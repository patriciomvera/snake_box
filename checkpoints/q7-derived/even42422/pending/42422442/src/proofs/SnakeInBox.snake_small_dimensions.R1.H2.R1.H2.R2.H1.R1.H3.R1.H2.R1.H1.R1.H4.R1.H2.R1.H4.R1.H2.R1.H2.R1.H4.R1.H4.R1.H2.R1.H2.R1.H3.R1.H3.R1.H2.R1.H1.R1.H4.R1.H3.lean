import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27412 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 3227973) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1080969475564880044) (lf 136350046027806) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131955422757064) (lf 112158642389068) (lf 131955422757064) (lf 131955422757064)) (node (lf 130307497500845) (lf 8781587017975575740452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 13690847308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288983) (lf 1130538755930636302) (lf 6510288983) (lf 6510288983)) (node (lf 7986913395) (lf 9076861042636729712710) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 86869874860062) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 9150666011339979096094) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1130538759554515012) (lf 15101321431) (lf 15101321431)) (lf 1112522164304265398)) (node (node (lf 97318390292621) (lf 112158642372675) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 7822338321638029361206) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 7674521155976508391444) (lf 16040927463) (lf 16040927463)) (lf 8523817025))) (node (node (node (lf 10000375941) (lf 3539279) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337364) (lf 105564793733166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 8855401042256591503444) (lf 64327403610133) (lf 64327403610133)) (node (lf 61030076637231) (lf 7969822193439333613606) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3691241495) (lf 12080930868) (lf 3691241495) (lf 3691241495)) (node (lf 8120705081) (lf 123159530176596) (lf 8120705081) (lf 8120705081)) (node (lf 1008925627905638600) (lf 1130517865746268182) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 112434676557187077582258228)) (node (node (lf 127005338427527) (lf 918833290969448500) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575609) (lf 1080958477025542188) (lf 12953575609) (lf 12953575609)) (node (lf 827459) (lf 1130537661385048152) (lf 827459) (lf 827459)) (lf 8121032761)) (node (node (lf 8707709976289488486540) (lf 1080980466318344259) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 1135012667535769664) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 8560027923010472411158) (lf 136904835915977) (lf 136904835915977)) (lf 3195139))) (node (node (node (lf 11476770955) (lf 3440987) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 131953475846196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 9298276029010826690656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946225) (lf 7969885249331675054128) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 188437) (lf 14227767363) (lf 188437) (lf 188437)) (node (lf 1564861) (lf 16107159664) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1130522264866586662) (lf 2056415) (lf 2056415)) (lf 139104664330421)) (node (node (lf 860199) (lf 109964250579008) (lf 860199) (lf 860199)) (node (lf 1459212463857246274) (lf 864786794422992942) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1925283) (lf 8707691942095406694412) (lf 1925283) (lf 1925283)) (lf 1121531563521802424)) (node (node (lf 105015240155303) (lf 1080987066810892384) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 1116998269160849472) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 8560226081394077073430) (lf 15906726059) (lf 15906726059)) (lf 3522847))) (node (node (node (lf 918828891447050372) (lf 3391851) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 12885540928) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1130517865075179532) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107217) (lf 8781541992974418231352) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960965571011592206) (lf 1335422) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 900825489194090526) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1130511270958104632) (lf 14832804045) (lf 14832804045)) (lf 113039213253971786519593014)) (node (node (lf 11745452171) (lf 136352864600131) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 864790089736650804) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 6789149494732342476814) (lf 16443613413) (lf 16443613413)) (lf 139104664527037)) (node (node (lf 35737416622125) (lf 1135043458626453624) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 1008923977697722454) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630434348) (lf 9002803831672416895012) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 954875279644983372) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 9076770951952484466724) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 131955086458956) (lf 3825655861) (lf 3825655861)) (node (lf 8120967257) (lf 1130504671472320532) (lf 8120967257) (lf 8120967257)) (node (lf 16577880275) (lf 8781695128555888640080) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517413499013) (lf 109964250415148) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 1116979577463177246) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1130534361642156102) (lf 1843297) (lf 1843297)) (lf 66528440393817)) (node (node (lf 130303739125901) (lf 131948912164899) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249747652) (lf 1080973874617516096) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 6789194534027151147028) (lf 16577847527) (lf 16577847527)) (lf 8389599345))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740181) (lf 123156980039726) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 9298239993616737894484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 8560226090190170095654) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488019) (lf 12886237248) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 14228111444) (lf 136902151184567) (lf 136902151184567)) (node (lf 778333) (lf 1130534358420930582) (lf 778333) (lf 778333)) (lf 136905641320661)) (node (node (lf 1035923583015338118) (lf 1080962877555081268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 869299194305118384) (lf 7527082325669036064814) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 1130537662458789992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 136905775554793)) (node (node (lf 26941189316623) (lf 1135023667417153620) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625468997) (lf 954868682575216704) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803273) (lf 9076545764274534137878) (lf 136905372803273) (lf 136905372803273)) (lf 3449251))) (node (node (node (lf 909820592747806859) (lf 3318163) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 31339772796967) (lf 105565330604086) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254355) (lf 1117024657439916144) (lf 65426915254355) (lf 65426915254355)) (node (lf 7584211025) (lf 8707800048277673082928) (lf 7584211025) (lf 7584211025))) (node (node (lf 729109) (lf 15033720928) (lf 729109) (lf 729109)) (node (lf 1564851) (lf 7527046288075924013086) (lf 1564851) (lf 1564851)) (node (lf 1126021967398977738) (lf 1130537658029604902) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 9150688575524852891828)) (node (node (lf 466981) (lf 963875879145463872) (lf 466981) (lf 466981)) (node (lf 125907840344261) (lf 109962840752174) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 9076861010750892507148) (lf 1876069) (lf 1876069)) (lf 2056315)) (node (node (lf 131404458762415) (lf 1135030264486920288) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 1080976074177642572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613)) (lf 3326247))) (node (node (node (lf 1216014782356905994) (lf 3244399) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 135802102669479) (lf 131954281152576) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 1130534357749841932) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507191877809) (lf 8781587028970692018232) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546511) (lf 783715955963707422) (lf 10671546511) (lf 10671546511)) (node (lf 16980123837) (lf 9298023791147809767454) (lf 16980123837) (lf 16980123837)) (node (lf 1810637) (lf 1130531062167699512) (lf 1810637) (lf 1810637)) (lf 113039213249465437307715638)) (node (node (lf 26941055131685) (lf 112155421147171) (lf 26941055131685) (lf 26941055131685)) (node (lf 963880284776317062) (lf 9298023803242437673012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 8560081961807954444302) (lf 16443547813) (lf 16443547813)) (lf 1139548160517701820)) (node (node (lf 62126769446959) (lf 138549404876924) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 1117015866312949856) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 7674674287159932289060) (lf 132507057873069) (lf 132507057873069)) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 16308936883) (lf 112161729380396) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1117004866230616140) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 7305703377987562766374) (lf 1957999) (lf 1957999))) (node (node (lf 12147925125) (lf 3473791) (lf 12147925125) (lf 12147925125)) (node (lf 466999) (lf 14227767374) (lf 466999) (lf 466999)) (node (lf 136903762043093) (lf 1130522263658627092) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007157) (lf 9076861052532334362712) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284114751620) (lf 810743601377476654) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 8855301941074556616748) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 1130531063778312272) (lf 15101321425) (lf 15101321425)) (lf 66528440295481)) (node (node (lf 103915728511117) (lf 138549404860494) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 7822338327135587500096) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 7969822183543728963604) (lf 16577781927) (lf 16577781927)) (lf 8389533761))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 11677974574) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 9150666042126304673878) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080995317913796782) (lf 7305739412282139934768) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532423) (lf 1638595) (lf 118208171532423) (lf 118208171532423)) (node (lf 136351858475188) (lf 138552827412566) (lf 136351858475188) (lf 136351858475188)) (node (lf 679963) (lf 1130500274499485732) (lf 679963) (lf 679963)) (lf 139104933028069)) (node (node (lf 3825524773) (lf 98966986276916) (lf 3825524773) (lf 3825524773)) (node (lf 680003) (lf 7084369475098456277038) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1130538762238869612) (lf 1876163) (lf 1876163)) (lf 136905775456441)) (node (node (lf 61026049777679) (lf 1080981565829988387) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 8855446067257749012544) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117020816129425608) (lf 7305739397988488773654) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244301))) (node (node (node (lf 1207006484530044938) (lf 3539297) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 65424633159703) (lf 117659958689846) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 1130481581190922252) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129722695761) (lf 8781695110963702595632) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253979) (lf 16107044931) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 900815593589293086) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 1130512369932877872) (lf 8389402717) (lf 8389402717)) (lf 69827109511283)) (node (node (lf 7046897713) (lf 1116999922857476160) (lf 7046897713) (lf 7046897713)) (node (lf 7822338331541218279556) (lf 1080959576537169966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 6789077437138304417806) (lf 7852630117) (lf 7852630117)) (lf 2072827)) (node (node (lf 7010555477762724118670) (lf 1117024657037197379) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806791) (lf 131954818023502) (lf 61028331806791) (lf 61028331806791)) (node (lf 59930564993069) (lf 6789194542823244169252) (lf 59930564993069) (lf 59930564993069)) (lf 3359023))) (node (node (node (lf 96217938911367) (lf 3195253) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 1638478) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 1130504671069667342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132506789224625) (lf 8781695115361749106744) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15101075615) (lf 1008895937332641822) (lf 15101075615) (lf 15101075615)) (node (lf 1548461) (lf 1135017067864358942) (lf 1548461) (lf 1548461)) (node (lf 6510338127) (lf 1130538758749208632) (lf 6510338127) (lf 6510338127)) (lf 136905775440055)) (node (node (lf 59926403915789) (lf 963882476215304259) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 7822338320538517733428) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 8560117990604973473806) (lf 7449944167) (lf 7449944167)) (lf 69826975227967)) (node (node (lf 7583834161) (lf 105563719991326) (lf 7583834161) (lf 7583834161)) (node (lf 1513271052884099148) (lf 1135039060915486832) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 139104396091621) (lf 8781478931584518651940) (lf 139104396091621) (lf 139104396091621)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 8929043885775664726162) (lf 131952938975276) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 1117024657037197390) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 8781442903887011250214) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087049461892) (lf 10603749406) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 466997) (lf 16643981390) (lf 466997) (lf 466997)) (node (lf 123709622493385) (lf 1130537656821645332) (lf 123709622493385) (lf 123709622493385)) (node (lf 66528305913909) (lf 9076870070726705397868) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691372583) (lf 1116988376039227438) (lf 3691372583) (lf 3691372583)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 1130538760359821392) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 8121131065)) (node (node (lf 130303739076749) (lf 13087260750) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 918839885556187200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121098345) (lf 6493992586751244533782) (lf 8121098345) (lf 8121098345)) (lf 8120967233))) (node (node (node (lf 891803995751956615) (lf 3211609) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 134702591025317) (lf 12080234548) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1135024762298269782) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 8707691961886615994416) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851410) (lf 1335374) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 138553498501216) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1130504672680280102) (lf 1810635) (lf 1810635)) (lf 136905641205941)) (node (node (lf 401447) (lf 1080963977066709046) (lf 401447) (lf 401447)) (node (lf 1728707) (lf 7822284274044454305838) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 6493992581253686394892) (lf 1892547) (lf 1892547)) (lf 136905641107641)) (node (node (lf 91277957943849737030778894) (lf 1117010368419266646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 9150666030031676768320) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 9076626829067826954262) (lf 7449976939) (lf 7449976939)) (lf 3408159))) (node (node (node (lf 11610988677) (lf 3178857) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407757334) (lf 138550679928886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 1130500272888872972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584161873) (lf 7674737348549831868472) (lf 7584161873) (lf 7584161873))) (node (node (lf 1548429) (lf 16644595832) (lf 1548429) (lf 1548429)) (node (lf 4362575917) (lf 7084369466302363254814) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 1130533260654116912) (lf 15101305045) (lf 15101305045)) (lf 66528440148023)) (node (node (lf 3154485291) (lf 112163608428579) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 7084369478396991160372) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 6789140487533087719438) (lf 15906709733) (lf 15906709733)) (lf 8389566573)) (node (node (lf 8781505959783715618958) (lf 131949851967555) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 1008922878186094676) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 7969786163542802956324) (lf 68726792233005) (lf 68726792233005)) (lf 3391797))) (node (node (node (lf 95668115988618) (lf 3211639) (lf 95668115988618) (lf 95668115988618)) (node (lf 7010591510958326464662) (lf 16107765872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1130531059349127182) (lf 1777753) (lf 1777753)) (node (lf 1085498367919390896) (lf 8707836088069808390212) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 319523) (lf 1116979577060089886) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 86869874950174) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1130531062973005892) (lf 6376054815) (lf 6376054815)) (lf 1117028513516142774)) (node (node (lf 90673421238059478307651596) (lf 1117004868713644108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 1080962875072053300) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 9076842997451894620174) (lf 7449927751) (lf 7449927751)) (lf 8523849825)) (node (node (lf 132504104607917) (lf 116558836432926) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 138551887904892) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091565) (lf 7674737337554715590692) (lf 139104396091565) (lf 139104396091565)) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 131954281685166) (lf 138549069316126) (lf 131954281685166) (lf 131954281685166)) (node (lf 131956429430988) (lf 7896161338824648720460) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127393965) (lf 9002947946860493013028) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 1130485979774369812) (lf 8120901719) (lf 8120901719)) (node (lf 16577896691) (lf 8707836094666878156880) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 783720904101576748) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 9298239963929923944478) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 1130517868967493702) (lf 15101321375) (lf 15101321375)) (lf 2039929)) (node (node (lf 130304007577771) (lf 112163273293900) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668971721) (lf 8855355989767643299894) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 7969669061156398088212) (lf 16577798375) (lf 16577798375)) (lf 8523751521))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 93091568007182266614972436) (lf 112161863598126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327135043605) (lf 9150548947436481200212) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438094895) (lf 8560118003799113007142) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5838725143) (lf 13087703092) (lf 5838725143) (lf 5838725143)) (node (lf 991289) (lf 131955623329876) (lf 991289) (lf 991289)) (node (lf 1117015867454570708) (lf 1130522263792844822) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 112434528969722038816768052)) (node (node (lf 127005875298439) (lf 918833285130903604) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575601) (lf 1116987274044571692) (lf 12953575601) (lf 12953575601)) (node (lf 827427) (lf 1130538760896692312) (lf 827427) (lf 827427)) (lf 8120901689)) (node (node (lf 8707709974640019669132) (lf 1117009266760155220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 105561572622400) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803301) (lf 9076536757075279380502) (lf 136905372803301) (lf 136905372803301)) (lf 3219847))) (node (node (node (lf 13624254603) (lf 3473755) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 136351522422836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 1117015861346893920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211049) (lf 8560181059691454447664) (lf 7584211049) (lf 7584211049))) (node (node (lf 466967) (lf 14228676692) (lf 466967) (lf 466967)) (node (lf 1548467) (lf 138555109113976) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 1130531060959739942) (lf 1728715) (lf 1728715)) (lf 9298276040563618513108)) (node (node (lf 3825606693) (lf 918839882200670272) (lf 3825606693) (lf 3825606693)) (node (lf 1459221259950268482) (lf 954873083842953262) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1990851) (lf 7969876222341210996748) (lf 1990851) (lf 1990851)) (lf 9187586568371679461560)) (node (node (lf 97318524477583) (lf 1080987068958376032) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 1135012667670364224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 9076734915458884042774) (lf 16040943787) (lf 16040943787)) (lf 3162407))) (node (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 116561118134336) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 1130522263121756172) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107185) (lf 9076689898154307928120) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960982613777399830) (lf 1032259) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 7527136360068471586846) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1130512370469748792) (lf 16980353237) (lf 16980353237)) (lf 113039213253971786519461942)) (node (node (lf 15772016811) (lf 136352865214584) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 8265006135112823734324) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 7969741115451901263886) (lf 15906676933) (lf 15906676933)) (lf 1139548161054703836)) (node (node (lf 62125695688749) (lf 136350381621368) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 1135024767264325718) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623227781164) (lf 9076590807967389319204) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 7717953587) (lf 100067101294636) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 9150666036628746534988) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 8781695104366632828964) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704687637) (lf 3391869) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 136353133035596) (lf 3825655861) (lf 3825655861)) (node (lf 12691900407449987498068) (lf 1130511268542185492) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577880243) (lf 8781713142954398154832) (lf 16577880243) (lf 16577880243))) (node (node (lf 125906229502117) (lf 1008900885470511148) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 1134993975972691998) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 1130537660177088582) (lf 6510288977) (lf 6510288977)) (lf 8121147497)) (node (node (lf 103915728511141) (lf 131952334995534) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044953874296258756) (lf 1135017070146060352) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911047) (lf 7969786154746709934100) (lf 16040911047) (lf 16040911047)) (lf 8389599329))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025331) (lf 131953073193006) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974708232082422267924) (lf 1080980467258097748) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192058031) (lf 8707908129171172032550) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 12885450816) (lf 118208171532435) (lf 118208171532435)) (node (lf 136902151184565) (lf 123159664394326) (lf 136902151184565) (lf 136902151184565)) (node (lf 761939) (lf 1130537656955863062) (lf 761939) (lf 761939)) (lf 136905641320629)) (node (node (lf 1035927981061849222) (lf 1080962874132160564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 8855247898978539700270) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (lf 136905775554777)) (node (node (lf 61026184060967) (lf 116559172321364) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 8855401031261475225664) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063176) (lf 6789194535126662774806) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3482023))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 13423263798) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1135039055949430896) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584210993) (lf 8781587024572645507120) (lf 7584210993) (lf 7584210993))) (node (node (lf 5973155861) (lf 15033172035) (lf 5973155861) (lf 5973155861)) (node (lf 1564843) (lf 9297933719155262193694) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1130538757541249062) (lf 1810525) (lf 1810525)) (lf 9298262528114529304756)) (node (node (lf 7046897701) (lf 1080969471201927232) (lf 7046897701) (lf 7046897701)) (node (lf 112713432342661) (lf 1080959575597367342) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 6493920524759159963662) (lf 7315726437) (lf 7315726437)) (lf 1024123)) (node (node (lf 131403519221903) (lf 123156242088032) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1135019269706186828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722712141) (lf 6789149506826970382372) (lf 62129722712141) (lf 62129722712141)) (lf 3391789))) (node (node (node (lf 1216014783430647818) (lf 3285391) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 135802102669463) (lf 136352327729216) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1130537656284774412) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856721) (lf 8781623057767711047736) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999903581552427150) (lf 810737553727979550) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12685058221) (lf 864777998329970718) (lf 12685058221) (lf 12685058221)) (node (lf 2072797) (lf 1130533261190987832) (lf 2072797) (lf 2072797)) (lf 136905775538391)) (node (node (lf 26941055082509) (lf 112163272900684) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035937878814244998) (lf 864790092957876276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 7305739393590442262542) (lf 15369543845) (lf 15369543845)) (lf 9335178535360133824700)) (node (node (lf 4362477613) (lf 138551552360572) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192781) (lf 1135030264822464608) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 7969822192339821985828) (lf 139104127639757) (lf 139104127639757)) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 116559775957036) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1117009263874179150) (lf 16309215443) (lf 16309215443)) (node (lf 62129856929871) (lf 7674638259462424887334) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295408773) (lf 3506559) (lf 14295408773) (lf 14295408773)) (node (lf 8120639543) (lf 14362001486) (lf 8120639543) (lf 8120639543)) (node (lf 123709622509769) (lf 1130531059751780372) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727597867123) (lf 8781713156148537688168) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1026919682161262724) (lf 819750800632234030) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292335) (lf 864785694911365164) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 1130533262801600592) (lf 15101305049) (lf 15101305049)) (lf 66528440164409)) (node (node (lf 130304812916909) (lf 138551552344142) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772262603) (lf 8855355995265201438784) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 7969930269934786052116) (lf 15503777959) (lf 15503777959)) (lf 8389402689))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 9298239994716249522262) (lf 119311307415701) (lf 119311307415701)) (node (lf 131957436268718) (lf 7674674293757002055728) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118209782210711) (lf 13691543628) (lf 118209782210711) (lf 118209782210711)) (node (lf 136352328261814) (lf 14362329174) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608356753915930) (lf 1130517866685792292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104933028053)) (node (node (lf 319525) (lf 109963377926198) (lf 319525) (lf 319525)) (node (lf 1614019) (lf 900819992709611566) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1130537662861443182) (lf 1876131) (lf 1876131)) (lf 136905775325369)) (node (node (lf 91276186993368266130636814) (lf 1080981565829988419) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871749) (lf 9150593972437638709312) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664621465800) (lf 7674674279463350894614) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3244303))) (node (node (node (lf 11610988683) (lf 3162467) (lf 11610988683) (lf 11610988683)) (node (lf 93694038668630720082395158) (lf 123157516910646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 1130484879725854732) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129722695729) (lf 9076861030542101807152) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220749) (lf 16107724912) (lf 1220749) (lf 1220749)) (node (lf 2056363) (lf 7527082316872943042590) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1130517867491098672) (lf 6241820749) (lf 6241820749)) (lf 66528440377431)) (node (node (lf 860209) (lf 1135014321366990912) (lf 860209) (lf 860209)) (node (lf 8412634141899923931268) (lf 9298276001523035996206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 7969669057857863204878) (lf 7315693637) (lf 7315693637)) (lf 2056435)) (node (node (lf 8781505959783715651750) (lf 1117024662070427760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 136352864600142) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930637) (lf 7231916400593078714404) (lf 68727060930637) (lf 68727060930637)) (lf 3457327))) (node (node (node (lf 783713206178758790) (lf 3277173) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 14228717652) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1130511268139532302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919587536) (lf 9076861034940148318264) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1843393) (lf 1080953531370700830) (lf 1843393) (lf 1843393)) (node (lf 16980091053) (lf 7822338308443889827870) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 1130512371275055172) (lf 8523620447) (lf 8523620447)) (lf 136905775308983)) (node (node (lf 90671650296583557193433100) (lf 963882483530252364) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125765) (lf 8855355988668131672116) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 8781478919489890746382) (lf 7986815079) (lf 7986815079)) (lf 115457101795695841518534718)) (node (node (lf 106114751783085) (lf 13423067166) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513271053890756686) (lf 131954818138224) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057823949) (lf 9002839860469435924516) (lf 132507057823949) (lf 132507057823949)) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 136350985551916) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1135039055815114830) (lf 1744981) (lf 1744981)) (node (lf 62129856700463) (lf 9076590809066900946982) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 16912449614) (lf 8120639541) (lf 8120639541)) (node (lf 136904298930389) (lf 1130538756333289492) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727329169461) (lf 9076897092324469669996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10847144912193109418018) (lf 1135002774548742190) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362543153) (lf 1135001672419491884) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 1130531064315183192) (lf 843877) (lf 843877)) (lf 66528306077785)) (node (node (lf 6936768500368374268044) (lf 963886874261880899) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 954868679756595264) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044900) (lf 6789140491931134230550) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 7584096321))) (node (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 134702591025301) (lf 116560312827956) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 9150666047623862812768) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 8781478938181588418608) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870385950048390) (lf 639043) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 15033417824) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413)) (lf 136905641074869)) (node (node (lf 7046832167) (lf 1116992774085738550) (lf 7046832167) (lf 7046832167)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 6789140486433576091660) (lf 1892515) (lf 1892515)) (lf 136904835801273)) (node (node (lf 97318524510375) (lf 1135024764781297750) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 9298239982621621616704) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261412394) (lf 7674737329858134196246) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3440927))) (node (node (node (lf 13758472325) (lf 3211625) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957927) (lf 12214845494) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 1130504670935449612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584161841) (lf 7969885253729721565240) (lf 7584161841) (lf 7584161841))) (node (node (lf 120958896734348) (lf 16912769148) (lf 120958896734348) (lf 120958896734348)) (node (lf 8389140541) (lf 7527091324072197799966) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1130534360165761072) (lf 15101305037) (lf 15101305037)) (lf 69826975260759)) (node (node (lf 11745468587) (lf 112163609403468) (lf 11745468587) (lf 11745468587)) (node (lf 1468220762757849154) (lf 7527091336166825705524) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16443580645) (lf 7674584203072756809742) (lf 16443580645) (lf 16443580645)) (lf 68727329366077)) (node (node (lf 8781505959233624260750) (lf 131954482593904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1080980472224153684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623630630988) (lf 8560081973902582349860) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424565))) (node (node (node (lf 95668115988614) (lf 3252619) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653869361651925158) (lf 16644636792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 1130533258372415502) (lf 53332287348821) (lf 53332287348821)) (node (lf 1085498367650955440) (lf 9076861041537218084932) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 352291) (lf 1134996726899245086) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 8855392005370522796062) (lf 4362592303) (lf 4362592303)) (node (lf 8523604047) (lf 1130533261996294212) (lf 8523604047) (lf 8523604047)) (lf 1117028513516011702)) (node (node (lf 90673421238057828838834188) (lf 1117004865827602499) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906183) (lf 1116991672091082804) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 9076861011850404134926) (lf 7986798663) (lf 7986798663)) (lf 8523849793)) (node (node (lf 105564995961004) (lf 117658348077086) (lf 105564995961004) (lf 105564995961004)) (node (lf 132506252353741) (lf 1080976068271784012) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057627309) (lf 7969930278730879074340) (lf 132507057627309) (lf 132507057627309)) (lf 3547567))))) (node (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 131954281685164) (lf 10604232734) (lf 131954281685164) (lf 131954281685164)) (node (lf 131956429430984) (lf 8855392030659290234956) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298240007368016167116) (lf 9076734923155465437220) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 117661435084876) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 1130494775867523092) (lf 6510288981) (lf 6510288981)) (node (lf 16443662547) (lf 9076770976141740277840) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 810742501865848876) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 1080950780444147742) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1130531063107223622) (lf 14967038111) (lf 14967038111)) (lf 8121147509)) (node (node (lf 95119232770189) (lf 117653516173347) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 963870384271835190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 6493992585651732906004) (lf 15638257863) (lf 15638257863)) (lf 8523751489))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593222676) (lf 11677581358) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632900) (lf 963886876946251860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110621361578709332567834670) (lf 8707691956389057855526) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5838921751) (lf 12215148598) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 136353669906516) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117012018962530504) (lf 1130531059885998102) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 112434676557187076642734132)) (node (node (lf 819750800901554310) (lf 954862087988478004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115557171377) (lf 7084360467899201519662) (lf 106115557171377) (lf 106115557171377)) (node (lf 942183) (lf 1130533264412213352) (lf 942183) (lf 942183)) (lf 66527500640313)) (node (node (lf 8707709976289488437388) (lf 1117009268907638868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 8855392024062220468288) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 6494001593950499291158) (lf 132506789388489) (lf 132506789388489)) (lf 3293443))) (node (node (node (lf 11476787339) (lf 3490139) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 1135030259856408672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913489) (lf 7969930285327948841008) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 729111) (lf 14362001475) (lf 729111) (lf 729111)) (node (lf 1548459) (lf 16644030584) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130533259983028262) (lf 2056403) (lf 2056403)) (lf 9298276040563618513076)) (node (node (lf 401445) (lf 105558351282211) (lf 401445) (lf 401445)) (node (lf 1459221260487139394) (lf 1080973873409556526) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990819) (lf 7969930265536739541004) (lf 1990819) (lf 1990819)) (lf 1121531562716496056)) (node (node (lf 131403519221927) (lf 1117015863829921888) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 112163608445004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 8781695096670051434518) (lf 15772246187) (lf 15772246187)) (lf 3211559))) (node (node (node (lf 25840603750411) (lf 3244397) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802505339063) (lf 117660629778496) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1130531059214909452) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074449) (lf 7969930289725995352120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399822) (lf 1597566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 8855301933377975222302) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 1130517868027969592) (lf 1810645) (lf 1810645)) (lf 113038991888536552793096246)) (node (node (lf 8633859947400709554314) (lf 138551888470140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127007083520135) (lf 8855301945472603127860) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676901) (lf 8560036925811680657422) (lf 15906676901) (lf 15906676901)) (lf 1139548161054703804)) (node (node (lf 4362477615) (lf 136347898544195) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412365) (lf 117661166977110) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091627) (lf 7231952429390097743908) (lf 139104396091627) (lf 139104396091627)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 12282405043) (lf 105564659515436) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 9298239989218691383372) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 9076861023945032040484) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925139) (lf 3416479) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 138552156323916) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509781) (lf 1130512368053829652) (lf 123709622509781) (lf 123709622509781)) (node (lf 16309182643) (lf 9076861048134287851600) (lf 16309182643) (lf 16309182643))) (node (node (lf 810742502000967812) (lf 1116987276527599660) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 1130538759688732742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8121147481)) (node (node (lf 97318390243469) (lf 131954482479182) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874766045382) (lf 109964048711744) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040911015) (lf 7305739396888977145876) (lf 16040911015) (lf 16040911015)) (lf 8389599297))) (node (node (node (lf 10134610055) (lf 3424597) (lf 10134610055) (lf 10134610055)) (node (lf 99517816152213) (lf 136351119769646) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 1117009264277127252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131957436268774) (lf 9076861025044543668262) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118209782145171) (lf 1638563) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897460) (lf 131955757547606) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 1130538756467507222) (lf 761931) (lf 761931)) (lf 139104664576213)) (node (node (lf 8486322024707295297670) (lf 1116991674574110772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 9297969756748374245422) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1130534364192292972) (lf 1925349) (lf 1925349)) (lf 136905775554745)) (node (node (lf 61026184060943) (lf 116556688949315) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 9298122889031309770816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465828) (lf 7969786155846221561878) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3547567))) (node (node (node (lf 147337511018506) (lf 3408225) (lf 147337511018506) (lf 147337511018506)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1135043453995942008) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856716849) (lf 8781623053369664536624) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 729145) (lf 15033983072) (lf 729145) (lf 729145)) (node (lf 2056383) (lf 774706005782396958) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130504673351368752) (lf 6510321749) (lf 6510321749)) (lf 9298276040562678857908)) (node (node (lf 860197) (lf 1080971125838446656) (lf 860197) (lf 860197)) (node (lf 125908377215173) (lf 954858786970566702) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 6789068429939049660430) (lf 7852597349) (lf 7852597349)) (lf 1040507)) (node (node (lf 131403384971431) (lf 123158389571680) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 112163608838220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 7674593222366639472676) (lf 68726792478797) (lf 68726792478797)) (lf 3457325))) (node (node (node (lf 1216014783430770703) (lf 3309935) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1130538755796418572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856689) (lf 9076770962947600744504) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1581215) (lf 819744752982736926) (lf 1581215) (lf 1581215)) (node (lf 1548469) (lf 954873082769211422) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (lf 136905775538359)) (node (node (lf 59926672416805) (lf 954875276826345507) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 1008916279774150708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 7674674275065304383502) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 8523800687)) (node (node (lf 7583703085) (lf 98966650126366) (lf 7583703085) (lf 7583703085)) (node (lf 12396716473473078771788) (lf 123158725116000) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104127639725) (lf 8560118002699601379364) (lf 139104127639725) (lf 139104127639725)) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 117659287601196) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 116556688949326) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929839) (lf 7969786164642314584102) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295670933) (lf 3539327) (lf 14295670933) (lf 14295670933)) (node (lf 4362543157) (lf 15033172046) (lf 4362543157) (lf 4362543157)) (node (lf 136904298930391) (lf 1130533258775068692) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867093) (lf 9076861061328427384936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8412526040113556504708) (lf 954870335063883822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 1008916279237279788) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 1130534362313244752) (lf 15101305041) (lf 15101305041)) (lf 8121131113)) (node (node (lf 130304007577741) (lf 10939777102) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 9150503900445091135552) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 9076861015148939018260) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 8121098337))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 134702859493557) (lf 105565196386356) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771093) (lf 1080981566769725526) (lf 134704738771093) (lf 134704738771093)) (node (lf 131957436235950) (lf 7969822198936891752496) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 819742003734659206) (lf 13690830915) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261812) (lf 131956428636256) (lf 136352328261812) (lf 136352328261812)) (node (lf 1827037) (lf 1130531060825522212) (lf 1827037) (lf 1827037)) (lf 139104933028021)) (node (node (lf 7046750245) (lf 963870386754863158) (lf 7046750245) (lf 7046750245)) (node (lf 1630403) (lf 900825490267832366) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1130538762373087342) (lf 1925351) (lf 1925351)) (lf 136905641238745)) (node (node (lf 91277957943850287122169894) (lf 1117010366271782998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 9298167925027583557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621449416) (lf 7969822184643240591382) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424537))) (node (node (node (lf 13758472331) (lf 3195235) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855638) (lf 131953610063926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1130485979237498892) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584194641) (lf 9076870037741356564528) (lf 7584194641) (lf 7584194641))) (node (node (lf 1548437) (lf 16644333688) (lf 1548437) (lf 1548437)) (node (lf 1126004373065187498) (lf 8855247890182446678046) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389369941) (lf 1130522265537675312) (lf 8389369941) (lf 8389369941)) (lf 69827109511255)) (node (node (lf 860217) (lf 105561572532288) (lf 860217) (lf 860217)) (node (lf 8412670170696942895236) (lf 1116988373556199470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 6125057700878335901710) (lf 7852564549) (lf 7852564549)) (lf 2056427)) (node (node (lf 8781442908838841073806) (lf 1135039058432458864) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 138551887888462) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930605) (lf 7305703376888051138596) (lf 68727060930605) (lf 68727060930605)) (lf 3506479))) (node (node (node (lf 86871016292486) (lf 3309941) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802505322647) (lf 14362935382) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 1130512367651176462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919587504) (lf 9076870042139403075640) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15033958558) (lf 1080950779504255006) (lf 15033958558) (lf 15033958558)) (node (lf 2072765) (lf 8855355976573503766558) (lf 2072765) (lf 2072765)) (node (lf 6510338079) (lf 1130517868833275972) (lf 6510338079) (lf 6510338079)) (lf 135805189939383)) (node (node (lf 90673421238059478307651620) (lf 1080976068271767619) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 1135006070466002996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 7969930266636251168782) (lf 7047274567) (lf 7047274567)) (lf 8523849849)) (node (node (lf 132503030849709) (lf 112160789856286) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271053890756684) (lf 1135043458961997944) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507057823917) (lf 9076626836764408348708) (lf 132507057823917) (lf 132507057823917)) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3408207) (lf 1597587) (lf 1597587)) (node (lf 93089501971846011145191444) (lf 138550008840236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 131949851967566) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438324303) (lf 7305739406784581795878) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080563219) (lf 11678277678) (lf 2080563219) (lf 2080563219)) (node (lf 8120639541) (lf 1032270) (lf 8120639541) (lf 8120639541)) (node (lf 136903762026697) (lf 1130504671606538262) (lf 136903762026697) (lf 136903762026697)) (lf 112434676557187077582389332)) (node (node (lf 100617059360903) (lf 819754099167117364) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 94566456344620) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 1130533263338471512) (lf 876645) (lf 876645)) (lf 66528306077753)) (node (node (lf 8707709976289488486564) (lf 963886881576763476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 1080969471202017344) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 7674584207470803320854) (lf 136905372803303) (lf 136905372803303)) (lf 3162371))) (node (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 117659824472116) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 9298240000213807661152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211053) (lf 9002839867066505691184) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870386419851398) (lf 1597518) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1007667) (lf 136355548954736) (lf 1007667) (lf 1007667)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (lf 139104664461525)) (node (node (lf 466983) (lf 1135007172595253302) (lf 466983) (lf 466983)) (node (lf 55531042086981) (lf 9150449847353957941294) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 7674584201973245181964) (lf 1990891) (lf 1990891)) (lf 1121531563521933528)) (node (node (lf 97318524510351) (lf 1135024762163740739) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 1080969472141819968) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 7969885235038023893014) (lf 16040960235) (lf 16040960235)) (lf 3473695))) (node (node (node (lf 112711552835717) (lf 3228009) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 13423345728) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1130511268005314572) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129454063665) (lf 8560181064089500958776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 9297978755151535980574) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1130537658700693552) (lf 16980386013) (lf 16980386013)) (lf 69826975031351)) (node (node (lf 11611234443) (lf 13423370318) (lf 11611234443) (lf 11611234443)) (node (lf 1468229558850871362) (lf 9150404814656219037748) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 15638241477) (lf 8560027918612425900046) (lf 15638241477) (lf 15638241477)) (lf 114852565098911132447113276)) (node (node (lf 1450033) (lf 1135043456478969976) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 1135023667752697940) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 8707655926492527198244) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473717))) (node (node (node (lf 10134659219) (lf 3277175) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 16913072252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 1130534357884059662) (lf 66526426882133) (lf 66526426882133)) (node (lf 1085497268139327664) (lf 7969930297422576746566) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 417827) (lf 1134993975838007326) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 954849990877544478) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 1130534361507938372) (lf 6375989279) (lf 6375989279)) (lf 9150697582724241866934)) (node (node (lf 90673421238059478307602444) (lf 1117004870861127756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311039013061) (lf 9150449851752004452406) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 6493929535256949604372) (lf 7986798631) (lf 7986798631)) (lf 8523817073)) (node (node (lf 1080969475564880044) (lf 123155906297886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353737) (lf 1117004865827618892) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127590605) (lf 8560226089090658467876) (lf 139104127590605) (lf 139104127590605)) (lf 3178821))))) (node (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653896) (lf 9298113888429124780108) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007368016167084) (lf 8781623046772594769956) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 945853788350218387) (lf 3187075) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953558581) (lf 123158993305676) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 1130500273425743892) (lf 8120901717) (lf 8120901717)) (node (lf 16443662515) (lf 8707908152260916215888) (lf 16443662515) (lf 16443662515))) (node (node (lf 3557138469) (lf 819749701120606252) (lf 3557138469) (lf 3557138469)) (node (lf 4228243487) (lf 9298275992726942973982) (lf 4228243487) (lf 4228243487)) (node (lf 123160269340830) (lf 1130533262130511942) (lf 123160269340830) (lf 123160269340830)) (lf 66528440393833)) (node (node (lf 130303739125925) (lf 117653516173379) (lf 130303739125925) (lf 130303739125925)) (node (lf 972891882211819716) (lf 9298239977124063477814) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15638257831) (lf 7674584206371291693076) (lf 15638257831) (lf 15638257831)) (lf 8523620417))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 101716973740197) (lf 117659421818926) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 9150666041026793046100) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 110620845065368920025317422) (lf 8781478932684030279718) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614297269) (lf 138552693194836) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454554312) (lf 1130533258909286422) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 139104933028083)) (node (node (lf 1035927981531652258) (lf 1008905283517022260) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953526449) (lf 900818893197967406) (lf 12953526449) (lf 12953526449)) (node (lf 942187) (lf 1130534363923857512) (lf 942187) (lf 942187)) (lf 113643491687329514818043960)) (node (node (lf 1433647) (lf 1135023665269669972) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 9298113881832055013440) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 6789149499130388987926) (lf 136904835899593) (lf 136904835899593)) (lf 3318163))) (node (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 12080627764) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 8560226095687728234544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 466965) (lf 14362894422) (lf 466965) (lf 466965)) (node (lf 2056381) (lf 16912466044) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130534359494672422) (lf 2056395) (lf 2056395)) (lf 9298276040563618382004)) (node (node (lf 7046832165) (lf 954868679756505152) (lf 7046832165) (lf 7046832165)) (node (lf 117111747322053) (lf 1135017068938100782) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 8707836057283482812428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1121530463204868280)) (node (node (lf 105015240155279) (lf 1135030262339436640) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 954875284611039308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 9076861016248450646038) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309863))) (node (node (node (lf 43433863667727) (lf 3162479) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 123158187999296) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1130533258238197772) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192074417) (lf 8560226100085774745656) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86441664369572064459407374) (lf 774708756708950046) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581245) (lf 9150449838557864919070) (lf 1581245) (lf 1581245)) (node (lf 16980353229) (lf 1130522266074546232) (lf 16980353229) (lf 16980353229)) (lf 113039213253971785714155574)) (node (node (lf 1417261) (lf 13423370366) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 9150449850652492824628) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 6789194530728616263694) (lf 16443547845) (lf 16443547845)) (lf 1139548161054572732)) (node (node (lf 7583703087) (lf 136352529105016) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 1080987069293920352) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 7305739405685070168100) (lf 132507057873101) (lf 132507057873101)) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 12148170899) (lf 13423181868) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1080976069211586636) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007367613317292) (lf 6789194543922755797030) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295408787) (lf 3383707) (lf 14295408787) (lf 14295408787)) (node (lf 4362543159) (lf 13691240524) (lf 4362543159) (lf 4362543159)) (node (lf 119311441764553) (lf 1130517865612050452) (lf 119311441764553) (lf 119311441764553)) (node (lf 9224480056519836713138) (lf 8781695132953935151192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026919682631049378) (lf 1135001675037114412) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575599) (lf 864785691690139692) (lf 12953575599) (lf 12953575599)) (node (lf 15101321433) (lf 1130522267685158992) (lf 15101321433) (lf 15101321433)) (lf 66528440295513)) (node (node (lf 130304007577765) (lf 136352529055822) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874766045380) (lf 918839882334961728) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16577781959) (lf 7674674278363839266836) (lf 16577781959) (lf 16577781959)) (lf 8389533793))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 138550143057966) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 1135023662786642004) (lf 134704738771155) (lf 134704738771155)) (node (lf 1080995317913796782) (lf 7231952435987167510576) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488007) (lf 1638467) (lf 100615985488007) (lf 100615985488007)) (node (lf 1116998273120780468) (lf 136353804124246) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 680011) (lf 1130494776941264932) (lf 680011) (lf 680011)) (lf 139104664576181)) (node (node (lf 3288653861) (lf 1135006073083625524) (lf 3288653861) (lf 3288653861)) (node (lf 614467) (lf 810743598894448686) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1130537662727225452) (lf 1990885) (lf 1990885)) (lf 136905775456473)) (node (node (lf 61026049810471) (lf 116561319805012) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 963875881829974080) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 9076590800270807924758) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195149))) (node (node (node (lf 147339658502154) (lf 3514795) (lf 147339658502154) (lf 147339658502154)) (node (lf 65424767508503) (lf 116560447045686) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 138002668584987) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584194665) (lf 8707908134668730171440) (lf 7584194665) (lf 7584194665))) (node (node (lf 1261056277933637652) (lf 16107462768) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1466539) (lf 7084333437505344225310) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1130511270421233712) (lf 6510321741) (lf 6510321741)) (lf 2023543)) (node (node (lf 466993) (lf 1116998268757762112) (lf 466993) (lf 466993)) (node (lf 8412670172896167502018) (lf 9150666020136072118318) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 6493929531958414721038) (lf 7047258181) (lf 7047258181)) (lf 1007723)) (node (node (lf 131403384938639) (lf 1117024659922944112) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139655) (lf 116561655005262) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478765) (lf 8560036937906308562980) (lf 68726792478765) (lf 68726792478765)) (lf 3522861))) (node (node (node (lf 96217938911371) (lf 3482023) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418983) (lf 12885934144) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 1130494775464869902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057660081) (lf 8707908139066776682552) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1843359) (lf 864777994370547742) (lf 1843359) (lf 1843359)) (node (lf 16980091061) (lf 1080973872335814686) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135)) (lf 136905775440087)) (node (node (lf 59926672416781) (lf 954875276826345539) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575395639430) (lf 109963243405364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 7969822180245194080270) (lf 1892455) (lf 1892455)) (lf 69826975227999)) (node (node (lf 62126769446957) (lf 100066161770526) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513262256791076940) (lf 1117024662405972080) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 130307900154029) (lf 8707691955289546227748) (lf 130307900154029) (lf 130307900154029)) (lf 3522875)))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 1335435) (lf 1335435)) (node (lf 16308920467) (lf 123156845821996) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1080981565829988430) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574799) (lf 8560081975002093977638) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 10940039198) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 16107044942) (lf 4362543157) (lf 4362543157)) (node (lf 136903762043081) (lf 1130534358286712852) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867061) (lf 9076870068527682142312) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1368103) (lf 1008901984982138926) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 109962706534444) (lf 12819226783) (lf 12819226783)) (node (lf 15101272273) (lf 1130537660848177232) (lf 15101272273) (lf 15101272273)) (lf 8121131097)) (node (node (lf 103915460010125) (lf 8456355907) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 9298077853035035983936) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 6125057705276382412822) (lf 1908841) (lf 1908841)) (lf 8121098305))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1117010363788755030) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407344877742) (lf 8560118009296671146032) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963857191810515078) (lf 13691805772) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499755) (lf 136354475212896) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1130500274633703462) (lf 1810643) (lf 1810643)) (lf 136905641205973)) (node (node (lf 3825606695) (lf 1008906383028650038) (lf 3825606695) (lf 3825606695)) (node (lf 1663171) (lf 7527136368864564609070) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1130538762775740532) (lf 1990887) (lf 1990887)) (lf 136905641238713)) (node (node (lf 91277957943850287122169870) (lf 1117010363385823299) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 1008911878103760960) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 9002839852772854530070) (lf 1925227) (lf 1925227)) (lf 3359007))) (node (node (node (lf 112711552835723) (lf 3309923) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104703966975552176150) (lf 136351656640566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722499121) (lf 9076680890955053170744) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1810581) (lf 16643981379) (lf 1810581) (lf 1810581)) (node (lf 4362575925) (lf 810734802801426462) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 1130531061630828592) (lf 8389369933) (lf 8389369933)) (lf 69827109511223)) (node (node (lf 1400875) (lf 107215269642304) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 1135002772065714222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 6493992582353198022670) (lf 6778560549) (lf 6778560549)) (lf 2072701)) (node (node (lf 8781505959783715651726) (lf 1135039060579942512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 43435743043599) (lf 13422805070) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722466349) (lf 7674638258362913259556) (lf 62129722466349) (lf 62129722466349)) (lf 3375413))) (node (node (node (lf 95667109314694) (lf 3162487) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 15034024032) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1130517865209397262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8892402629997261095088) (lf 7969930296323065118788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 303139) (lf 1116982328389730334) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 918821193858514974) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1130522266879852612) (lf 8523604055) (lf 8523604055)) (lf 1117028513516142806)) (node (node (lf 90673421184014633310388236) (lf 1080976073842098252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311039013063) (lf 98964502855732) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986864231) (lf 8560262105793049591822) (lf 7986864231) (lf 7986864231)) (lf 8523849841)) (node (node (lf 132504104607919) (lf 10603839518) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556937) (lf 136352864649336) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091597) (lf 7674728330355460833316) (lf 139104396091597) (lf 139104396091597)) (lf 3440961)))) (node (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337380) (lf 11543756844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 136347898544206) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 7674674288259443916838) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838659603) (lf 13087653934) (lf 5838659603) (lf 5838659603)) (node (lf 532537) (lf 117661971955796) (lf 532537) (lf 532537)) (node (lf 136904298930377) (lf 1130511268676403222) (lf 136904298930377) (lf 136904298930377)) (lf 112434676557187077582389300)) (node (node (lf 127005875364007) (lf 109964250480692) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691389105) (lf 9150666019036560490540) (lf 106115691389105) (lf 106115691389105)) (node (lf 942181) (lf 1130534362850115672) (lf 942181) (lf 942181)) (lf 8121032793)) (node (node (lf 8707655931444491223180) (lf 1008922875703066708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 1116998268757852224) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404873) (lf 7969732112650693017622) (lf 132506789404873) (lf 132506789404873)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 123157382692916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 1080987064327864416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946257) (lf 9076626843361478115376) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551422750854) (lf 14228414548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 138554572243056) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 1130517866820010022) (lf 1827019) (lf 1827019)) (lf 139104664461493)) (node (node (lf 7046897703) (lf 100066497904694) (lf 7046897703) (lf 7046897703)) (node (lf 11953940565911115702338) (lf 9298023799943902789678) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925315) (lf 6789194529629104635916) (lf 1925315) (lf 1925315)) (lf 1121531563521933496)) (node (node (lf 131403519221931) (lf 117656200593475) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960629957) (lf 9298276011418640646208) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 7969930271034297679894) (lf 15906726091) (lf 15906726091)) (lf 3490079))) (node (node (node (lf 13758734477) (lf 3309929) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669491) (lf 112163071557696) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 1130512367516958732) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107241) (lf 8707755016679445807160) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551816850382935736334) (lf 16913031292) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 819742002056183838) (lf 8389107765) (lf 8389107765)) (node (lf 1843421) (lf 1130538758212337712) (lf 1843421) (lf 1843421)) (lf 113039213253971786519593046)) (node (node (lf 15772000427) (lf 131954818703472) (lf 15772000427) (lf 15772000427)) (node (lf 1468229559387742274) (lf 7527136372163099492404) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15638241445) (lf 6494001589552452780046) (lf 15638241445) (lf 15638241445)) (lf 139104664527069)) (node (node (lf 3288719405) (lf 1135043453861691459) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 116561655349332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 8781442902787499622436) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506485))) (node (node (node (lf 12013707411) (lf 3309943) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1638526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 1130537656418992142) (lf 5973401685) (lf 5973401685)) (node (lf 1990771) (lf 9076734941847163109446) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 89620801896478) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 963857190132301854) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1130537660042870852) (lf 8523603999) (lf 8523603999)) (lf 1117028512710705334)) (node (node (lf 97318390292645) (lf 1135019269370642508) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 864791192469504054) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 6789077440436839301140) (lf 6912794663) (lf 6912794663)) (lf 8523817057)) (node (node (lf 131953275027628) (lf 131951999451166) (lf 131953275027628) (lf 131953275027628)) (node (lf 123159329734856) (lf 1135019264605536332) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590573) (lf 8707800041680603316260) (lf 139104127590573) (lf 139104127590573)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p27412 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d923b4cdff1f92373404f8e05048e15fc07c832d0b5a16c433383811c0237dc3b685b90ed220143fe87ff1092221c4448857100e3d3c7cf852906be34f436983ab13ce278c608854707260f1a3b4cdff0b5a199c70085b91f92373404f8e050b620e046fb82470afe03e41968cb306860d141d5841b1a7a3d3c44488551f3e14a43408faf1c0608d436184eb0ed13d3e2bf80f90f8a046c0d381b11ab61e7601f8076813f091c2bf80f9065a09ac6ce80c11b0e0c9c15a823b1c06034c69e8ecf0aba37dc1d58343100a1ff442488870f8e1e74403811b06be069c04f80011f0a3d3a767c5ad0b6218e433383811c0237dc3ac85b907563b3a7cfc52f0cfe16b429486671f3d3f2619681010b0e3c640958d9d04d23814140880911121ffc7e48fcb818a37ea7e4c32d0182361c7d48fc91bee15747d14fc986860eac7e3c0d31a793f166fc832d027a053c6e68dd70202161c0948f971f5a069c70085b90af20d747e1c80f109221b431e86269f8315642d64fbf8356189a2d5c3750b553ef6134812a9f770cac1a24fb98eda380432f8ee89f6f1a0c37c4fa386663e8a7dacf9d1bd13ece0b182d486d737dc1ba836a8dcf03346fd46e38dce14943714fb18b0a0cd41bd836a9f5f19fc3408e030e6a156c3644fad9f2e070c70083d91ab53e8e0148fa29e9f3d3c6ad4fab8b0e3c627d4c41b08660d146fb4fa7911a21342864fa5820204aa7d1c38106a93e862c38f9c9f3f16e47004f9d9e3203146ce4f9b9bf603346f44f99865a15ec225835e9f2f071478b4f958d021b920c8c19103020b527c9cecb10113e460618d9c9f1f000c0078435047602627c6c3270565187625f83c28c27184c30e862116a111d61958555083a0d12239c473097a11d2773c0371dcd3e2e34185670a8d18d61998634850315ec22a835e84ff09fc16482809f13156c39a85b09f0f156c39b85b09f0b00f40004f8390f61eca7c0c46106d93dfe003800301693df600180b69ef71a0c39686fc86cf0cd41b34f7980620daa764c0371d913dde22f8366817b14a436f8855111221e205cc0bd001e02e27bac5730a9a1a042cd8859110e21dc37046cd81fe008c08646c785460a7c5b3460f8d9a14bc363460b8c1e14b43054f7387ee136c1e647cd90de1f323e7c7fb0f9d3dc6132825f05a93dbe18982789edb01f405b4f6b8a5a18ba7b4c07d01311bfe01f80608df71bec29b86fe9c933924725863b1c8d3cae1878f2a9ecf22543f7c2bf0ff61fba3f2c8850fc93d9637c86f704ee11ba7b1c26b08dd3d86207868e9ebf3d6c4044f5d90b63d6e44488709eb300fc03a4f578206057400f4f558022151a7a9c57f1ea30cb41ae4f4f807601da7a6c32d06bd21ce43588729e97083416a4f49820216342a3445d810a117420c4f479e8e291434a8a3a9e8f1a5c34c8aa69e8b3cf44114f15801e3c527a1c15b03a120b6442882c9e83151c3a986890991220e2c085ac8f531ea44414f3f86560d0a79ec887100d1a163a986849e770cac2a783429e73060c16a46858d0a132279bc6c10ecd3cd6270834707893cce06883030142038a798c0d1060e019c0724f2f8b520fe433e4f2d8d7a1ab42a34f2b82b607cc0eb4f2989f2034405180e108b3116441a87ba9e4f3c9c61d8775187d3c9e3bb878918853c967928bb717621ddc5da4f259e4a30fc3bd8c3c9e4b1e143c88c449e47139c3b44f218ea21d9c3b486830ac2151a3d1c0010f461e8278fc0351e3d1ed644287b49e3f0cd4235858f06dd3c762ae834e9e37157c2d74f1982023c6277fc3351dfd3c66133812a9e2f04042c381289e2b005403a4f1389be03d2788c21505a93c3e35d87429e1b083413d4f0b80fa02ea784c1c31e010da619a836890cf221c43347a78f4e21d2783c46509913c162b5802b06a53c0e42488049e0303a403c436988c20ddc1b44eff88c20ddc1b64efd80fe0b5277dc027047a0262776c0e91dd93be60e081bb05a920ee435883a9cab15c42b98e549def0cd41b44ef59dae0e2a779c33506d53bc62c5859303a53b9e19a8ee69dc30c3c19447b79dc21eda777c7ab0f793bb603a8eeb802a02d2774c5bd0c593b9e2c9836a9dcb1644095412d820204b2041c08301693b8e03e80b49dc3223c4254edf8126023c00f4edd82b6075a76dc4e108793b662c78ed7866a0dba76ac3350b260dba769c1010b2604b2768c4db07ee0f123d8c87b0f61206e447881a9d9f0d0c40f85da90cb21ec43247e189b60f123d6c7ad0fc13b363a887689d9722243ff4ec98b2604aa40fc86510f620023d5c7ab103d1f2e44687ca906b1ea441a4ec785ca3ada41cc7ff111220e274ec5291d3a1ff2762c7ff1112216a2dac15b03a516ce2d9852b0b693b0e29b853d0c593b06295852d0c593afe2c486f89d7b0a0c75dc2cf03b53ae6081810505a93ade0ad81a09d6b1d4417986030ed53ace01680749d630884757c7f50fb322343ec4ead866e0ce42644eab88161162754c20d10a7056c17582d48f87082412a46358ace0d52319c8870f8501ee31985350c6901e603c800d00f51fe63d687f88f3f1e7c42985289d4f06dc44887d390de1f4a3e8c88f0fa13a9603e801e9d47103421f488b911a222a750c7f31d3f223c3db47bf909e1efa74ec88710a530661c983c297fb2ff460583e518312ff61f483eb17f9) (q (ReplayFast.packedGroup 6 0x37a42e5866d0b6638141c08df70eda3e342aa8e030a46147c28d8cb3048e0dbc6ce825d04c60c9408d87c50f9222243f887ff102214847a882d507b2356c0de8182864b32cc0d381b11ab6060c16a8193064a07f20c1c183008a05922e5ce050a92147c28d8cb31bfe15442a98e031bee172c29b87611bf63e64225880f109221fc40282471f1920166fd870d0dc91d86199838108621b2478e86c305de3c8a2e5c5ad0b62199c1c08e011bf61db43868f9908960dae407836b0dbd02f63058dcd0272375c09e8de90a92146c2c180bd0b6237fc2a885531c0637dc341838106ea37ec6fc85cb0df1182e2a485870b5a16c430587611bd23c646ce88051bee154c6ff82351bf20dec7e5480587023f2a3b0c14f163e375c6fd866d06f63f146ff460b8b0e040409580bd04d237fc6f485531f8a3a746fb45b78aaa380a2bec5511c061cd439b8f9a84e71a1c16a426f84de09cc16a45218a9214843b086c50d860bac20d860b07360d021a1c66d0b59027e6fe809f0ab20d0c38186151c0a0d746f4873b0e6e37ec70186810dc2373407c857d0272375c33685b71bee20146fc858506ea16ba402c09f06861854702835d1bd21b846e6857d0e6e380c340873b1bf61c0c7cc844b100e203c2c088491c0221fc3b686de8b6f32cc1958475083a21dc06288050eae3674424885710ea14a435185b70436181c0c98183064e0ab412e826305a9201e04f83430c2a0d746f486e11b9a38142be87371c061a0439d8dfb0e061b9e7cc844b101e212443f8fb90dbd1b8639d8fa11bf50d7630a8e050ab204f40a78dcd1bae04042c3812b025219b412385af0dce3e5c70085770e060dec39a8df91c060cb47d6835d0eda1a04407836b0dc1185639787311f350d0e04f8559068616142d685b10cda0dec6eb8dfb029e04e46f48f9d1b990d0e04f80bd1c0a37e42bd82350a6e14d42c385811b9a04f409c8de91bae19b41a186139bf63e6440788490f8e3e3407c82470236069c1938202868704e46eb813d1bd23e3433685b3070237dc07c8e050af60cb42ac8cb3048e184c0d3831302361f143e488890fe21ffc408834305020e6c6ce860904ba064c79c4613848e03e47008e050af60cb43b686131c061a0438286e116aa312443c86150dd3222442a85288c27091c07c857b065a184c37488050ffa212444387c7100e046c7a9835f0c361b4c62446e999660d0c1a2839b0836181430486c90ec2060c106823b05aa361c13180c11b39184e12380f90af60cb4659836f1b3a0974131852707360d0c40287fd1092221c42b88070a52184c7a945278c0a18243b08f3886df15ec196828108aa203c374836b909221fa11ac0bd1c0a15ec19685590b5a18e432f866d1c02375c3b6814f027237a46e68f19020204ac0948d9d048e069c1408455101e2124436887f0c4a149c37440bd8ab2160c2d6866d1bae053c09c8de91b9a09a47d2409f9bfe027c19a8585017a1c0c11a8e0506de373409e8de90e761cdc6fd8e030d021d641b58877883a11d434e87a78f4e2012252c88710ed0dbe04f80bd0b0a0dbc6fd80cd1f690dbe2c2833506f61cec1b68de908c23e4211ac585066a1cc46f4813d1b9a040409586f306dd02f604f85851bfe02f474e8df7046a3e146e681391bae129409c8dd7027a3e346f444a59c0a15f407c832b1bf6091c25285ad0a5a156c701868108ea201442488570f8e14a408d85b9034e18bc70044a59c0a37ec3338e010e1a12927c2c09f017a08d46fd8585163e3ed211acdfb046a373409e81391bd2375c0628d9d04d63e3211ac585020208d40954e9d8b0a0dd42ae85b0963f38140a787131bae3e5c7008e05094b1db4562423584d23e6a05ecfb1013f37fc6fc832d013e1c0c11a856f0b0e16042c18dcd1c02381407c813d0b7237a439d87371bf6380c225876d0d0202f211ac703046a37ec0668de90e621cdc7e48e051c0637342bd8f9908961a043ac8809101e2224424887110fe1a7434f86e508361074210821b04a237dc6c38d9d00523da211ac32d0e5e1cec7028de90af604f40a78dcd1bae04040948f97034e3eb4700835d0b723f0a04fcdf9065a37fc7e28de91f92373407c857f0272375c04f85810b06380470285b91f1a08d46fd8f99019220246c38889064e215415a852904761a0470142359bfe160470085b90b06381429585390a6e15fc07c832d048e1294404880f1112212443188550ffe1f1c294811b0d02069c70182351bee0d1420d8faf0d860a943ab820303f618e40b385dc846b1a047018cb3070210c47d786c31e3a08d479144a58b0238042dc85831c0a15fc07c832d06be111c58f8df71f0a167c252841b0eda2fdc1a286d31d393e167008e050c7a3d3e3b68ac0963f38147008381094a10c470187698eda1c145fb45d18872173611d86c8813f37fc7e48dcd0272375c2bf809f1bf63e342e5c247018a03246ce8d8704d60c9c70282b51f32112c11d880f1c062124384868110fe1b9204fcf8d1bfe3f246e6857f01f20cb4123809f1c0a1da4296855d0ab637dc70186810b96201442488570f8e14a408d85b90b99172e7028e030d02091c6e6857f01f20cb46ff8343075634f42e5852910aa22243e28f4f0236173670081a70cce18c22e5ce031c0a37fc65985b90b9617442e68e010cce1c146238b1f05e6) (ReplayFast.packedGroup 6 0x3dea0cfc19f058a0692422c63b0b3516de25982bf0b6e21123ffc7071f291fb62c58ef28f67037407a43258ac60c923d0c20310a6081236fc203040a1a7e1898ea88b6f213c3f64523872a0f221afc315056507f612d82d482571b3c39f409f820209dc772406d813e05546f48dfd1bae32cc0a08dcd00da00dc2c98ecf10ea367406080d51b0d01b604f81411b9a04040aa8de91bfa375c6fc832d0aea04ac223835f101621ec3d981fd1b0e148c6fd80c51b3a099c0198f191dc604942c680dd034e070c7008d5b07b201b2291c09f02aa37a40fe8d871bf215d4196812b088e0d7c407884910fe217c404888910e21ffc0a08dcd1bfa375c2db83271daa381458f8523001e000c7c780991c06086c2a686810d3e166c3bb86de8a4707f46c3809f02aa37a40a08dcd1bfa375c1938ed51c0a2c7c6fc8575065a04ac223835f101621ec3d9880f109221fc42f87a11ab6148c0d381c51c020f6443c4523813e05546f481411b9a37f46eb83271daa381458f8101025204942c682470a4638023d0c1010386049410182470c721b9428f859a83fb027c6fc8575065a04ac223835f101621ec3d981411b9a04040aa8de91bfa375c65980c11b3a099c0198f19024a16340d381c31c02356c1ec806d01ba0c9c04182ad05da3be2095c09f1bf205046e6810102aa37a46fe8dd703fa099c019812b024a16340e18dff1c02356c40583d910f61ecc6fe8dd7013e05046e68033020205546f48267024a070c6ad81a70172037403641fd9b3a3f2c04f81411b9a1e840178d5b0006003c6ce80c11b0e37e42ba832d02aa37a46fe8dd719663e3c701854d064e3b5470282810e0e2024407888910921ffc3d7885f0b6e166c04c80d50c7208a40698ef903fa34f40b3803d00993b5613487330565261608082690b22049a3d0cd9d013e05546f481411b9a03046c381011bfa375c659832701aa1e8409282ad04523be23d0c09f028237346598dfd1bae05546f480c11b0e37e419688111c0a0a04404888908aa1e8406a8ecf0b1a3804405887b0f66096c130811f05aa034c69e8ed51ab60f6401e8985000201a604e80689dab011403b4ecf820204ac094825b1df1204608088109057223441545d18e5a17426fbc32d1bed3b2634284c9010a106274ec267056537fe0e181c51ab621547004dfd82a6027a43ac10110e937de226835e963f1c2c04f487584ce3b22434c0311dad218e7d3882a8ba31a0c2b385d0902316447de47f18b7e13223f4c34709451f260c482d48f8f00dc76a47c58a0a11da3b4c759188d0dae01a836a8dc7138421f436f9112218a1a2c55508461a8a11ac87b10d1060e2ae8182839303a405b418388663e8a05ec88f0fd20afa04fcdfd013e060c01a8d9d017a072439d8fca839300d46ce80371b9a004c7e5858506f604e46eb85b31f12199c7018e011eee1da470240bd806a02f20dfc5850469060e6fe809f10ea37e465986e31b9a15fc0c187030e761cc439b8dfb1c0a380c7cc844b0d02203c424887f0dca1b7c123876d1c0204e46eb86670192361c19382ad045208cc10181c9037e0b520c1cdfd013e21d43718dcd1bf215fc1b781391bae00b46ad80f919660c9c15a82b3041a091c131818304660b541a2811b0f921fc440888551c02199c0df8202868b375c6fe81a7036238042c086670b8618c20c1c57f01f20cb46c387c702361f143e488890fe21ffc40888551c02160433385ad0a9215746fb818306891f1e0d381b11c02160433385ad03fa156c175824486df36740628dfb10ea03046c38f8f1c061b8c01c8df91b9a15fc07c832d0272375c19382b5056608a4123836f06be202440788891092218c3e3811b034e07ec10181670c72199c3368e01163e37fa1b7c875064e0acc15a8df91966111c22a8e0504ca0dba58fc5b90aa21d642ee436f9d3a080c3368dff196621d415981fb06de34f412f82b50b0637e41968b1f1f1e1bdc70185510a5e3b3a74ec1bd05da0b5258fc58303f60bac12288878d061bda0c1c55d0ab6060c6fb46e3806636743718fca90ef0f6437088548dc700bc6ad80331b3a21d42c38df900221cec0608d871f1e21dc4438e03065a091c1348e050af60a0434086e2910f32cc15882b3024e08a4119830f034e0b540e68e0107b22154405887b0f6621e6035803d1f8d21de22384551c0a09a437d48759bd202f4019813d1b9916de2db8fa890ab15e41ec8f50900f1d645fa480582023b22222c6f304fd110622084b708891d8628f86e48dcf1bcc239435586660d52371c80f109221fc38286e48dc301ac7c1880a8c2b160c2d64613898612fc236460b858a0742192c333004a0c922dbc433086a16dc6fb45cb84660ad22d5c23b086a1b222bec23304520b52291c76d0dc514862dc85de86df097c132819086d7161419a837b1f010d760e18f16864b0f041a942358aba16aa0c1c4231c0502f67c88de8813f37f404f851b0a3e152405e87030306381411a8dff06ba37a439d87370dc237ec7018dcd0aaa37dc19285850b0237e47008f9908961db41b543258272375c33685af06ea1b9c6fc42358afa02f20c1c615017b15243058dcd0272375c05e85851d3a16b46fb866d0aa637fa05ec0bd1c0a182c6e681391bae04f46f4851b1bf2172c11a866d0a6e14ec29a85810c26380409c8dd7027a))) (q (q (ReplayFast.packedGroup 6 0x4cc09e81411c1a39cc3d18e94863f008c088404d9b2a013418f45cb8abe220a026cd95009a172c74a4d498ad635226e3c3270a2e03d22e5cd31028238b2026cd311c5a01340998e0c809b01342af8dc71ca6199c441873b0b95371e69881391c5934c675e8e951f2a39cc69e8dc71f563af474a8f951ce634c47298e911f2f009c3d14f959a62053c72946878d0e086275ecd311d793b3e2b5802b1f293af60a98e529d3704a434f8fa486a300941a84e998ad600ac1ab4e91828a3832746c2190a5e044a698c04d0b1a34c40e28129024e00340018e8d0cce3a540aa814d1ce63834130825b1f6a0b540bf85c302c93a3602681c500f60132740c53d0a5a1b2273dc07d046e026211ec027047a3e8a6bdc2390225352601583548f3b070c3ce48778a2e128241ec0291d790eee01283ba90330ebc40c883c8f47157c2abc23702250dae2ab8f3e863f031c73940f78726171a034c20d04f9013674c804d00d23a5407b8d490046383409981491f5903de0348e9501ee394c09c814f028a38b47398e0d1a7a009c7d58dc681ef01a474a800301ee38b4099813d1c1a39cc01580271cf6365418f8e8106d63a341e883a51ea603244048e911d960c9c39d8341056a108c11c8e9a86d719c41b585cb81923a421b5c73b070616ca18fc0c10192371c1b58e9081ef0d7478b8d7b034e00f443b8e810b0e34c407b8dc7018603040628e731b2a3a4476783270e76172a07bcd3d06d639cc0668e9080d3000c0a0815502a605347168e731ca6383401380231b2a35240348e810182371c1338125034e070c6bd803d10ed01a60aa8e73028238b443a80c11b8d013674c8fa91a9234c40268e95063e383407b8133028a05247168e531ce6161c1ae8d3d1af6371c01e80c1018a36547488183064e1cec73d82b5065608cc76780371d020f6442a880910161e8c7c18068863f34c42af811302220bac7dc8dc71f2e38b409e81391ce6394c0bf831e9f2f00cc7cb431f9f72371c6988237044e365416a80c9063e098c748873b05653ee606180c11ce608dc6ca404d9a6205040aa8153029a38b47398e531c1a3ee401b8033005e3a046e38d7b018200f442a8d95101208dc3d7810d02ce01327dccfb51d9e14ac0898111044e05fc77c82d504c204927dac18b046204327d8c59302513ebe0bf82d49f533ea4706814d0266052474a8fad9c5a39cc69e8dc70182034c6ca4fa99f5e39cc7d48e2d028204e47d64faf829e05547d6ce531d2a06347ce4fa99a623ea472981531d2a157c69e81131b8e08dc7d5c0c11b293ea60cb818d02221b34295852d044e3b3c77c800d024e059413082d4832f08c40cb4fa7905a20fa7d1c56902253e86106831304f93e7e25a84709f3b157c0884e0387a6380a7cdc41f1f75065e0cb810c9f2f161c2af8f959f4a04a4089869f02213e4e2b581129f230b2c0d04f8f8ad6044225cc18d02210f3600a8098878f0f1c25c83cc90df17ec33b41cf839e21ba7c6c6a70a8d209634084750dca21044014189831217047bb4823861a0ca228dc3a507e220944118ecb1e7a146a370c855035a1b827c5c70b0b353e260b185469f0b216c2cd4f819e8a3d427bdc43906ad3de629a86049eef01040b24f759d8a166a442c58911093d9635d843a9ec33b044414f398b02156432f85ac9e6f06543394f3187463cea791c5030a313c7626e87629e37152c328859a9e33162c76b4f0589b210f277fc5551f75368616082829b2f365c6d0813b1b313bb625e85189dcb160c39488869dab084c043487d90fa37b46e5813b1ba13b4e7c98f4c9d93209c4004ebd887218d275ac39500913aa61898ebc8a373cfc28d8f509c0b15d47a84e038aea19747a88e019e8a0fca447c3a51e7522363a386830e8922262b18352910b3b0c37b487d90fa376c09b8dce90fb04fc0a88dc890f70714437c58d025121ae2c9836c90c316141b645278ac2149a42bcead1d91213e2c88f6490931c1c7ba4847805a3bb21ddc33307750d0e2ac834290870ccc7c545ab8e7216aa140c32d05011fee3a88f3681bf034406f40e581a203923aec74b0eb90cfe195833e86830cac1a040e781a2039a071c0d101c5038606880e0823703e408d47738e9a1dca1adc32d06b51f9e3fd87e68f831fec3e0482f909e20ba000c8490001203e424880e903321bc40c47db910a1f6a2ddc88d0b751e9644687a4857f223415f4815911a20523f5c88f0fd52106435887c904f21ec41347af91121eba2ddc8610b7514a642b85288967211c259483f908212ca41ec84309651fae41e84b28f4b20fc25942bf8fd60afa000c7a5000137fe2bf83d31ea137f62c583669bf70cd47bc4df98ea63d8222ec33908b937a63a88f229baf13f47984369806a0da26e6c3331e3936760198f189b0f00d477f4d5b8b0e3c6a347c7530d1d059608181648253040409441278202049a1ccc3370731045607f8114822703fc089410f81fe043a088c0ff02210496080812486a30ccc1a8435786660d5a2e3c7550b8d1d9e3a887668ecb1d443b247638ea21d8a1b6c33506d90866082821888330ce420c410d81fe04323b5c7510ed50d4e1998352869f0ccc1a7409f8066027a69ec0331f550d76017835c996700dc7694b1f86663c1243fc4e71d690eee1dd835290f30b3c165827a90e3103423641a584d6) (ReplayFast.packedGroup 6 0xbc09450c3883213224e6c7771399430629785ac841f083c16a50bf8eea2eca834c5f520d13aae23f8eaaa17b028412a508389ca420a85dc4ff1e653fbe001812499673fbc6598125006611ca85cc0a50dba095a2f1c2ef215d17862fc8efe8a3b178c28e85e098771e043c28c3aa16f1e0462050b58d6a21aa859c5f9073942c67568f20987f1e5c61f50af8bee37a2851c105214542b625a8fcea1430b2411f48538eaa057c16a410b85d6042c35c82408123017c8504071841e214a037c07100dd016e048805a8adb17cc2b650ab87f221ba854c0330251207e40f85de811b0234048801e9ed714ac7b550a7859e0b147c4406f80de007a108c2110d1d0d161a28d30a14b090412189c3804e04424e0c9c11386151a851c20f003d1f566eb83070fa9428627480daa13f4114122509d80063b5c1c6509183a642440eb509b87260e540b2509982c2076a84bc025071d3e2675c8f8905a942560118f9ca12700bc4085091805e3e92847c5a90cf5423610882d481bf029c06f508b8a5e14ac37e4ea19d420c727d7c2eb044e3eba844c02506ad1a263448546a10f0d1c1e1507189c241c2842c22705a9420e04a80da881f103c21d508182be03da83fc2f100be068283ec243048202447f3507b82be171a83cc7c120b541de3c68c428973008c25c5075814e13e4071507389860f0a838c2eb012a017c06d456d869215b2837c54720d6047c13d506d833e068c0ad8202a0d71bb43788546a0d30bac0fa810b20c3056c0ce50578c5218ac2a341d9895a07620b4c2dd02d140be35d902e82fb159c0be4fd789ca4182422c57110891d3e1f28fd6839300b40e445bb8e9e16ea77fc2ef1dfd1e76017879ca01f15a48074fdd85c23f72313c55f0225065e01181968687161c1a141ad87b219042bc81ad0b72189a7fbc22f20ad35a62b38d689f1f00ac7c74ff185d23fc2435c4eb1fed12c601b886a82e712c40b950678126036a817c20d012a40ba832c6ed0de24032831c4db07f614620bec34f09d205f2830c0950d7610fa82fc4bb01b5318e63184c888b31164071505d89f2028c071505b8722134c2594eff8d6a1d9201fc1d303ae00fc77f50598c0637a21dfc50901e909263088678836709240d9425987660efc264425784b20ae412b46258b72189282bc07f0d0d3dee2a784750e363dd26b4c0291ef521162a588449abf35a40a981411abd35a66b481391ac941566ab81331abd40a62de9028a0a70d1c1c7505186362532827c02f1eb13d560098f54a09b0ee458f504b854e02e2822c0232089412601590429827190c61347a7985a304c30b8c26868b1e9c1a250478cda161c81b50458aca066408846158e621852821c18f1fcd35ee2b48d7aa08300cc1338124a07f35ec0898237087d039627f80e49d8b3b2479f488f8b363b14447503da076299c55b8781157540ee81d8a6f0f322b1281dc7870efe29aa7d8c0371f6140e639c8766a06f15642d74ea58cca3a9281ac5bd0b02197c31650338c9a0f441f850318d4e1d9a0f4d03103d228340f18a6883d307840f48a18a063281c51581ef144140be1538242a05b002c2a3502b8b0218b223dc8c708f6230a814c58b0c59409e29e860c8dc300f41ec86e0a04b163431650238b7a3d22810c333066a0e2a4dcc4551371407e2b1837d07720d4a80ec6b30ecd406e3b68bcca03314d430650178cca100280ac03d00a1404e1d58f3e8ff7138c17787faa023164c01b8ecea01f08e4087500d8bce17cc2a3500b8ac6158421d500985ea13ac7fb8ecd0d4e1afa058c1030202074204bc0970d761102055c0ab0162007a803c3f90bee139c206848f068e0d5421d8c191e5940162398477081a129a801c40d091e10f2800c16103ad3f5e2678fd68d7f17c42f285468d5f1abc35f85469fff13bc2798bae907b14dc29586c8870b0e3c1c385851dad0d562cf8361070905f62b3883d06aa016e02d80da82ef05f415b81769ffb13cc27a8aea9ff713943598ff69ff316fc1cc4ff785ea1d9a7edc40b08fe10a21cec4eb1fb50766257839d084d07560ec82cb03a93fd62fb83c29fe721e40e941b780ce188c0db4e3d9c7a3a446e84ff189ba3b32753c6231d4e1dca7f7c591024d3fb620a80869fd70ba47664fe9805e049214dc2dd020e0a6c1124fe78aca04427f2c26700663b8a7f1c68b1b293f8635a82408fab1f540db4fdf8aca043a3eac7bf0fa912c615d821e817b082414582210fae1f7c05e882f096210a27eec5d909ae1d727edc2f51d9905a615d8169043d3f6615c82209faf0e441d74fd58d6a1d9a7e9c11d1edd3f462fa85e90a8d3f0e1798fc29f9f12fc1e44fcd873a10927e5c56306a93f261798fc789ba1d9a7e2c7e50f753f0e26e88909f7b16340934fb98dd220227dac1331c2d3eb60cd8fab8aca044a7d4c40d08dd3e561c883de9dff00bc00f48918bf23b32410ceef07bd114e3a686dd04123bfa073c06709fa1d3431183df103a20843d587a50f82224407384530ee53d9e41684249dff3d9c3b94ebd8fb60882752c5810b5d3a562c381269d2315a40874e7387321322729c027021938b62af810e9c1b00b475240818102007a2dbc40b0b6d365603f82188fdb00c43f64d3188463bfa3d1c56b06fa0eea0e7c02f039d01366988e2d009a04cc3d180271c191e8e0268d311c5a)) (q (ReplayFast.packedGroup 6 0x1462873c2e90ec9218e26684ef10c63f6a865c4df01b51fc680586050eaa1fc285fc2e9215d428e2c28366a05f019c87342eba19612ec1754f658ef242fa61dc78718752096179916281bf0c0c06f441785da40ba10bc217082d00fe882803e82e70b740b94453860a114a073c30b01cd1a863848824812f0bb404690a30489020635d86a1012e3d940408440a32b0cd4080919495ff13cc27a84ef15fd46d62b38356a36710c412151b189e613d450251af85fa41728d6c0331ed946ae2c98546a10b0f0484250e3813e11b2714c14d026638a2175c2eb046e438a8d4c1eb143d469e00a800700c1467607f919ca34b12741c651a39136077c44e51a1976608c466b90d9828232da666d0d91999420e1769082a33f122453d50d9829e054c6744e17a1b2385a8cec1030339466e26784cd172146662b2860ca32f121453151958b2640328c9c4cf099a2a0a709c13d1c2546462ad855f0481463e2428ba8a04f14bc813518d89d20f0a8c5c3530012151a8c4c5330a82183280cc52b2031461e26884cf15194616805860ca113158c1a750858ac642223dbc7b701c508c61189084a307460c8c3814d2309461e0aa9182a30b05046e55183a30605240998e22a30737b409e8dcea303159c361517f859e0b141224e17a2fa383c0aa8e16a2fb050409e8e369cd745f4735517b89a2133c5cb4e6ba2f6288271ac5370a561b0a710ce351c4206ac7354d8b9b12031c6c54dad9b5a03046c5517d83ca07ac5034d899c6a03246c4517b83be283288bc6a9222d449e27191269beb37c43b68df4a2f30c1c82e517383be45ca8bbc5610c1145d63e58174a2e705640da51719f1e3f7c36683c6a2df138c7968766a2db028c067905ca26f08248a050b189d642c285ec30321791b162b486c480e744dc0398546a2d700540039108a2a70bc42759153073945a6272843ca2cf09ac1574d71800a000c03a4d618226003c29782188d133ab434484c880e73d5400c80729ab335846ac81351ae140b66bd85692059459610c82d4a2c717fc3588764a2c33a447ef8762a2bf1a2c10c4fc586063f128aec4e30875456e2b086ca81230bc4048506789ca0bc402c9066810700cc0415101860a44028acce911fbe1d928abc2e9225f0c34897515585d240728a9c19501b5454616b8220a29f009c0cd4b0d85ae0b6458651478dd6451a8a6c6910e79452e37586ef1fa145260458220a28f1bbc8064f418b1e3d028a2c08b1fb514b6295852ca28742ec36b90bd8f761f9485e514182b20b7415f507f8bf641fa85ec209051642f289fc2df0eb90f3600283cca27b016406d503185e640c2058c017002202c289dc2f305a944e62b28604a26f005c008807284ab0a2c12a468d8d1a105410c51358bf244543b2513381120872898c3130b69105e20b868ea0a71274829510189ee4402757c209050e3aba82cc2f320b114b629686369e2f3c5c3a2512f85520ca280ec4e3203917f627385fca25b138c3b3512b85d21d9a2fec5fd0d621d8a7c6c4e71bd21d9c2f585fd1f1944a62c28546a24f1acc3b150e9862a43a2892c49d0e8d448e13681d0a2430674011862690f308543548df8837706ec43c511f8e82156c3a2511d829a38da88dc7d9043d41d618190749f2700ac7c94fc5814e13e412a8fc501c53b860fb8ee09d5f0c74757821ea2331f6c3dd51178d6e151a88ac1a1033a1a960118fa28d430ce4199843a8a3f1a9428f86a0a2273d640188388a1ef034c87b5111801a000c030510f89fe0c2c071510d85de1b04271876a81cb0c2c07250d18626099c86850998a72162484c801ea1a3070c8688ef8a2170d841c6405582c2015475a510980c2036a76dc3471db5441e01981d4a20b040c08081d29a7f074c0b0807482e338e46e881711a7d413e0eb904f03a502c603a80b0a1eb08fc87a8110a207159430351018dba1dca87fc20d0d721aac8374fb38eaa3eca87ec40d091e13841a3843a815f14d430340a9815e02a400f50fb85c63b82846c753211943e60eb81d1216f16347d24bb785de3f525dacbb717693116349879e80b713a4176805a976b311485b8bb4976f42fc5db4325881a110c21f848f06491ed620a84c8819f1eec3da80cea1e31aec27290f0a1ef43d418f823ea1eb08fc2b48242a0ef00d405d4bb7a0ee2eda85fc77b217d04ae348812aa1e7056487350d389f211fc86950f1812a3a8a877c6110cf53a9e27d8ea6a1db224c3b9509ba1360b52875c02d01693a8e2488ea2987f16a43a34bb1987e2ec22e1c5c305a943a628280b301d5439e30d87d483671ee43de82bf0fa606ca0a5c14b1c2d43966b381491aad310e26284bb087930fe6218c3b187d310e61d8c42a1c31b647dac40b08b313e422c4bb397663ed46ed4bb3828205346e4485d90ca21725d8cbb321c22ec2871c19901b543863be8bb68f931d44175839d09d621ac11d822b0f92036a865c2eb044e432a293c5390a7e18b2117c2eb20b21d44275886b073a17b40ca8527045e036a86fc58d0c5d43762c385aca1b7003409250c18b06430437c50d9829e054c09c8e22a1af01e402450d588261bac3558210a1a7102c22c50d1898203aa867c20d04f143363328386a197061c16a4ccd999a055466b50c9999a04f465b50c7840e0afa82fc8650bbd3ebe1758faf031a08dc82f50c58b22) (ReplayFast.packedGroup 6 0x192c56046d18eda18f436849a5847a1b1464980c719d126760aa8cea918f111c7a648c38e161c1469446d18ea21d6462545af82823322040c5af0706157c36888c3010231b4463899d19ee34844d28c911f2e053c67349a59a621ff479e8281134926762d783830da2230c040855f18da231c7cc88091d96053c4ce8475019233847cb8c8a933b230c2d783830d9e1b44040855f18da231c0a78f9910123b2c67f8cef133a3e5c20f8c98933b47041a08ea50736488a463c4c5097610ec26083590d9e11b46678cd518463372040c4c106b21314367846d0abe1d543a984bb01fe16842a38f550032002c3138081118e333c66a844b133a107c20e8c87047a3372463c4c106b21314367846d118e112c22a89a5994604e40a78cc11a7a339a461c6d10b5e0e0c2af87550ea603fc46185a10a8e3d540058627134a1cc44d7809f2192053c09c8cb8935f47640a780cd19a9269669189a51f4a0a9c0668cf0934b26bc66f48c38da216bc1c188c306b21d4c26084c5199e340442781391975230e2d78383098a12ec2af8c6d08761b441ac87550ea6130407f89a50b06213c2a389b11186332409c8cdc9363335409c8cc09187107446149a58b5e0e0c26284bb0abe31b421d80ff19be348c69b841d13621d543a985470e2e26924d8c587135f04e466546d18b5e0e0c2af832d09761d4426291dd0ce226bc44185ad21ba15bc2c18b4518da10ec75285b91ab626c43688d011a6e348c665841d08ea03e46138c29188a1ff24d8c5530aa233fa368c5b909820d64262858308da15bc36892211a411b46196844b1f3230c461a89b1101e1b442944ea5898a12ec21d84c106b211b46978cfb1a3a308c0264d5b8b5e0e0c2af91dd0ce2220c2d685830c7a2d12636c7530ea208f462186c2968b33f468f8d2d1a6a154c7cc88091d9611d47cd8d33047a325a4d7cdf30ce247742d783830abe1d543a984bb0ea203fc2d085471eaa006400586270102234c4d78b4518da237c2e988b698db1d548d549af8ea2260c4f589af0ba633ec68e841f083a325411e8d2e98c70eac6314b499a0201341d58c6c968b185c45e45af8b5e2d143388df308012d162af8ea505a60b343a88b491ab6074c5a28a7f0c3229e25a4c66b1692161c2c1859d1f0e33648648cdf244247ec66e4f878b06161c09c814f198a332c65c922123f633225a4c55f0eaa1d4c07f88b10a8d16be2af8ea50eaa1d4c3a880ff0b5e336c5a4866b1a5a04e40a78cc719da161c7c385471a661d644b24b4999b6356c5a3c139198d16be2af8ea506b2130426286711be616bc2038d350a2e11b468f844b14e92d165a48b450eee2d1a611c41d0e12112c61152238eaa1d443358604a4431db431e87510e0a1d64625859d189937ce1e184c7097647746f983ca8787131c25d83c5208a0f0a90fc4c70976487c7c783c50cd60f2a121c2c709760b4426286bb087e1cec121521f85a6131c16384bb0bf60f2433881a0a0e33e3c7c98b1f20e2352290ed213163d486e16982c7021a044c2b281a0a433483c07f856b242f118c90ad20d1985484e26384bb209246dc1e451f3847a47ca901c7030ea633dc38892031a011c4638187110e0e33848fd8cfe8bbf16e431d85dea42333ec8ee8ccea41f03fc2af9128a41b04e466b51f78eaa162c8fb920b8cd218b28edd205059a0b447738282a367476c67451ab8c5a34b2231c7550ea60cd48d5427788c609da219cd49086646ca904c65d0c8a336a13bc7530b2209dc38052078ea6164437b4e7b804e39ea902c7530e66480a8fdc7530ea247ea901c58f08be1bda900c54f1f7547fe68587071a191e8e01582d3058e1e8a362c7530ea208e439c86c4a3fb337c3408cdca3f708e436251f98aca19f28fbc75505a60b342c587ed03a218da3d1c7a3203e06828facd1b23e7032464951f19e2a0722035c3d900d52fbe3a88bf517ee1ddc5f751ef92be47b64b2877712cd47ae23186f6a2531d543a98335225147a6011818d0dfd477633791dca3cf03340638c90a3cb04fc66251e3819a33028f0d1b31a91477e2a59012a3bb1d543a8818f2205476e0618ca4a3b332740628ce6a3af106c25051d58e421c2c67851d38eaa1d4c07f83330ad6151a19fc551083a0e8c19f51d18a9e153467f4ec59a920fdc74c43f58746154c76283f4a39f0aac77051cda39a2afc2ec8a88a39b175c2ea8a8ca39710742aa86a2845b08b46ca51c9943207ac53451c7846e1b32876c4ff0612375c31187bf21d9448e1679122a38b17ec33c50f380ce43ca2d7c5b316de160c2d74fd585de13747ea51c381423ccc14580cea383154c7dd51bd80460634088852b21511a9611c86a483630e4c1e4406b807a06c403551b7831a3e3a6f9c18d21292f662bf8f4c9717030c6df4b898ab20e725b7d1b70ab2169c8de8b6f073a2e2a5b7c72f0e521cc42d3855f0ab215745c491bd16de1e6c14a91c1224e20943b184dd17b22c540838df2a3831e145fc4b6f8f0a2dba6f9cdf31bca10746f54b6f97f23bfc5b751bd971246dc2d387910eee2e325c4d1b70ab2168c2d3839d237a2e243bd8bf2a37f1e1c5bc51bd8b46169c5f851b78e52169c2ac91b721ce29f28dbc0f3236d46ee2808fa8a36f168c2d391b7156a1de45f951b9829e05246ee51b78b4e1ddc53f516385960ca230ec4db0c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x166c42d8ecb1a623eec64d841b1cf61472310c64f0cb601348ee8cde8a3b02046958575195a14740608c9a8a3b1b148e88557046e394c2b28167009a193c02687150eb2166c42d836f0a3a034c5a442818c9e166a08dc6250d8a020439986d10502046c3258c92823733e42aa8885198615fc07c832d09761d442628089084634c422187fd0c663cf434e8bd91ea616242238d270df6091c08d86230c4230b46228c2e85031ccc44286390d8a15d48e881411976192c1408c84910b1d4c2c882690df1219e8e88575101e217c0d346d18c4a1ccc36280810ea612ec262864b08861b442ba88670dee1be42238269028232ec6428ed31a61219e04086250e66192c25d84c50d8a110c36885910b12219c65d8c85198e108c38a8c1290cf189436280810e66192c25d84c508860504368ccf9192634c421187fd0c663cf434e856f0b2216246618d2717b23d4c22386d10df51a763a986f70df2111c1348bd91985192e39980810ea6155c11b8e530a9214ac2b282b10dee09a4223864b19f234946618bd90272202466b8ecb031a3cfc1d58c648c9715d43a986f7088e3d34407885f034e05043278cc48c4b02ec04083590ea6130425d84c51a3633dc69185750d3a10ec69086250c96219c64885570a561bdc7b186f890cf0d643a984c50982213c6608d3108461ff43198f3d1ea62f6422388850df6347c368c2470236188c30d8c2a8c97189434e8d2119ee346c2a787030c9632446988ecb10b6166c327865b1a3a477466a464b9a361d442ab85651a3a193c3ac838b17e1189634e8d2119ee346c312864b19211a7639691fa8c9708dc729814102a6330466a81f51309189631c854f050334c4765885b034f1c542cd40bb81020d64368838b0c962c5c36881a70af6020405d85570a92159431289af10b621647658f3d1f760a0420d8e7b194e477c0698c548c4b155c2b285491a4a1894652828110123b2c79f83ab01a63192312c5570a5608dc7298e7b1b3a127466182b503f2483205dc64b162e1b440d386c507fa15ec04084bb098a110c3128d29192615543408d3108461ff44018f3d10e60a047a68ca5088e128c38183450d3a086c3ac8d250aca322c0898cc3000e000c13380ba8c4b1b142bd854f135e216c42c8ecb1e7a0a040a0815310ce34c46558cc919ba367413380330b1a477429581251a661894697486782a605046418c85190e367413380330b1a47742958125192e3254312c4b9038621548ef8c50834f1b1431c857b010233e438891d10b36216479e88670502327c0a081531976333c6ce8267006616348ee812519fa33ec0d3876d0c4921de0a98cce8da32c5c32586390af6020425d84c50da21b145398cf90e2233fc8e8859b0d02216c42c8f5b1e7a3d3443b841b08861a742ab85650eb233ea539c57b01022f842a78a73083626bc42c8f3d170d26be31c89af0b352e1e2bd8f4d10ef111c43b4a7397c2020431c8b870d8a15ec25d84c517c6155c2218a7297c714ac6ce85af0a9e1c1c2cd885b1d9648025f0c0810c722e1c36284bb098a34a42aa868117c2200c4398be314e6110c2ab85651a4a230c3ac869c97c7106c2118e7b19252f862aa8d311f76324c20d8e7a970f1b3c1ac84c10ea2131423b8b87194a115428b8be317ca1de45f04b8789821b3c262835908ee15ec2a789af0b36216c765851723ae4802368c64b0c7215ec0408d1b19ee153c3688ca30502203c42f8f8a8da333dc32580811a362c5c2a7814102a62e1c6608cd51e7e36748ee86691d9614ac68e8d1f10b61b444224b87898e130425d84c50282054c6608cd51b3a47742958b859a3a12e46314b1781022c5c68d815519cd2c5e58b864b170e18e40408ccd0cd2349c0408ce90af61db45c28ccd027a2f9c6614b8599d21b3c1ac84c1059a0b442628ca508ee09f422a824f17092f9e04091dd1a4a154c5f3880910163b2c11a8f3f0c4a0eac0d391bd18c92f9e42a8f0918f12e1e58b864b0c7215ec040854f170e05544d7859b10b621647658f3d10ce0a0464e8ccd028247743348f3b197233ac67683ab0c4a316c0d391bc970f05543b68ced0cd2333258bc08119f226c60aa8ce0934b054409f8cd518463302325c64b01021d444d88cf91a36349c4d28d251932335c6118cc3162e2fac5f986c5118634a43ac8c4718962f9c24b8c3d18661e1c36e8bbb05522e1a5f9cbf319852fae5f587591a521b145f9c13d19d12fae3a88ac70f061df455c8be7893e2b0a58bcd250ea22f9c58b8bf90f06145c5f54b17898e12ec3bb85d50ba62c5c5e6818d07952f9e3a88bf317e21de428b8be6993302043aa8139204a330a4d2c7550ea241142b28605220631941cd8167134a3cfc4008c8b0f62330c80a81cf18f126962aa89a51a51322e8ee920c9363192c2bd87550ea21c2c4d88cfd0a9e322c696856523ba181466d839b0cb63dd479f4c8b8a9e1c2c2bd864f0b36216c76591df02a63cfc6348cdb0736063420180f30409308e3aa81c521bd26c63aa8ec10c5a16344d84b458a9e152c90849b1810226c42a7854b23a233dc65d8cfb0d8a04ec8ee917c93631c2c2bd81411976054c65b91dd0972331462b864f1eea477a4d7c6cf11861b148ea464b8c96190c7a74557804e155a368c7030e0e31b4690464b8102346c3b689a51a521b4469291dd19ae) (ReplayFast.packedGroup 6 0x2fcc3628d2907121d645e545558eaa00f43d881ad0e4215523d8c1c50b1a18da390c1410a3501460d68639046a00f404083c30f3a01442aa8cd7027231e40e78cc28aab15d42a7888e80a302041e1879d0aca00f4028851b0282483228dc70319861c543908cc923f632e211ac3d30a3501463a987512046260c3ba897e807b06b404083c30eaa1d4407f8555007a18e40288d2d208a1594306879d18d2336c1d2851b07a608d463e435d92b6260c4bf85a90eea25f211ac3590ea613042628153029e04e46938ced198e34f42c3909308ee32a47e88d3508aa25ca028c03d0c72155404081ad07861d543a980ff0aa60e8c79f87fd1d963cf442d80510abe08d41e98c7d06ba336c0a7813919da331c7cb8d3d192e0304654435d874618e43a8835d07ea331c284850b027a347c67683270e762a3c7b28a8c80a30d6469383890aea05540a08f1b179a3d346768cc70e061b544428d34807b155404081ad07861d543a980ff0e1e34b41d188071a4e157c01e8cdb0cae25dc2a38587168d00f62af870f1a5a0e8c2a982c709761d4425c8c69202620043d8803d18fa0d74663813d19da3e5c06d403d87a600f45fd8bff0baa0142403c1ad0aaa02041e1870f1a5a0e8c1ac85970ca21b461c48bc88aab02041e181ad06b215541e886d1100e1c3c692864507122f42387c7550ea244e2368c081078606b42aa86390da206b41e8904501020f0c3ce870f10220e940a98c5890230f4404083c306b20e245e2470f8a363192368c081078606b4339855587a21d543a9875101fe157c2aa854712d60e8c1d2872b0eaa1d44302898d18ce193425c8cd88aab157c1e887550ea61d442c386d10c0a201c6628f5310121c3c76584b918ce0e941a08bc51e7e168420d85550d8634ba387c2d3059a074c3874807874618fc5fd470f998a336432681ab16951b463a8859f0b3a2f545eb877517a506b604083c30eaa1d4c3a880ff19ea1b4467c855f035a33ec302865f19fa0f4439585470b06167c3878d008e57264c4ae872b133106b63688cf9010233d43aa81ad0c7218fc8158cfc835b020467a81ad19fa0f440d68cfd0af2201c436880f1ea106b60d685c90da233e42af808119ea0f0c3aa82d30ea60b1c07f85810a8e002c088881118ba06841d3866712ed20463688cf90abe073c65d84b90272333a403c6d119f2157c0408cf507861d543a980ff046a0e9c62e84b9199e201c2b785810b0e33f465d85b91f7d201e3aa87530ea2151c4c9895d13322634395c5a90eea263a11acbfb178a25ac2cf8546835b1b4467c855f010233d407f8c7307a608d44058827035a201c66784b918b908d63aa87531ea63d441ad8855197615bc2bd844719fa3d24680862d12ba16a437b41ad87a61d543a98751104e08d41f981ad19fa16042a3871193261de44cc46d1810233d41e185750da21cac639869d1016203c413885f02a6333c3ce8cfb0ca23c6c38187111a02201c62e84b90ad233fc38e8ce1110a1b2a403c3a707e11e763aa87510aca063c306472b93621b442cb808106b20e240a08cbb005e20440e78d0119fa1c3e3b68bd68da3020467a83d107a633f463981cf0d97050465d469d87a6381232dc7530ea21b0c39a87371a1e032c67245af8eaa1d4c3a880ff0abe151c2c1859f0c0a013220fc40b1f4e3f6a05dc3a3074a32548228c52810302ec040841f23e6020420f8cf9017611e41ac838b09761d44262843b1a52107423a8bdd0ffa3cf47cc80c51a56329404f8cc30272335c8ee87591a49107e05d847906b21d4c26084c5083e1c0c38d870f0b5e34dc0a0884f199116be2b48c6c883f15d405d841f0282054c65d8ccf0c96477467e8cfb108a216479e8f991bee340404f8c9e883f05542ba8081017611e41ac838b0ea61d4420f85af0ad208f4319c23918861b2a2d7c081017611e41ac838b0aea12ec262843b0b5e47743a8815319ba10747bd8bdd0eee2f7a2d7c0bb08f2131425d843b01020d641c585af0c66054c66e46338c6618860a98cd88b5f02ec23c84c5097610ec2ba808106b20e2c2d78d2f083a05047bd847517be33143fe864b1e7a34b430b8f508b5f02ec23c84c5097610ec0408359071618842d786338ea210743ac8bdc8c4302ec32586211a66211442d88591d963cf48ef885518d61e7463f46218aea193c7bd441f999a47740a0899d1972107c6778f7b0c7218ec6118cec883f11e426384bb0ad208f425c8c4319120f2c62d841f07562f1a08dc44b199502ee31080bb0a9a15d408d8081199a1c548ee899d0c9e166c42d88591d963cf431080bb0a9a046c0aa814119c232e48ef8f3f18b60e6c0c6879d222231c443d885519d909de3a88ceb0e2a201a05dc11b0176020468d8ce91a5646cc13b86328c9719a46114621823602043108ce91a5208f40638c928c6704f46614621823618842a78b4502a23382310c11b0c66216c765862119ee339c69085691e7e192c0a88cd48c97131c26084bb098a47745c246338aea046c3198ce71a4215a463687030b3618e432189a51a3d18ce08d86218c4215a42ba811b01761d4c3a8815519e2338439586c308363eec3fe8f3d0c4a231c9034625828232e2310c15519dd046e05d80810c4a1b1408d8d291a6e1ccc28ec8850b5d046e31286c50176020408d8d2b1a0215d48e887150c42)) (q (ReplayFast.packedGroup 6 0x166c0a081551972118c2b48cef0e363b9c1bb8ce687530dbc2b880fd0c760ea442d851d063606ac76580fd0a96050465d8cc9202634c462b8c85031a471a0d5c7530ea215a411e81aa8a3b0c6c86c43a981fa152c2cd870323f60e8438a851d1a6d0e8638191fb0b2e230a1b7c57101fa18ec2a5802f19e633441b783a11d96216c0a0859b197a1c0c44291fb23fd0e868098c5f031a1a943668d0b046e34c4646436f82aa338a1a2c18d21ee1b3218dc4c1098a164c402803710ea09a47798ed706ee11c20d3c597199903f601780fd1a0e069c68291dd0503054c66841a7a3ba33442b287550ea603fc3358139197a161c2a38527117a234c47286171a1103f607f920f01fa34942b291dd242d054609c8cc281fb0cd43aa875301fe03f42c585470c5a15943348620826f3b9c8fb40fd81fa477467d8d2d0ae247743aa8753058e0b4407f899d028233147d88593100a3674816824721a209a46538d2f009a04dc1bb8d1d089e1a8209bc5931b3a130426284b11b8e11c207ec0ff100e118c2b28620807b00bc07f83c31a06483c688803d1a2615943ce846301f7334c09d8cbe807b05440178d03241e34440d38d17007a04dc0b38cf5189e1d241408cbf100a00dc12382691a3203ec68a887b0b5d03ee2b986810a9e0cac2dc863b108a212442d88590ee21dbc1b78ecb0dd212942ef85dd01f603f437283a107521d6c2db8fba850300bc681920f028234420d3c02f1a06483c68887530ea203fc2b4823d08c6069c0d5c6c50c65069e65f813f19c904de0178d03241e34441e181a718c206b468981ab026e345a0d5c1ab00a106b63aa8751233106ae01e8cf50a9e0eac8098ecb10b61d640d592051a3215cc14041ab8d2233d425d8751098a343c21d841d180d069e0178d03241e344467a904500461b346898111043615a468b803d02a208dc647864f010105460178d03241e014468840818a9e34c41a28ecb0a4a3e1201ec7070e3a1c6c68c8ce5240a343a017c081078606b401e802f1a22153c18d8d170cb606ac0a88c6100461b340888051046e323c69887fd1d963cf442d85af0aea47a463b88551a2a3b0431c81a682a302041e181ad007a00bc688831b1a2e196c0d58d130a9e15d4196875520263b2c42d85cf1ca608dc672813f02a21c7465f8cd3108a1ec468a45cf8a9e404c765885b1e060eac68b84bb0ea21314647844308462c644b68c070b9e14a42ea86930b35196e3ce85ae8357059c0d68081007a00bc688854f1a2606ac68a85b90c76196c63083ab103e404a32dc03d010200bc32d8d10835700f4040802f1a2206ac630865b831a16be0a98cd2835700f4040802f1a221d5416982c7009606ac0d0431b8a9e1d542b4815319a61e7425c8d1318c20eac809880110ca04dc0b385df1a2a06ae3d88141197d04de807805182aa3392017c03d01020f0c2af80510f3a334c017823d191e196c62186c5029e3392017c081007a0f0c2af8051046a34543ce8cd3208a31843708c770eaa1d4430283590ea6130426280ff1a2e04dc2c3802f1f4a151c00581130356424c69e82a71a32328423b8705137106ae66982c7059a3394194831b0e321cac4a04137807a020468b83c30abe014411a8d150f3a334c2e481ad05a60b3425d84c5197e074c0d5813719ca3e5c647844308462d345a189150eda16ba028c55f007a06b404083c30eaa1d4c07f8d1300a234542bc85b90da2151c2c185871a3232fc3698c61212a063409c8cd28da703e42a9832d0756404c3fe8f3d0f3e2f647cc86810da61b6c6878d170e6a3042368c03d0102344c0288d150b7206b42a9855f0786002c7ce81670da212e463083ab2026260c4b588010c2e417a368c03d0102344c0288d1519a619040058f9d05a60b1c0d082cd0da219e4672832920a1014601e80811a26157c3aa82d30ea60b1c166875101fe16042a3800b1f3a01443338cd303421b4467283290636254c4a089570eea1cae2d489508da300f40d6808109761d442628f970d4a323c2218d17084615563ac89a880a31d54815403d835a02041e187550ea603fc01e80510abe16042a382350c5a1d442aa83a306b915563338cd90aaa073c09c8cc48aab1d4463d83d30e5508d63aa87510cbe1812028c1ad00a20e8c1d282351a4a41146324235846a00f40d68051074a1d543a98751101e1554822856518b21c846288f491c060f4c3884555846a06b402883a30c4108d601e81ad00a20e8c1d282350c7202041e1879d1a4a319c25c91e90ad231ec69788670d3908d604083c30e1e349463382351d8212e2028c03d035a02041e1835900a21c3c2aa8d251022335c32b86d090231c3c6928811039601ea408cc231986154c63c8ec11bfe12e44048c651d96404a2aac05101020f0c1ac86590da108d6407875505a60b34316807b0b1a0742028c03d035a02041e1863900a208d4822879d18ca1554628880f839e201e0a08153196d1c8662c813b18ad08d60288639007a06b404083c30eaa19f43d882350aaa1c848f4814118ad1c860a08c6e8aab153c2ba83d30d3a3004405880f104e217c1f6877f0b3508d63a88d2518ca008c0c684b90dfe15a463c8d2907a61d645ff40518c7200f40d6808107860d643aa8751046a014433e87b10aaa349463c85532026072c3fe8f3d0c6e16246958f991a36) (ReplayFast.packedGroup 6 0x20490e80fd23a615ac26084bb01fe08dc2d08519026d08de1c6846317e503f601e85c907c6130425d8597046a146407e4235805e15ac26384bb098a2c7c6a4921d0792333435285570dc503f62cb803d07c600bc7c9856b01fe0e3423180fd236e06b207ec4c1005e0ccc07f856b09761d5426383e30b2e00f41c68f410ca217247c983c91d3202047878136810300bc2b5802b0976131481f403d87c600bc8e9875101020e041b980fd0b1a00f411a91b724263a648d284310caa08dc0a08cc90a361da211bc6550ea2319469483a70eb2303211ac02f01fa02048e9858d07023e4c90a81ad85a60b346668153234100f60178081070217241f1803d09323a64909867c807b00bc04085c907c600f424e8e9924263cba01ec02f010200f43f4802f01020e042e483e31f263a6484191b70cf903f6017808106e60e042e483e301fa484c74c91a5093206ac33981368357194431f8d26826f1d4409b8c4718961dfc61e41379e4e1e2c5fe40fd805e02041b983e3070217248e9856f1f1e0b4c16381a10cee03f432b81530272330c2c88ccd0d4a34146948d271a560cb42a883d10b721a047a889891f7103f6017808107020f8c2e486771f1e0b4c16381a106e6474c2b78f93059a334466d8cd7065a0f442dc863f0a963d444c48ccd23422024352859123fa1ba2040d071005d00f62e483e3005e3e3c26384bb007a017c1e4403d963e123c74c402f81fe00f41f183c3005e483c04080fd1f62164c402803708c6091c2a48569026e21ec0e18ee71dae0e3c223845f092e11e40d581ad19fa31cc90183d5153106b632883a31e621ff44008ecb094a209c42d83f1035a34cc1ea8c7e835b06b41ea8d350ae61ffa0d6cc7d19021c1c42241ab99f234a46938c791a560cac1d18f3f0b7215dc1ea86811e0625a42944137805e03f440280370b26483c01e83e3059a0b4409b8ee71dae0e3c230845f194a09f40608c93004e08dc069921a826f03fc01780fd08c615a42a488050102483c01e865110ee3cc4765885b02a63374666826919be15cc383859a81fb0204017920f007a0f8c1e180fd19f2330c1d1813d19d206ac69487510eb22a3207ec6cb007a020401783e307860e8c7988ecb10b605040aa8cb90356332407e8f1b026e1c1c6609205199503f62b98ccb240a03f2040c02f241e0c6c692808102823312040c31b005e0204696803710f606b2040c1ad063633ec01e802f241e3494322857101fe0cfc66284630ad234bc7bd8d1d006e20142c98fb1046a0e946338023031a043476b821b08c2117c0268fa10e0e08dc040433f863600bc90781411a490c6e11a802f241e00f41f183c301fe41142b2879d08c60c6c1d2872118c90c6e07f802f0aca118c01e83e307861e74907831b19f108d601e83e3078608d467d879d035908d6017920f007a0f8c1e180ff046a34942b2879d242d08d6017920f007a0f8c11a838f0a9e3cec765885b005e00f41f183c3035a05540a0879d19d633140d59205006e21ec697804d1a5a15cc38386450b3508d6017920f007a0f8c1e181ad0f3a34940a08ee7198906b60d6802f241e03fc66b8cd9028215942318cb6835b00bc9078335007a0f8c1e1875301fe054c09c8d2519861c3c0d685931fa100be01e83e3078600bc11a8d05067e341c3ce8280867f00bc67982351a0a153c01e83e307120cac1e187550ea20e8c7988bcb12b21ff4765815302aa050442d8cd119c632f40d587b11a1634242dc8571188a211211ac02f19e600f41f183c301fe157c11a8d070aa60e8c79f880110ca0d140b3835d1a12195419f435d8c7e14821a2c02f19e600f411a8d070746154c79f87fd0abe0cac3aa875301fe38b47ce800b0a8e161c1b48cbd1a1604f411c8ce2867f1d543a985810a8e25dc3a8835c846b00bc9078cf30abe00f41f183c30eaa1d4c3a880ff208a1c3c11a8c5f1a120e941ae85470b06167c80d8d0c81770f5463a4081810202ea18dcccf027632ea09bc33f0e363b2c42d8f1a81fb332425d8751098a10ec660841d0eb2301a01ec31b007a03f401787550ea612ec3a884c501fe04dc6798d050656154c2af83451f2e06ac64684431a1634c421187fd06d215542a343698ade16042c185871a12343465e85b90d0203e43cf4345805e338c1a2802f19c603f407f87530eaa157c2a3802f19e6053c6688df30972317c1d588b6868b161c09e8cbc826f0c6c01e920f026e33a409e8cc30b260d1490780cd19d104de01e80fd241e0c6c09b8d270b7233e42a981ab1a520da468d8475083a2004401886510e618f43ac87170bb6177428f83ab02ce086c3668c6486d3483c1bb920506d234ac65291db100a330c1288a4a868b346c6c391b2826f0c6c9078cf9007a03f419a87550ea612ec3a884c501fe162c2a381370ad20ddc694843b1a3610743ac8aa6863700f40178345063633cc67e836f10ed0c6e1a2803d005e0c6c6848153028233443258cbc86370d1401e80fd075206ac18d8d330c9e152c28e8141198d1476402824704d234d42b987070d02166c7bd88591a3e12941bb86e5088e12c218dc36f0636201a1d4c345007a069c1b7815519d90dbe3aa858b24150d1601e859702a60ea4666803d01fa054c1b783a90a3a3b2c0aa80fd0a960b1c1688ce120260d1462d451d8ae218ec2a580ff10b6))) (q (q (ReplayFast.packedGroup 6 0xa0619a8333070d09de130833506660e1c4af42618a7e14c413082770c09098609d826104ef0fdc8f7426184c226344c987771331098629f85390c5a09844eb89db01e61dec4a64261866a004c00c826113d6260c2e98d071a5a0f643c88c7b12ae03c403a42618f0a1ddc079895282cf059c079894084871dec4b241678486257c4b3801d001600643bd878112ca258c26e8fc31faa059c17a8099215e4422121c78512cd08e6280846e846f1de44a941fd861e3d0a0d6c5010a3105460a8894d0f0e276a0a8c79b02a1059e3598166835727843bc89e6834f14fc29c85310a86060c4e089cd1391060e0c187830ef2275a0c1c9db0f1e27aa0b3c333067245720a8c78312ad04ee19b83390a2a1444264413785c6473a07dc33506660ff41c340f984c207f2065c52b0a6a1822040c5b1219a220a028d0851ad2036a01ec4dd225500be808802b80a200f40178ce500560334687402f810200ac01e80511a1e00bc7c9821b23a615ac7c784bb098a08e42ab8d17087e323c74c84212426334c0658d110a9a03ec68a864710de334c3a880f9055630ac08dcc290ef62e9207dc58b0b12340c08d8d1881f3309c323813b1a2a163465f40cb805600f40288d0f005e3e4c11c8d170ad6155c64784210976131421f8d490102474c2c0859f0b421e9c68a4081805600f40288d0f005e474c7c980cb19ca08e468b871b0e120202065c7130e4a020668c85831a2101460178f930ad61d4c3a88051047a08e407c80cb0e061b0c07d8b1f077604dc90f808081f700bc02880cb01f23e4c11c837f026d032e065815502cd032e0b380f9005e014411e80fb1a920dfc06540fb805e3e4c028823d00561aec07d837f23e903ee0a8875101f5059e07c802f1f26014411c823d02cd054607c802f1f26014411c823d1d8a1aec0a88b1f06fe059c0aa80cb8196324a0b3c0c9191105461fb83fb01022fbc09bc7230e3e33a207dcbe917ee1de45fa40f9805600bc7c980510472339c11e91e680a300bc7c7802b00a215ac2ab84bb098a10fc0488e9880a300ac01780511a920dfc07d802f23a600ac0288d4906fe0dc474c83b907f2055426084c519ce33bc6718ceb0e3604dc3a18cf108da112c3278c3080a300ac01791d31f26086c20d80f906fe0dc40288ce919ce33bc671871b0a9a046c67881378b221892028c02f01f20dfc015815500a103e6017802b209a03e407d815501f633bc3a3827681f300bc826802b23a615bc90785810b06161c09b8ce319d6339c6768cf119720cb42dc8f9901f2202467785510d021ba209bc587027a478a07dcce900a3033468d402b805e3e4c16382d1005601441be843280a303ec01e80511a2103ee015802f1f260b1c168838103064782028c02b007a0142015c03d005e3e4c11c802b1a2e04dc8e980fb0b223464383854d0d021d5419987530ad63d2468a856f0436190c2cd885b1eb61a8c20d8e99242616ba015c137005e474c07d85910eaa0ccc3a9856b1e923e4c11c856f043600ac80f837d1a92106c0a88d2d1a6a34cc2a587590742193c2cd8f5d0a3d0546017837d163e0e6c015901f026e474c07d85911f2608e42b78f8f02ce05440268d370c9e152c2ef871510ba166a0a8c02f06fa1db453f4137805e474c07d8587007a3e3c09b87a31a2103ee01e802f23a63e3c09b87a301f634442c083810e762c7c8e285b281f700f40178f8f026e1e8c07d4137805e3e4c1668faf1f1d046e3408f991ebe1a8a040c2430b6500f601e802f0236020409b920f243241246924137805e474c6838d052092161c09b4081805e046c01e80811a0e4124140408182a20f8c01781a7243a484c1b980811d31069e07f802f0ad6118c2cb81aa82a3054408d802f034e4864668814f19c5069e0d38151823600f4017856b01fe41246838ceb241e118c8f28d24823700f401791d3023641240a88ceb133a04f46928587198905460179049007a0f8c90e92131d3202041c08d25093a15ac2ab8c95028203046628ca7064e3a7208dc3e30eaa00bc19987530ad605447a491d30b22161c33d81ad02a6349c695864d023506b61f1867b19ae336c66f92090235054618d81ad0cba193411b802f02a2474a0d6c31b005e474c7c9833f035a335a19fc5810c92336a18dc02f23a60c6c1a28cd7196e160466d83d121923d4c7cb880b190e209c06483f119aa0e6c19f4345805e474c18d834502a316040a84345805e474c2b781391986331c1e8814f1ea232e44058f97104e321481980c90736330419fc381163d0c6e2cb802f035706b47c9411b87a21db460e40fd87a60f4463e403d8b920f8c01791d31f2615ac7c783330eaa131c26084bb01fe00f407e811b243a46dc90981f90b3e3a641c6808108c63d0478781ab074e2a2c11aca8f0f02297a0d5cc6518ae04fc62d411b87c600bc8e9811b241e162c33b411b805e474c08d85810b0e167c538823707a204de66881391979046e1f1867c81fb00f42e483e3005e474c07e8137243206ac08d838d0469046e26084c50b02160c2c3846d046e046c09c8cd519a2337c1e8844b182d046e26084c508da32f466083d10236305a11bcb4719b506ae32b863f19ae160466d4137807a0f8c01791d3243a484c74c8081026e18fc11b838d0b1606aa11bc5811a3e03346764137807a00bc1f192131d32) (ReplayFast.packedGroup 6 0x1812121c02b02820534657423791d2077c473422f805632dc0998cb083571d4c2c186f683331d4c16682d104f609e42c191ea830714ac37b4177881a123421d41518ea20b520a3c10702ed04ee0058565204504b60038f7c81f703ec5cc8799182103ee3bf87871729006600c80fb1a8a0e8c6a140fb874e0eac73b40199d06351c1d28e7880170064466800b046e0e0c09681508033006419f80fa803303ec00c849f0016259c1218940826b1414802412d85ea42bc29241298b920e7200cc00b0a99004e2cc8e9680170a0446681350016060c076813b0026006403a8f2b02590076186801c81fb0a9478640bb861e07cc2da401d854a01a2005c14709d60a041b780bb05ce03f4466853f0a6200740058ecd0c120ef406d8099216a04a20a3c2810a3a23320a1c1431bba053c6f74143a372051471c40bb8286051c14088cd0176139475680fd01da100c28d850701fa0a0424883c307fd052e185905c828f050c07e828106de100a0a1c0fd050204d4202814322aa04d427282e701fa14e4298833506663b3443585ad077a06641c54143826a139414088cd0a7e14c419b83330c0e0f2c06983390286127428d414381fa0a042024135850223341b7851c826321f40988143028e04bc7114131826a04c40a541a78b521d12094c12913a61e0c4f341298f2a098207ec12901fa0a0446681a7217e146c19a8333045d069e07e833706664634094853f0a62181c0d381aa84c31dfc4ed41ab894a04a20d3c335066621ac1c38735071104a60948281119a03f485f826081fb03f445841298502233422f896681fb14fc29880fd0c120a041ce81a681fb0cd419983890b520a0446681ab11c902ee3a88281119a098407e80bb204103f63a88281119a03f409485a90a3504a63a88281034d03f63a8828104c2233205dc7510502069c29f87510a6203f430680bb02520a0409d831b0ce904a605d802b0a72004c0fb86710252150a07ec0bb0ea20a040d383f9116102ee3a88281119a04ec19a80bb1a2a340c07e8c7707b21c4207ec0130032145205dc0130032144c28a813b01fa02ea289c75105021c4446644bb85a612ea140c0fb0a2603ec28782810ea23ab2140c0fb0a2e04ec07880fb0026006428780751d5a0a0405d80fd1a2a0f6463b40bb82760cd468480bb1a050a0607d899913261dd44c7849f12b904ee09d88cd01e604ec46680fb0a9e1d5c140854b093e2502140c13b119a153c3ab80fb0aa20a0424f89668aa31dec2a7c13b119a03ec19f813b119a03ec2a7849f12c9153e09d88cd01f6153c19fc50f067d153e14089528a970a042a5454d8502254c2a5c9570eea25422a1c3272305149e3a583768a43372c09c8dd0826b383c09a8e368277148409d85430a4d149600e800b003214922a1c01d0016006411b83830a4b0bd427590b52166407404c91088a4323943bc85090a4e0dbc46f41ab8efe14241c1836f0355147e75091ae8a2b03b403a435d85c60d721c1c38312ae1dfc4a843838f0e1e644f3413b8a4e04ec1fc8661073a09864b2877912cd04ee29382610a2a06ac11b851f0a7e14e419b833302760e0c274918d078a18dc17383350666473c822806d0712247c08389088a3f149c1f182610a3b23943bc88de846f08dc4f5879312ad08de3c382368a3706ac28ac77f0f1627aa252c5390a620cd419984a4897700ac0ce44a58b5a0e2223dc02b05a60b1c0f9819c83fb07cc0fe445f8f06257a063c0c71b0508ae171822a886b083487a4383866e0ccc332865f23190c6e1c183fe8513022c8e1422f8b520e22115c2ab0651066621a80da825b0dbc09680190a7e41640b285390a62004c005811103fe04a40cc822b0512455c28a422b90d60bd43a8822b045d0a2617a8751003a150c10c822f86420b520ccc013073a002c275886b20b207fc29c81290a62044417a8335003a0ccc22f9155216a026406d83bd1c2e40dc39a8386825b0dbc1ce886b09d60bd43a888cd0a7e14e4298801d0026150c30480ed045e0c6c06d81890332129428d9155225e086409682d5064212ec00985390a7e18bc096801d016a0cd439a872908e6228c23d889f114e0a24710451b8a72004c28d8329061a04b422fc5390a62117a28dc5390a6200742a1832105aa086412d85158b5a12ee5d9889f03ce234a252c39d05ea13ac06d8199094a0c843e444a5a1420ca218dc36f073a14fc2988609045e21ac17a80d311620c6c19a833308060e1a18dc531003a150c21a85ab1df60c6a117c39d05ea14e4298801d0026002c8a9818f064e0c8c094822f0132407422fc5ad23050dbe1ce88b108be21ac17a84eb06de036c466801d001610d404c90b511b21dfc472445f866a0ccc1c3866b204110ce2fb839c88470bcc2fc876488430bcc44843f19b1e36341e98d4c84c3139c13043c38b5240821ddd1af0146033a09dc337066617ec09d43b982b2019c3ea43a989c60e862fc8fea86fb17e4830437789fa03442059079235d0dbe0058019217e42cc030433986660ce48b4436985ea036a1aec2a510450d162738bb6867f1d442758eac82cf16a433e40e180c6038209dc4e900be0f2a07dc16701f604ea140c28113ce1e344f542818ef61e044f04261866e0ccc7fa413b84c20a043a8813a85030a04458431ba2c6066a13bc1f31d8d098613b91ed04c2)) (q (ReplayFast.packedGroup 6 0x56c83f428d85e60a3223ec7512275114e0ee810101fe110e0a2852086fb196c00843698f361e5c464800911a90a1e143820922a10a362fc919c85030bcc1be415186460542128c3231d7109360ca839c84971064739424986260a0a11bc6610cde0752004cfd5001106b61e9828082ef078418e40a7814e11f2098c797119d02fe280848d0a3100f617690ca803713ac1b440118022199418791a280231994188830d007a006c160810501fe0aac120823f002202fc08081770e5204c2008c0111dc5006e47085450cca0c3429d86f9017e0c3c1888011003602d40d68237020203fc12486d70142368c0978da8849324340ef8918835b04040d686d711ee246408c80a11b4906b60808e1b1b5e046405088e882ef05dc0d6824d1b5506b6128824b1c1d05de71f824b1b5d02fe01e8665061a241c186893f04360b0405f87030556189449e877901e624da05fc30d061e244c0ef8177061a151429d86f9127e03fc6f1893b01fe1dd405f877d0e161db449e8ff11272376c0d4c65f1bbd05de186893b0a8a14ec37c830f1226077c49f8101017e04cc70d86d50e1a24d470a84931265037e49f8779126d00f63328311007a0c3c47488e711d60c3406f88ec807b00f447040df820203fc0ef8119020e372201ec03d0cca0c3c0bb80df120505de0bb889b020203fc0ef81191b92041c45041778cca0c3445240df861a0c3c48989110e9a03441888011003602d405080df02d31ee488740df861a0c3c489828b04120b7417b87d9057e05a41908daa817f24ec3bf8936807b013446d88e10ef200f40048665061e0c3418882f71216272c4788937122e249c10480d10e9a45043dc90ba809b1a44435403d809a199446a8691007a0b0405f876709c61dfc4988699135502fe34889270d3244b44cf404d8d221994187830d06220bdc3068669009a462405f89e913ba24bc47d893d12361d3410480d122821f8c3bf828d0c9605dc4dd40bf809a0c341878311017e1a5c34e40bf888603442a6874b0cd2151429d86f90d220bdc0808011003624b44f18919041245043dc86a10c9605dc05f89b5014e1b7406f8da9035236ba0bbc4e1059a10340bb850104b101362a2830d0a761be40d6864f0492175402686af0eee278a124c9e90efa27720d6c311061a0c3c17b81ad0492114c350864a8a9b24ec34b891c88a7150429d83fb0c6e19e2221c8f70d2e23aa124c9e913ba09241fd877f0c9506b622181ad0cd21a442a0853b0a6615142a686a30c9605dc34989e9125e23ec49e891b13760b7406884ff02b2114c31189908d27151429d86f90d26176402686af13c624ec36e89b4888719a426c86be835b19a434881ad07f20d1c35283c70986034c22141ad835a0ff435fc64b0d471a8435141ad8cd2151429d86f904921a4c2ec804d0d5e278c49d86dd136a123c3bc81ad0c951abe34b89310dae2472349c693124109264f489dd125e23ec49e891b0e9a0b7406884ff04121b5c0ac87ef112a09243b946a587f2421a351c9e90efe2772350c78b0ef2278a34ec77512611996332810101fe08bc0a28139195d1a4e34b89788cd319a44ee892f0d32269a334c669124a1a54496416b9bde38e40b58d408d03148433bc1331c1d19a634b869b134519961738eb88cb7040c08282e505a9193e49489cf0d2e2752325c9c5124e1a5c4e346438dba3f12004c0f3001118f61fe908e8c773b6c0698f3487e31b7412a400980120ef645488db075f1dec470401789b2126c28c40098012040407f886b0e721cd48c140099ff60e7443582f511421374004801b013203bc07980db210a18ec45f88a9002e23cc3c288fe802f1a4426e87510022005c1d785190a0201d41de898b0f0a26521dec0110a763b5c14b808b07e21cdc1c788ac875f0a5c04582d7009617242a0801707c614441de83990992102406888b31172134c1c884fd075e206440b82bd1d7918ee00480171f8642bc030463387ee1462317c4dd20c60fec2fb8fce8c4b041407f893b1fc224721bec1f506f918863a882f51d71183648689050d2e243a303c2c104f102c618780b084ab082412a45df87ce3e522eec58510d1176e55b8abb0dae294a2e7d1cd142228642e98a1c8b73075c28a81d08b6f27dc1f289f48b63075c882806e851b029c14686d906061f0a23ec47d21c116be3a584d50f49093e7ed824f20b916ae275839d10d615dc8bb40cf819e038a2cdc0a321a5093e41687ba8497093c1258e1a849b36bc1268da487db0fb47a28e048b3314d4153820d0a6e14ac283457785e640c44128ecd0bda0cca2bac0311ded15ce2de858b066515c624f85a90e7915562788af88aa71404438455189ea1edc286454f804a42141ab85670ed5010e2df80430731002e0058e0c8a9b002c8c540978016025a2a5c00b22dd0236005808c8a8f002c88b40a9801602a22a1c00b228d14fe005914a8a73002c7c64531801643fa037c00b00dd14960058f888a3b002c853403f801600fa28dc00b20c9145600590228a27002c7e84507801641ba252c00b20ad117e005906a8157002c0554405801640221e1c00b0d7d0e9e00590068747002c806438380161aba1b7c00b1dbd0cfe0058f568673002c7a4433780163cb219ac00b1e410cce0058546803f002c00f431b832a1bfa140ce010d3909863aa87510ab2) (ReplayFast.packedGroup 6 0x1de4471804d0952237407688990efe109434a90bf01a213cc3a6878313a2268485a80e3011624aa34ad0bf22aa1dfc2e9c78313a1109621280d109e61d342e9877f12f5174e8aa90b512de248c04580e2884b0344279874d06560cc419784cf0fd61dfc414886b0d221094460915511ad12a647184a9009904a609483b08a9f03443f540e386560cc419784cd01c513e617a84eb0a9e006c0148d6906ae158c35244a98f0e22aa026c04d1195109e08c82568207140408143db8d4e0df2196c58f1bf5013602688ae81c73e9c213404d81de0cb41fe804d11ea0134071878512010cb60268899009a0f6c19684a901de23f2265c4dd0a3112a626e8f22865b013419680ef1201116e3fc87ad1fb20c72196c49f009a0cb43c080e287b7038c02680ef0ef62402196c0ef11f1038e079804d01de23ba026c8e30952013445a80f311561e1421988d0809b12a426e804d065a146428080e2865b0cb43be8639095213fc3ab832b065e0f8c45d84cb11ae3fc41ed86db0b92207426988150759038e07184a8865b013425484f909ba146428080e389fe0c2c3a68331065a2314051905d01c61eec26988351182116c22b8ffb0e1a235a27cc3fd11a1132e455878511a112a646e84a907c60fdc1fe84f909961a543bd85d28d2b1ddc4ba44cb89f226044ec87910ba512a647186950952028c46244a989fe013446e874b0616038c26b84cb0a3212f425f84a901e618ec3bd8942895323743a584ff0616038c26a80f309511a56026850106bd038e0688331065e12cc3e080e28ba71d2c068832b06620cbc26b87eb10260eb42e980f3129518ce26d863289f313f427f899687b70cb419783db11a2185c47144a9935a1dec4a3404d8932124c24f8479095220ac02684f90dc220dc3e091af0d2a03cc4aa469589f21b8441b87c10295013623c832b0662266c4db804d137a1a5426a8424809b0134269897105ea03cc4a490af0f2e26ca254c493093e11e441986e309521b844db80f312921e044df46e38932124c24f86e309fa13e44c346e3906611e40688331065e1b844cd89b70dc626f402688290fd61d344df404d88f20cac198804d08491b8e1958331065e1d2c34a8f67107d1b86198832d0146115a36dc8dd22aa230236bc2e31e9510ae21584ab08591a26069914f013119a65da86690cef1e4c3cc86768cd32ed434486688d9b061411846c180de03aa359ca8d07ca2a6a347d10d0d82427a344c7790f162f0233bc787189919a65df877f17850c7e106831f048918860ad82c3042606743578023003d16fe0ad81f5222916ae2d483f9071d1666145828f16cd15de26e876a8ae71cdc2c1826b1f6d152e227844b1b61151e01386268a8b056c0ed454385923aea2a0cdb11b72112c6da453f8ac216fc07f400980121b3229dc0090d6514e600485728a6700242bb4531801216aa290c0090b31002e004800a8a37002489440978012025a289c0090d11141e004854a811b002404644a580121a3a22fc0090a8d02a600480a888a700242a14405801214fa1e1c0090a710ef6004866887730024298406f801201ba1d3c0090a350e8e004851287070024283437d801212921b7c00908bd02ae00480aa86d30024202433780120f0a19ac009074d0cce00483a2851b00241c1427380120dba128c009108505ce00483368203002419a40ff80120cca00fc009003d01ce13987668023041c0b94009801201cc1b48011119d002645480730ea200241be830d0642114c14888a481bf188c1dc40b19ff60262008c00900e60a34008810101fe02c45d985210b5222b2058c009002222a40f5889a80e700241de85410a7614cc2a280df01da02c403940df81be03fc080822f077a002400881fd01da0942117c139028a355206fc3bd01e608bc00483bd08a600441728329061a0a4406f893c845f00241de8101045e0c841be43af88fe0eea1afc4df0a310c562808ed684a322e444b8067113905466f881331c4d04c6280849520c5041624f90628013002446d8105075e22a2082c00911b623843bc80f31191040e206848d08e1002617a810309ba0c5408080ff00123b34336918280130bd40828103001204c2081c2f5020a1d4408180f504060c5c75c41058ea20942081c2f5020604140a882f50ea23ae407a8317216607ea18ac3270c420c54098835f1f860acc18981fa86bf0c54310832706be03d218ac62100120c9c07a8315216a0ab2290c8a911aa1e04470413191aa04c44544453820203fc29084530ced11067c7802708811b4e3c38ac68da3201487146cd85d214e2365c67b0b7a19f2362c2131fd915ae2b585568d67138c35991270be217943b3873d058616746fc83328d7f135c1c884b28d5f07d475b46a585ea1d92351c26704b6021a350c0c11b2116e618982cf042a16e2332c2d70cc914c61538530814f0c0c053469d8592448a0f1c1e321e502fe26c80be8aa712342a940fd861a03f228ec2cb0a39010e1db804289770b1c25d44638202118a34cc5ef21011a5e0158cb48d2700ac65841b3860206ca347c751216119a62c890988a0f0c4c283466585f23aba32dc2ed21ed14c6189853081cf0344073464f8606450a325c3091d4d18968e98ece846300ac118451d85a61472306c2150d1d153617a887f0c06017c048823d20d91046208843c89c3))))) (q (q (q (ReplayFast.packedGroup 6 0x2b041f58a8e9143024402f88a091571d441ce84eb115522de5808783161122d65aa877916a522ce076888e91632c143ca8b08915f104c23b48ab80e61c92365c58b0d9521fe3bf8b508c43047416a8215023e18820cfc60310fe08f40cf489d871a0e1c2ae8882902743a47f780aa8d8b0d8440940ad8e56034c05686c48fdb211c3f6454f85ca056c2a7830f0d1a14140f988ab108e1fb423786ef21223b04814889d033a001c08941a1a2420682093c127029e384a410cf7f1041038e3a280e30e8d22b603681490266387a455c1f321d20ce2454c1f302b60b947d68276914f362c0668d88914b14ac7bc46539c92190474386471d15190632086531d111c865968779165d1b2e33d86cb0c6d038e2b480e286730c3c1728f2b03fa1c847618ec11f660ce2024c15f003e0e5c0244721861e056c87c8f2b001e1c82060cd93018236fa451c0e30e8922860cd8557113f06842b2819a8d1b131434682d48093007c3958048913b038c8af8852911f223c85987a691371fe418e46698a1219a244ccb3f0f162cf244bcb970ef22e6244acb6b0ef22da2448c4850116143410e87ad10a1223e4428a69111b1e0c53748858f361e1c560478f8f1e1e6c3c38793189521f61ac83dc8f1f1e3c3bc878317751e3e5de878f178521ee43d877f0f062ee243dcbbd0f2a2f0243bc489178121c633d86790b3a0e8a437c4b720e521b60f28a3090cf1ae42d1874690cb1bac54c485f951e0f9454e485d8b1e160c1c6485b85fe0be456f485995ea1e0c57b43dd89e20e441f283dc88270bcc25b84130ece1b2476648239e8e208c552485595521e0c551484f94fe1e0c53c47ff8ffe015c00f48499a923f2c0d143e990920fa41f28a8890932a5c1f58a80908b28846eb8a60902f0e341c3855d06ad049e70f81391c6500e601c8817024e14ac1ab48438bda3a043524293908a0a4c4218b7c908b0a4c150829716b9210e14e8b58907f086429b8fa4906f1214554483385e20b54429815b0c6d20b62428aa6905313c454e482787ca2a62412c4b71f3d208e561869b148520861ab838a8b3312142448aa485270a4c2cc481f841a0a0a2f7c6010bde03fa3ffc7ff003d207626884cd154d20663138f930715205e01c8e950711204e37a8594880f19bc20348118b42169c07f480f890a2f7a360c3170d81201e209847090033e4c7d1843a8fff0cfc75a47ed88ee11c424b8ee70fda16d23fac099003e014c00d454d802a105473944e189c21532395c0530e551b262ff86c88fd712242428c2c8fab13343ea46f9842611f229ec3990a7a14d437c47e982b607d40cd47e3899a133c57947d5899e30223e4caeb0ef22ba23e1c7c3158a1e2c56347c38ef21dfc56147b78f6e2c243c58b0a8f6f1de43bf8b068f631ec4563878f15811ec63bc8783157d1e9e3d386d38f261b4a3d3ca6f0ef229b23d1c0f90e3e0df40e9479f90d60da439b862b0cf51e766a580c11a9d1dc6007800301311dbe610878318491dae0ff91568ed31da46188783186d1da63ca877f1869092608f82488eb70fdc1a38499070d16fe754811f0a49108e17985f90b7e108a3a4c4cd099e300a0c8c21303211cae02c801e8e5308648d3801a8e4b17fc2f680fe8e471c8c3cd878718691c8e5d58783175d1c867618218809b3b0c8b24001800201320bfc17f03160b5238fc7531e211c7601381128a530bc402f809105aa08b40d1404d809a14a2000c04d00011c663c8877b18691c5624f8c3e8a170b9428547138116041c11247118bf6017c85641238b3e048c2ca45ab868e12742d544e183ea13822a7c1f30a9d1c3e84686f68e1307e4115470781421542382c11904a51b86337839c8ccb00748d680fc8c430e8c31045df89d60e822e9c4fd0bbd0a562e98ab30e0a2ac414a8fc3155a1e140798a64852b2acc3828ab10ba628543708a650f022abc7ea8a3d0f0a2ab4077886b073a3fec1b489fb0d2215842f28a9f0e0e289c315829514a21c240ee81070cc91c262e9863d14e90a563c28aad0c561e04557859d0ba60dbc08f85950e121c1455885d30f022abc7ea8a3d05fe285416c81dd052a1c2e083831d0fea1f6404582248e13075431e85748e0f078406f8a928e0b1dec53286e181e6174e2e98ab28bbf186c0338dd71dde177a2e9caab0f0e29942e986e115622aac3c18aad0efe2abc1b48707144e18ac382470795561e0c55686e115621e1c53290bf150a1bac549470595561e0c55686e115621dfc55790b3142a42d451e839d0bca21ac358878714ca455454f84f3090a022c8e18a5105520dbc74886ff8532041c6fa46eb89e60f94374c3910dc7375c033862310411b86555877915651b6e85e8f328d2b0ad413f45d381da27ea2a7c2ab21f511060d385a90cfa223433d8589074504360868e910881142e0fc912e89530ba428344538b4a19f2212c4e302e61d8a19ad127092214ec2f885e501c71bbc37580fe809b038c02640ab8a0a02ac07543318b521d142298f2e865f160c195cb890b59038e19580e3090a2302195c32b084a3fec46e432b884a038c195848913bd0cae071869509521b6c4b084f30e9a0cac198832f066a25ec26787870a160e744a785c901da0eb447c854f10250cd619a85d28db7038c3bf84a88d2b122424089b6895312244f244258ef2238a071c8e3009a) (q (ReplayFast.packedGroup 6 0x100e2428b4287e3167c33d43df8b8a0b521eec40d0825048e1b2812286b30bbc347433d8e961afa117c22f20a90ce632b8640864b0c3436b4281860a0a02136c78f1e49020e136808285f70bf442d42bf86261482040c58101010a362408862850302941f84231862e16c2105c3690a61080617a84a482ef0074508400182ee00040f4c78710bd06be1f2832482ef02ac000409d85de0a343b3406587ca2e72000c0650f0e00045184065800207a459b8acf0502133c5a0877f0f060c2c59e8b3b066a2ce42428551013602845988369166a125c1b086e6800307a400087a70f361e643c3809d02ee01943c3879b02ee06bc19a84851812305485a90b30671019604e81af066a1f5427a850d1096214474f87f91bae0bec85a90b316ee019458e41af981e3fec26784f505f630ac24284eb0a1a2edc4288b790ff20a5c16b81e5063905de17d879b0f321e1c07d8c49035e138c3fd842116f62c8c14b82d703c20c740bb87f2835f133c3cc878709ea1fac286884b02ef3a7c6eb8c1e813b2bdc5848b05099e0cd457e8485013a1554286409d85f621443fc90b521662b5c5668065852e0b5c0bb400183d200040328ffd0f920c948bd8897013a121423c878f1bae019c375820107221ee43de87bb17862e3444587ab0fca16a41ef83dd0c220d640d78b7f0de61b9c39e87450c26099c34886a90d6e231c7ee80ff1626057c2f485c6835f2f0c3a5830701a20284878889505be0a2c1048253035e0afa04ec50d10963a7c6eb832480cb19a4000c40309ea10140008231066a466c5c884850a1a212c74f8dd7171d00062018405067a1e0c27582f510d60e745db901d0d22172437584cf0e9a0c1c27a80d1173a25145b08b9b06d242cc04584850ade2c3c2a8850d02b20b7404e884b109a21443f78e9f1056082c072842d0852019400084af0c3e16ea202c33d0efe03ec3758b9e867b2e6419e8ba3099e13d46eb85d31d3e2ef44258335231e143219ec4cf09ea21dc19e850c880707a4575877f0f062b9c572833515c213e41b484970b520d841c5433d90963a7c6eb8ba280030cf400043a98f321e6c5a742e585ca2cf205ec08b05ba02f20f4c7a703d21e1c51881e90f0e2a3c0f487990f0e13ac17a888f158a2edc80e8a9d0673133c17d84f1143e0b640f08a47106e0a5c286889b10a10c961928ba083d307a43d3428185022cfa192c77917450a063bc8b4084032ea43bc8ba683d3297c27587510a0a07a4140833506d242d41ce886b0a6a1724348854d14c2465c27884cf09d61d44286884d102a20ac3a7804b0036022404c800507321324204842914c507a6447850900f6100c19c8a2104020c940f48e4a86732e743c18ba286531e0c5b243258c36188c5de42e58f2a2cea140ca6b0efe29ba118cb930f062e6208aca97144a186454e40ab94be0f94530404d811a006a01fc115004e233200ec88f003a00fc0f982e5061e0ca40ad88a0807f223c00e81f305ca056c01f804d0a160d7489a87c2809b007401f888f03e60b94187832902b60134140823101550a06447801d03e60b941878329009a0ac2055c2810f85013600e803f111e04dc211804d108e03b478a8d7111523d6401880ab080a11cc248848e81570c3c0f9815b05ca11ec0ce8e8d05a9013600e803f111e04dc21182e503e60c3c194815b1e5607f487c862b001a003c001846f115202ac25a84c101a60b541d48687033a0c94247403f911e00740f982e5007e44bc462403f911e007446281f305ca0c3c194815b05561a3419c854f1e2a35c402688a9007e3b0476185bd043211f4302454f861e07cc282854f0e661fb2237c30f05561a346ce880508ee1ccc23745ed82b618821d4cd6121f1013618781f302b60b9413b847b009a413a17bd0f10f850076447801d05ee0ea43e1888f05ee233c00e85ed0b5222cc03c83a903f2357c409c7070ef21f165178a030e13019c54d4707946228140338a9c8bdb0bdc447801d0752129e53f877914f911062448ac485ef223c00e84a705ee177c3e142f7911e00740fc835d0e12178415582cb05ee0c4440e907f02e611043bc8a2f14062a343758a9a8883223c0fc8a0514b602842a883e314fe125c22044a7911e007445985df0f86007444785df03f20b94897848fa36205cc0cf877914062914553828914b1067e5028aa9148e0a2452d4173905a1de441b4135919228c2092ca2d00ce2a6201cc4850e0d007644782e5033e3ec43d89059003a10342718ecd0ece17b40b985910072232c03c8f010f8900e60cf801d0f62223c17284e31d9a17b43b381730b22455482c85091f6232cc092848f117a00cc09a401d8f6241642848403033e3ec444788130072232c45e8f01218a141400e88ae80733ec46598fe9024a129c00180330071204e3d89059033e3ec444788bd0622204c0748fe90dce125c42748cf9f62124465986e70de60aa40198f16919743a445e48c5918a1dfc3c18abc833f223c46587b101da067a466c0230035232e4478509064e1ec482c88cb08060fa445648cb831e0e72464ca9d1bae2812409d0e921b6204a0cfc8bd0122017c0cf48c786c2168445d48c595821e5456248c3a32645548c348bd918222fc45e8783152e1bac54448c193fe1e0c50248bf94561e0c51848bd95822a7450285d3151d22ee37785949173) (ReplayFast.packedGroup 6 0x29a201fc407007e07a4055403f8a120384075840704da1d4400e850500020c5c0dd842d10d60e7427582f50d621ad435380cb0c12149428e803f0a7e16f43da82190de608140e9825b07ca2b043cd8a6e837703ac203843c81d7101c2a781bb01d6133c54e903b14de13c419a82d9155220dc286884d216a21ac3ec8a470d220a5c38940eb8376153c20380e1000213cc3c38317099e40ec5308335232e298c286884b109a206c41590b510d60da451a86910dde022c1ff84290166102407541bb880e00740dd454f8f4e101e07680e081d71414075847700c621f21ffc7d91492298c2038a3487d30e7443583690f3e17c4335872d0e720fa2070c50901ea03841ff88c08807100c45843ff8002038428481f7092211ec1ff84f5940a1de45014491940a1dfc500442d885a2c4c3cd8b20885b1e1c3c18b1087ff45541748ee109d60e741b4879f207217c433586ef07d310b41ff420b85063acc0ea40e18a12038407a41bb941a1e1c50f40e189ea03841f4801d118a00043d882e90ea20c3c26781bb073a21ac85a80cb0d621a9c2928d950e5106ee00e822b118a00043d882e922aa1d4418786f30552455c0dd832505aa0e748ac82070196082c2de83e5148e2aa416e8107053222421f2c7830dfe2902115ca1f0f062862070c00103ee03841f183e504560a6c174879f1dc10a6e42f87790d6508ae54c877f153903860fb830f09ea007426780e104560a6c23d8491066a0ba4770915909d60e741b4886b050a1e7c81c87370cc21bbc2a78f3301420c0c3dc87bb0aa21f643f2848504aa28ea2a7ca5b1466293c08384851c121db4703449183ee133c070847b061e08ac14d84f5091e12442448f3301420c0c3dc87bb0fb21f9425385a905ce3b8414282550a63291c3bc8a4484ab0b7412a8209020e1b3c8a6821e8913296c3bc8a5888f70b9c897429b803a287c5048779143a0cd48ab8a13080a282a070c1f7061e13d400e87c30ea20ba4770839d10d617c42f286910a4211ec3bf84890a1a212c4268e9f0fb23ccc52d835d0f46291c167829b01c2022c554447b85d23b84562830b08f6295c05085510b321fec158447b8bca17c41748ee1061e07dc3a884f5003a0d743d18fdf14860b3c16e810700da198433585310a1a16648cf84a908f61b12298c2851096213474f87d901c208940458aa48a43287c3bf8a1a895f0c4c7a540e183ee0c3c254847b0c561bd414181d50136038223dc7fb0952047c15843f18c560fc2203c28b080d11be899801a88c300ac2f64445888a1e1c3cd8b04888b2b943c18aea88831f243c38793161510f6284887b18761e643cd8c4888270a64363440784120b748a4440589ea11ba201c77f116d06d60ad87e9113e00ac3d140398f6a007a000c039144600e445f8039146206d4202800122aa03b41ce83690be216743778445000203b401c8413003a13cc8aa84cf0a12100c286884b1d3e2b4485d8b3305920e742f8803f22ae101c0368a07020e2c9a209c3e51449101620280391461101601c82898ef228ba0dac039145a1dfc51841a7834e1e5443f41a7969e1e0c5aa413f916a1e2c3bf8b56807300e400088c30072133c545877f151d00e601c885f000200e409f80ed2362069c8aa883702ed069e00080ed236211040bbc50d10963a7c09a413f8f6200e409f8405000104fe01c87c310be000427a8307027e296c79980a10f721544242817721e22aa20bbc01d143e0c1c0688ac7148e1d2c89b413f85521bcc186801d027e05dc23c81a7101d05de18384f501a215442868a1f158e026c426815905c21d2c863827c827f0b9c89782a90de600742068491082e13944678745087a19c445640bd892e069a01cc0010ef21e0c3bf8039017a3034605813f01da216209fd155180a121400e84f3036a1dac5c140bd80720c243a68001082611848aa82c902ee04fc144815901da21ac5798ad315b61a4424280bc851300740768ac8827f0074279813f090a28dc1448a4c88df121414441778002104c23082c905d2007401c86f30552455c8ac817701da2b24569839d0532041c3318df482ef104c230800122ae077401c817701be2a02230c0390efe2a2a209c77900722a320dad155180a0a2485a8b72827f034458c8b8116e242ec21087b880730004076813f003a00043d883090f0623141f481ff22ae455452a88c10072215209fc413027e0da4377859d073a17c4000915501da06d4222c497034e10b61b0882108e506d60008413027e03b41ce836922aa118400e8a0f02b206d4279842d0a1a212c74f8a4b217627ca0dac6ef0b3a0aa48ab874503ba198c23c84451176045c0da446187ca29c20dac30909e6143442587d1036a188c53844459dce1184222413f8002007420980ed0ef213cc359846f1026056403c81df08f6125c2d481a7196612bc15590f102e6358c6bb813f1add12be6af84af1d220c9c3a344af864e1d146ac86cf0532192c5ba443d9f1e394c21e447b8ef21acc279847a894b045c8b9447b97aa1ba4578446f96361ba456542c98d6a435477f82ab05920cdc33686ef0e7d10b62428aed0dd62f3a213c3e517a9108e148842688270004076877f08251086184874d226d104e4328a00834f1bcc0d3440581da28120d3c2a9034d0f7e1ef839885930ba435a8eff0bc208ac15582c920f9))) (q (q (ReplayFast.packedGroup 6 0x133c21e44fba15e10f227bc4ef0ced13c6376887889df0c6403287870f4e0d1452344d9976e139c03244cf88660192257c2fd0a3d12967ef8e2d0ce912760a08d5485870b0c6d044918922055409e8e2a892339bc0a08e24891f42748da4473806a02da237cdad019203146be44458b1203fa0fcd08903f111062ff86bd0d4905de27b8176887f0504393442d86161b542cd44298586181a143d0bb22320a1a184c4ff0dd106de18481b6880f2e2444143ff8e1a378a1f5c2d5039a0a0a1f4c2971d62029a1cfc2f522b10d6627d86e2864b11cc41285391d990c762ce83a303410c5e26c843e85730ffc83a429b8b4617d433e40fb81f60d9a146c2090c85095619b8ecc8433078406f41f99d32068a0d7c2b5095e0aca07dc57501f5048e0ad83130df103ee2c58ee703a903ae1c78585070d01960328a8f015702ac03280ea8157019454781f90156048c07d8ffb01da1e1c8cd40fb80ca03ec091c1f90156133425580650002142414d8ffb0e9213e43f1848101460c2c22c86dd17021e1c091919a81570194547877f00ca07e405590b5151502ae0fc82f509d61d9c348878700ca00040d7829501f63fec0768b5f1722022c055828c81f703b407d41af83f213ac17a87670d221e1c03280010a120864240829b1ff613e40d7812316be2b8c5c8830b04a906be0d78ad315e62b6c8a282810fce20c20d7c0a302960c2c15c8b71035e2d6a15cc7bb0fca1ee4415914505022e0214dc77f00ca2a2a10cc001052907e63bc8065151907a62f082b8814f0a5c16b831c80cb029c0fc8ffb216a21ac348839d0b9201943c384cf00020a54277848107d2133c40a882b03d21d3c025801b01123f6c55441f980ca0c6481d41e996ee451460a40a78da6019600080a703d207e427582f510d61c8c21e8bb7203a1a4403283eb0f060862032cb65174a022c032828c83f3029c3c781e981da067e05380010f6213ac17a886b0d220a540f4819f087a2ef480e8bb707d608620cfc8b900021ec414a886b0d22067c57f84cf0a1a213441588c5216a45542678aa9228a291a0f4c001014e1ec414a886b0d220bd427584cf0f0607a4222843d0296407414d41e98f0600043d8829510d61a440cf8aff099e07a40fc915513fe1d34068814b0f7220ac551840b1f9a1e920fcc77f17f907a63c1886b0d2207a420190b522aa07e214dcbb70f722e945b2882b22890956045824e84332ea410c8b6a83f32b5410c8afa83d3028c1858550835f1b747da419f89021214391876922aa1dba0bcc20904b504ae04680da81fb02940518ad8814f029c07e80ed025642d43d34177814a1b74755412b8002029c07e80ed1ffe0a54095886b1ff602ac51a86910902133c286884d10564514531412b83f203f60d780a7077e000414a848115fe067c85a8137055603f40bb8a1f158e29fc27a8489080e16a41ac80a306061ee4554888b1f6a04ac7ee4177a16a0a6c19240fd826e42d41738703082e44bc0ee80fd02ee28145638a1f1552101c51880d105c2176420587b902b216bc3e5839f02f103f6240877914062874553831701460c2c0a58fb50f7a1b3c3b687d3094a03f20cfc001052a120457f850904aa455427c8123033e0954284800122aa13e4091829510d61a4457f84cf03d216dc185814b0f721eec41587e508521b74140859b147510a65279145146507a643586910902133c286884b109a3a7c415814b03d1048e1b4859d073a45548ab82a9061a1bc4331866f0e8a128409184278712164c13f829d84f6084c05b425580020a5414e8427143e29fc5028489091e291c2d480a306060a2c83a849d0f721eec3ec87e504a9109e17382a9225e3b840ee8a4714622b1c50f840705ba041c0ac85d922ea1ee2203ca0522f228c214ec29515fe1de42038a03148a0a7452c44078ef212041548325084e280c5228a1d0b52028c18581070532033c203808b093a2a9a203cdeb1d221d1a192c481099e14344258e9f029613d215cc2ef0d6a3bfc153820d20f90a7636e86da814f029c076903a814f06bc284840701ea00043e18ac5053a14243fd84a3052a12041ce85e50ea2124455480a3014e296c1ae82a5064a07dc0b28f77001a006c1518f6d1b690a7600087c3052a2b142408aff10d61a4426784910a42291c05182dd053a041c42f850d0aa2213415c911a880f000414a84810efe133c24880a30616209c2a843e9909a217c28641afa16606bc0fcc0ed0f4d06be8598001099e1f0c1f48295090207e42208bc301460c2c0d7855083f32b1c28581f909ea120426780a30616052c2a887bf07c6109c44984890b5243bc88043ff8f7e224c88043e980021de414a87a7090200043e18aff099e142c1f4829b0a190fa627a884b1d3e3ccc52d41778902133c0bb43598d76449204ac20d012a0d648414301814a028c4f7425b8602096a1f2ce1f0282399a19ac161095d0c5e51790b5145909b677e809884b70a44382421981160a320f4d0b51ff627b48a289f8828f0b740f68299020e051c0ba804b057611ba0a3c1ed028d06ee331839c807f449c29d85f10bca0dba000c03f00021e1c5474001800200fc52f4001800200fc0dd80eb8f062a22000c03f151e03b43bc800101d607dc01f850905ce11ec7708a8d22aa0fa2075c0eb037700fc54740eb8efe00fc54540e1910a) (ReplayFast.packedGroup 6 0x3b4286853b0a12155428f84e50516028416f8209060613a427f910f0db6190c3dc87bb0a9e0a543ec87e504a6087404480db1d46012c34886a90d6e087c08b8509051605e409783a900220c3c1be8402843b082405083030516443c3dd87e504a61ee43ec81330439155614582df0412022c34d82210aaa1f5a2ccc5330aeb1ddc274455581423a7c88784e8808b0234022857c8aa30f4c1f743ed8aba158c33e43398672194c326865d1d2504e609c8dce800300041f6454f8002176a0d6c00103590fd600083f48a77000452943ef80020fba299c001156914c60008c408a5b0004533452180022a1a1f9c00107e5122e000848a8a3f0004550450d800227f2284c001147d13de0008b6289eb000450b44f380022a52277c001156d13a60008aba89cf00045f644e1800229da26cc00116d911860008b1488b700d41c440a981523aca21ec46108b610f2268c5f50011133e1be851d03ad1336574877715c912b65d687771755129e3a9875501fd079e0f381e514d1129626e853282df157c2d6416d85823e420b5c1dd02d605b40b78d3a894700043bd8ab8802300043ec87cb147e004450b449780022c320f0c00114ce285c0f08a28867f0bc419f84898e56066a0d0c65f034112160008a29157627f48768a94890341ec07f44798dda1832230c46108f21e443bd8c4888f32ee43bb8bc088c3311c6268785177d116e3c687890eea2ef221ec43d0efa1e045dd443d97861e5c625435980020d62202c00115710fe63c8877b16090d562a883548773000455d8775156d0ea60008a2886b31e1455a4277820e287a115d03904fd04d602f84e10c0609da004c15b06261c7c1be81f502b60c4c38f8403023e11841d1819c800314240048001026a1e3c1dc90b50a76166209ac4cf0269000600080090aea155409ac001001214c2032c33307f20f22004c00900ca1e6c44640e1852e116a032c009026a0382004c009087a019482c822a801301941d4843d22aa0d6404584cd10d61a4409a82250fbe20bc8a2829501da230420284790f06296c0048a7e88f3295453c80098552002221ec1350f610ea609a88c4845704d4115435990aa04d626781350f4d0a2617886ae826b1f0c09a81f705120b9c076912f087a13d42028488826b04d4032435589ce2b1209ac43302690a2603287c30b56129a09ac7a701da0a2427a81351d3e212c03283070f861e9c274835506b20f8c25383a9052a02f424484050b5610f21d4c7c30b5213a41aa84f301460ea4045905308790ea614c80ce86b313cc1ac850c86ab1f0c23c84850902129c21e829507f243f41a383550d520ea422f4359895a13445638359153510f6553877915510a261448a30826b13d409a877901ca1c24517440383ea16d2112c2dd020e0a6411240e38c52038a1e5c10f0a5a12921a8c34d071d07e61a881f8878f0c4c7f943bf85e222aa1dec5f30a4105fe015817e877310f45d843a785d23b8202bc05709ed0cc618987a280e71d4c039400985d200242fe8de90bd6168419843838b1e21a21a2cdc31d0a113473f4329822a188c30b8a2a85ef14742e342ef90ea34f41c5409d89d60e742f2809c85cb00b488342e1877a058438742bfa03219ca155c155029e391a0ffc1eb143500060008064830f444400d40f786fa083415382bf07060ccc28e80f68003061c177821b000214240ff813701e907fe0c385e30f8506ce189811d103d067e185859a830f1ec426c88c482fb04b487a4173983218b20acce3102aa390a09fc2bf0d721aac1dc851d06660df407b40ab9d3202aa085cfb3077102ae0148244803b36fc22a8e7c8003061c00080ab021604fc1718509041a0c3426c8065088e00742a787b1003a016c274841706ba0b8c10682ab0cb643d433283a707920f2c1fc8671094205f43a3413f830e042c055813f0002056426c844701720aac2448079060e41743dd87e501460a4408c8d5121721c1a0acc4d909e9042e0c3810b0f861554032905903fe0d72085c7c30156000422380b9030e042c28487fb0946155400080a3090204fc05580791aa6019c0cf87951531042e03287b7217e100a00ec20d0556042c18682e30122214c1b7866480030a541728187068a04fc0558001217e0bdc00090bf0f860aac0b990bf0f8601e400e80d1077e1d2c3bc8707026a287c0ac82e114fe02f424b832914b635bc0ee81b2877f007454d8a1d158e037c0ee832914f90d163d88001068a2312172c0ab05ca0efc3bc8a04877f00041a28a0285cb061c05582e508050ea61998c1885cb02ac00090bf0f6d069e2d1873c833f019c54b413f827e1c840cf813f09de42fc2d8419f89de0c6409f80ab033e2ca209fc13f0ef228c209fc13f09b228ba0c3c0ab077d04fe0c381a700ca42fc09f4187830e0ea4172418780ca178c44c87990a3d06160c38185078d16c65958783165d13be2778b25168201942d8877f167916c61a28779167d16665b2878316d515d652387831481155685f8064815713bc17780ed01550cc624b88a28653125c19840ab96d60ca45b580ab08662252290c3f908a513ee78f874489cf1b6452d42ef81da01943d382ef09ce42bc29084fa8aa31b5436e8a5689f713ec032454f898e426a29dc79b237d14865db878e8a3f1e4c5a944f782ba3ad2279c4f3105113be27b84ef0632)) (q (ReplayFast.packedGroup 6 0x1d142c88e16816700fc3ab863901ba03d47e18fd501661d440b2843305ea21ac1cf87350cf607ec0c48ff702ed06260fd839f05ea1d4400d91a70d0e05de77c918282cb1d5c31c803f01e6037207ac03f0eae18e406e8fc31faa0e7c1b4859d0e8a16448c1405185222d62021c2c3045500fe07a8051073a17c42f2836f0bf217dc0f480b30ea20bd443583690d4e16740bb803f0036469c0b287451eb2062402183250a8602dc1ac404386d202cc2ce839d0be217941b7875105ea01440f485f9007e006c0b287450312165426e804302ee03cc73581fb0cf618f423785111e0e3bda0c4c11f031203e20b2c39d0bee17e405985f10bca0dbc02881e906d2167401f801b234e05dc43580f301ea125439c8517016e059201fc1e9073a17e42f885e500a20da42ce817701e603d41b780b3007e1d1424a85171eda059633d827f023e07ea01fc051007e07a41ce85f10bca0da41e685f902ee21ac35382f501ea0dbc059875100ea059408f83250a863db41ac416583d20e742fc85e500a20da42ce803f079a0bd41cf80f30ea2059473581fb01f22eca07ac0ef00a303d4076839d01ea0aa42f885e506de455c336873f0d4e0cdc3af874503d217e47ef866f0646455417485f7016601440bb81e1017a139c23086ff09b1078621384a081eb21ac3488ffb073a17e40f480f509d213d4284851f0a5a0bfc16e81eb0e1502ce24280b3073903d614f829909ed02ce7fd85f703c210fc05984f906d2162c1c440b38eae18e424b80dd0cc6455c2f885e506de128427582f506d203d481c858d016609fa0f0c7570c72125c06e81e9073a17c42fc85e50cc60dbc8ab873d0d4e0f6c28a81e107962eca247c48f071d125e1ce86630be212147e1886b0d4e0f6c28a80f31faa0e7c7358bb2890b16741b4443f8cc20e721edc6b107b50c9618983250dc20e740bb83690cc2047c69f81d488433f545208ffb17b605f414a840106490b261568744807f126c01f408584ce00cc7d282c91a7a099c019910b0b261644042850508da12dc28c84e0810b02d4042846d0a02138219cc6530672196432a8e4e85f32a0c2438a8a85931f1c69e838d09c2099c07780b885371dd43be80dc84af019c27941e3809a078c27942099bba1d646f0416d82da07420c3c29b06fa21c206ec06301ba101481e82090a5a42d443590b3092e1a440c342098a5a42cc0f584f4830f14b429d82f9207a42d47fd85090a3e08240c34047808e0b520c3c08b07d105de17a901d08661dc40c340dd81ba03b428640dd80c61ecc20284e909fe034412b80dd0a763ccc3dc85df09ea0ea4210850881bb095c27484ff01ba1fec28f853b1e661eec41a8177052a0b242a7848484af13a427f83a7050a13ac435869100221fec5db851f0a7613bc2a7848701423ccc3dd87e50f5210fc12b452583ea3b720c1c52f030505c6253852482d705ac0b845558b7a406431b454b8ea210f229ec0630a6714cc3c88785158d1276031849d09ca29aa299ca6d0eee29ba272c7851589127603187970efa29ba233c467019a03146cd44679b3e030c6f540738ece3b3403986c887f70bc489e40418082007a1ddc7f103450c96280849509950c3e3c28b0a81d716b407585b2860736cc0628e6485c7306c3bd8c1c8423084423c82ac851718041454297852e35940998d5c852f053424e428b86923dca143c3d31f021542122ce2900d9090640f8694841f091410682b2840f152c73141f3870216ca0f2c29f05460a445be41b787f22c0a072c5670aed018e299806301de27fa031c53300c60a2a053c40d082a0262031c06304822afa031c20f14d20bf40f982f505c62af47fd886b15460e7434886b101162b041438a55036e1fdc3dd80a701ca07740f2830f00c616e20dbc20f05c62af417a8303052a07cc534853310d61a447fd8aa301162b041438a550de6125435886a7052e0bf43a887db22a20aec103830f014e1fcc74f87d1221e039404d8063064a0d6451581b7152d0d6618985be861f1d440f2831305aa056c8e441e583ca29a2171c20f05c629a2181c20f14d207cc0be8aa3203a2af4171c78115810a2e0798a6883e707cc52042418ef62b020f9c20f03e629a20f2c1e51455083e079853283e72b04299877b0f022afc7ea8abc83bf119c29e84c881633f54058417d88fe0a5c04583ba82170c3415482e3041a19940be8068809b0ea4193804d03be0a8c10e829109de14ec18782e3041a042c12041df83be0c9c02681f309ea083c28481071bde07dc279853309d2185c6f88ee9038a16048c1420f851613bc85a820e847f08fc299428b83ee13a43be853283bf07cc27a81f70a6617240ef85d5080a0ba46f442538efa13a2026c1f3009a3a447ef81f70a66439c11fc57508090136026820f880a07dc2cc406f837a083c037404d873a13a40fb8533009a088e3bb8404809b07cc7f38003000a411402640af8a5602ba10fc7770efa101485a84ee843b0a6428440c7843a0334063421d9b6a03246bf41739dd205ca0efc5cf1fe2148427a85d70a6505e61fd867c825f0b44015823e822f0d6427440df83be036e06f84f2802303b4173850d0a76142418182090022101427580a10516036c27791550a3e1d9c045869109d242ec3dc87bb0fb21f94111813304a5036e076850d0c9e13a2008c59905ce) (ReplayFast.packedGroup 6 0x127c3194129813610c4026401b85b212ba00cc019025205e4531801b0b560592094c01901cf1274025c4330141006600c804b0037067c24e401994be0044280829514de140c4f8801b02f2298c24d8129033e00fc5368221146a0b7c07383e302ca16a40a587b91116006434881a70eb900661108a35002229bc280829502f2298c24d850313e2052c3dd87e5050229242d484c1096a12f421d83170e2a15c41a6801901aa0dbc7b885c10ce5039e00d819f007e29b41108a3514be05e453181290022126c53083910a020a54537850313e2039c51080a30446087c0b442238b9217641448a0c844300440bc8a63093612f47eb421f9116205425a84bd075a44fc19d86910875067e29e81791ff6298a094c4d71ff629b200dca6b0022140c4f88a6f0616140414a8483033e298c84184130eea29b400d808922d9012e008812914c6143c0254129843e067a025c21f14be004402584bd02520cec0698f04825329ac0088a610722140414a8a6f0a0627c424180a30daa0c2c0a584590f72028425588150251087e025801114c2297c1c88501052a29bc28189f1097a05e401f8a6314da126c26b816507fa16a4069814b1e0a1ee419d88150762069e2e481a70ce505e620d821d0022140414a8a630816140c4f880d114c229bc27680a308fe087c536851102961ee43dd85af106a115c1eb83cf02f236fa10fca630022140414a8a6f216a28d4045847f0a0627c4185829922d908762878010833f0044280829514de29ac36a8503033e27c20d3c0110a020a543088a6f0a0627c418584ed043a069c367877311261efc0a5421d8022140c4f88a6f0a020a545308a6b0daa43b451086290c56109405041a78022140414a861114de140c4f882b91492298401f84f114da069c510821d21d9069e314862b06fa117c0d3421d8022140c4f880d10a020a5453084ed0c22288442280670f7a1f043d5821d14be18741a38164843b0e4419e845107c10066008821d0a020a543088a6f01de27c415c8a4909da0c2c0a587bf11261dcc36a8a6b09e21f0425e80d109be034c00c865f201614e404d40198022140414a8a6f0daa29ac01f8a6d0d9e298427690ad14be0cf422480191ad215c40b2421d86be0042105c683088908062c4825083ff0bcc392906c83cf079c51040e185ae03820c3c1f5030d06d60fa81b4826f138c09b416f8b0e05ba097c2c7025d07de16b83e8836b0c4c0da41eb894e144a0f4c7191865078e200810a822f045c18141e19c6638e43288e368373026c0268493091a0d3a0c4c55f138505ee1fb8010822b0454031417587be13220abc38b01360fdc6b4413f8672018a061c0c3027d031e2c980370629030e06180c6824b21ac39a80f30a1e059424e886b0d220e742fc866d0bca167c32f809d1c5a080415a8413024a38f471f8e3b0eda09dc5234125824a05146fa8a6e824b07fc3c091a8822b0ca408a861b146104060928a0081ef03dc080413f818e031435041378d5a103a075c0eb0215045e0668b8a8183030406481168233164c2c3804c822f364c0628d8082170e3c0b240f7821603dc719410b8cba191c73441019cce192473840f78c8a38ea072c88901ca0d4a06fc4dd002103761f6835681b704fc15380f510ce11e407b40cf86aa0a5205ec3f11dad02860508ac715861e0453640a181422b143bd8a6a81431dd43c68a6e81370e340b24095806a3c62026c38902c90046026801120790136008852d09d21e14031803f0945004600884e9009a087c031404d809a004404a840509d613a4076850d054a0e841d3835d09ea0ea40ee80da812b025414a84e9009a0ee43bb80bd00c50256076850d013613bc274804d002210b43ba851f012a101204dc0ed0a1a111c008804d082e147c274830b0b361b3c04d80630a16042a04dc011216a088a026c04d080a13a43bd852d01da143429d829b09de00443bb806321761eec3f287bd0fa6028409b83a9060a0464211825b0eda0aec12b81b8809b13a43ab80dd043e0046008852d009a10143bd84e8809b0044296903d007e045a008c18900c601342778011061a03b428682e70a1208742748775080a1d4427583a1215e0e74435916109ea14842b085e50d22041c06f81f7074e0cc40ab82cf02c2040404d851f095218ac08f820a8137041c16e85c9061613fc243808b044a033c3ee87df0fb2026c3e6882f11020fac0ba817b0856054c1d2872700da1db43358e0a8203040413582690b061bd46cb80a30529037e0c48063009a13bc2748775080a13ac1d084f501da143406f83a88313013412984ee809b0044173804d031244ba026c0ed0a1a142428f808b03c2018c0f181e903ba013410e84f31bae40bc2e987b9056e0aec29087d920b2088434d840483d311ec00841e383c2004417384f5225e018c07681e30a190786284808b002203b428682e7007e44bc202804d0d361354183824f052a02f605e8164831301340ee801101da14340c4850b09ea036c2744189a2aa08fa095c2ed025505e68f88d7482cb13840798a5d02ca29fa0bbc5fb02f105960b2877b14f9059627081650f0a10cc53c416582ca1e0453d416581de1e1401f842115dd03d625b8eec81673bdc006800f049500fe05987570c7200fc06e8fd501e60ab2059c7570c7200fc06e80b3073a0da4370866b0a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cac016824d0d3901ce008831302b600c423e807504e2048c7e182f109be02a419584070b0a076c0e4855300e502a60088075006204d4079812302b60c4c178871f01de02a48338441022600447e180d303fe0394094c49902c9039600880e508023f1c0ab836108e50396008810b0136039488584728153004417884df00e501d6008803106260bc40ad84df00ea0fec049807280eb00440188fc301e60ad413f832f05e21d4403a81a90882044c8c14075802200c47e180f3056a09fc197815b0626004417890cb09be021428b8fc7077e01cc2c781288063004418980f305e2056c07784df0532432c1fd8053030e0ad4111840303ea13440d081d1033a01d40548f93010a00c412d422381e6061c21e41b7836e088a0fcc0110936127c0fc418785e2056c189871f056e061c15cc0eb02c90ade079853c85630e2c0b242a58e7a1bc415242a98ab2146a0b4c0110a2e1cbc24f81688533056c18982f10e3e03cc06982990a7908f62a3823d0e8d0a9677a81648543056c7d68eb685371d6c008429988060df42fa86ae8523004417884df0a02029c40083ba85130a2400581490d010a260a784428503411484a867c84f70f441e98e3b039e359a13bcfab0c4e19f20b3c0eb02cd08961128f5084db105411c426985e63f1c76687250d06201a0f6c25703da018a12dc517009908d612d80f30469096e0798a8b04b62a3401f806314be1e14547425d8f0a018a12dca8f0ef603cc52f425784ae03cc506425794361e0450f42558f2e018a129c4dd04a905d63e3809a815702ac1ab4047808e05d2059c0b30a6e0d9a028c29f00a109464368a6e83cf079c0f88062848f018c561879714d9083e10782b480370a8400d423f893e0e1a118cf1f0f8e09ea0dbc3f9061e06da111c4cd15d5086e2d383508413140440286d10471011e02384c8835b03ac84741a982b60c4c34f826c834b0dec8c1416d8582182a076c1ed01d905861e883d31ae5041e2f58f1c81db041c00540eb87fa0042074c3a30901035e32b83f4801341a4004401d868a0074227844b1b75033687580c2810b034c061405185320142040c23702b605b2035c67b0cfa05dc6fe90890099013e258804c808b1a2c37b403b804a0132005c165001606a46ec83ff008a06a46ec80cd1ba203246c2800b0076376c1c5871b04a100ee0d48dd9019a37440628d99007615cc6f04045835237640628d990192361403e80cd1ba201146f1846b04d641da022c1a91bb21c34005403b801606a438b8dd88017002c6cc81a9018a3762005c1a91bb203240668d851ba2002c0278044801700ec6ea800b1ba605846ed81a91bb2111c2258de30b061cc40d28de108ea200c43981ad01721bf433f91cb043603b48b3404f807637540b08ddb1a7a37242bf81a91bb2002c6e98f4d10122034765883b08ea122c6f0841b04761dc2022c1a91bb200ec6ea81611bb634f46e4857f00fa002c6e980d31a7201141d58ddd0ab2013c05a8f0b01d2111c6ab8f4d1012202c7658f8308ea01ac6f08ddf0e6e0202027c03b1baa05846ed8d3d1b9215fc0d48dd90016374c12381ad04d63d346f18809101a3b2c41d884108ea122c3728de1083619fc39b85cc808b011401d8dd502c2376c69e8dc90afe002c6e98247035a09ac7a68de31012203476588410ec23cfa022c1a91bb2002c6e9816500760e1c0bd81611bb63c2c2238223083610746f0873705f100ee0d48dd90016374c0b281611bb60de403680c91b0a034c69c83a50352002c0b281611bb60de401a8385035237640668dd1019236140058dd302ca05846ed83790d26111c23484650446106c20e80d51bc2156c39b823b01d60ac41e6860f04c6097406b90af02e9002e0b08ddb0aba06a46ec800b02ca0dd41bf8dd5019203346c28dd100fa35a4014808506ae372420d84370afe00ec30a8de31f32112c406883b091500ee03681611bb618e42d4823f07a60f446ab8ddf03923ce405f8763041214c2005c165073605846ed837506fe0d2c6ea806d0462372409e857f1ba2002c6f1873104d60acc15881a91bb21a4c0648d85050e0c846ab802d0089002e0d48dd91f3203244048d85050e1ebc0698d571a72002c01d804e846306a46ec80cd1ba205ec042416182c206a40b28597176605541778dd082c306a46ec8597019203346c28dd1005201f45d9803304ce41047f290b7003e058411842518ba23782125c0ef0021088e111848a84570f4c112835a844720e41a041ad83523764225844d1bc609ac6cc41a9845606a46ed806d0cb20594008849300da06a46ed82231aae06b46ea87c703522eca111c22304a23752111c1a91bb62ecc0e78223212639546ef824b00d909460d48bb302ca004424987c6844737440d481551bb506a600881a90445093e1f38062844b3d141f741a9835208946ea81650702374c008849f049e15646ee865507e9093e44185ad1bbe15bc1e88649047d06a61128dd502ca0e046e9863907ea093c6ee85790351093e31c83f51bba197c6ef824b87a208fe7c083f28457145c008422586f60592111c51700d90886131857c843f37143248dc0840f15041038e5b08aa39b2103c44d040d07a610f84ad0f0a07a210fcc390e322eba0d3c3ed1d81067e0618d69021503ce079801082f302e40968f6d086905a61b6804c8297) (ReplayFast.packedGroup 6 0x4201ec03d002102b62b88010814f18bc00840a58c3a0042049d0cb0021023e831801081073dcc00840819da2004203fc501002101f624c801080eb124c008406b8a06004202cc0f10021014e28c801080a31444008404f89be0042024c4db0021010643487c703a900c605f8010805b0f442bc8224804f004426d858102e5008603e822100420102003c01109be03bc0ad82f101e600b4003806b004e432c04883fb00a61cac01883130e3e047c109812302e20b542628ed50d46027c0248413016a447a024c01119120324673851702ca004424f843d03ea1344229403180223e9415680b90a56021428b811906a612641ab4027806203cc013806b05e200b40ad80490626047c77e872b011e07d41df843c809300c403582f1005a056c7d285371b2a3be40698136806303cc01382f105a20b340698080804f00440358007005a03cc0ad8027055a012424f80e50e7600c2024c2f102b603e408f80d3094e00ac0ad831305e21c7c0da81a30bde09842b185610549009e00880ef000e01ac7b682f1005a03cc0ad807500a20c4c38f811f004e013c1378efd0e56023c0e18049047a068a024c011094a016407f80490126029202cc5590ac21d0a027c2d10056129c13e8b6f009e0bc42b180850345009e008802d01e601d4028811f062603bc003806b1eda056c24d849f01ca009c168816904f9009e008802d000e12c418982f102b606a477e8059004e023c0d18517208e013203ac01100ea0044077800700d63db41788295005a056c3e382070b223e941378ce319ce113464e406b802201ac3b880f3005a047402882ad006e001c077807f025202a203fc01100d61dc4079802d023a01441568121006600dc0078007052a0bc424d8085040e023c3808fe30ea63be2035c01101e600b408e82ad00660bc4865808500ea0594008807f005a024401980f3023a0ab417880ef2196021424c84f900d501fe008802d006603cc08e82ad05e203bc86580850a2e00dc0b2804d024a01aa003c011005a03cc17880072196024403f811d00660ab4042849302c901fe008807f0e5602b420a8fa5041214ac2c38517037101fe40280370159001e008802d000e000c01b80330ee2029c2468238800f0044003802d01e60bc40ad80ef0e56023c0fa81c30382020c24a807f01321ffc058829080ff004407782f101e600b4003872b011e07d40e0850100fe020c24a815b0126009c0d180b31df211f42628753041211c4236915b04ce0aa43a140b38022056c0d1849500fe07d4168883f042a03e408f81ff014b456c3a04083802201fc040883f042a020c08f81030132009c0ff843c811f0bc40ad82a101261a22040c15b08fa0b5401580e280ff056c2c88fa504de1bcc01587e90a95001e01680f305e2001c007841500fe023c03e80a51f4a0c4c05986f30101038e3f4843c81670044280827d08e2125415a40a5802214042c8859308ed02060ad8fa506261c7c0d481710a9617d40fa84ba809f1f1c15840318a2e013a016c02d006203cc050402d802200b407782f101e600c402180fb014a137c28085190a7a00440fa83fd01c6211c6b880c3010202ca071c01107fa07d4098815b046e07540ce901701c5029600880ef005a03cc07d804300620a5409a80a5014603f456e877b15bd04d605c80c300a208f46d3813308cd03ee01680f305590206008851101a6020407d8847065a029c23840438022145c021406b80220abc149849309320a5430780b910460c046db404381e6010c01880a08087010c09a806b02b60bc402f81378336009c150406b8022056c09a80e509361dc424a80f3093e010c01882f100d6013439787350a7a0c742a38217091101ae008886106da01ac45280d31d6d04d6008849501e6127c24d80430062137c1fd81350e7601ac29e41358a7a09dc1444043816a010a072c011093e126c17881f90052017c42440b5802201d624f8164808707d4079843d006304d402180310022059424c84f9024a096c00840318022010c01680f300620abc149813501de01d405440b38022140413680c31f520262054c29501721bec103407580223f0c280807521820f742364075802214043a884df056213e42a991bb03be00347754043802200b40798031055e3f0c02181bf1f26460a021c01102ca00b40798031055e0bc407784df008614ac2c28361017201d424c883d0ecd01d6061871d230501ce1aa83011b71010e008804302ca00b40798031055e04d43a880ef09be01cc280836300ea210c2a680b504d101d600885010ea2137c220840d026e400c26480ff072e09ca039c0111f8602e476b80c300061dc422081370226034c0ff404381e60594018802d06f60abc70b80f302ca00c4016837b055e0e740c79182806300b40188043002212942c7858501e6127c1644043802200c42528535026a3fec27c8fc30ea2137c02184950a1e02ca021c58503c500c600884a50a6a04d47fd84f909be40c401882b110220592018c011026a3fec27c8fc91f86127c39a8401009900b6008815b01de0c4c018813500e63fec25284f9005a35c40ed85810b16013428b82b0805b00440398031094a1bc409a8ffb09f20e74091831305e2056c26f80b10fea432c0ca81d303a23bc42c0802d00860ac2039c0110062048c189815b08fa0bc403a80732196)) (q (ReplayFast.packedGroup 6 0x6048c1402182ca00bc079805900be05ec02a81fb0042042c1a483c106fa19ca010c05f01e601540fd8165005e005c02c801302f601f41b980750f8e460c01c82b3056a0c4c10685e3017615b41be867302f6005c1b98075062608342f180bb0ada0df43e38049076e0ccc2c783650492117401084c922fe01ac88981da81771f1c3618e3503063b5c22d828280ab0594017801701e601640098153056a178c050402f82ca05ec009805f00b203cc102802f00ea1f1c09c402f82ca05ec02c801300be03cc08583b50692425c10281530092029406387c7006e164c7d884631b3a00bc3da86c11eb20152052c205027101de193813880b303cc0b2837b06ea161402f801302f6012402c80ff183217ac2de85e7040a01dc043c0c701c901de1bd858502f60124072817300d617740208167045d01661bd837502f61564052403984861a5c0998cc2805f01fc8858363094e00e2011c04901fe17bc0d84013802605940d1802f1f1e15ac048401382ca068c017817b01c6042c295836106ca008c8228081072a155c2c9858f0b1605ec02480b5002604ac8b84013a08a02041ca84c3033e42ac00982b50566042417582631daa007a009c0bb052a01dc6af80590e0e018c08081150daa004a011c55702f6020c8c6886f0046042c1ca8113022202d400f82270d9a021c13181770565038e0b2817b0342068c017802b01fe15940418197021602d403a8ed710d2038c3e3813f030a07f40d7413f82f6116c03a80b522e203cc15981830365038e0b2817b034600bc0d080ff0aca020c085807510d215a40cb87651f62038c079824b03f6357c1de816681c705ec2b281a1033e038c318813e834301240d041a382f601242c283750abe03fc0d0c39318324114078405b897e0392017c05b005e059202dc0f302ca05ec05a837300ea1f1c70b819f040a18e402d8083092212e429581831dae116c13f81e507ca0fd40678e5680b705940bd837300ea1f1c70b819f22e2016c821419f831e0634041402f82f6042c01783490696385c25c9043033b42b4072419381fe1a64088418182560ad20bec3c30a7904e603182451766051432e813882a7054c0a781490015054e0be800b02a637b20bec145223905d61c38164801f01242538ed701fe003c1c990c282d314dc76b41678e0e1f143bb806282bf2a74079815f0f0229820afca990207005c0b240fb80d6039207cc86b014103be29281d720020b14030809281d70e7405040e987c628841848a6081b730bc61587911751012e00b804b046902c680c90270ded02b67898172807f0f546b5403187a20f646b6401781e6067407580b50192036c0188017043613c425f84c1007e02c405680ef04ca097c1b780e901aa170a01fc0eb002e16ac0ce84f1016a086c2d480fb06fa040c1789067021600fc100872d02be067c260827504e20b5201fc2f10b5202d4075810b1ad2024c260819d007e1d146bd8167030203e40358079052e01ac38387c50ef606e20b3c0b50b5203ac0c9809a820700fc0fd855502cd03ee075801700d616ac20b84bf09e200c405a821b0b5200fc0d6867301d2040c00381a3034203ec84e8d69038647c418d82c30125040e0fd8169021503ee2d4803f016a03ac18980070346147407d40e981d616a433981ad016a1bc41b780e90b8206a40fd831301f705d40ed40db816a03ac0dc819d0b5202d407581bf01f6040c14a806b0e22036c5548a0502fa0bf42cd8a470d9e0a9c3a240db820601ac01f80fb052a02d4075877b154e280c54d8a1d02fa086452280db145d06fe0df8235007e03ac027824b02e6070414a41bf81d6013c1258173037e0a520e0ca05158e2a742938aa8837f08d401f874d0ef6280c5538377153506e602780f30032014a0dacf1300a506ae0798a6e833b03ac05a80c9007e013c12580f302e6014c14a84bf09da006417d819d05b606ac52d8a05051e3ccc25787b903ba222c0b385c9036a1b3c05686910eba135c26a82350c762aa20dac0b50db6166c5238fd7155106ae07980b501d6013c0298019007e03241258173052a1dec0cec2fb016a2b1c52c8a030dba0a3c2cd819d1fae2a9a0d4c3830135068e31582be82470ccc09141a18b5202d4075810a832716a407586cb035905a633980f30e2205a40c98d69012506763bd828d1489066e37d85890dee1a2c13c411980c6067454e819d023227dc11a819b01be05941f181a102e60a520d0c30b09fe1d34068905d0efa1ee454c882b216a3fec4358a3915221a44269847f0116076420f4119833a066c1f1806b00b202cc08c8797153102ce05a80b2833b093c11a419b846a093c0cd80f305c604620cdc235049e2a6c3c880f30231061e3c28a60829b05140a68e46814707a405181b682ef0c4405c417380fe01d40294171840a151410141699e6e080a03ec07d02c9055e16681ab026d052e1a48082826f0ad440f82b2826b0f241c9862c8263131421788568253037c766412580920f1425f8052824703fc1be82f682433b241b54119846a018c1f38a608023094c0084107847e0042082c14b0021040e082801081fb041c00840db81b60042063c0c7002103ee098801081eb049400840f18fc20042077c31700210396319801081c705dc00840c981ea004200bc017002102fe14580108167132c00840b18e2a) (ReplayFast.packedGroup 6 0xc02d80170572116c32f80ea80b70ae406e4023852a092c011405980360ae41f8800d00aa0a5400b801f049619e402c8ff900b6017415981e50df601ca02ec11d03a60b3c0b1828300af087402b405b80360ae433c83f10006015400b801f0496013c064802b102e047489881d3058a058c283918480b347c409682e51eda03ba02bc04f030607aa02ac24b057202b2029c0b50141012e027812a8037092c0b2801701e601e40af82b90036028402580ad21660bd443582951cd607ec01f822f21ca008c13382b504761e7200dc16501e6094400b82b9015a0a5405090b3140a2b14537801b04ad012e080878113e2019c51040238566008a024c07d21060ad40868413008705ac12b403f85720a04049818923f2270a01ec093007a0ad4214403981e6092c01c8295007e02d40b28017050a018c0dc853d0f0a3fec0608aa9140a02241d7403f82ca02d404d80170a7a0e7481480630c92196401f80c51d1d00fe32c821e8073092c05681648063036c08d87850eee2e9a017c413005b057c0168e59006239a2016c161007e3982013c1690001008e0f280218df602e4039400f80be008a000c02101e6009c0b2800104ba00640724001804e018c0798001040a4164299400182ca05ec010800f013600b481a80010b42009c0248135102203cc537806303e200bc06988a6805f018c39b80fd0a6500b6010800f02ca05ec04d80010b4220440798a6f004e018c0ba834b0aba1a640c98205143e03b452390b50f222b1a000c02700c603cc53781f1001e059414d8aa9005a05ec010889d158a00042438e411c9a0f44722402d953a009c03180f3030d009e0b2802101f60ae402481730042003c00b80f3004e00ae0f282b30151009e0108017001e0ae404d859f02ea157402a829b004e178c8c0808f0572034c1768711063d009e010808f001e008415c817506962064079801708260ad404d859f0dee157402a83b502460a541038711215207ec144402181e602d4073401f82ca0e6c025400b829a01b2000c00105660ad4106817b0092080c1028313003e1e8400584c701e206548c6400b84060c4c10687a1098200e40f98052800300040058203040a007c0108349004e080c18982050b5a160c7868006804f460c01c869f1f250086000800b0406081400f800f02f605d402681990d3e010a00fc31302f607140e1811f023a1a6402b85ef01fe052c1a4805d231a007c2638190801700040bd800f0736009c015802d023e047401790dd02de3f041a4814300b6002c0a48020805705ec007839b0056163408e802f0056073c44e8f3902de0e040a1805900b705140a7806d01ae379202cc00b21ca05247198e311c5e04842a8402f809a18940a9402d8626385c14483c703a6157c2c1851c804f05ec016812700f6003c1cd81e7004200bc09e8026805b01ec000800f02f60e6c01690dd00b2104c0f380219c6200847194059841a0bb48c8402d80f6003c0bd839b03ce056403180f702aa0aac0168e50805f0a7c1518b9e8057385c2e58288800307940008203040a00ac0e2802f1ec2460a017c00f038a00bc0bd889d00ea072c1cd818d033e063c05f802303e63afc2b7806307ca124406782870ca235e2017ce1d02823d8472e402b800208140f2817b001e00ac72c8e6100c6191431f8e5d1cbe063c1a18de702663872015c1e502f60e6c0158e69005e05846b98225045615bc2bd84470dfa39d2017c1e519da0004102820302b6070c0e38151031e14a2015c00100c6081410181e502f60e6c0168ce5005e00c40e181c707ca22b40c5819f02fe0d2c0f98f93005608b403780cc805f2a643cb8a6080030794017800103da018c0f88a6b00c641643c48246800305ec007839b1c6238cc0008021805a38ea000c17b1c66003c718839b113a01d40008381004238bc2a4855f21163cfc1448e3f0ffa09ec2bd8f3d1ea1000671981531c2e38dc09d827b03c20002017c1e502f6003c0f38e311c6600bc71d8f6b1f7a220c70b402f873600b2015c02b1f2601c47c740279c220f4470c402186fa009a009c7851539003e0b2805906920084007802f002605ec02d802306e601940bd8087014901960bd80e5018e01dc8c1405b82ca0084007802f002605ec2c9918300ee0594010800f005e004c2c9817b00b6019430180a480cb05ec032405b82ca01641b9802102f6016c0ce4065814a0bc4836405b80b20594010800f005e004c2c9918300720d941a5858f06e60d1c02480af04960bc4049805b0256456c39e82b480b700540ae8057079a0cfc2be81c700f101660b28021001e00bc0098081097e131c02c80e50b2605ec05a81a500ee0acc15a86df027101660b280210106003c017801302f617bc02c805b034a01dc052405b80b6020202cc17b009205cc3e3402f8b0a0dd40408083072620447e0400f804205940bd800f06ea0dec092400f80420594017834900aa0d842c9800e80ab012407f839300c9003e0b2801701e600bc0099183056a0d1c1a4802106e6029c361834b02f6012402a90ad0a46003c1b2809680ab059400b80f3005e004c8c182b3056a083401c8347069200841b980a70d860d2c1d983330b1e0d9402a8015083209640358473026e092416590d680ab460c04b82b4805f059407980170042004c024808101060e54199919506ca))) (q (q (ReplayFast.packedGroup 5 0x148da873d04d61d1a006c16500a2041a004cffb000614f2002c37f1b99000e0798165000a000c00b8009056a006c159803506ca0d8c0d9888701f1001600b800905660ad410682ed003600140fa8003003e092c02780551dae3b64124803b08e50026001801704960ae400480ad00360c4c3e3800d23e202542a18230801b1f1c00d831304823dbc2c780448013005c0f2824b00aa008414a40058006013c00d80050012000c00b801b006a0d9401b83630082008c189819b048100260018017056a00241b2802e8013000c00d804f000b0ae40b980bc8007005c00f824b0036015400680030046005400882b505da00147ac8025005a0022002c2ed05720fc4027812b2106001419a805b0056129a012c01700220ad41768015007e006c02a800d004608347d9804f00060ae41f8801f04963d64016808d07320184107802502ea013410e85a50d0a133a016c2b907e2400419a84a7034e00ae2d2804c8023006c15c801507e2005c02a800d000600ac00882f50141004600d800d0046092c019802d000e0a5400f804f007a104c103827d042a0044029402d84960bb40348f6d02f204bc74d402b80360ae400a83f1002e01540118183110e0114253802b05da1a7c852402b802e006c02a82b9002a0fc4443886b008a1bdc0c18023001a000c00f80070826043c058867900563dbc0e6871f01b2010a015c24b009e006c8f880b71eda027c0b6916a802b005c02a8023001a000c125801b057207d40158015056a104c0168667038a00cc0c1810f230500ce14e8240802b006c0fa8023001a007c125804f05720bb400a8033007b02dc01dcf6d22d500ce106801b049200be04e80a0802b0bb40c18015011a012c18f80611dca00ea00ac005002a0b82015c01700aa008c0068003003e092c00d82b91ae23c540de81c323e23d64120803d030600ac15a82290afa08cc841823b0156055c026402b802e006c15c8f6f219e011404c807d10b9003600d83130045000e02a8017003e092c00d82b9009207d4888800d000601f4841802b056a104c08e82411fa6066c01680450b3e06a2001c01f0006005c15c8817014203d427c804c801b007c00d804903ea44440018055002e092c8f8802f001a06ec050400d803e013c10e8033049647c4006801b03b6150c16282d302c6011c1cc813101f100be00b801f0572026c40b866721060ad4017404980aa005c00f824b00360ae41f880590046015c0da84c100be47c434e805d013620cc32f91110091017e00d8023023a18a41208183041603e202bc01b002e0154011811d003e003402c862907320ae41f8807d00ba015c120405d803e) (ReplayFast.packedGroup 4 0x26004830b05fa29ba004c9f105fe2812000c0f30001001612e8a048003000c24e807f00d612d425e80b5000a031c0008009001a059400b800f017247c401a8473012a412c7b6826308223b6c0b88f9306e20464005400f801200340288038801b00240008005016a13ec05a8747016a030c21c8051021500260008005016a01fc25f84b5097a161485183751dae005c1bc843b006a1cdc04281171e6a0462000c00500fe00340b280010b0a1cdc1ba8ed7006a0022000c00502ca003403f8051016a003c2c786830002123a007c0b5001a01fc0358051000a042c007812d006a009c8da400f80a2003a006c86b020614f2004c10300a202d425f84b5010a045c1e28118800b014405a807f001a0014772809a800b01fc14a8005001a002405a8103003a0464007873702ea030c014863501aa16840be400f816a00e43a2400d800a003405a886b02ca005c002807f052a12f40078741003a04641088000801f1b3c3988009000a02d403f829500d600c40db80a3081611fc2cd8dbf1b7a36d414f8f2906160f4c5d1400d816a00e43a340058012059403f806b017204b405a800d000a205c04d83490b42004439b80150122003c3558f68802b005c03f806b025a02d47ce820500c600640f88289235a229a008c4bd08f20002002c0b502f6)) (q (ReplayFast.packedGroup 3 0x37c3a6800b046a018c06884ff1ff621ac1ce8a630d4e172453080e9000e2834065853f0992102482d87cf0f5a051a004c1ab000b00240088ffb0006001400c80628013000c00640058026000c00b806309ca000c000824b0016003c00284fd01a2004417a823507220c6400484d30ea2037c03190b510d604a434886a7019614fc26484090f0a287c52381ef011607dc07082bd096500160018004801f000c0058011002e08d4031800f140a2b142e990b50029004e001801300c50046001801080331e1455440178006095200ac0071461004618c853c801f000c12e400d86321272005c00301e61274000810502c9) (ReplayFast.packedGroup 1 0xa03cc000824b13e100060018001000a03cc004849d0a7a42d451a80b30ea2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27412 : (runProg 6 (evenMask 217) (s27412,get4 s27412 0) p27412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h72 h76 h78 h80 h84 h103 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u20 (R u12 (R u4 Z149 4) 12) 20)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27412 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3635,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R Z1251 u72 72),(R (R Z4781 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5795 u103 103) u127 127),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2779,Z7542,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z3859,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1411,Z1411⟩,⟨(R u12 Z2249 12),Z6164,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2895 49),Z7789,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4251 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5307,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6564,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3051 u127 127)⟩,⟨⟨Z1124,(R Z4619 u127 127),Z1124,Z1124⟩,⟨Z1858,Z5673,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z7180,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1330,(R (R Z4815 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2152,Z5839,Z2152,Z2152⟩,⟨Z2803,Z7581,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z3998 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1432 12),(R (R Z4884 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2290 u76 76),Z6264,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z2969⟩,⟨⟨Z981,Z4434,Z981,Z981⟩,⟨(R u80 Z1638 80),(R Z5505 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2493 49),Z6644,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u64 Z3070 64)⟩,⟨⟨Z1145,Z4659,Z1145,Z1145⟩,⟨Z1930,(R Z5730 u103 103),Z1930,Z1930⟩,⟨Z2662,Z7314,Z2662,Z2662⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3737,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R (R Z4834 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2186,Z5866,Z2186,Z2186⟩,⟨Z2844,Z7653,Z2844,Z2844⟩⟩,⟨⟨(R u12 (R u4 Z567 4) 12),(R (R Z4023 u8 8) u72 72),(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,⟨(R u93 Z1484 93),(R (R (R Z4900 u8 8) u72 72) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6424,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2991⟩,⟨⟨(R u20 (R u4 Z999 4) 20),(R Z4516 u36 36),(R u20 (R u4 Z999 4) 20),(R u20 (R u4 Z999 4) 20)⟩,⟨(R (R Z1734 u2 2) u36 36),(R Z5541 u127 127),(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨(R u113 Z2517 113),Z6987,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1179,Z4694,Z1179,Z1179⟩,⟨Z1969,(R Z5751 u127 127),Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z7371,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3467⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3803,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1391,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1391,Z1391⟩,⟨Z2224,Z6072,Z2224,Z2224⟩,⟨Z2869,Z7701,Z2869,Z2869⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4046 u8 8) u72 72) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5258 u36 36),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6496,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3021⟩,⟨⟨(R u93 Z1082 93),(R Z4579 u36 36),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,(R Z5600 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2553 113),Z7096,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3202⟩,⟨⟨Z1203,Z4724,Z1203,Z1203⟩,⟨Z2003,(R Z5774 u36 36),Z2003,Z2003⟩,⟨Z2758,Z7509,Z2758,Z2758⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1255 29),(R (R Z4800 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R Z5801 u127 127),Z2083,Z2083⟩,⟨Z2783,Z7550,Z2783,Z2783⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R u20 Z1415 20),(R (R Z4872 u8 8) u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u12 Z2261 12),Z6192,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2933 113),Z7804,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z926,(R Z4332 u36 36),Z926,Z926⟩,⟨(R u29 Z1568 29),(R Z5311 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,Z3055⟩,⟨⟨Z1131,(R Z4633 u103 103),Z1131,Z1131⟩,⟨(R Z1867 u68 68),(R Z5713 u36 36),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2612 113),Z7227,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1336,(R (R Z4821 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2159,Z5848,Z2159,Z2159⟩,⟨Z2817,Z7606,Z2817,Z2817⟩⟩,⟨⟨Z550,(R (R Z4006 u8 8) u72 72),Z550,Z550⟩,⟨Z1446,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1446,Z1446⟩,⟨(R u45 Z2297 45),Z6280,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2975⟩,⟨⟨(R Z985 u84 84),Z4454,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1654 u128 128),Z5512,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2505 49),Z6664,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3080⟩,⟨⟨Z1154,Z4668,Z1154,Z1154⟩,⟨Z1941,(R Z5737 u127 127),Z1941,Z1941⟩,⟨Z2671,Z7330,Z2671,Z2671⟩,Z3333⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3756,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1362,(R (R Z4838 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2192,(R Z5870 u127 127),Z2192,Z2192⟩,⟨(R u64 Z2848 64),Z7662,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 (R u4 Z580 4) 12),(R (R Z4030 u8 8) u72 72),(R u12 (R u4 Z580 4) 12),(R u12 (R u4 Z580 4) 12)⟩,⟨(R u93 Z1489 93),Z5213,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6440,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z2996⟩,⟨⟨(R u20 (R u4 Z1003 4) 20),Z4531,(R u20 (R u4 Z1003 4) 20),(R u20 (R u4 Z1003 4) 20)⟩,⟨Z1750,(R (R Z5550 u36 36) u127 127),Z1750,Z1750⟩,⟨Z2522,Z7029,Z2522,Z2522⟩,Z3105⟩,⟨⟨Z1183,Z4704,Z1183,Z1183⟩,⟨Z1974,(R Z5757 u36 36),Z1974,Z1974⟩,⟨Z2734,Z7489,Z2734,Z2734⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u8 8),Z3821,(R (R Z322 u3 3) u8 8),(R (R Z322 u3 3) u8 8)⟩,⟨Z1395,(R (R Z4855 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2233,Z6088,Z2233,Z2233⟩,⟨Z2876,Z7708,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z755 80),Z4198,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1530 93),Z5266,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6512,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3025⟩,⟨⟨Z1096,(R Z4589 u103 103),Z1096,Z1096⟩,⟨(R Z1813 u103 103),Z5606,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z7112,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1210,(R Z4730 u127 127),Z1210,Z1210⟩,⟨Z2038,(R Z5780 u36 36),Z2038,Z2038⟩,⟨Z2764,Z7514,Z2764,Z2764⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1287 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z5815 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z7569,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z502 78),Z3884,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2271,Z6208,Z2271,Z2271⟩,⟨Z2946,Z7825,Z2946,Z2946⟩⟩,⟨⟨(R Z932 u84 84),Z4370,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),Z5460,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2470 80),Z6608,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3061⟩,⟨⟨Z1135,(R Z4642 u103 103),Z1135,Z1135⟩,⟨(R u45 Z1873 45),Z5718,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z7241,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1344,Z1344⟩,⟨Z2176,Z5857,Z2176,Z2176⟩,⟨(R Z2836 u103 103),Z7634,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z556,(R (R (R Z4012 u8 8) u36 36) u72 72),Z556,Z556⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4892 u8 8) u72 72),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2308 45),Z6356,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z2983⟩,⟨⟨(R u20 Z991 20),(R Z4466 u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3087⟩,⟨⟨Z1167,Z4677,Z1167,Z1167⟩,⟨Z1949,Z5743,Z1949,Z1949⟩,⟨(R Z2678 u84 84),Z7344,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z3764,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨Z1380,(R (R Z4843 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2203,Z6032,Z2203,Z2203⟩,⟨Z2852,Z7674,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4035 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5225 u36 36),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z6460,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3000⟩,⟨⟨(R u20 Z1007 20),Z4544,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1760,(R Z5583 u127 127),Z1760,Z1760⟩,⟨(R u49 Z2527 49),Z7057,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1195,Z4711,Z1195,Z1195⟩,⟨Z1983,(R (R Z5764 u36 36) u103 103),Z1983,Z1983⟩,⟨Z2744,Z7501,Z2744,Z2744⟩,Z3536⟩⟩,⟨⟨⟨Z343,Z3843,Z343,Z343⟩,⟨Z1402,(R (R (R (R Z4860 u8 8) u36 36) u72 72) u103 103),Z1402,Z1402⟩,⟨Z2238,Z6128,Z2238,Z2238⟩,⟨Z2885,Z7719,Z2885,Z2885⟩⟩,⟨⟨(R u80 Z813 80),Z4234,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5275 u36 36),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2384 45),Z6528,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3034⟩,⟨⟨Z1114,Z4599,Z1114,Z1114⟩,⟨Z1845,Z5618,Z1845,Z1845⟩,⟨(R u49 Z2576 49),Z7122,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3229⟩,⟨⟨(R u20 Z1219 20),(R (R Z4773 u8 8) u72 72),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5784 u36 36),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2771,Z7518,Z2771,Z2771⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1304,(R (R Z4809 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2133,(R Z5832 u103 103),Z2133,Z2133⟩,⟨Z2796,Z7574,Z2796,Z2796⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z3983 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2279,Z6224,Z2279,Z2279⟩,⟨Z2962,Z7844,Z2962,Z2962⟩⟩,⟨⟨(R u20 Z941 20),Z4410,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1606,Z5474,Z1606,Z1606⟩,⟨(R Z2482 u128 128),Z6624,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u64 Z3065 64)⟩,⟨⟨Z1140,(R (R Z4648 u103 103) u127 127),Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R Z5724 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u20 Z2646 20),Z7308,(R u20 Z2646 20),(R u20 Z2646 20)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3726,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1348,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1348,Z1348⟩,⟨Z2182,(R Z5862 u127 127),Z2182,Z2182⟩,⟨Z2840,Z7638,Z2840,Z2840⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6408,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2987⟩,⟨⟨(R u20 (R u4 Z995 4) 20),Z4498,(R u20 (R u4 Z995 4) 20),(R u20 (R u4 Z995 4) 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5535,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6947,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3094⟩,⟨⟨Z1174,Z4684,Z1174,Z1174⟩,⟨Z1962,Z5747,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z7351,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3793,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1385,(R (R Z4847 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2212,Z6056,Z2212,Z2212⟩,⟨(R u64 Z2857 64),Z7697,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4040 u8 8) u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1502 29),Z5247,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6476,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3009⟩,⟨⟨(R u29 Z1044 29),(R Z4553 u36 36),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z7084,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u64 Z3169 64)⟩,⟨⟨Z1199,(R Z4719 u127 127),Z1199,Z1199⟩,⟨Z1996,(R Z5769 u36 36),Z1996,Z1996⟩,⟨Z2754,Z7505,Z2754,Z2754⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z3852,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1407,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1407,Z1407⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨(R Z2890 u128 128),Z7749,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4243,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5291 u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6548,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3047 u127 127)⟩,⟨⟨Z1119,Z4610,Z1119,Z1119⟩,⟨Z1850,(R Z5649 u127 127),Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z7161,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R u64 Z3267 64)⟩,⟨⟨Z1242,(R (R Z4777 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2068,(R (R Z5788 u36 36) u127 127),Z2068,Z2068⟩,⟨Z2775,Z7531,Z2775,Z2775⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4782 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5796,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2780,Z7543,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R (R Z4869 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u12 Z2252 12),Z6172,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2921 113),Z7798,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5308,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6572,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3052⟩,⟨⟨Z1125,(R Z4620 u127 127),Z1125,Z1125⟩,⟨Z1861,Z5676,Z1861,Z1861⟩,⟨(R u113 Z2603 113),Z7181,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1331,(R (R Z4817 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2156,Z5840,Z2156,Z2156⟩,⟨Z2807,Z7582,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4000 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R (R Z4885 u8 8) u72 72),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R Z2291 u76 76),Z6268,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z2970⟩,⟨⟨Z982,Z4435,Z982,Z982⟩,⟨(R u80 Z1640 80),(R Z5507 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2494 49),Z6648,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u64 Z3071 64)⟩,⟨⟨Z1146,Z4662,Z1146,Z1146⟩,⟨Z1936,(R (R Z5731 u103 103) u127 127),Z1936,Z1936⟩,⟨Z2665,Z7318,Z2665,Z2665⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3738,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R (R Z4835 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2187,(R Z5867 u127 127),Z2187,Z2187⟩,⟨(R u64 Z2845 64),Z7654,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 (R u4 Z573 4) 12),(R (R Z4024 u8 8) u72 72),(R u12 (R u4 Z573 4) 12),(R u12 (R u4 Z573 4) 12)⟩,⟨(R u93 Z1485 93),(R (R Z4901 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6428,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2993⟩,⟨⟨(R u20 Z1000 20),Z4519,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1735 u2 2) u36 36),(R Z5544 u36 36),(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨(R u113 Z2518 113),Z6994,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3102⟩,⟨⟨Z1180,Z4696,Z1180,Z1180⟩,⟨Z1971,(R Z5752 u127 127),Z1971,Z1971⟩,⟨(R u113 Z2720 113),Z7375,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3498⟩⟩,⟨⟨⟨Z300,Z3811,Z300,Z300⟩,⟨Z1392,(R (R Z4852 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2225,Z6076,Z2225,Z2225⟩,⟨Z2870,Z7703,Z2870,Z2870⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4047 u8 8) u72 72) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),Z5259,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6500,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3022⟩,⟨⟨(R u93 Z1083 93),(R Z4580 u36 36),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z5603,Z1800,Z1800⟩,⟨(R u113 Z2554 113),Z7100,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1205,(R Z4726 u127 127),Z1205,Z1205⟩,⟨Z2030,(R Z5777 u36 36),Z2030,Z2030⟩,⟨Z2760,Z7510,Z2760,Z2760⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1261 29),(R (R Z4801 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),Z5811,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z7553,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z475 12),Z3874,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1416 12),(R (R Z4873 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2263 u36 36),Z6196,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u113 Z2934 113),Z7808,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z927,Z4350,Z927,Z927⟩,⟨(R u29 Z1569 29),(R Z5312 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2452 64),Z6592,(R u64 Z2452 64),(R u64 Z2452 64)⟩,(R u64 Z3057 64)⟩,⟨⟨Z1132,(R Z4634 u103 103),Z1132,Z1132⟩,⟨(R Z1868 u68 68),(R Z5715 u36 36),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2613 113),Z7231,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1337,(R (R Z4822 u8 8) u72 72),Z1337,Z1337⟩,⟨Z2160,(R Z5849 u127 127),Z2160,Z2160⟩,⟨Z2820,Z7618,Z2820,Z2820⟩⟩,⟨⟨Z551,(R (R Z4007 u8 8) u72 72),Z551,Z551⟩,⟨Z1452,(R (R Z4889 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u45 Z2298 45),Z6284,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2976⟩,⟨⟨(R Z986 u84 84),Z4455,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5517,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3081⟩,⟨⟨Z1155,(R Z4670 u127 127),Z1155,Z1155⟩,⟨Z1943,Z5739,Z1943,Z1943⟩,⟨Z2675,Z7332,Z2675,Z2675⟩,Z3335⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,⟨Z1368,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1368,Z1368⟩,⟨Z2197,(R Z5871 u127 127),Z2197,Z2197⟩,⟨(R u64 Z2849 64),Z7663,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4031 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1490 93),Z5220,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6444,Z2329,Z2329⟩,Z2997⟩,⟨⟨(R u20 Z1004 20),Z4539,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1751,(R Z5562 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2523 49),Z7041,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1184,(R Z4706 u127 127),Z1184,Z1184⟩,⟨Z1975,(R Z5759 u36 36),Z1975,Z1975⟩,⟨Z2737,Z7490,Z2737,Z2737⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),Z3823,(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,⟨Z1396,(R (R Z4856 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨Z2878,Z7714,Z2878,Z2878⟩⟩,⟨⟨(R Z776 u77 77),Z4202,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1531 93),(R Z5267 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6516,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3028⟩,⟨⟨Z1107,(R Z4592 u103 103),Z1107,Z1107⟩,⟨(R Z1814 u103 103),(R Z5607 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z7119,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3209⟩,⟨⟨(R u20 Z1212 20),(R Z4732 u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2044,(R Z5781 u36 36),Z2044,Z2044⟩,⟨Z2768,Z7515,Z2768,Z2768⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1292 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5820 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2790,Z7570,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z503 78),Z3885,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u12 Z1423 12),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2273,Z6212,Z2273,Z2273⟩,⟨Z2947,Z7833,Z2947,Z2947⟩⟩,⟨⟨(R Z933 u84 84),Z4374,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5463 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2474 80),Z6612,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3062⟩,⟨⟨Z1136,(R Z4644 u103 103),Z1136,Z1136⟩,⟨(R u109 Z1905 109),Z5721,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z7265,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1345,(R (R Z4826 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2177,Z5858,Z2177,Z2177⟩,⟨(R (R Z2837 u103 103) u127 127),Z7635,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4014 u8 8) u72 72),Z557,Z557⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z4893 u8 8) u72 72) u127 127),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2312 45),Z6372,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2984⟩,⟨⟨(R u20 (R u4 Z992 4) 20),(R Z4474 u36 36),(R u20 (R u4 Z992 4) 20),(R u20 (R u4 Z992 4) 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5522 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3088⟩,⟨⟨Z1169,Z4679,Z1169,Z1169⟩,⟨Z1956,Z5744,Z1956,Z1956⟩,⟨(R Z2679 u84 84),Z7345,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3385⟩⟩,⟨⟨⟨(R u78 Z281 78),Z3765,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1381,(R (R Z4844 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2205,Z6036,Z2205,Z2205⟩,⟨Z2853,Z7680,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4036 u8 8) u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1497 93),Z5238,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z6464,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3002⟩,⟨⟨(R u20 (R u4 Z1008 4) 20),Z4548,(R u20 (R u4 Z1008 4) 20),(R u20 (R u4 Z1008 4) 20)⟩,⟨Z1761,Z5584,Z1761,Z1761⟩,⟨(R u49 Z2528 49),Z7061,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1196,Z4712,Z1196,Z1196⟩,⟨Z1984,(R (R Z5765 u36 36) u103 103),Z1984,Z1984⟩,⟨Z2748,Z7502,Z2748,Z2748⟩,Z3540⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3847,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1404,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1404,Z1404⟩,⟨Z2239,Z6132,Z2239,Z2239⟩,⟨(R Z2887 u128 128),Z7725,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4238,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1535 93),Z5278,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z6536,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3035⟩,⟨⟨Z1116,Z4600,Z1116,Z1116⟩,⟨Z1846,Z5621,Z1846,Z1846⟩,⟨(R u49 Z2577 49),Z7124,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3237⟩,⟨⟨Z1229,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1229,Z1229⟩,⟨(R (R Z2055 u8 8) u36 36),(R (R Z5785 u36 36) u127 127),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2772,Z7519,Z2772,Z2772⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R (R Z4810 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2136,(R Z5833 u103 103),Z2136,Z2136⟩,⟨Z2797,Z7576,Z2797,Z2797⟩⟩,⟨⟨Z512,(R (R Z3990 u8 8) u72 72),Z512,Z512⟩,⟨(R u20 Z1428 20),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2280,Z6228,Z2280,Z2280⟩,⟨Z2965,Z7846,Z2965,Z2965⟩⟩,⟨⟨(R Z962 u3 3),Z4414,(R Z962 u3 3),(R Z962 u3 3)⟩,⟨(R u64 Z1624 64),(R Z5486 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2490 49),Z6632,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3066⟩,⟨⟨Z1142,Z4651,Z1142,Z1142⟩,⟨Z1924,(R Z5725 u103 103),Z1924,Z1924⟩,⟨(R Z2649 u36 36),Z7309,(R Z2649 u36 36),(R Z2649 u36 36)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z194,Z3729,Z194,Z194⟩,⟨Z1349,(R (R Z4831 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2183,Z5863,Z2183,Z2183⟩,⟨Z2841,Z7639,Z2841,Z2841⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),(R (R (R Z4897 u8 8) u72 72) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6412,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2988⟩,⟨⟨(R u20 Z996 20),Z4502,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6948,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3098⟩,⟨⟨Z1175,Z4686,Z1175,Z1175⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,⟨Z2705,Z7362,Z2705,Z2705⟩,Z3463⟩⟩,⟨⟨⟨(R u78 Z291 78),Z3794,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1388,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1388,Z1388⟩,⟨Z2215,Z6060,Z2215,Z2215⟩,⟨(R u64 Z2858 64),Z7698,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4042 u8 8) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1504 29),Z5249,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z6480,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3011⟩,⟨⟨(R u93 Z1070 93),(R Z4556 u36 36),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5589,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u113 Z2550 113),Z7087,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3176⟩,⟨⟨Z1200,(R Z4720 u127 127),Z1200,Z1200⟩,⟨Z1998,(R Z5770 u36 36),Z1998,Z1998⟩,⟨Z2755,Z7506,Z2755,Z2755⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u103 103),Z3854,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1408,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1408,Z1408⟩,⟨Z2243,Z6152,Z2243,Z2243⟩,⟨(R Z2891 u128 128),Z7761,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4246,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5294,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2396 45),Z6552,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R Z3048 u127 127)⟩,⟨⟨Z1120,Z4611,Z1120,Z1120⟩,⟨Z1852,(R Z5651 u127 127),Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z7165,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R u64 Z3268 64)⟩,⟨⟨(R (R Z1248 u72 72) u84 84),(R (R Z4778 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2070,(R Z5792 u103 103),Z2070,Z2070⟩,⟨Z2776,Z7539,Z2776,Z2776⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z4783 u8 8) u72 72) u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5798,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2781,Z7544,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R (R Z4870 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u12 Z2255 12),Z6184,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2927 113),Z7801,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5309 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6580,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u64 Z3053 64)⟩,⟨⟨Z1127,(R Z4625 u103 103),Z1127,Z1127⟩,⟨Z1865,(R Z5697 u127 127),Z1865,Z1865⟩,⟨(R u113 Z2604 113),Z7203,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1333,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1333,Z1333⟩,⟨Z2157,(R Z5842 u127 127),Z2157,Z2157⟩,⟨Z2809,Z7583,Z2809,Z2809⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4002 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1440,(R (R Z4886 u8 8) u72 72),Z1440,Z1440⟩,⟨(R Z2292 u76 76),Z6272,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z2972⟩,⟨⟨(R Z983 u84 84),Z4442,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1643,Z5510,Z1643,Z1643⟩,⟨(R u49 Z2496 49),Z6656,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3072⟩,⟨⟨Z1147,Z4664,Z1147,Z1147⟩,⟨Z1937,Z5734,Z1937,Z1937⟩,⟨Z2666,Z7320,Z2666,Z2666⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3739,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,(R (R Z4836 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2188,(R Z5868 u127 127),Z2188,Z2188⟩,⟨Z2846,Z7660,Z2846,Z2846⟩⟩,⟨⟨(R u12 (R u4 Z574 4) 12),(R (R Z4027 u8 8) u72 72),(R u12 (R u4 Z574 4) 12),(R u12 (R u4 Z574 4) 12)⟩,⟨(R u93 Z1486 93),(R (R (R Z4902 u8 8) u72 72) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6432,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z2994⟩,⟨⟨(R u20 (R u4 Z1001 4) 20),(R Z4521 u103 103),(R u20 (R u4 Z1001 4) 20),(R u20 (R u4 Z1001 4) 20)⟩,⟨(R (R Z1736 u2 2) u36 36),(R Z5547 u36 36),(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,⟨(R u113 Z2519 113),Z7009,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1181,Z4698,Z1181,Z1181⟩,⟨Z1972,(R (R Z5753 u36 36) u103 103),Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z7384,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3500⟩⟩,⟨⟨⟨Z314,Z3813,Z314,Z314⟩,⟨Z1393,(R (R Z4853 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨Z2872,Z7705,Z2872,Z2872⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4048 u8 8) u72 72) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),Z5264,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6504,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3023⟩,⟨⟨Z1091,(R Z4584 u36 36),Z1091,Z1091⟩,⟨Z1801,Z5604,Z1801,Z1801⟩,⟨(R u113 Z2555 113),Z7101,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u20 Z1206 20),(R Z4727 u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2032,(R (R Z5778 u36 36) u127 127),Z2032,Z2032⟩,⟨Z2762,Z7512,Z2762,Z2762⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1281 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5812,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z7559,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z491 78),Z3875,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1417,(R (R Z4874 u8 8) u72 72),Z1417,Z1417⟩,⟨Z2269,Z6200,Z2269,Z2269⟩,⟨(R u113 Z2939 113),Z7810,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z930 u84 84),Z4358,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),Z6596,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u64 Z3058 64)⟩,⟨⟨Z1133,(R Z4636 u103 103),Z1133,Z1133⟩,⟨(R Z1869 u68 68),(R (R Z5716 u36 36) u127 127),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2614 113),Z7239,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1341,(R (R Z4823 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2162,(R Z5851 u127 127),Z2162,Z2162⟩,⟨(R (R Z2834 u103 103) u127 127),Z7625,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z554,(R (R (R Z4010 u8 8) u36 36) u72 72),Z554,Z554⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4890 u8 8) u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z6288,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2978⟩,⟨⟨Z988,Z4458,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5519,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6676,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3082⟩,⟨⟨Z1158,(R Z4671 u127 127),Z1158,Z1158⟩,⟨Z1945,Z5741,Z1945,Z1945⟩,⟨(R Z2676 u84 84),Z7336,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u8 8) u14 14),Z3759,(R (R (R Z268 u2 2) u8 8) u14 14),(R (R (R Z268 u2 2) u8 8) u14 14)⟩,⟨Z1369,(R (R Z4840 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2198,(R Z5872 u127 127),Z2198,Z2198⟩,⟨Z2850,Z7669,Z2850,Z2850⟩⟩,⟨⟨(R u12 (R u4 Z585 4) 12),(R (R Z4032 u8 8) u72 72),(R u12 (R u4 Z585 4) 12),(R u12 (R u4 Z585 4) 12)⟩,⟨(R u93 Z1492 93),(R Z5221 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6452,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z2998⟩,⟨⟨(R u20 (R u4 Z1005 4) 20),Z4540,(R u20 (R u4 Z1005 4) 20),(R u20 (R u4 Z1005 4) 20)⟩,⟨Z1752,(R Z5571 u127 127),Z1752,Z1752⟩,⟨(R u49 Z2524 49),Z7042,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1187,(R Z4708 u127 127),Z1187,Z1187⟩,⟨Z1976,(R (R Z5760 u36 36) u127 127),Z1976,Z1976⟩,⟨Z2742,Z7493,Z2742,Z2742⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z325 u3 3) u8 8),Z3824,(R (R Z325 u3 3) u8 8),(R (R Z325 u3 3) u8 8)⟩,⟨Z1400,(R (R Z4857 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2236,Z6096,Z2236,Z2236⟩,⟨Z2879,Z7716,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4206,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5270 u36 36),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,Z3029⟩,⟨⟨Z1108,Z4593,Z1108,Z1108⟩,⟨Z1815,(R Z5612 u36 36),Z1815,Z1815⟩,⟨Z2574,Z7120,Z2574,Z2574⟩,(R u64 Z3216 64)⟩,⟨⟨(R u20 Z1214 20),(R (R Z4771 u8 8) u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2051 u36 36),(R (R Z5782 u36 36) u127 127),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2769,Z7516,Z2769,Z2769⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1293 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z5822 u103 103) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2791,Z7571,Z2791,Z2791⟩⟩,⟨⟨(R u78 Z504 78),Z3886,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u20 Z1424 20),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2274,Z6216,Z2274,Z2274⟩,⟨Z2958,Z7835,Z2958,Z2958⟩⟩,⟨⟨Z934,Z4396,Z934,Z934⟩,⟨(R u93 Z1591 93),(R Z5468 u36 36),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2476 80),Z6616,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u64 Z3063 64)⟩,⟨⟨Z1137,(R (R Z4646 u103 103) u127 127),Z1137,Z1137⟩,⟨(R u109 Z1906 109),Z5722,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z7285,Z2626,Z2626⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1346,(R (R Z4827 u8 8) u72 72),Z1346,Z1346⟩,⟨Z2178,(R Z5859 u127 127),Z2178,Z2178⟩,⟨(R (R Z2838 u103 103) u127 127),Z7636,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4015 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4894 u8 8) u72 72),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2313 109),Z6380,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2985⟩,⟨⟨(R u20 Z993 20),Z4490,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5532 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6696,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3092⟩,⟨⟨Z1170,Z4682,Z1170,Z1170⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R Z2680 u84 84),Z7346,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3434⟩⟩,⟨⟨⟨(R u78 Z282 78),Z3767,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1383,(R (R Z4845 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2209,Z6040,Z2209,Z2209⟩,⟨(R u64 Z2854 64),Z7683,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4038 u8 8) u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5243,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2335 45),Z6468,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3005⟩,⟨⟨(R u20 (R u4 Z1009 4) 20),(R Z4551 u127 127),(R u20 (R u4 Z1009 4) 20),(R u20 (R u4 Z1009 4) 20)⟩,⟨Z1762,(R Z5585 u127 127),Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z7082,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1197,Z4714,Z1197,Z1197⟩,⟨Z1987,(R (R Z5766 u36 36) u103 103),Z1987,Z1987⟩,⟨Z2749,Z7503,Z2749,Z2749⟩,Z3542⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3848,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1405,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1405,Z1405⟩,⟨Z2240,Z6136,Z2240,Z2240⟩,⟨(R Z2888 u128 128),Z7728,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4239,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5281,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2386 45),Z6540,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3045⟩,⟨⟨Z1117,Z4607,Z1117,Z1117⟩,⟨Z1847,(R Z5630 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z7145,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R u64 Z3265 64)⟩,⟨⟨Z1231,(R (R Z4775 u8 8) u72 72),Z1231,Z1231⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z5786 u36 36),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2773,Z7520,Z2773,Z2773⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3682,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1328,(R (R Z4811 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2150,(R (R Z5834 u103 103) u127 127),Z2150,Z2150⟩,⟨Z2801,Z7579,Z2801,Z2801⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z3994 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1429 12),(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2282,Z6252,Z2282,Z2282⟩,Z2967⟩,⟨⟨Z979,Z4422,Z979,Z979⟩,⟨(R Z1627 u16 16),(R (R Z5487 u103 103) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2491 49),Z6636,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3067⟩,⟨⟨Z1143,Z4652,Z1143,Z1143⟩,⟨Z1925,(R Z5728 u103 103),Z1925,Z1925⟩,⟨Z2659,Z7312,Z2659,Z2659⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R (R Z4832 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2184,Z5864,Z2184,Z2184⟩,⟨(R u64 Z2842 64),Z7640,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1479 29),(R (R Z4898 u8 8) u72 72),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2318 109),Z6416,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2989⟩,⟨⟨(R u20 (R u4 Z997 4) 20),Z4506,(R u20 (R u4 Z997 4) 20),(R u20 (R u4 Z997 4) 20)⟩,⟨Z1729,Z5539,Z1729,Z1729⟩,⟨(R u113 Z2515 113),Z6951,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1177,Z4687,Z1177,Z1177⟩,⟨Z1966,(R Z5749 u127 127),Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z7363,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3464⟩⟩,⟨⟨⟨Z292,Z3795,Z292,Z292⟩,⟨Z1389,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1389,Z1389⟩,⟨Z2219,Z6064,Z2219,Z2219⟩,⟨Z2859,Z7699,Z2859,Z2859⟩⟩,⟨⟨Z724,(R (R Z4043 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1505 29),Z5256,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z6484,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3018⟩,⟨⟨(R u93 Z1076 93),(R (R Z4560 u36 36) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5595,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u113 Z2551 113),Z7089,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3183⟩,⟨⟨Z1201,Z4722,Z1201,Z1201⟩,⟨Z1999,(R Z5772 u36 36),Z1999,Z1999⟩,⟨Z2756,Z7507,Z2756,Z2756⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3855,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1409,Z1409⟩,⟨Z2245,Z6156,Z2245,Z2245⟩,⟨(R Z2892 u128 128),Z7769,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4247,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5297 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z6556,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3049⟩,⟨⟨Z1121,Z4612,Z1121,Z1121⟩,⟨Z1855,Z5660,Z1855,Z1855⟩,⟨(R u49 Z2590 49),Z7176,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R u64 Z3269 64)⟩,⟨⟨(R Z1249 u84 84),(R (R Z4779 u8 8) u72 72),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2073,(R Z5793 u103 103),Z2073,Z2073⟩,⟨Z2777,Z7540,Z2777,Z2777⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,(R (R Z4799 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2082 u72 72),Z5800,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2782,Z7548,Z2782,Z2782⟩⟩,⟨⟨(R Z455 u77 77),Z3866,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1414,(R (R Z4871 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u12 Z2258 12),Z6188,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u113 Z2928 113),Z7803,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u20 Z894 20),Z4322,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1567 29),Z5310,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6584,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3054⟩,⟨⟨Z1128,(R Z4627 u103 103),Z1128,Z1128⟩,⟨(R Z1866 u68 68),Z5703,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2605 113),Z7207,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1335,(R (R Z4820 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2158,Z5847,Z2158,Z2158⟩,⟨Z2810,Z7584,Z2810,Z2810⟩⟩,⟨⟨Z531,(R (R Z4004 u8 8) u72 72),Z531,Z531⟩,⟨Z1443,(R (R Z4887 u8 8) u72 72),Z1443,Z1443⟩,⟨(R Z2294 u76 76),Z6276,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2973⟩,⟨⟨(R Z984 u84 84),Z4450,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u80 Z1649 80),(R Z5511 u36 36),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2499 49),Z6660,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3076⟩,⟨⟨Z1148,Z4666,Z1148,Z1148⟩,⟨Z1940,Z5736,Z1940,Z1940⟩,⟨Z2668,Z7321,Z2668,Z2668⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1360,Z1360⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨Z2847,Z7661,Z2847,Z2847⟩⟩,⟨⟨(R u12 (R u4 Z579 4) 12),(R (R Z4028 u8 8) u72 72),(R u12 (R u4 Z579 4) 12),(R u12 (R u4 Z579 4) 12)⟩,⟨(R u93 Z1488 93),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6436,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z2995⟩,⟨⟨(R u20 Z1002 20),Z4527,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1749,(R Z5549 u36 36),Z1749,Z1749⟩,⟨(R u113 Z2521 113),Z7017,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1182,Z4702,Z1182,Z1182⟩,⟨Z1973,(R Z5754 u36 36),Z1973,Z1973⟩,⟨Z2731,Z7390,Z2731,Z2731⟩,Z3505⟩⟩,⟨⟨⟨Z320,Z3818,Z320,Z320⟩,⟨Z1394,(R (R Z4854 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2231,Z6084,Z2231,Z2231⟩,⟨Z2873,Z7706,Z2873,Z2873⟩⟩,⟨⟨Z750,Z4194,Z750,Z750⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5265,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2363 109),Z6508,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3024⟩,⟨⟨Z1095,(R (R Z4588 u36 36) u127 127),Z1095,Z1095⟩,⟨(R Z1812 u103 103),Z5605,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z7107,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u20 Z1208 20),(R Z4728 u127 127),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2033,(R Z5779 u36 36),Z2033,Z2033⟩,⟨Z2763,Z7513,Z2763,Z2763⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z5813 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2786,Z7567,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z492 78),Z3881,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u12 Z1419 12),(R (R (R Z4875 u8 8) u72 72) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2270,Z6204,Z2270,Z2270⟩,⟨Z2942,Z7819,Z2942,Z2942⟩⟩,⟨⟨(R Z931 u84 84),Z4362,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5456 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2468 80),Z6604,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3060⟩,⟨⟨Z1134,(R Z4640 u103 103),Z1134,Z1134⟩,⟨(R Z1870 u68 68),(R Z5717 u103 103),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2615 113),Z7240,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,(R (R Z4824 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2165,(R Z5852 u127 127),Z2165,Z2165⟩,⟨(R Z2835 u127 127),Z7633,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z555,(R (R (R Z4011 u8 8) u36 36) u72 72),Z555,Z555⟩,⟨(R Z1462 u76 76),(R (R Z4891 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2306 45),Z6352,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2979⟩,⟨⟨(R u20 Z990 20),Z4462,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5520 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6680,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3086⟩,⟨⟨Z1161,(R Z4672 u127 127),Z1161,Z1161⟩,⟨Z1948,(R Z5742 u127 127),Z1948,Z1948⟩,⟨(R Z2677 u84 84),Z7341,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3373⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u14 14),Z3763,(R (R (R Z269 u2 2) u8 8) u14 14),(R (R (R Z269 u2 2) u8 8) u14 14)⟩,⟨Z1370,(R (R Z4842 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2199,Z5922,Z2199,Z2199⟩,⟨(R u64 Z2851 64),Z7673,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4034 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6456,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z2999⟩,⟨⟨(R u20 (R u4 Z1006 4) 20),Z4543,(R u20 (R u4 Z1006 4) 20),(R u20 (R u4 Z1006 4) 20)⟩,⟨Z1759,Z5581,Z1759,Z1759⟩,⟨(R u49 Z2525 49),Z7056,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z1193,Z4710,Z1193,Z1193⟩,⟨Z1978,(R (R Z5761 u36 36) u103 103),Z1978,Z1978⟩,⟨Z2743,Z7495,Z2743,Z2743⟩,Z3534⟩⟩,⟨⟨⟨Z340,Z3830,Z340,Z340⟩,⟨Z1401,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1401,Z1401⟩,⟨Z2237,Z6120,Z2237,Z2237⟩,⟨Z2882,Z7718,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4211,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1533 93),(R Z5273 u36 36),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3033⟩,⟨⟨Z1111,Z4595,Z1111,Z1111⟩,⟨(R Z1817 u103 103),(R (R Z5616 u36 36) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z7121,Z2575,Z2575⟩,Z3228⟩,⟨⟨Z1216,(R (R Z4772 u8 8) u72 72),Z1216,Z1216⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z5783 u36 36),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2770,Z7517,Z2770,Z2770⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1299 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R Z5824 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2795,Z7572,Z2795,Z2795⟩⟩,⟨⟨Z505,(R (R Z3982 u8 8) u72 72),Z505,Z505⟩,⟨(R u12 Z1425 12),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2276,Z6220,Z2276,Z2276⟩,⟨Z2959,Z7838,Z2959,Z2959⟩⟩,⟨⟨Z936,Z4402,Z936,Z936⟩,⟨(R u93 Z1593 93),(R (R Z5472 u36 36) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2479 80),Z6620,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u64 Z3064 64)⟩,⟨⟨Z1138,(R (R Z4647 u103 103) u127 127),Z1138,Z1138⟩,⟨(R u109 Z1917 109),Z5723,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,Z7307,Z2628,Z2628⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,(R (R Z4829 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2180,(R Z5861 u127 127),Z2180,Z2180⟩,⟨(R (R Z2839 u103 103) u127 127),Z7637,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4016 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z4895 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6404,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2986⟩,⟨⟨(R u20 Z994 20),Z4494,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5533,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6704,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3093⟩,⟨⟨Z1172,Z4683,Z1172,Z1172⟩,⟨Z1960,(R Z5746 u127 127),Z1960,Z1960⟩,⟨Z2681,Z7350,Z2681,Z2681⟩,Z3460⟩⟩,⟨⟨⟨Z283,Z3773,Z283,Z283⟩,⟨Z1384,(R (R Z4846 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨Z2856,Z7695,Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4039 u8 8) u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1501 29),(R Z5246 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6472,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3006⟩,⟨⟨Z1042,(R Z4552 u127 127),Z1042,Z1042⟩,⟨Z1763,(R Z5586 u127 127),Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z7083,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3158⟩,⟨⟨Z1198,Z4716,Z1198,Z1198⟩,⟨Z1990,(R (R (R Z5767 u36 36) u103 103) u127 127),Z1990,Z1990⟩,⟨Z2750,Z7504,Z2750,Z2750⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3850,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1406,Z1406⟩,⟨Z2241,Z6140,Z2241,Z2241⟩,⟨Z2889,Z7741,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4242,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R Z5284 u127 127),Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6544,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3046 u127 127)⟩,⟨⟨Z1118,Z4608,Z1118,Z1118⟩,⟨Z1849,(R (R Z5631 u103 103) u127 127),Z1849,Z1849⟩,⟨(R u49 Z2586 49),Z7152,(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R u64 Z3266 64)⟩,⟨⟨Z1236,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1236,Z1236⟩,⟨Z2067,(R (R Z5787 u36 36) u127 127),Z2067,Z2067⟩,⟨Z2774,Z7523,Z2774,Z2774⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3684,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1329,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1329,Z1329⟩,⟨Z2151,(R (R Z5836 u103 103) u127 127),Z2151,Z2151⟩,⟨Z2802,Z7580,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z3996 u8 8) u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z4883 u8 8) u72 72),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2285,Z6256,Z2285,Z2285⟩,Z2968⟩,⟨⟨Z980,(R Z4432 u36 36),Z980,Z980⟩,⟨Z1637,Z5503,Z1637,Z1637⟩,⟨(R u49 Z2492 49),Z6640,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 Z3069 64)⟩,⟨⟨Z1144,Z4654,Z1144,Z1144⟩,⟨Z1928,(R Z5729 u103 103),Z1928,Z1928⟩,⟨Z2660,Z7313,Z2660,Z2660⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R (R Z4833 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2185,(R Z5865 u127 127),Z2185,Z2185⟩,⟨Z2843,Z7641,Z2843,Z2843⟩⟩,⟨⟨Z564,(R (R Z4022 u8 8) u72 72),Z564,Z564⟩,⟨(R u29 Z1483 29),(R (R Z4899 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6420,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2990⟩,⟨⟨(R u20 Z998 20),(R Z4510 u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1733 u36 36),Z5540,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2516 113),Z6971,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1178,(R Z4691 u127 127),Z1178,Z1178⟩,⟨Z1967,Z5750,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z7370,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u78 Z293 78),Z3799,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1390,(R (R Z4850 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2223,Z6068,Z2223,Z2223⟩,⟨Z2867,Z7700,Z2867,Z2867⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4044 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5257 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6488,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3020⟩,⟨⟨(R u93 Z1077 93),(R Z4576 u36 36),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1789 u3 3) u36 36),Z5599,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u113 Z2552 113),Z7095,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3201⟩,⟨⟨(R u20 Z1202 20),Z4723,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2001,(R (R Z5773 u36 36) u127 127),Z2001,Z2001⟩,⟨Z2757,Z7508,Z2757,Z2757⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z440 65),Z3856,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R (R (R Z4867 u8 8) u36 36) u72 72) u127 127),Z1410,Z1410⟩,⟨(R u12 Z2246 12),Z6160,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2893,Z7774,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4250 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5302 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z6560,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3050 u127 127)⟩,⟨⟨Z1122,Z4616,Z1122,Z1122⟩,⟨Z1856,(R Z5662 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z7177,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R (R Z4780 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5794 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2778,Z7541,Z2778,Z2778⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27412 ok27412)
