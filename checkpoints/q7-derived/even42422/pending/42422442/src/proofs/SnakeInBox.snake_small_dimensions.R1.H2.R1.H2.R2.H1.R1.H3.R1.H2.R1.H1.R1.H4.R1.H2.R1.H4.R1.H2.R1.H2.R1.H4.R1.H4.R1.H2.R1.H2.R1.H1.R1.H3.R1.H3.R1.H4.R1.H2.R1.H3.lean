import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s21948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754099167117364) (lf 57349) (lf 57349)) (node (lf 846763051944411276) (lf 117659287928918) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 119310502125765) (lf 118761215164496) (lf 119310502125765) (lf 119310502125765)) (lf 16577896691)) (node (node (lf 1122313) (lf 86871083302942) (lf 1122313) (lf 1122313)) (node (lf 1044936279761125512) (lf 698136016694919176) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 114912656949392) (lf 3293443)) (node (node (lf 96217938911367) (lf 109961363914776) (lf 96217938911367) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 13288824902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 761939) (lf 3227975)) (node (node (lf 84023517546408279781031942) (lf 95669055635486) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226783) (lf 90169349013516) (lf 12819226783) (lf 12819226783)) (lf 6778560549) (lf 109962102702152))) (node (node (node (lf 1204363) (lf 13423108168) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 112161864007756) (lf 352291) (lf 352291)) (node (lf 119311039013001) (lf 8560172045895129923620) (lf 119311039013001) (lf 119311039013001)) (lf 16443547829)) (node (node (lf 10268778629) (lf 954862086713409588) (lf 10268778629) (lf 10268778629)) (node (lf 1062952877763674252) (lf 698140415009931276) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 134704738771141) (lf 3277077)) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 1098968477287219236) (lf 3825639449) (lf 3825639449)) (lf 6510321749) (lf 3440987)) (node (node (lf 118209782145159) (lf 7822239229252087496734) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926681115941660810297348) (lf 8560027918612425900046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986798663) (lf 918817891968114712))) (node (node (node (lf 9463472261) (lf 1597536) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 117659824472116) (lf 15369412773) (lf 15369412773)) (node (lf 59928820162573) (lf 8560226106682844512324) (lf 59928820162573) (lf 59928820162573)) (lf 1112522164304265398)) (node (node (lf 42333143932939) (lf 1179774) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170899) (lf 828747553117241358) (lf 12148170899) (lf 12148170899)) (lf 12617969311018801217558) (lf 3309861)) (node (node (lf 86321931657363) (lf 11678220316) (lf 86321931657363) (lf 86321931657363)) (node (lf 1007679) (lf 972885277557686299) (lf 1007679) (lf 1007679)) (lf 193520556802136) (lf 3309929)) (node (node (lf 48932092846101) (lf 112161864384588) (lf 48932092846101) (lf 48932092846101)) (node (lf 118210990497927) (lf 135249997512726) (lf 118210990497927) (lf 118210990497927)) (lf 15638241481) (lf 810734798842003486))) (node (node (node (lf 1543626759) (lf 954846693550620696) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 963870384271835190) (lf 100617059360903) (lf 100617059360903)) (lf 8707854109071898132676) (lf 15638143161)) (node (node (lf 112711552835717) (lf 810742501127651352) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973625493) (lf 738675561106538518) (lf 101716973625493) (lf 101716973625493)) (lf 53332287348761) (lf 3277113)) (node (node (lf 6641530511650192507012) (lf 819740902544556060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074909) (lf 1071975468972752984) (lf 4094074909) (lf 4094074909)) (lf 1990887) (lf 3359103)) (node (node (lf 7969822186296669536392) (lf 963870387358842934) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57730333745223) (lf 108863999754296) (lf 57730333745223) (lf 57730333745223)) (lf 1067481769849749676) (lf 112161730093132)))) (node (node (node (node (lf 548871) (lf 918833285130903604) (lf 548871) (lf 548871)) (node (lf 8117414155484147122316) (lf 954862088726675508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107132035271) (lf 135253889826896) (lf 128107132035271) (lf 128107132035271)) (lf 1675403390463279156)) (node (node (lf 9740205143286557491204) (lf 109962706681928) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342130965958639626) (lf 747682759421771784) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 14295916691) (lf 3547567)) (node (node (lf 783713206178758790) (lf 7822338305145354944536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 15570526312) (lf 100617327796375) (lf 100617327796375)) (lf 1827037) (lf 3457353)) (node (node (lf 87421443301511) (lf 11544018974) (lf 87421443301511) (lf 87421443301511)) (node (lf 614467) (lf 7969876222341210996748) (lf 614467) (lf 614467)) (lf 15906676933) (lf 1179715))) (node (node (node (lf 7158066364012550996100) (lf 963880284506996808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1425534) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 8707836070477622345764) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443416757)) (node (node (lf 110511187435657) (lf 954863186225037366) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105872015) (lf 828747552983023628) (lf 105015105872015) (lf 105015105872015)) (lf 8117540287063797563540) (lf 3424537)) (node (node (lf 14161207443) (lf 95669055619100) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 972868789379727398) (lf 12416639157) (lf 12416639157)) (lf 6241820701) (lf 3408225)) (node (node (lf 7896026202252887867526) (lf 109961766567966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 117111478853765) (lf 82473304375316) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375) (lf 963877532842246168))) (node (node (node (lf 10000375941) (lf 116554675683395) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 963869284760207412) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344827939109294114947084) (lf 8707836094666878156880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023641)) (node (node (lf 95117487743115) (lf 7526974227183351070744) (lf 95117487743115) (lf 95117487743115)) (node (lf 8929043885775664726162) (lf 972862741193359374) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804250415303) (lf 3227943)) (node (node (lf 117108525670547) (lf 95667981631516) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548459) (lf 1098986071620747332) (lf 1548459) (lf 1548459)) (lf 942181) (lf 3195253)) (node (node (lf 10330573028832560988180) (lf 11678351486) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 963880284776317062) (lf 107763145932836) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040960235) (lf 13087522846))) (node (node (node (lf 4764917767) (lf 810733704497758236) (lf 4764917767) (lf 4764917767)) (node (lf 11208532105) (lf 116561923440716) (lf 11208532105) (lf 11208532105)) (lf 8707854107422429315212) (lf 1941725)) (node (node (lf 7527046280383705464964) (lf 11543969816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936804533563976614036) (lf 936833944711200790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12691760790363645214744) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 900805695837372444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992669) (lf 1099009161364930670) (lf 12684992669) (lf 12684992669)) (lf 1925315) (lf 3506559)) (node (node (lf 237595) (lf 954873083708735560) (lf 237595) (lf 237595)) (node (lf 57729796874309) (lf 135252279214136) (lf 57729796874309) (lf 57729796874309)) (lf 131407344877742) (lf 116559775957059)))) (node (node (node (node (lf 1138821) (lf 107214464335924) (lf 1138821) (lf 1138821)) (node (lf 1288063580369010702) (lf 954863188238303286) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 128106595147913) (lf 135255500439656) (lf 128106595147913) (lf 128106595147913)) (lf 1675403389523623988)) (node (node (lf 9731907719) (lf 11543904382) (lf 9731907719) (lf 9731907719)) (node (lf 11745452171) (lf 936833943771676680) (lf 11745452171) (lf 11745452171)) (lf 64327403610181) (lf 3326217)) (node (node (lf 114908697043081) (lf 10201579544) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 747687708499165220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827027) (lf 3424597)) (node (node (lf 118207768879239) (lf 810743601041932318) (lf 118207768879239) (lf 118207768879239)) (node (lf 1663171) (lf 6051207674188580175886) (lf 1663171) (lf 1663171)) (lf 15369543845) (lf 9664708643))) (node (node (node (lf 2483101701) (lf 954875276826345539) (lf 2483101701) (lf 2483101701)) (node (lf 1315106070263537698) (lf 819754094670823476) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15772262603) (lf 7969822193439333613606) (lf 15772262603) (lf 15772262603)) (lf 69826975162455)) (node (node (lf 1138699) (lf 13422952520) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 972862741059141644) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9003002018649834291348) (lf 3359007)) (node (node (lf 46731190509587) (lf 918828892453175324) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416622745) (lf 1107976778201088038) (lf 12416622745) (lf 12416622745)) (lf 14832803997) (lf 3514795)) (node (node (lf 13745439023113) (lf 7896125284738862252062) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412634141899923931268) (lf 127553281785876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911047) (lf 95668451639324))) (node (node (node (lf 13221666949) (lf 711652313672171544) (lf 13221666949) (lf 13221666949)) (node (lf 1324114369164140578) (lf 7822338321638029361206) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 130305886871693) (lf 2007273)) (node (node (lf 86321394720901) (lf 774706007527112728) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864357) (lf 10403086356) (lf 64325255864357) (lf 64325255864357)) (lf 8191327264458147414166) (lf 3162411)) (node (node (lf 117108525703317) (lf 7822230220953321111580) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564827) (lf 1044943975603830854) (lf 1564827) (lf 1564827)) (lf 942147) (lf 3162487)) (node (node (lf 119307280507029) (lf 12081004596) (lf 119307280507029) (lf 119307280507029)) (node (lf 1646665) (lf 127554355527716) (lf 1646665) (lf 1646665)) (lf 1071986469458493610) (lf 13087654060))) (node (node (node (lf 11208302727) (lf 954848892573876252) (lf 11208302727) (lf 11208302727)) (node (lf 15637733513) (lf 7896161338824648720460) (lf 15637733513) (lf 15637733513)) (lf 5436448841) (lf 1720444884832075838)) (node (node (lf 148435076464646) (lf 7527082313574408159256) (lf 148435076464646) (lf 148435076464646)) (node (lf 9002857884217955877012) (lf 1098963531296833558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14564384969) (lf 3506497)) (node (node (lf 30238650343447) (lf 116558702215196) (lf 30238650343447) (lf 30238650343447)) (node (lf 516151) (lf 118756383326216) (lf 516151) (lf 516151)) (lf 8929278100447367282850) (lf 86871082819614)) (node (node (lf 1269907) (lf 963882481986748492) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 127556503011396) (lf 57729259970569) (lf 57729259970569)) (lf 7449976937) (lf 13087637630)))) (node (node (node (node (lf 1138823) (lf 954863182198366262) (lf 1138823) (lf 1138823)) (node (lf 999903581552459918) (lf 13691633740) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128107668906181) (lf 7969741127546529169444) (lf 128107668906181) (lf 128107668906181)) (lf 16443662517)) (node (node (lf 13490004103) (lf 116559910666324) (lf 13490004103) (lf 13490004103)) (node (lf 130303739076749) (lf 1098963530357309448) (lf 130303739076749) (lf 130303739076749)) (lf 102762974726248130400632852) (lf 3293453)) (node (node (lf 114358941237388) (lf 783713207050289180) (lf 114358941237388) (lf 114358941237388)) (node (lf 1515577) (lf 972867689868099620) (lf 1515577) (lf 1515577)) (lf 1728667) (lf 3490135)) (node (node (lf 118209782145171) (lf 6715425577628246376478) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 6789140487533087719438) (lf 55531042086981) (lf 55531042086981)) (lf 7047274567) (lf 810737553325326360))) (node (node (node (lf 4630618117) (lf 14228676692) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 112162266251316) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 7969876246530466807864) (lf 1679437) (lf 1679437)) (lf 16577880247)) (node (node (lf 9597722763) (lf 112159850741836) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 698140415144149006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 65426915254295) (lf 3178789)) (node (node (lf 29139004465157) (lf 94568470003740) (lf 29139004465157) (lf 29139004465157)) (node (lf 499763) (lf 972878684984377400) (lf 499763) (lf 499763)) (lf 14967038111) (lf 3342691)) (node (node (lf 48929945346057) (lf 117658348077086) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027664485213765386246) (lf 101165136543766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1908841) (lf 13087506460))) (node (node (node (lf 1006706695) (lf 819738704729260056) (lf 1006706695) (lf 1006706695)) (node (lf 11745419399) (lf 117659958689846) (lf 11745419399) (lf 11745419399)) (lf 121510062301325) (lf 16443449529)) (node (node (lf 112710479126669) (lf 86871619387416) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973740197) (lf 891797948303196180) (lf 101716973740197) (lf 101716973740197)) (lf 1777753) (lf 3359031)) (node (node (lf 99516339626117) (lf 100066027552796) (lf 99516339626117) (lf 99516339626117)) (node (lf 855787295240175770) (lf 972891879123910736) (lf 855787295240175770) (lf 855787295240175770)) (lf 1990885) (lf 3449251)) (node (node (lf 119309428007049) (lf 900819992575541302) (lf 119309428007049) (lf 119309428007049)) (node (lf 40136939708425) (lf 107763280150566) (lf 40136939708425) (lf 40136939708425)) (lf 130307900154029) (lf 100067101294627))) (node (node (node (lf 13355835527) (lf 900806796556959774) (lf 13355835527) (lf 13355835527)) (node (lf 15637880969) (lf 1032288) (lf 15637880969) (lf 15637880969)) (lf 14027423944) (lf 3219847)) (node (node (lf 87420906365063) (lf 100065759117336) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508519) (lf 13153894427) (lf 65424767508519) (lf 65424767508519)) (lf 119311307448473) (lf 3293509)) (node (node (lf 47830836371475) (lf 954848891365916700) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341879) (lf 8560226073697495678984) (lf 8523341879) (lf 8523341879)) (lf 7047258149) (lf 13087637648)) (node (node (lf 10478164998020038606868) (lf 1409120) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57730333745161) (lf 118760544075846) (lf 57730333745161) (lf 57730333745161)) (lf 893033) (lf 112161864310860))))) (node (node (node (node (node (lf 90117) (lf 819754092724666420) (lf 90117) (lf 90117)) (node (lf 990878240020267148) (lf 819754099905314868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595147973) (lf 127557308317776) (lf 128106595147973) (lf 128106595147973)) (lf 16443662515)) (node (node (lf 1188963496369373188) (lf 11678351504) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127555698213000) (lf 698139315229851656) (lf 127555698213000) (lf 127555698213000)) (lf 5839167571) (lf 3326211)) (node (node (lf 6420178585566483398790) (lf 7822320290746845429784) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 13959913552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 761883) (lf 3260743)) (node (node (lf 87421443301523) (lf 810742501530304542) (lf 87421443301523) (lf 87421443301523)) (node (lf 175926021685304) (lf 118756651761676) (lf 175926021685304) (lf 175926021685304)) (lf 15906709733) (lf 109964250185800))) (node (node (node (lf 1335435) (lf 13423370312) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 14228504660) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 7969885242734605287460) (lf 128107132035209) (lf 128107132035209)) (lf 16443416757)) (node (node (lf 110511187370117) (lf 98965711208500) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 10403020812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 119311307415701) (lf 3162391)) (node (node (lf 12013707411) (lf 7895918118056491204636) (lf 12013707411) (lf 12013707411)) (node (lf 1405154423445291032) (lf 882796796832153638) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 6510321741) (lf 3539291)) (node (node (lf 6715326495144419672198) (lf 7896026205547059920926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681115943859833552900) (lf 9002749776382260445198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986798631) (lf 10201096216))) (node (node (node (lf 10000343173) (lf 1032259) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 12080627764) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551661581) (lf 8707836088069808390212) (lf 59928551661581) (lf 59928551661581)) (lf 2023669)) (node (node (lf 42333143932933) (lf 116557897252948) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308936883) (lf 882790748645785614) (lf 16308936883) (lf 16308936883)) (lf 12618104419557713788950) (lf 3326245)) (node (node (lf 99516071190675) (lf 954858788983832604) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558540946620442) (lf 972885282054144068) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 193520556802128) (lf 3285391)) (node (node (lf 48932092846089) (lf 1425580) (lf 48932092846089) (lf 48932092846089)) (node (lf 127007083520135) (lf 8560027923010472411158) (lf 127007083520135) (lf 127007083520135)) (lf 1908965) (lf 900806791725080606))) (node (node (node (lf 2617368583) (lf 83572548419608) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 100064014630966) (lf 127005875364007) (lf 127005875364007)) (lf 8117504253868195217548) (lf 1108019664322756792)) (node (node (lf 112711552966797) (lf 819749700382408728) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 747682760361295894) (lf 134702591025301) (lf 134702591025301)) (lf 53332287332425) (lf 3326265)) (node (node (lf 7822122132367603810436) (lf 7527172387765978988572) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685058221) (lf 1071984265065775208) (lf 12685058221) (lf 12685058221)) (lf 1892547) (lf 3383707)) (node (node (lf 972878684850667656) (lf 100067101884470) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933166964745) (lf 114361557975096) (lf 48933166964745) (lf 48933166964745)) (lf 1957999) (lf 112163273670732)))) (node (node (node (node (lf 548883) (lf 12080144436) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 98967724228660) (lf 1302559) (lf 1302559)) (node (lf 114912455614601) (lf 127557845188696) (lf 114912455614601) (lf 114912455614601)) (lf 1675403390463148084)) (node (node (lf 1188989885655097350) (lf 112161729937484) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11745468587) (lf 828747552714588168) (lf 11745468587) (lf 11745468587)) (lf 16309215443) (lf 3178761)) (node (node (lf 79724190736521) (lf 7896125281440327368728) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642742935) (lf 15838961772) (lf 105015642742935) (lf 105015642742935)) (lf 1810643) (lf 3391821)) (node (node (lf 100615985504407) (lf 954857689606422558) (lf 100615985504407) (lf 100615985504407)) (node (lf 680003) (lf 7969930265536739541004) (lf 680003) (lf 680003)) (lf 15906676901) (lf 1597584))) (node (node (node (lf 1089541) (lf 13691543628) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 11677974624) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 8781623046772594769956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 134705544077493)) (node (node (lf 13490069641) (lf 963870385479794742) (lf 13490069641) (lf 13490069641)) (node (lf 131404458746023) (lf 882790748511567884) (lf 131404458746023) (lf 131404458746023)) (lf 9003002018649834406036) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 810742501396086812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 1044926383417786406) (lf 12416639129) (lf 12416639129)) (lf 6241755165) (lf 3440993)) (node (node (lf 7896026205551489900678) (lf 900806795349000222) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 117111747289221) (lf 90169885884436) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 107212585287704))) (node (node (node (lf 11074117765) (lf 116556688949315) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 98964503003188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 9003074076237361938520) (lf 114912724082885) (lf 114912724082885)) (lf 2023609)) (node (node (lf 112709673787531) (lf 85772107743256) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 1044920335231418382) (lf 1482805) (lf 1482805)) (lf 119311441649815) (lf 3260711)) (node (node (lf 117110136283283) (lf 6715425576528734748700) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548443) (lf 1107993270875504708) (lf 1548443) (lf 1548443)) (lf 827427) (lf 3277173)) (node (node (lf 10330573028832560988168) (lf 819754099771097140) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1035937878814244998) (lf 108862657576996) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906726091) (lf 954849988058832926))) (node (node (node (lf 4765048839) (lf 819740903752515612) (lf 4765048839) (lf 4765048839)) (node (lf 15637733541) (lf 117661435084876) (lf 15637733541) (lf 15637733541)) (lf 8707854109071898083468) (lf 134156258083004)) (node (node (lf 7527046286980775231620) (lf 963864888458526744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 972862741730230294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 119311441764553) (lf 3375425)) (node (node (lf 7822230220957885309060) (lf 112160655638556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548461) (lf 1108016360619688046) (lf 1548461) (lf 1548461)) (lf 1925283) (lf 3539327)) (node (node (lf 253979) (lf 109962706534472) (lf 253979) (lf 253979)) (node (lf 44535120437257) (lf 108864805060676) (lf 44535120437257) (lf 44535120437257)) (lf 131407344877742) (lf 116561320181844)))) (node (node (node (node (lf 1204357) (lf 918834384642531382) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 963870387493060662) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 119311039013061) (lf 135255768875116) (lf 119311039013061) (lf 119311039013061)) (lf 2007283)) (node (node (lf 110510650499207) (lf 98967724621876) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772016811) (lf 972862740790706184) (lf 15772016811) (lf 15772016811)) (lf 48933972254741) (lf 3178765)) (node (node (lf 79724123619464) (lf 954846692342661144) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 828752501791981604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827019) (lf 3359063)) (node (node (lf 118209782161559) (lf 918829992099020830) (lf 118209782161559) (lf 118209782161559)) (node (lf 1728707) (lf 90169483231246) (lf 1728707) (lf 1728707)) (lf 1892455) (lf 13087408254))) (node (node (node (lf 4630585349) (lf 954875284275494988) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069256880132) (lf 819754096684089396) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758980235) (lf 7969876236634862157862) (lf 13758980235) (lf 13758980235)) (lf 69826975031351)) (node (node (lf 1006739467) (lf 954873081829687368) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 1044920335097200652) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1761367) (lf 3408159)) (node (node (lf 29139004497941) (lf 11544002588) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515701) (lf 882806692436803640) (lf 1515701) (lf 1515701)) (lf 1810637) (lf 3539297)) (node (node (lf 31337759301653) (lf 918821191845249054) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412670170696942895236) (lf 134150351650836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911015) (lf 918841536836894748))) (node (node (node (lf 13221798021) (lf 94568201715736) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368157466630) (lf 918834385984782390) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 121510062301381) (lf 2007257)) (node (node (lf 95117487743109) (lf 783713206781853720) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864341) (lf 738675560972320788) (lf 64325255864341) (lf 64325255864341)) (lf 9076798002144061571222) (lf 3309867)) (node (node (lf 99516071190661) (lf 810733701276532764) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 1071965573368102982) (lf 1466539) (lf 1466539)) (lf 106994141370981130044981282) (lf 3252619)) (node (node (lf 119307280507017) (lf 954862088592457780) (lf 119307280507017) (lf 119307280507017)) (node (lf 44535120453701) (lf 129753378816036) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 98967589650467))) (node (node (node (lf 13355786375) (lf 85771571675164) (lf 13355786375) (lf 13355786375)) (node (lf 12416491657) (lf 954875279644983372) (lf 12416491657) (lf 12416491657)) (lf 6510223437) (lf 3162371)) (node (node (lf 148436083138566) (lf 98966247473176) (lf 148436083138566) (lf 148436083138566)) (node (lf 9002857885867424645268) (lf 11007123492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 119311441666201) (lf 3522881)) (node (node (lf 47830836387863) (lf 117658213859356) (lf 47830836387863) (lf 47830836387863)) (node (lf 516127) (lf 135249057988616) (lf 516127) (lf 516127)) (lf 7315726437) (lf 107212988088350)) (node (node (lf 1269899) (lf 112161729790028) (lf 1269899) (lf 1269899)) (node (lf 57730333810761) (lf 134153572876356) (lf 57730333810761) (lf 57730333810761)) (lf 909421) (lf 109962840309795)))) (node (node (node (node (lf 1204359) (lf 954870335600754742) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 954875282866208844) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119310502109321) (lf 8560036937906308562980) (lf 119310502109321) (lf 119310502109321)) (lf 2007269)) (node (node (lf 84122371432581) (lf 11678122110) (lf 84122371432581) (lf 84122371432581)) (node (lf 846771849111306380) (lf 1107970729612066824) (lf 846771849111306380) (lf 846771849111306380)) (lf 119311307530437) (lf 3162383)) (node (node (lf 114358941237384) (lf 6715326497336932417564) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825655861) (lf 1044925283906158628) (lf 3825655861) (lf 3825655861)) (lf 1663131) (lf 3277145)) (node (node (lf 100615985488007) (lf 7527082316872943042590) (lf 100615985488007) (lf 100615985488007)) (node (lf 46734412128261) (lf 7231862345302922264590) (lf 46734412128261) (lf 46734412128261)) (lf 7047274535) (lf 819738698689306648))) (node (node (node (lf 2483200005) (lf 14362001475) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 7896125296833490157620) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 8707836081472738623544) (lf 42336231399437) (lf 42336231399437)) (lf 16577781975)) (node (node (lf 13624254603) (lf 14228258900) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 10403037198) (lf 3691421747) (lf 3691421747)) (lf 65426781003847) (lf 3195173)) (node (node (lf 46731190509573) (lf 810743600907714588) (lf 46731190509573) (lf 46731190509573)) (node (lf 499739) (lf 1071957876786708536) (lf 499739) (lf 499739)) (lf 14967029918) (lf 3178857)) (node (node (lf 48932092846103) (lf 10604232734) (lf 48932092846103) (lf 48932092846103)) (node (lf 12027736542807803314182) (lf 108861718052886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1621353597059760200) (lf 954870333855924252))) (node (node (node (lf 1543577607) (lf 900803498022076440) (lf 1543577607) (lf 1543577607)) (node (lf 15503581351) (lf 12214599734) (lf 15503581351) (lf 15503581351)) (lf 130306155323533) (lf 1908953)) (node (node (lf 112711552868493) (lf 7822131139562495524888) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517816152213) (lf 936833944576983060) (lf 99517816152213) (lf 99517816152213)) (lf 53332287348821) (lf 3424567)) (node (node (lf 117108525670533) (lf 7822239228152575868956) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548349) (lf 1044949473161969744) (lf 1548349) (lf 1548349)) (lf 1876163) (lf 3187075)) (node (node (lf 828746454143238280) (lf 918834391085056054) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933703852103) (lf 118758396592166) (lf 48933703852103) (lf 48933703852103)) (lf 15906676941) (lf 100067102187574))) (node (node (node (lf 11208417415) (lf 918821195066474526) (lf 11208417415) (lf 11208417415)) (node (lf 101166211170440) (lf 963886876946251860) (lf 101166211170440) (lf 101166211170440)) (lf 114912656949392) (lf 3227907)) (node (node (lf 96216999387271) (lf 7822239225953552613400) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508503) (lf 13154607172) (lf 65424767508503) (lf 65424767508503)) (lf 14564368537) (lf 3342661)) (node (node (lf 30238650327047) (lf 963856088607408156) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 6051171644292049518604) (lf 8523341855) (lf 8523341855)) (lf 7315693605) (lf 11678277776)) (node (node (lf 10478164998020038606860) (lf 1409150) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 99135754527527676485877768) (lf 127556637229126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 893009) (lf 1425571))))) (node (node (node (node (node (lf 548869) (lf 878301994975412276) (lf 548869) (lf 548869)) (node (lf 990895282651873428) (lf 900818893198131252) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 110514274869385) (lf 129756331606096) (lf 110514274869385) (lf 110514274869385)) (lf 1108019665060905138)) (node (node (lf 9740205143286557491204) (lf 98967590404148) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127555698196616) (lf 10402988040) (lf 127555698196616) (lf 127555698196616)) (lf 14430150867) (lf 3350935)) (node (node (lf 711647915559436422) (lf 900803496814116888) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107859607) (lf 14496235547) (lf 101717107859607) (lf 101717107859607)) (lf 680011) (lf 3293511)) (node (node (lf 100615582834835) (lf 819749700785061918) (lf 100615582834835) (lf 100615582834835)) (node (lf 565315) (lf 135249326424076) (lf 565315) (lf 565315)) (lf 15638241477) (lf 112163273441356))) (node (node (node (lf 1335443) (lf 954873085252239432) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 14362722390) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 8560181053094384680996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443547861)) (node (node (lf 13490004101) (lf 918834389206007862) (lf 13490004101) (lf 13490004101)) (node (lf 1062952877763625100) (lf 738675560435449868) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 134704470204565) (lf 3277079)) (node (node (lf 14161191059) (lf 711654509474201628) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 891803996086911014) (lf 12416639157) (lf 12416639157)) (lf 6510321693) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 819742000042917918) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 117111747322053) (lf 7969741115451901263886) (lf 117111747322053) (lf 117111747322053)) (lf 6912794663) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 1597566) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 954862083492184116) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114947140) (lf 9002983993249698086980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577896633)) (node (node (lf 1207006482449645572) (lf 5829873772398985314328) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12282388627) (lf 891797947900542990) (lf 12282388627) (lf 12282388627)) (lf 119311441748167) (lf 3162407)) (node (node (lf 117108257235091) (lf 963865988238589980) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564861) (lf 1044942876092203076) (lf 1564861) (lf 1564861)) (lf 193520556769360) (lf 3482023)) (node (node (lf 10330428896601853558792) (lf 116559910895700) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 127008023044231) (lf 91270471270436) (lf 127008023044231) (lf 127008023044231)) (lf 1908937) (lf 918821190502998046))) (node (node (node (lf 4764852231) (lf 711654512695427100) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 112163608428616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707800064226900869260) (lf 1040507)) (node (node (lf 6346382602072256233604) (lf 900814493675225112) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915996881045) (lf 882790749182656534) (lf 103915996881045) (lf 103915996881045)) (lf 53332287332377) (lf 3359035)) (node (node (lf 7822230220957885309074) (lf 109961632350236) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058205) (lf 1099005862830047336) (lf 12685058205) (lf 12685058205)) (lf 1892515) (lf 3408255)) (node (node (lf 972878684850651272) (lf 918844286689706056) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729259986953) (lf 118759604551736) (lf 57729259986953) (lf 57729259986953)) (lf 8523735147) (lf 1409187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870335466537012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288046537603203086) (lf 900819992709759030) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 128107668906183) (lf 134154915053656) (lf 128107668906183) (lf 128107668906183)) (lf 13724904574675183108148)) (node (node (lf 1188989885655097348) (lf 1409168) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11611234443) (lf 882790748243132424) (lf 11611234443) (lf 11611234443)) (lf 14430134419) (lf 3211529)) (node (node (lf 114908697059469) (lf 918817895323631640) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010591510958326464662) (lf 15973179502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810635) (lf 3375445)) (node (node (lf 118208171548823) (lf 963864888861179934) (lf 118208171548823) (lf 118208171548823)) (node (lf 1614019) (lf 8707836057283482812428) (lf 1614019) (lf 1614019)) (lf 16443547845) (lf 116561319952468))) (node (node (node (lf 872488965) (lf 13690830915) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 7527091336166825705524) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443753096) (lf 9003056033251550101540) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2023543)) (node (node (lf 13490135177) (lf 100065222836278) (lf 13490135177) (lf 13490135177)) (node (lf 131403384938639) (lf 891797947766325260) (lf 131403384938639) (lf 131403384938639)) (lf 9002984002601856041108) (lf 3391773)) (node (node (lf 1220629) (lf 819749700650844188) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 1071947981182058534) (lf 1515703) (lf 1515703)) (lf 14832804045) (lf 3473761)) (node (node (lf 7896026205551422750854) (lf 112160789856286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412670172896167502018) (lf 101165002326036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257831) (lf 94568940011548))) (node (node (node (lf 13221601413) (lf 116561319805012) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (lf 114912724082829) (lf 16577798361)) (node (node (lf 95118293049483) (lf 7895909108658213191704) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579221) (lf 1071941932995690510) (lf 31339638579221) (lf 31339638579221)) (lf 135804116066455) (lf 3309863)) (node (node (lf 86321931657349) (lf 7527082315773431414812) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 936857584546742342) (lf 1564851) (lf 1564851)) (lf 942183) (lf 3309941)) (node (node (lf 84122774184073) (lf 900818893063913524) (lf 84122774184073) (lf 84122774184073)) (node (lf 8486466154191170060422) (lf 114360215797796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726059) (lf 11678351395))) (node (node (node (lf 9597689991) (lf 918820095554846748) (lf 9597689991) (lf 9597689991)) (node (lf 12416508041) (lf 13690994764) (lf 12416508041) (lf 12416508041)) (lf 1712209) (lf 1720444884832141422)) (node (node (lf 1171471) (lf 94568201568280) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1044920335768289302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564384981) (lf 3408193)) (node (node (lf 1237015) (lf 7822338307344378200092) (lf 1237015) (lf 1237015)) (node (lf 1548445) (lf 107761266884616) (lf 1548445) (lf 1548445)) (lf 1990851) (lf 107212585435160)) (node (node (lf 1286299) (lf 13691617356) (lf 1286299) (lf 1286299)) (node (lf 57730333745221) (lf 114362363281476) (lf 57730333745221) (lf 57730333745221)) (lf 16040935598) (lf 11544060000)))) (node (node (node (node (lf 1335429) (lf 12214362166) (lf 1335429) (lf 1335429)) (node (lf 999886538786652302) (lf 100067236102198) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107132035269) (lf 135255903092846) (lf 128107132035269) (lf 128107132035269)) (lf 16443662517)) (node (node (lf 10268778631) (lf 109962840899656) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125925) (lf 1044920334828765192) (lf 130303739125925) (lf 130303739125925)) (lf 64327135043605) (lf 3195149)) (node (node (lf 936828446616682632) (lf 963853891597418520) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 882795697320525860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1826971) (lf 3408215)) (node (node (lf 100615985488019) (lf 11678236702) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 118756785979406) (lf 1613893) (lf 1613893)) (lf 7449944167) (lf 878287699444989976))) (node (node (node (lf 1409392645) (lf 112156629106755) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 7527172400960118521908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772246155) (lf 9002983976757023670310) (lf 15772246155) (lf 15772246155)) (lf 13798700558169410289718)) (node (node (lf 2885804043) (lf 13691387980) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260750) (lf 1071941932861472780) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 65426915254343) (lf 3440927)) (node (node (lf 46731190542357) (lf 954857689472204828) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 891813891691561016) (lf 12416622745) (lf 12416622745)) (lf 14832738461) (lf 3162467)) (node (node (lf 48929945346069) (lf 918821193858514974) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670172895966150788) (lf 135249863294996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781959) (lf 10940022812))) (node (node (node (lf 7231862348606289805445) (lf 95667713343512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 918834387998048310) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 130306155323589) (lf 2007225)) (node (node (lf 112709673787525) (lf 6715326495137909162008) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 747682760227078164) (lf 64324987297813) (lf 64324987297813)) (lf 9076770979996205891734) (lf 3391797)) (node (node (lf 117108257235077) (lf 810733703289798684) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466523) (lf 1098987171132375110) (lf 1466523) (lf 1466523)) (lf 1892581) (lf 3277175)) (node (node (lf 119307280490633) (lf 963869287847215156) (lf 119307280490633) (lf 119307280490633)) (node (lf 48933166964805) (lf 134151425392676) (lf 48933166964805) (lf 48933166964805)) (lf 15906726093) (lf 98967590559796))) (node (node (node (lf 10134610055) (lf 94568604368926) (lf 10134610055) (lf 10134610055)) (node (lf 15637880997) (lf 112158642536524) (lf 15637880997) (lf 15637880997)) (lf 6510223433) (lf 3187075)) (node (node (lf 87420906365067) (lf 810731504266543128) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 11141341222) (lf 1499191) (lf 1499191)) (lf 14564384921) (lf 3178821)) (node (node (lf 47832447000599) (lf 10470015004) (lf 47832447000599) (lf 47832447000599)) (node (lf 1040447) (lf 7674728314962298044424) (lf 1040447) (lf 1040447)) (lf 7852597349) (lf 11544060048)) (node (node (lf 1286173) (lf 14228488276) (lf 1286173) (lf 1286173)) (node (lf 48933703852041) (lf 135253084520516) (lf 48933703852041) (lf 48933703852041)) (lf 909417) (lf 109962841055304)))) (node (node (node (node (lf 1335431) (lf 918844288233209928) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 963882482120966220) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 7305793448880598712356) (lf 128106595131529) (lf 128106595131529)) (lf 2007253)) (node (node (lf 9731907717) (lf 819754097892048948) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763674276) (lf 698136016963354636) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 134704470319301) (lf 3244303)) (node (node (lf 114358941221000) (lf 7379409283991684235292) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339772813337) (lf 1071946881670430756) (lf 31339772813337) (lf 31339772813337)) (lf 999920077649821850) (lf 3359067)) (node (node (lf 118208171532423) (lf 98966650126366) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926090784102505085681668) (lf 7305649321597894688782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449927751) (lf 819744752580083736))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 918833286473154612) (lf 15369347237) (lf 15369347237)) (node (lf 59928820162629) (lf 7674737355146901635140) (lf 59928820162629) (lf 59928820162629)) (lf 16577781943)) (node (node (lf 7453250302387237781643) (lf 14362476630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 738675560569667598) (lf 7717969971) (lf 7717969971)) (lf 65426780905495) (lf 3227941)) (node (node (lf 46732801187861) (lf 819750800162471964) (lf 46732801187861) (lf 46732801187861)) (node (lf 1007677) (lf 891820488761327684) (lf 1007677) (lf 1007677)) (lf 1585320401323098192) (lf 3211625)) (node (node (lf 31337759285257) (lf 100067236479030) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821732469624815622) (lf 114359276273686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257865) (lf 107212853723164))) (node (node (node (lf 2617319431) (lf 918817896531591192) (lf 2617319431) (lf 2617319431)) (node (lf 12282290311) (lf 12214845494) (lf 12282290311) (lf 12282290311)) (lf 130306960629957) (lf 1908921)) (node (node (lf 95118293049477) (lf 7895918115857467949080) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 1044920335634071572) (lf 134702322573461) (lf 134702322573461)) (lf 48934106603545) (lf 3178809)) (node (node (lf 117110136348821) (lf 7896026204447548293148) (lf 117110136348821) (lf 117110136348821)) (node (lf 499765) (lf 1071971070926241872) (lf 499765) (lf 499765)) (lf 1876131) (lf 3219847)) (node (node (lf 972861642219094152) (lf 12215222326) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729796874311) (lf 135251071254566) (lf 57729796874311) (lf 57729796874311)) (lf 15906676909) (lf 107214598930486))) (node (node (node (lf 13355901063) (lf 10604380190) (lf 13355901063) (lf 13355901063)) (node (lf 127555698213028) (lf 85221278965768) (lf 127555698213028) (lf 127555698213028)) (lf 14027423888) (lf 3260675)) (node (node (lf 96217938927759) (lf 7896026202248525037592) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258007) (lf 13154345028) (lf 65424633258007) (lf 65424633258007)) (lf 14564270233) (lf 3162439)) (node (node (lf 47832447049751) (lf 963856090620674076) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 7969633027961332547596) (lf 12819292335) (lf 12819292335)) (lf 7852564549) (lf 13087654032)) (node (node (lf 85837127663780156267462668) (lf 963886880033259604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99135754527527676485861384) (lf 134153707094086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 860241) (lf 1597614))))) (node (node (node (node (node (lf 90119) (lf 900827139937992756) (lf 90119) (lf 90119)) (node (lf 990895282651873420) (lf 12081020980) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 119311039013063) (lf 134154378182736) (lf 119311039013063) (lf 119311039013063)) (lf 2007157)) (node (node (lf 1188989884648439812) (lf 100067102031926) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 738675560167014408) (lf 1400875) (lf 1400875)) (lf 16309199059) (lf 3449251)) (node (node (lf 783705509597364358) (lf 112160387203096) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669479) (lf 14496784472) (lf 135802102669479) (lf 135802102669479)) (lf 12765696388744587329562) (lf 3342663)) (node (node (lf 118207768879251) (lf 918828892587393054) (lf 118207768879251) (lf 118207768879251)) (node (lf 581699) (lf 7674584201973245181964) (lf 581699) (lf 581699)) (lf 16443613413) (lf 1335440))) (node (node (node (lf 1597587) (lf 963880277192015939) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 1425504) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 8560262117887677497380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443547829)) (node (node (lf 10268844169) (lf 12214992950) (lf 10268844169) (lf 10268844169)) (node (lf 96218744414351) (lf 747682759690207244) (lf 96218744414351) (lf 96218744414351)) (lf 9003002018649834406084) (lf 3326231)) (node (node (lf 12013723795) (lf 711654511487467548) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974297) (lf 936839992360697894) (lf 101717107974297) (lf 101717107974297)) (lf 6241820749) (lf 3375457)) (node (node (lf 7896026205551489900690) (lf 819742002056183838) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 112713432342661) (lf 7969876223440722624526) (lf 112713432342661) (lf 112713432342661)) (lf 16040927463) (lf 954870333587488792))) (node (node (node (lf 13221568645) (lf 963886881576763476) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 963869282746941492) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344237589254090412032012) (lf 8560226107782356140102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2023657)) (node (node (lf 86321394720907) (lf 6715317487938654404632) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308953267) (lf 936833944174329870) (lf 16308953267) (lf 16308953267)) (lf 122610110881991) (lf 3211559)) (node (node (lf 99516339626131) (lf 95667981385756) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 1071964473856475204) (lf 1548467) (lf 1548467)) (lf 843877) (lf 3178869)) (node (node (lf 10330573011789929414664) (lf 117659422523478) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1035945575462789314) (lf 101166076067876) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1925227) (lf 10603749406))) (node (node (node (lf 2617434119) (lf 95667981778972) (lf 2617434119) (lf 2617434119)) (node (lf 12416508069) (lf 117661166649416) (lf 12416508069) (lf 12416508069)) (lf 8707854109071898132620) (lf 2007277)) (node (node (lf 7526974222789667537028) (lf 918828892184739864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702322458773) (lf 891797948437413910) (lf 134702322458773) (lf 134702322458773)) (lf 53332287234073) (lf 3391803)) (node (node (lf 7822230218758660702340) (lf 7896107269240841109532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548469) (lf 1108013062084804712) (lf 1548469) (lf 1548469)) (lf 1990891) (lf 3441023)) (node (node (lf 1269787) (lf 13423181896) (lf 1269787) (lf 1269787)) (node (lf 48933703852101) (lf 134152767569976) (lf 48933703852101) (lf 48933703852101)) (lf 16040935654) (lf 1597612)))) (node (node (node (node (lf 1106053) (lf 963877534721294388) (lf 1106053) (lf 1106053)) (node (lf 1288063580369010710) (lf 12215238710) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 119310502125705) (lf 135254426697816) (lf 119310502125705) (lf 119310502125705)) (lf 13724904574675183108148)) (node (node (lf 84122371432583) (lf 116559776448596) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 891797947497889800) (lf 15772000427) (lf 15772000427)) (lf 1744981) (lf 3293449)) (node (node (lf 114908697059465) (lf 10201333784) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 16510050422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810587) (lf 3391829)) (node (node (lf 100615582834823) (lf 94568604221470) (lf 100615582834823) (lf 100615582834823)) (node (lf 1630403) (lf 6051198666989325418510) (lf 1630403) (lf 1630403)) (lf 16443547813) (lf 117660831580246))) (node (node (node (lf 1409359877) (lf 13691805772) (lf 1409359877) (lf 1409359877)) (node (lf 1315079680977813508) (lf 100067638165556) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7181279307) (lf 9076843009546522525732) (lf 7181279307) (lf 7181279307)) (lf 69826975260759)) (node (node (lf 7379382255801213173892) (lf 918844284810657864) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 855780147877691534) (lf 936833944040112140) (lf 855780147877691534) (lf 855780147877691534)) (lf 9003002017000365523092) (lf 3440925)) (node (node (lf 29139004465171) (lf 900814493943660572) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639129) (lf 1098969578946330662) (lf 12416639129) (lf 12416639129)) (lf 1810645) (lf 3490145)) (node (node (lf 1253401) (lf 7822338308443889827870) (lf 1253401) (lf 1253401)) (node (lf 7822338331541218279556) (lf 118757188632596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577847527) (lf 95667980886044))) (node (node (node (lf 11074183301) (lf 702645114417414168) (lf 11074183301) (lf 11074183301)) (node (lf 1324087979878400006) (lf 112162400469046) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 130305886871749) (lf 16577798329)) (node (node (lf 112710479093899) (lf 702645113209454616) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 1107970730014720014) (lf 31339638464533) (lf 31339638464533)) (lf 9076798002144061571270) (lf 3326247)) (node (node (lf 99516339658901) (lf 98966515908636) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564843) (lf 972886381565771846) (lf 1564843) (lf 1564843)) (lf 843843) (lf 3342709)) (node (node (lf 101715094462613) (lf 918833291573428276) (lf 101715094462613) (lf 101715094462613)) (node (lf 1035945575395639430) (lf 118758262374436) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943819) (lf 11678351523))) (node (node (node (lf 10134560903) (lf 10470162460) (lf 10134560903) (lf 10134560903)) (node (lf 15637880999) (lf 13691240524) (lf 15637880999) (lf 15637880999)) (lf 53331750395977) (lf 1720444884832141374)) (node (node (lf 1215988393071165446) (lf 11678187544) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9002839869819446395028) (lf 1071941933532561430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311441764505) (lf 3440961)) (node (node (lf 17044108140563) (lf 918820094346887196) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564735) (lf 108860778528776) (lf 1564735) (lf 1564735)) (lf 1990819) (lf 107212853870620)) (node (node (lf 1302683) (lf 954875282731991116) (lf 1302683) (lf 1302683)) (node (lf 48933166948361) (lf 118760409858116) (lf 48933166948361) (lf 48933166948361)) (lf 16040902830) (lf 11544060030)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (node (lf 999903581552459926) (lf 13423198280) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455598217) (lf 135256305746036) (lf 114912455598217) (lf 114912455598217)) (lf 16443662549)) (node (node (lf 110511187370119) (lf 1425552) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884133) (lf 1071941932593037320) (lf 130304812884133) (lf 130304812884133)) (lf 102762089264516544363790356) (lf 3244301)) (node (node (lf 936828446616682632) (lf 774706007795548188) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 891802896575283236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1728715) (lf 3424599)) (node (node (lf 118208171532435) (lf 95668115849246) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412161093) (lf 135249460641806) (lf 46734412161093) (lf 46734412161093)) (lf 7986815079) (lf 94568939978776))) (node (node (node (lf 2483134469) (lf 14227767363) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 7822320306140008218676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053954476615417994) (lf 9076770953051996094502) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577880279)) (node (node (lf 5033287691) (lf 954875280852942924) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664227982) (lf 1107970729880502284) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 48934106488855) (lf 3490079)) (node (node (lf 46732801155093) (lf 963864888726962204) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515673) (lf 936849887965347896) (lf 1515673) (lf 1515673)) (lf 1810589) (lf 3309923)) (node (node (lf 31337759301641) (lf 116558836432926) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630279) (lf 90170020102166) (lf 1630279) (lf 1630279)) (lf 15503777959) (lf 10469531676))) (node (node (node (lf 1105927) (lf 810731505474502680) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 116560447045686) (lf 12282355879) (lf 12282355879)) (lf 114912724033677) (lf 16443580633)) (node (node (lf 95118293082253) (lf 7526983234382605828120) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593337364) (lf 882790749048438804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076798002144061472918) (lf 3424565)) (node (node (lf 117110136316053) (lf 7527091322972686172188) (lf 117110136316053) (lf 117110136316053)) (node (lf 1400987) (lf 1107994370387132486) (lf 1400987) (lf 1400987)) (lf 1925349) (lf 3342711)) (node (node (lf 119309428007061) (lf 98967590256692) (lf 119309428007061) (lf 119309428007061)) (node (lf 57729259987013) (lf 135250937036836) (lf 57729259987013) (lf 57729259987013)) (lf 15906726061) (lf 107214464712756))) (node (node (node (lf 11208351879) (lf 819742003264143390) (lf 11208351879) (lf 11208351879)) (node (lf 15637717129) (lf 14362329174) (lf 15637717129) (lf 15637717129)) (lf 114912724066449) (lf 3195139)) (node (node (lf 96216999387275) (lf 7527091320773662916632) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772698647) (lf 12349300792) (lf 31339772698647) (lf 31339772698647)) (lf 14564368585) (lf 3195205)) (node (node (lf 30238650327059) (lf 7896161312436369653788) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309023) (lf 7674737322161552801800) (lf 4228309023) (lf 4228309023)) (lf 7047258181) (lf 11543904323)) (node (node (lf 10478164980977407000588) (lf 14362706006) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 114362497499206) (lf 57729796874249) (lf 57729796874249)) (lf 909393) (lf 109962840309827)))) (node (node (node (node (lf 1597575) (lf 13422362659) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 112161863761996) (lf 319523) (lf 319523)) (node (lf 128107668971721) (lf 7969876235535350530084) (lf 128107668971721) (lf 128107668971721)) (lf 2007221)) (node (node (lf 110510650499205) (lf 12080775220) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062944631225090188) (lf 698139315498287116) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 117112149942421) (lf 3293455)) (node (node (lf 1543675923) (lf 7526983236581629083676) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 1098968479434702884) (lf 3825655833) (lf 3825655833)) (lf 1810525) (lf 3391835)) (node (node (lf 118209782210711) (lf 810734800788160542) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681079912863791333380) (lf 7969732108252646506510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927719) (lf 900827138058944536))) (node (node (node (lf 4630814725) (lf 786499) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 918833288486420532) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 7969930296323065118788) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871)) (node (node (lf 1155085) (lf 1179744) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 747682759824424974) (lf 12282405043) (lf 12282405043)) (lf 12618104419557713788998) (lf 3260709)) (node (node (lf 83418980840614172431630340) (lf 918829991964803100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516123) (lf 936856485035114564) (lf 516123) (lf 516123)) (lf 1585320401323098192) (lf 3260777)) (node (node (lf 48929945329673) (lf 109962841129032) (lf 48929945329673) (lf 48929945329673)) (node (lf 127008023060679) (lf 118757322850326) (lf 127008023060679) (lf 127008023060679)) (lf 1908967) (lf 94568940027934))) (node (node (node (lf 4764803079) (lf 10201727000) (lf 4764803079) (lf 4764803079)) (node (lf 15503515783) (lf 954863185017077814) (lf 15503515783) (lf 15503515783)) (lf 130305886822541) (lf 1777849)) (node (node (lf 112710479093893) (lf 711652312464211992) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447589) (lf 1071941933398343700) (lf 103916265447589) (lf 103916265447589)) (lf 53332287348809) (lf 3211577)) (node (node (lf 117110136283269) (lf 819740900531290140) (lf 117110136283269) (lf 117110136283269)) (node (lf 499741) (lf 1044953871208480856) (lf 499741) (lf 499741)) (lf 1925351) (lf 3416479)) (node (node (lf 972878684850667668) (lf 954863188104085558) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 44535120453641) (lf 107764488110136) (lf 44535120453641) (lf 44535120453641)) (lf 15906480301) (lf 109962706837576))) (node (node (node (lf 13356032135) (lf 954849992085504030) (lf 13356032135) (lf 13356032135)) (node (lf 127554490237064) (lf 698134917183275016) (lf 127554490237064) (lf 127554490237064)) (lf 14027391120) (lf 3285391)) (node (node (lf 96217938911371) (lf 819738703521300504) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 13288128539) (lf 65424633159703) (lf 65424633159703)) (lf 977398781112287384) (lf 3211591)) (node (node (lf 84023517546404981246148614) (lf 85770363469852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292319) (lf 81373255860236) (lf 12819292319) (lf 12819292319)) (lf 7852564517) (lf 107214598701110)) (node (node (lf 103914386137229) (lf 116559776301140) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912455614661) (lf 135253218738246) (lf 114912455614661) (lf 114912455614661)) (lf 7986913395) (lf 11677974563))))))
set_option maxRecDepth 524288 in
private def p21948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3552638c37d18e1362609381a89b0f0b2c0b34d858e5214fa367c6e90d9d322e01e8cdf191634ea6c1ccff0b751bf62bb85990df934a629a8d28835716d40d54d818e521c3e3af870e9a770e142bb8d3a9aef0e1c6bb4c9780fe325a6bfc1250a3935f625b8a6687430e141d04d7b843e09526bcc599077535de25b83bc9aeb166c1294d7380f232626b8c5751a4d35be68280829adb16ac1e88cac881b01f42064d6b8a5a12aa1e5c5ab071e01cc1e5469b8eb61a6a6a4c58509463522372c7630dca0d0a129c21f04a5357e25b8d5e8d4f1ba43534d698b06022a1dcc6910dd21c1c1c383b89abf0e1c2d28d5f05ee352a6b3c5c5015d35961c785ab08220f2a258c63f062512b6256850b0961358e16988569ac318fc26a43b3871a0eca6afcd4307791c06078869d0e01357629882029ab7145c28984ce8d471d6c351454b8a96151c17b82549aab0e340268d549aa3017c6a88088811b087c0464d5985c60592699c11f02fd10362d5838f081a34ca2b2c5630aca00a26a1cd430e09355e1c78583009a100c6aac45f0761354e2ce83ba9a27017c6a347518eb61d42046c5a31a25022e2e485e08003022c000808c9aa31a4437487071a2117ae2e485ea9993073c6644d49871a3522680c29306b11bde68086f683ff07fc0b44d4f8066135a6a6c5ab071e10341e54d4980a235226a5c21f0b4a09526a4c4190765341e10f81b705ee341c0454d47870e168425a83bc9a5f1d042dd46c585ee0b4c3628d2e9a8b324437f4d438e4a1b326a0c6910dd21c1c1dd44d7870a15f424883a089ab135428884d69a7f01fc6504d3d8c0216342b84d3b89260e8269cc58d094233da632c38d18c92e1e018802d170d34de2d084bd07791a3e693805f0e82022418ac7250d1d0c4e189834d062934d6020810b0eb1338610e8ce09a5f087c69747538d921a763a9869c9a67132c1e64d318026003c0d14d2f8b36019c12a43c7871e0f1a352c7430d4934b603c83ca85e708fc0af82ef85e60d1c1774bb9831a14e42694baf82a214c425541ab89920f1a0d3c1ab0036069a5d4cba9175e2f940d98bbe97532ee45d681bb17512ee60e081b5177134ae09081609a5300840678c6a9a4f16642dd4d258b22092a691c0b901c934861be830c8adf15bc01446fd8b761cec3ad86fd077508ce10e80370465347e09081668eb302e4074412983de04a428e430386061d9c36dc7590db5081e0f682069a3b09cc3314d1b8172039a68cc1f303da039a68bc4870c091d263ae8748820b02e40824d1584520a340144cfd80be33f2689c2f904a934462d283bb870e0eea307c38700d60ef211bc57f046e183c687c6bf0e971d0c3a54d0d857e0d62685c34b06ae0a6a684c2270b6615c2683c2551a0b17bc3454d03810e1aee35d8d018eba1a3267fc5ef0e7533f61c383bb19f7021c67cc6fd0eb61a2a388c7590e2133de1c6841b008e0eca67ac7290a8133ce1af8382873f0e141cf4cf18eb61bf2677c50f0a36118a676c007018933ae10e823299d301bc0574ce7855e17aa672c3850aee0fa41cf4ce38d2e1af2670c2cf0af200ec11a4cdf8aee0fb42dd46c586461b143ad86dc99bb04840b14cdb8a5a0e942314cd983d60ddc0b8820e99af189430b857099ab1cbc39886f0842f07bc10b416b8a5e1874335416582ca004c0b5467980a20eba33bc00d0cf219da2e7c5cf086d0f3e03e83ce99a7150c33886a98ec21c9a266c7590d510f3e1c784cd0b6a0f3a668c579046532ce1c78cb2999f0b1c1ac4ccd8c46198a665c38f081216ac1e6471b99721b7a33fc67f0e3613a2664c12103511b863a186e0998f0e3411280530051331624784e89987100c65a4cc1997a16ea65fcacd0a3932f665c873c9977164402983b08df31c9437c4cb98eba1aea65bc409196b16ac6564cb38996101c1e646c3809e0b9c0b346858d0a1b0a658c029017b07cc05e4caf8e861c6a1e4c38f079132b61c783ca994b16dc1584ca1871e3292358cca10d6132ae2f182b49953162c2f04ca78b92179a652c5b7079509961138264994704840d14ca18ec61c9a64fc15b029200a264ec14502aa00a2102c5310409326e29684a899330e3c1e74c97871e16dc1e74c95844e16dc13246978ea61a5a649c4fd18991a863a186a099231d7437b47138ec61c4a38cc6ad0e511c5e39887188d0f1a1c38b4c8783da321a647c6f90e4a1b02646c53308d131562e2842c8daf14d462a46af8dae1d643574c878a6e321a645c6f70eba1cf2644c1ef03e60412643c36d040d32162d785e699070a2c1584c818ac2159c2f34c7f8aaa155c2f34c7d862e0d4c15c4c7b81be081a63cc22904560d6263bc28b054131d61b585df0cd51b4637686ad8ebe1ab233ac6750da20a22639c23906c60a6a094c129042d1b563af86d48f070e441c9851c8f031e0c3c0802898e30afc637c28b06c60d62636c365029e314a635c20704060d940b34c698656078a633c15703c931962c683b28de71ae42f7c75b0d8917b62f6855f0bdd1a2634486f28e6b19d439a855298c70484014421983de0862630c4850955317e3758c5d8ec61ac262dc7690d6f1cc435b47618ec61d8262cc3630539315e3b087630dd531560f680e306d2081a102c1ed02a20812629c1ed040931460f4852506be07e2627c1eb06e6083a626c0ad03c9) (q (ReplayFast.packedGroup 6 0x15fc11a4c2f8b02365a616c59d184f00b467e45d188621742612c2bf06211c6e38d832297432e8409f4c23810e30866828252983b10246964c1b88060ec25eac0591aa633e404241d383a633a25e9c03d17a30b3c11a471180ce0bdc6bd46e78e221b9a5dbc03f07ae2edc11a4bc9857e0df41884bc58a12134a232c0db08c92f0e0ab8c60830f061c0954bb799721cf469346fb807e160424982cf0d0b1bec34282348927124c1d0416f82de19ca33fcb8f096e19fc3814ba399c215e46604ba18d421afa5cec14f17370d9429a8c5288d700fc1d08235091e361a232c4650a1a11aa5ccc5a500d62e4e2f7825297230ab42d98264971f01a46bb4b818a8219f4394470180ca1c046a94b7b857e0ba2526c2c71a2d1d7614985708d4b12941da40038006207c1388bd08c8b320432044058d5a31420d3c349040d04662c483b4800704642e28119103e000a079c123062d000e1e88ba118361b3c61284051842103c613827d015a02ac0d38bc30006168c3258c2e8007018c12980f318461b1c0018c9109ae30b43528645185d1a9617f832d0d49069e04c80ad0eba2e8460d827d01e6082c19681a6903f17f45e6475d8b263262398c73b1a4d1bd62e4873083ab324439e8cde82331bd41388bcd17a6075408c875d103d28de2ba85ba915715f41d0475d9202299c0ba8173149a1d8c4d446f59b3a04646c9469d868a0c5a33dc67b01e112f60238585076104665e68bd31b3a34ec0ea84bd02322edc13c869d1a7235241778bc717562f540d98d628d4b21640b988aa897b2f346ce8d3683ab2e4c3ae8d9d0dea2f4c51b81d903aa06bc1388bcb00ca2edc5d58bc7178a047c17b8d110e061a940bf84bd0c9a2f5a51bcd5f1799207e2fe8bc28ec70dfc10945fb85ee17ea383c2c102551bd65e68d451b3a1bd40ea8d3717991bd637a80410e0e34ec2c284fb07651c1e6ce8bd3179a077c13c87628deb2f4c5e68c7b0eba07540ec8d451b3a1bd45bd8b9b17222e3c5cc8b9d0e0e2e8432b8ba305de0b4c24a84fb146d1c1e0348c6a8deb2e045e68bd318f61d740ea8d451b3a2f245db80b3007210fc1c2806114ce207c41088b11046026c0478cb1135205e45e586730d061bd43838c1c9a8b367434ecbcb07a62f2233dc69d0cf5339629684a90a2e118a635c03919ca16646a2475d9b3a2f3463d875d17a62edc5e58d7d179d1d7663580730eba352c60f83e9184d32c610a85111961350e08f8035016619da63dcd4318f5367e2528c649b3b01cc1e44d43812a34ec0238585076613ec6a14cb1842608541a6834f0a2604ac6584d439a762f343ae8d369a772f346a180731a75366e21980bc9b332c5c28e4c7d86fa31f26cbc43f073d30761cf854707752f4e5e9809d116201bc60e875d17a6010c0238013179a31ac0e981a503520dfc10c85110a1213fc32b84ae983b365c0378bd3002606a40d2837f179a011c0208c1d179a0864284851308c629945e4843f1701365e5e68bd3008e307404d88b0983b01bc1e48d97184a0fa460e4d4b87e60f9c6104d439b322f323a9c0631ae90f362d883cc81e7018c129875301e52f4e0378bcd0792357c6ce81d3023202ba2fdcd111a86352a08ccbcd179604646cd83d3179235542fd8bd29b3b2f346af806f079234dc6cdc2711b25339621f8ce49b330f2469d4d9787ba0f4c6104d9397262f2c5e286cf80ca1b3a6b8c5890761357e2fe8bd09a7b0df41874d3b97a20f745e54d37979e0f6c5e54cd1818e00a263dc0a71161308e078875304a51d8e3b18c2307ba309a367cd110b4a1c1c367825298d731ac61183d3183d31ae1f383db18391d8e1f983db18491d7e2db83cc8ebb16ac1e6468f87ca1a3a11bc21d046d1d6e0f68c6a8eab01ac6af4745871a364a3a1c3e11ae11ce602c8d748e6f0174129454b80ce152a398c38d1a791cbe1c38d368e4b087466841f983d207e2108c1eb04211c8e29a8c7a84630874118422f843a08ba11ac21d046907ee0f481fa83fb07a40fe41f783d207da1cec38507390e8e1c283a2841f07ac107420d83d60832127c21f049d0ef61c383bc84a3087c128466f8cca19ba336c6650cd919c633286708e430fb469d46e98e621cba341c6e90d051b8e37486e28d231ba434846818e4a1a02382c7250e091a7e392869e8d331c9434c47098e8a1c2233ec75f0cf90d0e3af83428e171d7c38546d38ec61b4a36cc7630db11c7e3a187548d2b1d7434a46738eb619ca2a9c7390aa51c7639b85528a0f1c8c28346e78e42141a369c71d0a0d19f638f850686871b9c1a142898da60a22006c67d001919ee33d800c8ce719cc00646818d020032341c683001935760f68d5c9aa701946a94d4b80d6352a689c3e31a2534b61c78d2c9a4b08946924d958af608ca688c06b1a21173e1c885ce8cf30e3433c4cb380fa32ca095c1f1025510de1c88436840307b4100420383da080a104c1ed0411092e112824a875f0e341d743b5871a0ed21e6c38f07990b2611582c8842b07bc10a421b83de086a109c1ef04250ec61c683b0875b0e341d64c9580fe325265dc38d197531d62998c749b27115c1d84d8386a60d3c1874c8b830600a2152c3ed191509562cd821f1b06095214fc29f06920a926c8c4051959363e05980f09a7700f469d4d8d80e6362e2d88cac9a8b35141dd4d558b12) (ReplayFast.packedGroup 6 0x16565788a85000e17d42ca8ab1154a2ad401887019cae16d4556408b8b12022a2cac5f515e22a1400385950e02017c6da8af28b2b165472b8b0c8b2b165458c4b31994209fa578c5fd16052b3e0d28ae4954300b42da47018b72146c28a850f0a3236646da85f500ba016402d8b53164a2b145738b91060a0a122dac59919f916566da85f500ba01645b08b291c922b22171cc89080e0d5c1a882b5112901560598700800f07c40f98055000e29fc5468cc7150e364c2fa8cb9152e1cf40f981f1198e2a1c2bc8d270bfa2a3c1718a90800f001c57d43bd9c7a0c1e21485b1194d001e71e835703e20d2c0f681f3198e0a6c0038aa50af200c4183873d0e8232e418a823500020b2c0d781b9037e2a8454f839580a234aa183c1f303e2331c55285790bea349c2fe8ab5155a2abc171c3ff1b15001e2c4830705c6001a183c1f303e2331c2c485f50bfa2c745e6808b88aa022a171c5791b260a9665e8e64800f00b46c98db50bea1af4360800700be017434b8315018a10e42f082a50b922d4a02ac0551c790a9617185b10b6a2daa0b2c05f0779015602a868d062a32443a08b6919bd015615285950aee0154648873d0bea337c7328d270b26166c0b282e3155a2d4c5ab8b251aee0c1c6dc8ac485c7136428a851903e632641718b3109a62dac55b8db31aee2b3a171c3cf194e399c5774165994e2cea02ac0330aee0e5439083a109ae123c57b8001010e06bc02a805d03da2cbc6ac8ad480ab021c02f8001037206bc0f881f3044e099c0b28ad900aa39c20b2c1ed03de328c0b282e315e10a962ca8a7f15160a942cd8a8904ce2a1c6c986c10df22da2152c0390aee07c40f685bb054a1cf45418c9119720e8426b8dc7091e2a6454382e3009e05a22cac57703e207b42ca85bb054a1cf43a08c9119720c546d88a7f150600e46e383a109ae2a1c2478a99009e0b9c0b445958b261654739868d194e39ba739cc9116d139c61c780289cdf36c454b4b698b2a164c5b48ca7152d2da66a78667194e2da2736c5c91a1139ae112822704f939a62c48e609ccf06e400041a583e207bc26581a49ccb165c2dd456f84860a6a2b6c1f103e615b42b74e638b12104c730c4550761397e02f8e5d838602222b2c1f103e6159272dc61d0955396635d80829b8337046ca4e3d9c7a2c2a72bc4071b15395602d81b10105239e1a581ed06aa24c44f7813d11ce273c19882e891cf239c4984e5381660312728cb0107ae2c2271ece3d0bf22c22727c3d107ee36bc5a84e4d9c9a2d341fa8b4e9c9b0f7c1f18b589c971bdc0434e4983e607bc15681089a630c146984e47821232fa473c13511cd39160f981ef0211339e1ab835119cd390e68280868fc70dcc1c147e183e207cc3f087e300511f960f881f30fca39063f380289c7f043c6444d2f80be16642bb8d2f010d38f6287834b1c77194433547d183e207cc3e887cf005138e612c825b193138de0ab833103c11bbe2c48587094d1b6e1b8830107061b6c3774e358a4a376a719cc870092381a718c197033a00a2717c66503d2149433e4e1785ce385a313c2910569186630c86270ae138b61bf8539033e085a715c37f0316084a714c539031a0852713c539031a085a712c37f0336084a711c7190a81388638c85429c3f163469b83b31c3b037c1044e1b8a2e144c2694c4784223106358854096f331045bc83d9188d137624184dd0931381e29b8e069c33053c1774de786920d1412c8de69c2f163c1254e158a6e31b215bc25904f50ace15b834f0565384e0a88d5c9c030d947004e1184ae0c4a707c2571b060ac2706c19103c5141e34485069c171d9c3374e0981b2321a703c36d18a53816246812a9c070dec3384e01829e0802651c30500f6328a655c0ed195537fe19c83009bfb163c2c5866a9bf70db41024df984c234826fbc3750cdd1c5e23c811c89871c5c2614df581a603240144df3847209ea6f8c589076537be316816d062537b60ab84aa9bd71d843384de9891204aa6f3c0fb055d379611c8de30cce0a726f1c23905d5378606b8c869bbf035c1004ddd82ae0bb2322c0db054116be2d786449bb704cc0fc4dd9890a129a6ebc15d18a53756319866e9ba703f415a47178e2e1da26e8c0d7040d373e2538dcd80a235c26e5c16d0c5a0c426e4c257055d0f2603e83c899f301741f185a5011233e41de4dc78b0208ca38dcc6b05a21c6a6e2c0590105370e0de8bd31b831aec0004c6380ea318a6dfc5a504a536f668182329b770c5400042c982460b226dcc077172136de09281609b6b00c46818d929b672e44156819f021136c60e180009b5f01e46c548ab892a22aa6d6c59b0b7536ae2cd8cde83ff01240ff816918f233426d4c0b3049e19de07781770ced369e3468cb90e49369601783ef0925368e167822e9abf16446af4da18afe0b540418d9f8d7608d2235c58108d5367630182c883ff01240ff47158e2a12fa6cbc04d075d364e2bc82329b0f164402983b49afb0d0c37683829aef00b46b1c059010d357e02983b2898b131c262851c97432e8411a4d2f862a34ba6a9c3ff0e89352e2c084929a8b16046754d3b8b0a10543a24d3780a2367a3a2c04d0e89345e2bf82329837161460d4ce98b3e094a670c07f198533062cf873698d70b446354cb180fa32d263dc581073d30762d58c1c98d7))) (q (ReplayFast.packedGroup 6 0x1f444b1ce591b4524be0438dbd0d1a160465c8b3f1b4629f2473c0c1000e2a24135839c8b8f169467e42378b8e08dc3f0c1f103e61ddc6638250846f171c5448237155a0f7c71e8cfd0b261674238cca7156908de00380c115120e7411b843f08e238f42fb8b470def17242d385e688e3171c01680c1046e10e40038a89073a38f41ab81f1069607cc663829b1ad217dc2388b1d16a6017c54d45c7846e07c40f98a7f087e2a3466385c7150d08de00380c115120e7428d81f10a1e07cc11b86f7150e331c2318a8f03e607c46638a8d07a6299432d84248def08dc2e3c5c70bee2a5a2e3c34b06ae08b414d8e3d000e0304544839d0b0617246b48cef0b8e0ea632e827a846f001c0608a89073a08dc32d8e4c846f03040038a89073a08dc556805f03e207cc1d48aa5198e094455580870d1a324437b43a980be38f42c18031010e1a343458c9119e231ec55585f7156a17242e38d11154d08de00380c115120e7471e851b06ae0d2c287802d12c608b411b829b0752118c59e8d69185a2d1a1d4c0c112c60d2c1ab822d05362a240f6892f1262222c3f089e5022e01441d489ef11ce28d456c492f871a0d2c1ab822d053603040f881f3125e00a408e8774925f0d2c1ab822d053600b40608a8903da01441d383ab111224bc4f48117146a2b6409a813d00021aec1174a35805a07cc0f7805f185a36f404385470d1a32e41178109184604f456a8adf04ae2e424b1c0c1000e2a241ce8e3d0a360d5c1a585150a1e146451a829b1b32017c0168583185a021c58e868b0b9235a46788962946b00b40608e3d000e2a241ce851b03e2143c0f98cc708c62a541358b2500ba021c346868b0d2a17bc7298ce914692a5602f851b0182143c0f981f1198e118c016800715120e7471e8087185a1a3434a8e53146b09ac11281f103e628d46b4823b0052171440e4a358a360d5c28a83510a1e14640f981ef0562391a4b1ccef0b8e344458845c7871a0d5428c85c71a111bde54c839e873b2acc54a8b5b16a22bc402f83df005a146c0f881ed0a1e07cc5838b1b044a331c2318427168a258c4f2881d0052013c1218add146a04cc09e80850dee0e72583caf100be0f7c01681f303de30b40438dbd16c61a342a386951ca62b2c6118109055a2caa578c05f07be00b40f881f3087e2d146638b1b153736f454cc54719f92a260038a89161108de1f582369527184c3024a8b95162d0c1f58b5895170fbc1fa8b3e9513171465a4a839666070c5a14a81810e34146744a7d80a22b6a3e8cadb037a2cda39acb2707d62c8a33ac05d1ade33a22e3c6130c8e181211bcdc7191e30ba060c00701822c220ebc1f103da013c17081d702c103061a5835701820a6c1e6823706a20ad411281f103e608ec01481130ef909460168033155508de1a5835701820a6c1e681f306ae0d440f7810904d60ac2060c3cd1c7a08dc060835706a2171c15882b504d61ddc32d864704a1171e722811311050fce2ce8cfc857b16046de4251983a1e345878b0107e62c1a11bc5830a1e146422a84151b9a0eb432d8e5a81830f3471e80c114fd087667180c481832a341ab8351018209ac15882750cce2a2c546850f0a322a643e8804f047e2a0c257849505a628220f3c32905d9030654b8583150e2a0421c85e10b8e03042c18a87150210e42f085c70b02087401c838506960d546e386b904de2a2c33381e715320bac39a82d10b3a08dc5478397081227320f3c667153217fc3238a9a81832a1c2c0821d070a2a5c53e835703ce07b41a881ef15120ac42cf8dc7130224a435c827b018217bc39a83190cea094415e837306be35f2540c5810466160401c86bd0d821a5c37c8e53073e2a0460e8a8f0cb60f54549478d8f1a0f8c1ec8b428f1b2cf41f78b4e8eef00c40168aa48b2b0f441ec8d8b16a113260278e16879b001c1e68b0887e7017c67d8d1282cb12cc0b243cd8b4e329c71e416f8f1e136c3c640079c7a0d5c0f8834b03e6001c2ca816f079a331c14d808a879b0f446c583cd07f20fc41f28b56879b2a3c1eb8a8c82df38f42ca85c9000e0f441ab81f106960d5428c81f30e020e342c48cc7053605bc53f8a87152200dc6c983dd07e61af45478a930d2e16c46d783cd1502045c2648e530eea10e42b883ad0c2e18120b7c34b06ae07cc0f880070e02331c14d859507a207bc1fc83f707ca2d645578b87179a2d3410e8d931b5e0f3435c86c1022e2b1c26583150eee21d4059805915d205bc6e247018e020fc41fb8b3e8e032a441f48a8c8b2b001c1e885950e020f9459d85b91661165600385950e0317d454b459583e607c466383f1077b17d45a342e386ae0d440f981ef021232946964007800e2a1457885950e0200b41de82e316d716d459d42e3877a001c5788b0706ae0d440f981ef080e0b8c65685b705620996084811282ff2b3456f8aef0e72047c0d88b2d02fe0bd41324b618bea2d825b4c05900b62b246598ab8967717d45a943bd800e2bc42ca8b3b150a1c040168e3d077a395c65385930b662c9402e8c22877b001c2ca8b3b03e607c466385b9169e0ef46c54b579686395c59e4b3b950a001c57885950e0200b40f981f1198e017c04383150e822cec5a18d270aea194c5a44b3b950a001c57885950e0200b4697470183e607c46638ab1155617d455a80330e01) (q (ReplayFast.packedGroup 6 0xa6458a8ad30b1235541da84a308550f360408b0b03da07cc51a856d01d60a645e68b1515a616241da8e63094a2c643818b1f079a33fc3a141038bfa040c2da8b0b03da07cc5a6845b150e04340758ac50532016458b86599b4e021a081cb0b0b92003c5468659087203540818c91152217f451a4a8d8096003c069810319721c94579410382061a34043410383e607bc02f805d00b22c9456282ad020519660258049009a07bc32c868d010e000402f805d00b606bc59e8ad9162e2c9457385771b8634c459a4659961632e432c8ad7162a15e411a85e105aa161c5a44659992215dc2da8ad9162e370c4558721166a2d5432c8b4e93d301544f48b6a8adb28d40f681f30ada039c075810d15030a645e64a3588b6117c59f49e9961600ac01980310bea27a2052c51b03da1454287851903e636640528b3c93d307b40f98b47014a2c722b6c1ed03e62b0c0528abc873b043464440a588be022e14c80ea80ab001c02a80770ada075c003805500ee15b458580a5011627a451a802d073928d600380570de927a6003805715662cac5b1802d1501022e003800f011627a451a8b5093d30f94546456d814a001c0078b0b0ada2a3c04589e9151a2d42547c055000e01dc0528057151e2a540038057014a015403b8a8f15422a8a547ca9716a115b605280550ada001c03b8057151e2d4454acb25152a35d2547c00700ae2a3c54bcab3165600b42d28c22951f001c02b85fd151d2a5600380570d9a0c54043802d15452a3e5578b27005a1bd67218d748adb15b45ad83e516990156052800700ae2c2c02a86f516a22b1455680b3151a35dc345869b01e12a361fb8b4d07a20fc45468b3c8deb001c02b86f507ca1664613859907ca2a746a08a8e952315dc1cf472f8b4a1cda37acacb1566001c585800f146a015c01680870d161a6c6c74055814a001c02b8b0b0eee022c043868d197201545a88725162d01563bb8b0b014a022c2da8007010209fc12f807b00ae1ddc58580a50116021c3458cf10d1a32e400e8b1b15662b2c5768dc71b7a01543978b450afe2d8c5b386f516c9022e6858007001e022c1f28a3593d20f7c5ad408b96a20fdc1f88b4d167a022c59d49e987ca0f8c1ec8b5f1cc62d12052c007010201fc052827e8e030ffc73440a586a2001c03c835700fe0abc03e805701022c2c14187010bd202944f48acd0bea2b2a4f4ca8f0d1617bc0eb873919822d8a0ebcb2b0bea2cb2052cb0b07a22a3412889e9146a0fc40528b2315ca075c39c8ad70d9a0c5472a4a3593d209445598aed16562d1405983ef146927a656583f115851c06040800700fe0a0c03c807d00ae003c4f4870115960fdc563470187a202045858a9107ee1c041fc8ae9155e2c9c6f88b59005a02cc25180ef15b61a2c72a4a9195662bb45958b5b005a02cc1fa8a3581de2d7c34581d71caa2b724f4c07900fa01fc02b89e915662bb45658a35165527a602b807f00fa01e42fe8ac715d22abc5938a8f005a27a2547cd77154517a62e485b10bd12a3622a8cba8e0716241c68b1907f2089c28d81f10a2a143c28c81f300a2201c0148d9900f6166457081b9096e2e3c3818caf198a37c41da845508552a260c981de950f116c68c410b9912042c0034a7f837e1a3a53ec57f05aa2e8251ac02d1aee27a605980ef0d1524be0db82f71b8a3414127480783e207cc113807f00511f862c0803f0f3f340c675478180ba021a077c21f0d3617bc129824f01de153c0bb86728eab1594656456d87be393a15ecb5d19d22c9a060cc5f070502961f883f9168502761f18754807306e425b8cf8800f001c01c80ab014a0d5c0f8834b03e60274014822505361dd204ec2bd000e00e42058e3d11ce02b4055842307a20d5c1a5876d15f62c245808577013a0a6c3bc409d84d209cc57a8af700d60c7c12a40399c7a001c15e88e706ae0d2c04e8039053608f411d82390bb2089413b82730aca15b42b8838f103a07c40f98781100e2bdc05383210f3d00e671e8007057a07c40f98039044a0114134827700520e3c47381f103e6030440e878081830d5c1a8810f055e20744df40399c7a001c15e88e715f6001c15e809d154610e401c8af31b8e1af434b8e53018111ee01f85810fc2371a060ce3f1575027600380c1057a027423d47e5925e1f941eb83ed169d24be59e8b4507c22d0a3f2c7e516a103060f881f30182156c2ae8028818307cc0f880c1005215a471e85e103e607c406080290aca38f400382bd06ae0d2c14d826906ae0d44497835706a20ac43fe492f9c7e0abc2f540c19c7a0d5c1a582250ad60302473c589008e105c730481d9ca22bea3f2c3d516bd1f86647839e8fa30f741f48b3c873b17d455a42bd800e0af4113834b06ae09a414d839d013a22321cec1f103e6390215ec39d1912001c15e834b06ae0a6c04e87e4873b0d441ab839c879b2c443a98b1a873b0abc1a582bd0536270a15ecb0303e607c4663851b0a1e118c1128007008a00a415e8aa303e607c411280450052331c57d843f07a61e14055881c857b0e3c58040c185361782003c35706a207cc0f780c1079a001c1588109046f045c44b4007818208dc5488a89169a017c3f08aaf000e0e740f881f3044e239c5e6826f166e1f444978029071a2cfc1ec82bc925f017c497805107b22cfa3e8cb3715b6) (ReplayFast.packedGroup 6 0xbfe038806d16561b3c56542bd801e0104003417f857a02ac0bf42e383da07cc171417f961607b40f9817f05c70a6407242bd82fe0f44055823684a32cf459186cf158508de0f681f301ce10e411b85770356207a11bc5fd167d06ae01f83cc834b22ac16a868482ff0264003410386ae0d44158889681d7044454340a580aa2a12045c03f1a8901565858055014a040c045865b0f1a0b8c726408b814a02041ab8351071e201c075800700f20abc11b838f014a201c585805502060b8c0458b2307de196c594408b80aa040c1c780a5100e03ac003807d00f22c2c1a88357055e0af4171808b0b560f440bf80570a2a146432d81a50c9e134c1e341a5834a0fbc5a38a830ce90696575892f167105fe5618abf159a2ae41f78675036e2b243308ac081d7040c1e88b0b1aaa0e3c052880700aa02040f881f301d6307403c8a8b005208940bf40eb82060f4402a8cb1071e0294403835106ae0abc08183d1161635541aa80eb0e6a2a2c0d5831716060fac5728b4b05fe283a075cb0b071e02944038055010207b40f9845b01d60a641d44103814a2c2c02a835703e207b41a881f3034a0b8c0458103071e201c2048c1d055e17a43fa802900ae01f4128845b01d60a642ca425186a20d5c15787f30fee0d54043868d0d1617bc34d825119d22a9c55f8ae3094a19741868a0c84a3146c28a850f0a322ad45968cbf1b522bba0d2c1a50207040c58041a5834a029402a8b0b071e201c6ab825108e22bec1c781f303e200a4112858288e3017457a4251834a01545858d57071e0294403835703da0d440f9805700fa01e415782bd04a20a6413a80eb087215b401980870d1a1a2c64885ef0ca211c22b6cae516462d1c599859f1a0d11c6019839f0a8e15f41298b2e857b16ac2f5425184a217dc59f82bd0066390a128cb1d0fc22d1a0d2c0a501020d5c1a88007003e06944038079055e08da0d2c103000e015c585805501022ab401680870d1617bc0d28077164a33a437b8b52834b0d5c1a881170dee0ad444b4103814a0154585805f020600b4017808b034a09443bb8a9f155e352413a8ab11552070c000868b19e2351c55b85a90bee11c20d2c10300622bcc58580a5020600cc0f681f3053215b4075408b806200cc0f681f305c6094458a845b0115040e2ce8055034a09ac02f8103010d167602a86f71615165657d85838fc22bca252c0b30ced06962e381a4879b0e7c6478cea85c7105473441038d1a1a2c65c8cf10776151c2ce8ceb1639029602a80a502060b8c0158b0107e62c32171c00f000e013432d878c8207015408185ad194e2c2a081c103014a2c2c02a86f7001e001c0268b23164a0f6401581a587e62cb2081c00f000e0934025805501020ea2052c00f000e015404080a5049a06946a6805d0b56012c024804d0056005400780171616160c545810305c61f8456942e3809a2a2c02e804b0056021c346868b192217bc0eb8da50fc22c620ebc54704a5040e545805d16162b5c58a81030cea36845a38b490b9215c43008b4b0b46308a052c055001e001c02580a515ea075c026802b05c609bc1e681bf00021a346488cb9094a2ccc6a58b12894b003c003804d009600ac2528b151156194458f44a5873a31ac3288b48879b2d0c58c8b39077b16046e1439d8b022f4a09bc13710ae04d44344137827a04dc42742e3801e001c0248ad083af003c6a641a5801e001c02581f10a2a14640f78ccb04f60cdc327832d0cc2068c269417f8cc209ea081c1bf034a2d0a052c00f1ada01560408b0b00aa02941e88d5502060f941fb83f1146a2cf40bf800f00962cc20d2c1af03622b3a0bfc38f161607b40f9880701d62c8c14c859b162a1cdc01886f30e49040e052805516160f446aa808103da07cc5a283d907d62d445ad838f08b6040c40383cc82070fbc5af83eb16b60f645a8803307a20d5c1a8800f0092165456e8b6305c62b2c15a80590206020c33a868b16561a8c2db875f192a32cc25982f51a662bb2081c1af0362069457640a5961201540408b0b03da07cc052838f0bfa05fc0158033006200bc4038a35020603ac2da8a8082ff17f40528055161605fc25281d7073a12941c788071c9201340258ac3162a016432c41d780aa02940bf838f03ae201c02683bc83af015405285fd02fe2c2c0eb85b50bea2d720ebcb2300ba075a2dac5891aa512965858a3503da07cc007805700fe01e407585b505321c0432c8b1482ff0294585835706a205fc252805700f20abc2f481d68b6b16d459344a582fe17f40528055161612941cec39d164e017437a439d86ae0d442f4839d055d16d65638e430e7112960bf85fd00aa129402c81d7810e1a2c2f78d7503ad05fe02a80a5071e201c02485b7161605fc2fa8ca715bd05fe052838f100e0154025807f0bfa1c0c346868b192232e42f786a30e4205fc2da8725179916d672b8725163105fe03f838f100e012c024808106ae0d444f482b5192a0a1418285b70b6a01fc2fa8b6116ba05fc20384b30ebd27a607684a48e0716dc03f8087000201640df85b51c9212962fa84a48b6b01645b48ac6894b146c28a850f0a3232fc1ce8b5c879b03ac14c827e82072c5456b858b0532092c1708282814b01540408b0b13d2040c0158033006200bc05283cd08da12942b6c45f15f512960f681f301d6)))) (q (q (ReplayFast.packedGroup 6 0xdc41ba8a6295f70cb41874af787c6354257ac251094d2af61bf8abc95e7095c63e4af18b8a0a0a577c31706a6113a576c2c5089d0c0e1bc863306061672575c261055d2ba618482ae95cf0b141ac4ae598ba1d8454283531419011602281e08a530d84294813d03f12b8e1b88382941b0dec50646f586ee1bd2570c59d148d2b7e35681f88d5f1abc16b461187260e34253460b857e0d9c30f832905da0bac227823f19b9152630885490c152b76176804f05d52b6e021827a81d3006400780e895b30dec1074ad786ce18a4297866a88130dec2044ad586f60842234c52d08d2145c2574ad38522033c6cd4ad1850e0ae2567c5e301da0aca566c4eb090a2b2e1d28c9a9593066c6fc415982b2092612482ee958f01ec1594a8f951e19c2310c229044e0ac230ac2bf0c4218543514ac5890a13ac29683a5094d2a5e0cd819500510bf61bc847105fa083a40fc04900960bba3afc049152d1ad629a8365103d1a1635a84cd03910b762b2836503da14d45ce82dd0b6a1d7c34244dd8c0e04b426e415d8c4614c40ae4a8586f631743b08a848b1f0ba42c782ec8def0afc37b4ac3839204b4703415d82ba2b020e2c6b5099a071254ac15315292b062768c60957f14e410d44618a5a118255ec539033e086a55dc24d04f52ae63688382826b14a409a4ab78a520d7c09ac13503f101c60368071055d2ad60c78df895670d8c1218a9c9563158c2b485e6951718b40b68a8a955f144c06680bc955b122c31b86150c092aae27a84d495530f5c5bb430d857e0c32553c397187d2a962888216954701040574a8786f616740be8a8685b70b6c1ac4aa180de06a254fc04305dd2a7606e829a8e4314c43904a9b86e20c7c1c14a998c46055c1774a97847e0ba254ac23f05dd2a46036807503b92a3e381876a951b06441e084d4951711c4543cc5b041d2a162388dcb041d2a0e27e81e09503055c16088aa946b08ac3bd4a0d9c0632ac10849e9851e0d62122c363048a1884175492f8312322a455c1831bd121a62778485175d213e0f882c118dd1fde08087f69043090c0a982ee903f056470e481d828e0564014475d86a60d241ab875c8133096404c8280900f0d4c1a482ea8fef03fc01447f5828600a23f9c42b08aa10a23f2c2bf0fc9181616186048fcb095c18747d18b8a198a3c6c23905dd1dee16080288d9f14b41d286cf094d1dde12c810105651d7e0a380288ebb31e43ae83588eab081c62980490eb11ce6161835885470a8c178472386c61c8a39bc0c119b11cd602683b48e470a7416cc2d906b11c860ae82088a1f14c428745d1851e1742352c4f70d491c0e34483828e031bcc6bd46fd86d2038c15046f786fe0d622b2c3650ac91bd60be820e8d9f145c23046c582ae12b2352c3a509591a8e2b8863d04c60c3a347c2bf0b4d0a8e1a982a28c7b18e431e85708d0b0d9462946778076368233ac66519a519be02e892e8cb3017472e464f87c6397a300c581176d17a61eb86fc8b6b004469441e78c46079a207c58d081d03ae2bf80ea8b530d846ed45a786c6378a249c03d0925168e031825285130884144459f83661b122cec3791ba90bfe27d82fe8b2b01ac6df458787de353a2c1c1cf194515b61b48dd08acb14c46eb42dd83da1c8a12ac58b04a9048e16e8122834b16340d244bd883a12f228dc0531a49146629184730a85145665d8d550535143e62982070172327a252c15b0411079e15f815d03cd11c61bd866e88d70d9c22ec1570c520bb2227c2571a41103e1d685351c3d102662e8761041e0bec33743e781ae38021e6c5250a810f2e1b2820486ab05cc10743518a821aa4337431786fa372217fc5090a220b8e3118dec857b14d4103425580960a641254251889e117428e42378b0e39b210fc0310af21a3a091c1231b39076602e8d748357324465c846a834b01443524105883a0f2a081c06f024207340d440eb85aa08d2052c3a50859015617b8254800f01d4084400380aa2a1400180a51616040c04883d1057a001c2b280eb1aaa32b40828b4f169a0f9c59e4105820a2d0c1ed8b3e820b0f541e98b588207000c15e809101560d52001c2bd161607c40f98003000e03ac68c845f0206089c014838f04e2087a081c003000e07bc0828003057a07cc1ab81f106a20abc3bd877d0051000e04c8003000e01b41a8807106ae0abc44b4003857a029458585150a3203ac1718d55034a1594039807100da01bc268800303561f942d381028357346421c81ab04a1069658582bd1aaa0b8c07581a503b202bc10f838f100e0cdc13e421f9a322c2c21c82e3014a1f9411b8b1b168a06ae2c081aa83b30af468c8b0b03e607b407285d900e201b46738102834b2c2c13886f70205042e2c0803f03490296052810b00e6103c15e875482ff02bc0ec827c82170154542817f02162c2c15e82ff043e001c6aa831706ab07c40f98821104600a218bc7d1169a0f5c59f421f85fe05fc10f85fd1699087e0368abb021605fc17f807100de015c18b838716160f5c1ee8b3f164e2ba42c48cf71aaa087c3a984a3155e1b1c6a18ada862f024445842ff857a042c32d8b0b06ae0d4447380eb000e01c403682af103a024444a417f8cb62c22085c65b03e207cc1e880a50836108415e817f16a20bfc0858b2b044e00a4055878a82170bfc367810b1595) (q (ReplayFast.packedGroup 6 0x2e4432386510de609e4138827704662db41c68b6f0b4a01ac04682530d8e32e42b18c1f187231142bd8c8a8ac71bcc5c8827104f20f443238b6d04ee19445b785a50ac601ac12986c71972022c5cf85a1821e11fa046cc431852304c61d8c4b007e1684046456396da08cc3798b9104ee09c413c86510c8e2dbc2d2838d0b461b1c65c85631912310a2b1cb6d0de62e4413b827104f219443238b6f0b4a168c3638cb9071a17cc2b1857b0462329463d8c388ac71bcc5c882770ac615a42f38c2a96df0e346198c31183230d461b8581007e33ac16885ff1645041e156810688b70e0471342338de60f44119811108b61202580c50918a508ce1e8847f16e2302c5b786f3021e10e45b6838d04ee09c45808b8317b608cc5e74b01974e2df45cf8ba51602371a5b7cb6f07a212025c8cc0b16e30e345b88b6c96df2db4379838d16de2fbc5e783d704ee302a5b7cb6d071a2dbc5b8c3d717dd2dbe379810f16da0e346058bef172a09c46528bda96db0e3c5fc4b238d7e1d2c304481190221ef409e8aec8e3f1874380c38d07262c8a379c38d0de61c041ea83e316d91c061c78b6f0de60e341c783ef17d51bce1c7838d17de2fe41ec8b7085bf0ddc16f46cb871e0e4c5c8460d8702086217cc38f0d960be432886470cb619745fe8bff17f22f842ff83ef16de09dc5e582d10c1916863798c6a85f31b2c1ea83d90c8e194432d865d16e230346078be50b4209dc1388bcf17b600fc03582f90e0231aa365c38f071a2fac32886470cb619745f98bf517de2f7c2ff85a107c62db41388bd900d60be43658d7a8e230e3c1c6871117d60f745f8471187a60fa45fd46cb8d961c7c3884aa987e22aa2662c22104460d0a417c38f071a171405684288f530dd41c1416f905e211c272816f0f5120be26d84e10f4e05be054816e892b11cc41743a3892a0e8a35dc57b0d7533062e485cd0569320e2aa855f0bc118362bf803f19061832616c05907ee021a5ddc05b17751e7e02f80310f3d2eee01881b7011112de3148c2c88f710fc23d44b5896a2eec25c8bfe896b12dc25a8bc094cb11cc5324cbf8af633aa26bc4fb095907560ea84d68cff06ec33f4cbd85ea12cc0814cb180be00bc0de8088995b01fc72b42e785ce0952655c63b099d32962d285a319471bcc0454ca180ca35e2574c57707ae349a306c4910afa1832388c4b50b4218d236fc35315d11b762a08cd515c5152e17b83230dba1b7c2f7854a8dbf1b7c36e87490bde1c42119c0371ca61b2434c85470d8208ca2a6c54d0c191b262d18e530d2e1b22041cced0105326e0168086991f00c4043460f8b4a183a645c2d104611c46306854d0e2132266148c3b189600fc6354c839a1e08d263dc2d1188931e626d83cc96772cec6fb4c6f9c423142354c5430d5211c2630c5170a1a129a62dc52d094d311e23a88ae8a93343c2a44c4182e20ddc16c4c2f8022003c0518b2c96070aec5814c2d857e0c9c6ee4ba18c3e2e82613ccd50a89308e292886e8c4b176c312866a95db0d840fc464f8062193a2dac1ed0b692a561958aec91570cc454a4357828a22aa0f3c36503cd03ae01d80ea86970d8471a400386ae000c2e9834b054103be03080ee97a70d8c6f242f186ca207451a82f0976f0d7c5db4b918c7e133a50acb910a8120a61ba8371142920965e9882909b6209254cc33515312f4e26f84e3108d2ede55c81fa830f050c0c3435586e60d525abc37319e52cc6394854285bf0b7c2a146b188be1ac21d7cb5716610a8e15183ae97430d9c3354b3b96761da25c8cdeb0e4d2e1e092816296b708945ad4b778a6e19aa5b5c4f908552da627e842a96cf0dd433a4b65903e346a390c3650e411bde0f786f696632cc442d4b63853238625b0c1a309a12d7e05f8b5d86be07ea5adc22905392d66291852114352d5e27384e310c12d5602f85e88eb3207c3ac4b538ba6000a0c3c48d030d2d462918521116d2d3e65d83ad0cf2163417747558a6e1d525a6c97909ca233a5a5c5250a4614844b642a380a60a8a419c5230a4220ca5a4c3670c3219aa5a3c85109ca21fa5a2c365146a0bb4175822510392cfe1128b3e9687035401441878582061a3fac0490fe92cfe113827a8e6b16241d646b18b121cd216fc6b1041d0b66620820e80cf0b7c16c405580ce0152151c363009a01441514b3d8632078a186c07500ee0c323bdcc790ef60d6259dc6e90a852ce603a806d03c10af606c82bc966f0dcc2a186b104212cd6060821096670dcc6234b3189ca22ca506c76118ba0a2c1be8a0c965f029c08d4b2d89f632740f242d78c0e0b5a595c18f04c20c4a594c15104111aee04486bb19d52c9e19682571b060c5a54ec23b1539080606e814d04012c9619b81e2964714bc2534b1d8a6a053458e4aed830a2bb2252c53106d203742524ae586fa2b920e2c1c5041d1abe15d86ae963f013c14d4b1d81be080a227c2c5065a113a16bc12d05ad2c6e7038e3302cd2a2e1be825706f6113c545830e963308f414d4b1786d60d62357c3610d5e14a258ac37b0e6d2c4e12b837d19052a3e1ba8a8e8db70aec36d4b119ace09ea36dc31b0db52c3662e8761141919b62f1866c814b171427b80a49617187463a4b0986422ae42d44b078476028414246af827a1aba070c23b01c20a7a581c17506052c065cc86b894c7) (ReplayFast.packedGroup 6 0x2076113822b1a79206e0538b3e902f089c00a801d044a2c447354811865a1f42407c025163520360c984b0900b187456047fd86c22c223fbc31b063e1e623fac015004a08ac11282eb05d2188c0b147ad8faa1e5c09987ac8d5f0c6c35747f1814208ec13d47eb8c522f0a3f3c47511611f7623989068faf0ad438f82ae8c430ad4310875e81cf006400780e68183030410746c58d8a32ec54c46fd857e0c9c17645058bbe1bf2223c4470a0a125a3e4c17309c20b623dec38101fa084a3ddc4e10a811ee6246819709a51eae27083cc8a7f02fc639449989b6120c29f8d810931059e14581668f4f0a2c2b48167855e31dc0b3829a8f4b0cd40ef45f386be17cc5f7439589560e54253479f98ba313a342c3730d0a083a351c37506a10a5e14a829706b1028e05180970051041e31f81931555012603b8106802f02e402480168c2f08642b0c345040d157e2af8329057e15842aa86a2846f185c11b47958ea634146e247938a4215023c7c48309811e3602686b1076a163433544378b9602ec21b4017802e318a3c5c017185d1e1600b8b4485e3005c1784783802e2d223bfc01714691df600b8b2c8ef7005c3bd4779802e1fd23b9c01710391dbe00b8a968edb005c4974615802e185216ec01705b91d7e00b87f68ebb005c3ae450f802e143a38fc0171cd908de00b82368d47005c351463d802e18f238cc0171c611c0600b8c9c8c33005c30c46f3802e327a0ffc01703fd1b4600b8df48d97005c68a4611802e335a2b8c0170ae100a600b80288a9b01cc6c8453b8aea153451b41ab8242073402181aa88870c6c5714441863e2c521c8c05d191d04a61ef879e824b0494094834518a50e361908bca861b005c1be828b057e31c442781f300061d7c014830d15d50be61a9834905d108ce00b80cb168505be00b80d119a1059e00b858b1cd9023623a8a64804f009c0468b8b087a2e22046c441088630fa013cc49171a10fc6214017802e20bc4118017011a13d426c8841004e2f7c2a287270fce059c4228841011a13642a287270ffa283440b4167908a1d846fb86331079038e3298c74804f1f240138b9f002d009e07187b91082005c11980e3174e05bc39387610e521ab4399868902ce37dc316835f17de31440fd8319025a02fc013837f03160c440ed8c2506260d1c1a9826905361f5c29487ea804f1a2405f8bef0632211c294802716da0d4c41e859d18e61f720b3cba7002e1ef44088c51066a187c09682ef04721fc2071c01705f214dc1c8878a804f203c2ce8804803f03f4715401790820e3400f84d9002e1e5427286cb0f75005e00f84d9002e184429d4017802e007c311853a802f009c00b80e302ce381a071cb71003f007c3c9801f071a1dbc3b68ab10da21df43bc80e3162615143bf872718ba1d8466c859d0ee614e43c740e388da038c3c246cb804e005c37987010c5205821c9c5250a8233545f7438d871a14ec00f879303ea009c00b838d02c6149400f85410e521ccc35686890f4e2fbc3b6831906be04d418f880d0d96206a1c6c525071a0e4c297871f0c3a13642578541025a101620287288e2303f41c0856985160ad22adc35d0ab50f4e62e8761189e0f4c6fb455b86420e0a28fc3811ba50e3e31f87b2803f0e3c00f8027190e2c6c29b8de101b2156a24ac5390c19007e00f808d071e14c41c8cc8701b22f3a1c7c7b91082007c04684d9071a0e4c292838f0a82194c39486ad18a204b43c6438f803e023442084d90cb61c442a287290d5a07d45f8401f90820e4441185690f06147c00f84f10a121c643938c5d0ec20e3c24a47198f06150429dc83909ca1e921c7c38f1bee18b426a816d189e1f2228fc53b02de1b445f943918a3e142429c8391104512562b4884d0f561ca4356849517f62adc3de44958e321f9a1c8c8330ad212541c88bf302df150426c816e892b15a44198bfb092a2fcc2a14bfb804e15b42ad8b1a906715a43c1c83307222e9a28fc1ef0da21e0c299852f0a3e2fce39486ad17e31e943dc8ab71071147e28f84950a8515a627b871e8ab715a42ad85e117410e4623b839097df0d7c3d44be181ae0a6a3d3c34b0a521e9a423c84d108e167440d4bdf88ea21025ecc0fd15792dc626c871e8ceb0de433a481190222132306c0fd0c190e461c8838d16e107de09680bf03ed2f3e2b4855b06da37842f086530cd5038e1c8838d0a6a038c2314b718a6a2dc2308c5310c211e16239878497970d5462f87e28f670cb4708451f8a3e1ecc0f68782974f149429087ba974b11cc6234b7587ca2dd25cfc4fb0e3d2e5666a8382972314242574b83884e13fa3d9c5250a461eca5bec37f03163092362c62309f61b12119c38f072613d429c823296e303642314b618c5a3092390c0d90e4120be27e882e8d970afc5b6401f871e009c00f839309e21b2c5b04b6f8a6a03641044b6d8c3e20961b382ec8f1b14bc257464d8c9a0a0238cc391071a177c06d8c8c8de70e341c9852f09511b460f685370f0517ce36881f88ac70ccc3c643ed8e321512106c0ed04190f4e0b6862d09a90be6046882f104505be17c838f071a15042a1846d084a05bc41242f9904a1502119c18d09a1023604683d307c208cc1c682f917e10f4e1c68233071e2faa119c08d07aa0fb41c782f917f502361c68bef16da02341e98c00811b))) (q (ReplayFast.packedGroup 6 0x18c4b14083976a00dc5ee803b0b0a02ec0748c0f083209c45b9826f17d2018c167811109420eb41d98439009a2e1411786bd0d821a5c18a808282232ed45f482cf16e608b460b82ef0cee215c02f81db081a2ffa074cbb5006e2f7405d80e9022204a626c808107ea06fc42d826f03c903a626c8bb5017600ec1e8841d08062dcc5ff81bf07e63054156826f189a215205dc46d0b5a089c01d80bb181e03a41e8841d08062dcc08e8bff037e017c1f986bb0cee30546098c170b92184435840e98176303c074811184e22dca074c46d007602041fa81bf023a00046aa868d182632e465f40bb88da10641388b73023a35546708c1317fe15ec094406b9a222ffa031c1c3037a303c6a48bb4806f00dc5ff806b16e6018c5fa8105182205fc0358b73006e2ffc0318bf5020a02ea073c65d00e5018e03180e71811018e0318b9700d62dcc01b8bff0bee30546d784110461039e0318b9700d62dcc01b8bff183a02ee32e8c1100e717d460a406380d62dcc01b8bff00e6018c60485fd1aca3042031c06b16e6018c01b8bff0cba30546518ce8811732e4045406b806e2ffc01880e917ea039c60885ab02220fbc1f58c0f181232cc60e8bc1172e02ec0358b84822303a45fa805d0fc1039e07480e717e903a602e803717fe03a4608811119d21d4c60a8b971b5e094e1ff817f8bfa3022088c0310d8e17bc65c86fb1b2632fc1e880ef970a355460940e9810208b412683a8817700dc5ff80bb0115039e02e83f10e4902ee02e8b0f0d721b042f7831519d2094c6b18c150b260f441f783eb181e302405d83c7098a116423c406b807e371c05980ef0d7100de11680e701d200dc5b983e3181e198455d403781d2039c2d2806b006e2fd401f83d5181e09e45f482530d8e042e65c8c6b0cae305a01bc0e907a2039c02385850766123c085803718120f6c6078d391a92305c16a8bb48217039c2c280e907a2011c1d9848f021630241ed8c0f03a609e469c8d4917822fa460b8bb50076047c0d98a7c8217039c2d2806b11ce34ec6098b851b2a2e4c35c40e981ce08b40748b730222302401b842302162fd44738d3b053e2222085c0e701d22dcc1db85fb021609e45f440e98b4a01ac610839081cf30443078c110b4a08b412683d107ca0f741eb83e116e630245fa8c0f006e039c023817f1b2601b435c8b970bde168a073cc11045a09345c2860f07a20f941eb83e116e62fd460780370082115c0bf80e701d2365c29883690946314a392c6fb0dff17bc0ec46fb80621a2c043460f8af22e643984111822208c62fe8c10822304445c28b990d72022c5fa841d1aaa304c13c857b197e2fa401d8231176a0b4469b8c16897b194460b41118bfa30443288b99182e1ae468b40378b4a04440878b85172e00dc2d186c9194a1b1c21c8bf5197212f43928c108217183c5da810b0df6305c32b8c0e8c1f169403581ab0d8e1bfc6bd8cbd0c1d17ee5ff8279178217ec5f445cf976a06ac39e4561837e06e45da80171781113631c82c7062102ee05d844d0b9d126e1b68b768897085410985090ac10ec61d883b308a6112c24d851c8f3b128c35840138026003c0d4400383e21b4400141a383460d2a3ccc37d05160abc130836b0f321b440f88ae68f330dac1be828b0006333c3d341b586be1bac3768c5d0d5a313c0da81f88c2b0ca430a478f89b61e3a1d1c4ef0fd50e361ae838c807b00f41d1479787d22aa236fc34d0dbd1e1e02e8c9a8eeb0c74581475d865e203239ac52f10091b6e29c87b8896f0d9c25b462587ba32822ecc5330c4911461a7875c886f114421b45d18bb2174232ec40b1b1918561be861485471cd4151464586ba1b6a2aec0371b790b8e27d82e288bb0cd422e422b972a1502114c36b0bbe1912012c36b004a08a4115855d162d15ae1b48be0803b00743f1421d806e0874675455d8f0e1574417837f0cba1dd41b78345045208943e78823053602fc2b5465d8f0e20bc3d88787105e37843e7455d8aba208c00a455d8f0e1fec1be8775105615743da8de1002915761b78345044e08a4112835f0aba0e0c05f86eb053631743b0865c8eeb0c64114822b002a206c5e9879c8cbb1efc42287ee8ad71fe42aec52b176d152630f8c74854b0d7c29581f884ff136c16c41a38d5a1ca43d540e589be0f32012cb5316b5008e19287e4803b1bac62e87611089005600a833710361dd200ac227002a00740128225004615740d1881701ca0ccc0b085490c96197413f80af07a21eb45d98bb117562ed45bf857f054a345a0d1c55d0f2e089c11281a31cd609fc19680ab0ad5068e3ed81a28a93194432a8e6a85ab0b542a480ea8ad71f542b541a38f3a009400a8161003a089432e86510cb61f3c41781a3175a2ea45e38be705aa1e623edc32d1cd6191c40e87ce8f2f157419983670fe915ae3cb88010ad61fb22aec015003a008c2ae83330c3e1e122aec775101e14c4426855c8ad71f6c3ef8ae309ce11d4613455d8ad615741b6866b057a1782426c0250c3a2c6a423c35f15722ada422cad5159e380a420c52507062edc37586f1017e317437482110a8603b441ec46d022d20e610880ed022d20be1138229070220ba3eac35d0fa920ce27287928fef14dc101479d8fee1e72400c797063e1f6a3cec80106421e72417c0fd055d208e2ef836b16b5) (q (ReplayFast.packedGroup 6 0x2f7200dc02f000230446a4802d17ae09d4040816d03c6303c5f481c30b0a01442018cc319c2306c69b83b300362f7460b848f0a960b2c28d86d702c100b60008c11005a2ffc6708048805b00bc0008c111a92303c1f1805f076e00c40168bc1096a06e41dc8088805b00dc5ee8227005e00046088d49181e017c016843900620144090826f00f62fa4014864f01621a3434586950d3600ec0788b968077089c00b80c5170900b6024802f000230446a48c0f00a2306c5ff81a5182e00b41378be8805b15fc018864f05a2367a000c02f00760f440008bdd00b22ffc2cc802d034a305c0bf8413181e014c5eb821f0e86070c0dc873b17d22f04678807b060a05946644053805a00ec0bf8413181e00045ee805917fe16641e8805304ce361c03d8be9091e19fc5e0402d82fe00ec1e8802f0826115c22a8c0f170a304c0318bd71b8206bc0dc802d1781018e22984570076104c1d2800117ba0204017805100a6099c00d807b03c61d6c0b1400180021bfc345400180760f44000839117ad00b60908051074a115c229875b19b9000601d83d10f0e2e14017800105c2095405d400197d216e40408001170a0a0c016803b07a201645ff805f1b6a2f5c029807700f62e5c5e081b700c5000602c800080b72f0400b8b9680032fa4000805b181d014e02c8bff00be1664113803b07a200bc587859104ce2fa42fa8c1500a62e1401685f9010e304c18a871f0e8228dc60b84c90c060a5c15585ec80a72ffc2cc808100760f442dc80531782016c607842b08ae19fc2478d8680b700bc3ce80ba80a700bc02881210052000460784a303a2014c6c3400197fe1664040803b07a216e401784d9038610ac0008457062a06943a08a37182d0166129803b805e014469b8c170aea00ec02d805916e601cc5eb803118d632e439e80851be2304c2f88c1501d2349c5ff807f1b1503a61fc83e507ee303c5ff8cad181102160398bd7007600bc69b8c1700b22dcc0188c6b19721cf435f874b05a2123c251853b07f2303a039c02f1a6e00ec18c85b91abe128c331405980b60164032c26917ad016602c8c0f00b600ec0178d37182e15d4032802f1a6e322c60b406599721cf43a1811080b300bc028805880b700bc02d8bdd0946357c01b8bd680b700ec18c85b9005e34dc331403b805e34dc60b857517d200ec5eb82251abe123c251827304ce303c5b98bdd07f236b42fa873b0e7e1d0460a85ef195e0c543a98787172e2e146d780170ac212d4274403b97d200bc028803717ba00ec02cc4a31be202ea01dc26d16e600c401d802f181e01645e0805b037236d435d80ee80b3089c02881210b06073c03d8305035200a429c8059093e34fc267405980a219e4029c5b519b900ee01d8049806e2f7201dc26d16e60f9408840399a7e2f72017c02f00922f5c029803b172e00e46088bb500b2106c69c8c1702fe043c139826903a62fa45ee859f178101660178039182201640248bd71abe32ec2968e5b00922f5c6af8039005e127468e402f80762e5c01c802f17fe3044039808500c901ce0bf8c10805f2dcc01c8c1102fe00e4608804917ae01cc05d8bb5005e014c01c8c111cc629fc6074073807230442ba8573182e199c609406587fe34b2024c03b172e00e403280e918262dcc01b8bdd182201cc5ff83e50bfa017c6048db50bea2e1460a80b9021a0122039c03717ba304403985b7055a17aa032cc11008f02ec473817e807700e4608804700762dcc02cc41702fd00ee02383d100ca2f5c01b8bdd007230445da803b00b2358c6da81050d1a2e146098cb90d6203ac60b823700e5041601c80e98bf23042023c06517ae00e4608804716e601642fc8c131aaa2e146da81050bea0f940078c151b162ffa023c047020a03a45c241119a7e2ffa082c579016608742fc84391ae2304a074cd55017717e46094065807230445da859100ca00d40178b8516e609a45ee87530d9a1c1405d8bff0c4a302420b874480cb01945b9826900ca2dcc2c8803918222f743a986c70d9a1a5438280bb17fe1894604841719761d1421c8e53170902ee01c8c110a9a02162d8807280cb1644029803918222ed45878063037a06c40df8be91782303c1338bdd0ea61b3418a8c2d0f0230241e883e507622ffc26383c880c7018c032825317fd019603183d10f2a2f742fc8bd5182630542e485b30bcd018e6e2868b19e21e545ee8cbb1a7e2ffc2fc8625182611546044039976a00e45cb806317fe04145b9802f19c22f7401b8bd7198601f45e0866f04ea2fa2031c039172e2ed40328c091a7610545c28035010a2f7405d8cbb00c62f5a05dc08517ba34ec5c280b30872115460980c50d321b041358d9517ad021669d8b85082a169401b8bd7197610e4364406580ca020e1388bdd00db00dc13b8bd680cb2ed401c8b9700ca02145b9802f07be171c5ee80bb0cc22fa4658806d0d1a151c65c8082817700e4236811b16e62ed40948c0e810b0f4420e841916e6303c01785c7037e2f74042868d0d1632e467883bb0a8e020e137826b17d22f445eb406d87be33f201ccbb5010601d4036807900ee2f045b98bff17ba00bc01c80ba8107020c05dc65b181d020e6618bff01062f5c13b8b7304d62f745da81bf005e2bda041cbb5006e2f740418c09183a2ffc031c03b04e22dcc02f826f17d2) (ReplayFast.packedGroup 6 0x381c719814104e209cc3e58267109620643328633039d09ce703812d070a0e2c1c384970e1a1c4c25f87c71c0e05047198267108618cc40a427184de2124293883484db094c22541cd846609b46f081eb070a1fa470381d9025a2bf40e6426f8a42148c418426d83d60e141c58389109220d470381d90a4e04b424b870d15fa1b4a129c0f904a5099e715822704a703d4012424f82a2081458e8e13068e033c1ab8077004a0d1427d8a91042508de1c0806b042507361c2838b071214840e642318a42125c3878cf4845f095c024417382e61e8a116c22706fe14c41098219032a144c05d81110439089e07c8e24844b0e2c1c481eb1701073e1c58387097e073c343833f1c1505ce0b987b683af0e2c1c48541045a1c9c19e833b0da505ce41f822503ae20dc0b98175046208bc29182270f8a38243b8422782da08dc1138212846f05cc0ba8231045e148c1bf8813046738243c442318aca05b43e088030ec6089e1b68e0700d201e4113422f86ba0c84116c38b071208ac19f83411701089e1c2838717d6128c5fc4225907e0e1c1c584c10d0e1cac2a2876710860dd410fc5f70ce1087602d8d5c83b30db429b878d0fee01440d283b50b12126a0ebc1d7107d05be194816e83af210c0ec848f09660e141c38b0515fe075c57c41d98a4219941c583891701075e20084fe839f0e2c1c381ce83ab017c01283ab0951074e25c847083a32ee4268863b1a59073e0b28714839b1b9c24b41c386ea1ff20dfc0a9031a2ee432581e2837302a40ee41b7825a07920d8c31903c906ae05481e0834f01ac10d417f86fa095c158801d06a60c64545416f857e20920b2c389071619f2094c37d1c1d0496296861d18c2129c23084870baa00a2090cbe505f62efa088c0bb034e02f2087c141017504360c58e2b03b603d407c805e821707b4092851c820b0db43aa40ef86d2081a075c0fd056500fe31986a2802b005401f4039802a00e2074c0150f31000e00a80028147005405140e7802a157a062c015061902ee00a816e81630054119409d802a1e2a045c01505e1022600a8782810b00543be4083802a1de203fc0150ee501f600a876e80ef00543b64073802a1852036c01505b901ae00a875e80d300542874065802a18f2031c0150e31017e00a870080bb005430c405b802a1bca02cc0150da100a600a8570804b00a400ac025002901561b282bc80a7187456240498ec231741078def08e1011e1c08b16807f14c43798ac0807714cc3354039820203fc014876f089d00de185830906b100ce2ba80548037047c0308672802f0184059867a8003005c608800117ea006c1f88b7307d230241eb80e717fd00c658082168037005c6088031181e00dc2fe8c09080e2ffc2cc800117ea006c5b9803319f900c600b8c110bea305405d80170002006c01b84d9060d006e01b8017182200045fa801b17ba00c46048421181e36ac01b80311812102c5ff801b17ba2e6439d401b802e304401b801b0b322ffc205817e803700045fa8017182215dc01c85f50bfa3054604865d003600045fa8017182215dc39e8c910742123c39d8cf1006e10842058c0f17fe07542498b8f182e2ed45e081cd035604843618bd6807300045fa803f00c900de01c8741062a1cec2f7803b17fe00045fa803716e600cc00b8c111ac62e5c69685b703b22f7201dc00117ea00dc5b9801716aa304201cc00117ea005c60885771a4e16ec5ff80171822166c01c4037802e304401d8bff0b3200dc5ee800117ea09a41368bd717d2011c5748ba30b9d011e5e08069002e304400085e917e900ee01c803780022fd400b8c11006e2e5c2bb87530bde1cec6d64037806216846044031802e08c2017c5670bc1005e00b808316e5005e0178be9002e09d45eb4017802e0122017c01717ba01740008bf5006600c401786cd062a1c1432c8089181e06dc5e0840d00d500c60008bf50066005c5ee83d907de0fac5ff8c0f1812103460e8037178100be00b8bdd00ba00045fa80331c9600bc5eb801717ba01740008bf5006600c45ff803b1782103403e8c0f196e161c6048c1703ae00045fa839f092610f421f8bb518260b9c5c2403b802e2f7402e82f7049d00de3378b968063005c2ca8bdc805f00045fa8037002e2f7402e800117ea00bc0198086805f005c5ee800117ea00cc1ec83ef17fe303c2068bc10cae06dc17b871b182d005e0008bf504e209ac1378b7317ae2fa4019801707b20fbc1f58bff181e30242068c1d17822e5c0db8dc502161a3200bc02f176a00045fa826b17ae16041388b7304de2fa4113801717fe017c2ae8b85006200de045868c806300045fa80331ac62eec02d401780022fd41388b73006609bc5f4826b17ae005c3468cb918d612f200bc02f176a00045fa827116e600cc1378be904d62f5c1138d6317762e5c5e08c1d002e302423d8b84805f00045fa827116e600cc1378be904d62f5c0de839d0d820c546e28b97005e2ffc60e8c0907d60ef2017c3d9196100b627e81e4800300045b9802d182200bc1388bdc805f00b4608800100da2dca016c001008e2dca00dcd2717fd00060008c1100362f040168bff00fa330a016c02d17ae0004608802f04d62f746a48c0f07c609d45f481c30e5e36ec366401b805e00046088d49181e00b45eb827517d2006c5ff809d04d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e61dd833d07520b4403c86c5016901e619e83a908fa0cd411c85c5015a01e45b440b5866a12045d280b505920eca1d6c47d020e30021d4c3d508fa041c1d48c0085470eb42c682a2859322645a782c911290f5619e83c789da2ab456b83310a5e0b540c9863b066633321e2c4ed155a121456b833105aa0efc65543bd86ea0dc44d343bb8a920cf2044c53301110cf6013886f07760cf40298735116a04b420285188777009c611889f10de22ec29486ab0d5a1d8439488c1043f0dd410f8542855b0ab4349433d8fce009c437889f066222c445d828189c60a02198c4ed090a14bc1b5861d0e6a05ac63a8dce85e3149429089708533264409988d283a3063429c81d0808f0a2c023428187da14a2119c5430f3e1c9a04bc36b0c36025a0c9c36b0b7a194416a866a826f04dc438886102662282083c473116903be1b4802501ba053410440b589022e946004079992a0a02013c8c10dae009c0ae861d10d208ca013c6d70532009c03c833101de0da444b828b016a064c19781070eba0df417885b7089a033416a82a085331b5c14c802680f30cc403c8298866318ec198429981de08ce45a823303b31bc4374851881df136429b8ba10c3e0b9c55685dd0bae0ebc16a81730b7a0ccc331402781de1b5c5a885410e661a24351862d03b20da40f6847d116a225c145823309ea01e405a819306fa333c083875d05e216dc06682d5004d02d643e889f114e0c6c05a423386ea227c2ad885e81df1b5c5a885410e561334351862d0e4e076429b836905962e841738aad05aa08cc62980ef025a051c06e8299078a0cf426a83d302da068442881c9063e21da119c23306ea28542f1889705160e0455986208773041c69f875c876f0dd4393873308121c0a1d9c8b709c622ba1d8c87909c621fa1d4c85f09ca22ea1d0c86309ca230a1cfc50b17890e761ba855a858f0ccc16343918ca6197c176438b817a386c21a817287132de43cb8b7518790e1e6ad8663196a0e162de85c100510cc631b86430661069e1c081a686af0c7c1908a32856f0a2c15b433185aa126a15bc369153902561988239012a0ada1a0c35d0885037606680dc867f0b1458b433d89e2196c5d2848118062fb45e6860117ed0cee4198a68862b0c84272822a862314e41c08219042e065c035430d8a42148c4d7430b89e62a32051c02509ea2a3432580a286130f0421240a389e600940518e0c8593138c55340b989ea1e9203cc4f5040238a40c68aab0db62ee403c850b004a02e407742b38c5a19b41594123847231cc14f8667100d00be09182c909361564017430789ca27f2182c26118f90bf609382ae85ef14842918a7085e30df41978b2b05e1037606e802485e3321c18880dd058a0092173c537029e187c19a8ba116c61fda078c48901e10b86569807c85bb0ca45e442d58bba175c01442d1865a187c347403187020a2c1b48201006208dc0358077155e0862018c183028200c2155c36103f501be03781ac84030da4100427984f20aaa163c23905021944177401b86ea0dc45304005800a006a00bc005002d0036002800c8563001434142ad800a19ca155c0050e390a26002855284f30014340427799b2257213ac31f0e6d049e0938274819f381c0a08c871c6608dc067807684eb01ec0d4427186f619940f58c5d0ec20bf4372426f857e0c94545417b85161412078c149159502d6332837303d60d7415d8a8f0fc603042f286eb02f631743728ad5016a03c434f828884cf0d3c5424005800a210a128c0a7022d05962a087290d5a0592118c0a703c106ae27c81aa844b08e454c41d78c462b12002c38b071220fc0028e2f0eca0dd433885250e52073e2fb8542838f0b1c54941738c7618dc014416583f204b439a40978bba19aa002c005107d00260358218800b1edc0e78005001205cc3d140099086073c0028009038e19943c48e0904de321c70383851c12043c0ec83c115f205940468b308013073c0028385070e025c0048bea812f0db429b84d9070a0e1c7038c8702822fac0ec86b108ae025c71d842a80130db4004840f04e21fda04bc097190e033c06f8024839f210c00281cf1bf61e8a0e7c4e109ce13640eb836d02d6187429881ed107612140ae84a7039e09441d285390f85073e332880b039e20b20ebc36d02d618742988c87044a20ec0ae8ac503ad08966aa8dd9104d073e29181cf0a3108161d2847718c2118a0ebc37b03d619941c58389101620b42ad85230a0d073e1c583890e4e1ccc3698689067e156a0e3c83b09b620da0c0c2051c260d1c1a280d1018e073a0b9c4e5106d021e1b48dde801714e4129821504ce185a002c173107609d4421883f0f6e05cc1b68277000a0af43c4400980a234dc6f8849a800b0dd40968665070a0e2c1c480050012148c29e87270e521b4c38584450ba6126c0d28653168100263d082310a8a20c4399815d0d12156c4044005825a20b4291846f0f461994112855100160024002854f0a821a8c0eb872b063e133431a87570d221a9c0438181038d09de70387b684eb20fc3db8e07025a054441b8231870a0e2c11842738ca6126a138c6b10935099e0638062846712340cb81470e0d0736242861d02d613b457a41738f6e1e240b98dfb0399063e05381da830b06140c780ba839f0d5c1298077042507360b98233039a) (q (ReplayFast.packedGroup 6 0x7de52081c783b20e720ddc6f706521734654880682df187c0b741a18c66130a0cec4f71021066612b82b3164d065e130809104f5057611c823503ee0bba0acc3290c3e091456e806500fa3092021c37f0432084c2848227045a065405d875b0226010c10140e79c66347c7034073802a167448d401586f61f22005c1bb120e067419d81bb13e6002c0dd81970676005424a8073055205741f6883313dd01ce0dd81970016125419d8015149e11044d64015892a039c0398015006d052623a8544806f0aa451c8321006e1484534403787be08aa00ac36d0a6e0df40f6848509da187439a816b038e052464186ef0bc211442e483990572098401b801501760e2a073c37506e626d2039c63f06fa07b41b2832901ce0afc55682dd03423404014819900e6163c0ac802505d60a4416d433b9bc2065a154c35d139d09d61b98274832f065c0cec1bb075d065e0dd800b07ee03f455e833b12ae0c7c1c08abf02da065c0ce83c507e20fbc37886e910660aa44b643c592ae0a2c02c82af049a31cc322894c8677002c1fb838101fa2afc55e85390376149419d8a55063e0dc442387fd14e628fc1e282a886770d7c29283f700160e0407e8abf033a065c55e81bb06ea1ff41f982a907ea0cea1fbc1bb12d626b40d9c35f0a4a0dcc0da8541045606cc16c43f58e521ccc3568689156e2fbc18f8a5087e70a2c2b480590bc631cc547831f14590fc61af893087df2b8c4ed43ed8e4e31744c38cd913b50f762b4805906d632040b341bb83760f721f5c35d1109067e0cf838e837706ec29c860d00150aa629c81ef090a13b4297861d0a3a0e542538ba10b12172c2f042478b662afc0cb819d06d6320412341bb855206ec46c43e584d2044a154c1bb10be06ec291800b055211cc28c8b370e521ccc07686ad0d1223b4074828b11fe0d0447a83bf051e233a1dfc53f16b90aa60dd88e903760f94393876108e218b470185e318ba2b540768ad902da1ccc344800b051628342b4834d068a0fb41f580d707d231dc15482d508f20efc27884d487db122c54943eb919623e42048bee87cb148c3ee8542855331743b08b0d108a0aa41348116861f0d7c1db41bb861e06ec0138874861f06ec08381bb004e224429185430e4e317466c87610376009c0058ad908e205b431687b313b9083612b8e11061e05b410686de83830df468641bb8a320f940e081bb00161ccc3448989077a156c4ce823907d30a2c2b543e58a3207040dd800b0e661a2431f8de1131e0e7401189828733056c0a480f701f600920e0c519038206ec00587270e6631743448cd906e6156c4ee872718ba336414580d718e628ba0e0c51900161c9c62e81c1189d02ae196825701562bc214fcb190fad07060b6838e8377002c0dd81c10a321ca43568917156e314409687351315070628c83730e4e1ca43998c5d0d5a1a2466c8c4f0ab605b41cc83e5125a18fc5e48329125506ee28c81bb03820ef449087330d121ca4356835f156e31441c1812d063e1cd44d041c18376002c14f80c5865203120ddc00b07d214620dac35f038206d43f186ab03761e7a1f4c7270e521ccc62e86ad0d1233641b98c4f04220e6407680e912b10706628835f036a07043f143e586e6156c495429f8e521ab414f43e38b52275a1f0c5a914650f7e2728a6887bb009c44642a191be139c4d5429f933a24841a588d8851f035c63942498c56057c124424780b20b54150829f051e1b2c123802885cb017430241b383661012119c6cb046508162968204836b14940da42db85ca0b6a1edc33719250f6626d8792877b0dcc1de43d7804e22f20e3c639038d0f56145831680470df401140e786fa039a01ec57d00790f1e290849881830dcc06043bb86e60b62062c36301890ece1ba8373132d0ec61ba889a875f009c44543ad89ca25c2005c00b14310ea6292835f0455002e239800a80c70c7c031400b80160ea42918a18875323bc1d483730a861ccc344855b140d0ea62a1872718ba33644e182d1141d0e8e2928523127d002e00589948743148c1cfc52512d50e661af8c5103661f8a19ec93905a2258213cc39b073209e2139c6a10019092e29185211211002e0058a190a4623bc4a085430e521ab46288ab7025a1cd4511410b956e16a4504406386be2b8a005c5390015013e02c8c72801714dc6438e33009e031c00580630216123421b82730936190c269404f804e220a025c24b009e012c3fb429d9976145414e42c988e622e20d2c1e5034a10a211ac239100e31ca0d0c261034212c2119c02501ba02f20c9c8ff12261abc46740b58a7206340d340798a5e0e8a015c61f0545009e03c802718460cf455685490c3e0f1c05a847d020e0eb4603802b0a861c9c11a8335104208cc2eb86690bba0b540b983b50cc62fb40c985ab09220ec41e988c28467187c6118ba1180a08cc32385f9180508ce284850b180e0e7c33184cf02da306c1198bed092221fa11ac0271846150c3938761067a2ab41d78b47074208cc23883d302da18b41df839f05aa2e82015c2cb07020c44713802b04860e845e68b3b0afe17fc591823485470bb456e8cdc80f30eec03c833d016b0b2c25984ed09e212045d282a30c92194c32f865b180e2fb40008be3180617fc2cb80b50e8e1d243a8873d15d218d45fb82fb09962ef205ac57d0c11) (ReplayFast.packedGroup 6 0x17b42e880290ca2195407180a701c20a0c114825f051a06dc4fc8229051a0dac06d85df18ee0992095ce29030e094a041c0770a16142410b8215069a03e412980830255089e6f089f88093317411e804915aa097407680b11b3600920edce2b0316089c19381da853f026c6b8429981ee189a14bc0a718d1065e196819684f311dc27c86ce839b14e40e6426d8b7e00a2075c0fd04ae0c5c59380eb05263212121ca75136611045294233879e198a111c0b103b1008e0328022840704ec00b40b9825a02e2044c5db0111012e1b685371bfa012a0e8c1d11c5107de1a982c30fad076e07a80a70286076a086c0a70656043204ac09514d9072e06b825304da0624119414d829a080a006c6e100190616197818503c506de03b81e2812b29e44878a2713f2378404a81fb124a14ac0fb81fb134a378449280a706ea013c4cf831b176e088c2f9409583d607dc6f080a7066e013c0e5852b06be090c52d8a87012a102452386ab09ea06dc0fc41cb92be254c543835d063625ec06084f50395099e19b80a7030a09740f1864d0625098613c849684870d7c1ba866517de1bb46628260812b0d7c1ba866506820c6c15d86ed04c208841a1404f8c3e025402782430ac509861af852b06ea2fbc5db80c10be61bac061811f18ba005c10842438042050a11ec35304cd08b62e1823d050907de12b8a9507aa0cac0fb4223825a02fc1ed8716841b13f423c41fb8f7a0e0407e818303120f720fbc0fb01ee1fc401241e78d8a13ec19a80a918cd013e145804e83b3029c089402d815200b20e5c16d03c5050e0a181530049013e04a804e83870cac57741bb8442088c37241a1848600920bacadd170d056618d88c6821714ac5ae407d865a0832034c28b06fa0cfa00dc42d0b56109200ac01b14de005400d800b14d6293c01bc4e106f218cc0ba850106a1005603e853706da042c00a803702b206ea01bc01b00fa042c00a88b506ea37840348036802b138400d81a103ce005418686a30c5a008c4c94015802a09bc5ac41a1803628e400d838d1359042e00d807d001622f41ba81a113623784034810b006d06861ba801b0016068451d81e705ee29c427282d90d4605b431682dd143906861ba801b00160e743758c5d0ec2287410880ed033101f60d084e1003601f40f7837f03860d9c15f86f7065207245a5802b16c21a8a0e1c01b073e1eec3998689073a28e203ec1c302de04b403e8525123e09bc1d1407d80fa10143dd41c38386149448f838d1299070e03e80150386266a0d0c01b0341072656b86290b9a0bac14b8ca88343002c53541758b3a05d40d0407d92de005448f4069844e08b407a8069043a016c1a380d1017601f46f441c1855e01ec6c48b16837b03b41ea413585220702085c53706ca06ea03fc34114b901ce1d9855a8037006c0398523001601fc0858a7713c60c7c27085410e5613344f181751585042e291810b026a378445e88ad09c20c7c0ba854104561c9c39583390db2133418081cb03920934040812d058d042e09a8357021504d61b7837110520ef4456828b01fa035c15783e507d1042e291810b09c208ac1ae8de11145042e6f088bc80ff002c039801b00fe148c53b84e10a821c9c62e8355112228a44c7804381fa010a03fc52306d229dc27085410e521c3c085807f0aca230c15f832504720ba426e85a6821729dc29184e10a821c9c62e835503da042c1be828b1bc2220458b82c5056e01ac1ea410b94ee148c27085410e661a246f088a30762156a03fc0d7064a08e463982f9051a01fc048825d1be5006e039800b0036042c49c835f14021eac39986891536278a085c00b00e6006c49c80730016006c53b852309c2150439486ad037a0f8a00dc52304c2006c08584e10a821c9c3998c5d0db21a241aa813510e6249c4a4896105160e0407e831f06e205d41578ae3049a37fa09ac5410e521ab41b1835f03f604d405f81d906de0dc441483bd115a297c14580fd03de2b5c39c829e83b30d7c2a087330d121ca43568383063207da085c97d14c20d7c18f81d915c5006e1ab801b09c2150439486ad02160dc41f089608217150439986890ab608ac1af89548037006c08542618a46098453b84e105ea0cf42a0827b8e521ab40de4159857e0dfc0f78b17051a0d8c4f4815884c329dc4ba852309c2150439486ad0b52290a085ca490ffa25f2039c26100e6042c29184e10d4618cc4ee41bb8c3e06ec5d0410b821601cc130852309c21a8c3168023138509de1a9834905d9098603981c7801627da0decc51025a05ba039c10b0a46002c0de81c709c21a8c31980731bc2229a039c523038e13843518633114e148c27086a30c66150439486ad0e4e1d841ba8a150bc60984145851f077e01ca130c93d066607de30f815c838f22f46f081d90a4611cc28c8b670e4e178c0e38c5d0e2207dc13b892283ef06cc5f7831f1345071e5098063128906f6168810b86ea148c00581c703ee13843518a150c66178c085889d110a2c4c449419d863204a2085c9d11bc2042c1af894e82170dd429184e1142a178c35186330216252c589893a8217148c270837504561a8c3198a150bc6150439687090e521ab400a82a503f606f41308711021618cc30e8a030bc618b42708b13033a281423985f507fa0fec21d84bb1c5d09864cc8b130531))) (q (ReplayFast.packedGroup 6 0xa2c1b1873901fa1c440b380d318e2002c15785b30bce27a44278127046d01c6165802700aa03f4038851f0056002c0ca8381055e16cc0f7836706b2049c10d85e70a1233045d040718596009c149805501fa00ac1c083330c3e201c12085e106a607bc5d0849b0a12072410d405586660b2c013838103de0154057828b06c608e46398c5900e21ce455185c504fa096c16a40af805601ee00a885280ab00ac165802700160054132847d0666015403d806d1ae602bc2e284ff117a09ac60040af802a0a146c382a3084e240203dc2cb004e0e04015861f056a0abc18b82cb004e002c71c85e308fa005419985af00f61714136407b850a198c6c38b8280ab0b2c013802b00a901b612d85bf0505015600a828b10a500ce1a9834915b900ae165802700560afc1948ac900da182a015c2cb004e0e0419983670a662e842ed803301fa1ef402a81f7005500ce16580270a662e842ed85d50c3e0d9c19980330c8e16fc2f380290eee0b0c172806d02ea2db2019c2cb004e14cc5d085490c3e0d9c199838103de01ec11f8311117a090c109821701fe04040cd85130ef602bc69182a707a2091401984e1054b136c4304033977e2f946068c0b00662f6a122c2450836118a121caa102060b045b6407b8bb60d9c199838104860a0c10981f700f601b401542a388ea0e2213dc8e30b3a23b2136c86310c2216442d852108ea19d2135c4db09be240a11fc23f153d066e07f810106661e120cac1950335097e55284ae83370c94577419584ae0c5c0cd8325032a0a4412f802483930d9c0e482a284cb11cc42e426187b20f344b8425f847e2b6c17c405d870207bc680805d05d909763f38c00848f0d4c17e4245883e1084121c10101fe0e040f7828505060a9c11f877a847b03f41c081ef05160d8c38880db0e72059a11ac2911b3508962ac85550c8106b60d688da842b17141424203924e00dc48d41cf91ee2a1c48641ad91f62a1c489413b802a242a098c01511b9042e55683670c3e00ec2ed85d50485030e23a89a8801b0d7c29283730a3211cc39387290e662cdc62e86ad0d12313c37a810b070601840bc83230166030c006404982da04b418c8230804f281c0248083004e04c409d41a5855a394a098c225066a0f9c2a483a30c3e06b409881a5042a080c0b7812d18a21aac35687610e52073c70142038406146450d83d91439080e332835f06e607ac3938729076e31743568cc51422284c627821118a22d740bc8202834b0dcc0f583a30f5e250c4a28949127e08f426d848307b219940b78b3305b21a8c50a8b810e5204b403081790c5e18c42f280b70e1e0982098c33507ce15241d1861f034a250410a866506be0dcc0f582350e4e1ca41db8c5d0d5a33145088c4f042204c462842358a32286210ac15d144106b62a483a30c3e0cd448c899302bb057428c413b804e0124041813b09f6029c71b816d0796055c19a8079096e11ac16081ad1672260462786b318ba1ab439389290a4a2d742a180bf107904ee0418049042a08d44ca413196ba04ec0988016847b2524543893c846b08d44e38941047a09140d2c4f50c3e0d9c19a82bf0c7e1d740d282ea848b0d7c4e089bd13920edc28c423d8c3e0d9c01d85db0baa091211ac23d125227141b983d904f608d2122c33509ea2ab4121c17304da198a11ac4db05b205f44de42159c2a0122013c049066a020c4418363004e08540ab84fb0c46117437e82c100df077c0378c66842b220c0248235066a187c11e83d711320854433423591060b9c024417798ba10246278211176e17cc0bb8234847b14942908942844f11cc11340498092281a11ac035002d01264778083009200542a4898103662502024c015010608d41b28b6f028e1c8435a85491302288c29084e50a9231042a08727137a0ca44e4837b009108d636b8882844f05f416f42018a42288a050c4fd014231520f3c72907b1076e27084db1225072e31981b788e62cea041c083140d034649589d51bf6136c4e94087810e15b410081410a1a072a041c897036e03440ea80831282079c19a80830746187c0ed8a23144a085663c815d8e521ab40ae41db938e27240ed81e701060e8c51184db0d4618cc4de41d5802a23ba068c0d1001506de2a489c2834b09ac331414b88e625aa0a4c4e7029104ae311848902960e446b540d189ea04aa041cc6d1c0203440638082825704ac0a9812b031a026c0ee416392721674496411986c60cd40f7837f057e2df412289e900c903ee3de80fd014e2cbc0ec8183016211e42e284fd034a198a06bc52d03a9027e2778a88812b109c5b5811881270d1c34e4047813e024c012400393f2000c1b580db0bbe31dc5134003800602540d789f90c3e0ccc2b185a7046a0b0406b80d302c62b5c31481230b4e0164161809105aa097c6f94003847a0254113800314c603ec18f8047147a292c4a9852b00c6211c2f986eb148a04b43b0873515c1011e04a822713f208f4001828b035e06dc0f7851f01fa0e0402382af048e049c3de41b786ba03ec531825d0486110410a40fb94c606da001c9f905160dac07480f701f6000c0348059004a08ec14d41b79462257c0db8a5284bb26cc0db8924847b28ac04a822706ea287c4a381b7141508564bf81b78a561ff204ac095121e27e463a861b0c260dac06d85df18ee) (q (ReplayFast.packedGroup 6 0x150c26c846d022a02fc0ff81b1176d02be39387610b3a277a056c95112f2256c4bb82bb06360c0a02bc057015a020c29486ad0e521bb4355876106c214840578e2706de06347148e2d01060d041c189e3063237dc2a0862d09b21b6c0f1809b8136094a057c0830a521ab439483d90dda14842a084d900de0d0450940ad9282015e02b845b003e03f405380ad00f214a435686ed06822962056c52107b21ca43568b5f0225015e3de81830312116c00f80fd0446015a040c001129d01e60008a4080af25cc26d8b4b029614f4393876100ad01d6000889e80e318b41978e1080df062c14b405782c624da022c59d114d00ee1ed888880030b2c0008026806711d44b24001802600cc0008079096e14bc0ab833509f60b8c244806e8067004c70a80571266004c0388045006600ec4fb84db150e277a031c51913e100ee4ff84db140100ce0098071008a01d404089dd0a4a150c236835f155a187c0098335008a13641b3806d0d5631445ae812d017e2db41778277069a022401985330076018c3eb85d51abe2ce40b9838708c5022628c89ec8103004c19a84d9021614644f9407586e6004c393872918ba1ab41078c5102da02e2022c01300ea24d429087930e4e31743b0833500e224e4496837b06a22b642ce816d008a24da03ac0130a4a1504393872918ba1ab419a861f00e22ccc6278c5101da05b40968b6d05de09dc1a68b0d055e278c13486f503c213d45004071866a0d9c01e816e80db14941b98177044209c2031caad0c3e0d9c019803b0baa05cc02ec3850cc5015e0008988808b13d4090401795b2005c56a403f82fa030201ec2bf156a00240a1402380ea2b1a004c1f30269000600983810002389c00f87bd0312029c19a806d193200240f28143053216bc07d400980261ef40c4818301fa0764058820d165d00061c0801300022e74700814f18da142410c8d35066a1d6432981e48003004c1b38001057e062c1938ab50dee3484148826302860172000c013066a187c011803d1156002423e803f174a0b2c00988ab117a0cd40d78be3180e00fc5a78bed0002300426f8888800315f4324865b0002300c2ff86090e9e1d24371873d06462ba417d8bf707922ef201ec61f00260cd41b3803b1156002401e87e709fa0112004c38115020bfc004403d8596004c30f88ab06ce00ec21c8023117a0cd401e80450056137c26d88b2808b02b42e281e304661fca01ec1af09b213f4324865b04c211fc6f880010e4e1ca45f18c0317da301c2ff87610e261ab42ba86090e9e1d343a486e30df21cf4191803d15d2167417d8c510f1e25e201fc4fd015a171462a8663044a0ed2011c3350a72063427a8187034e054c02282ee8027008c1658027018a008c1658027007e0a2c114808b00260a3c03d805700c60224113808080c7015c03d88d711be072c46a4057801604c448588fd122a23341878518807f008c1658027018a022c038826500260b2c01183d70c3e02bc2b28e07190e126c12581ad025a051c05f80dd0ba6150c26d8483078e015c393872918ba1c2c38784970afa00fc04480630dea2cdc224839b02f21e6c47f80b7085e0ac435486310c5e0a2201fc8df007e2352057c26500f621442a180890e4e317437a808081170054038c5490045018e0d6827f06f60ddc47f40238596009c009806300e2008c00a808b11a1008e30f849b03da0d9c1be82bf06520bac680858b0045022e00a800b01121464393876104f623aa044c0150016073c09d407180260b2c0138063002a23440e3807104de23b2038c0150016073c03880818f360034463407191da2a1c475406391d200cc165802706ce187c01d85d50046018c2b28b9b025a01c4040808913be0dcc29087c913c102260b8831f0d0a13841834081955a00a44ee837302e20c7c0e28081066601b2038c0131311018e03181b31265018e01982cb004e0d9c30f803b0baa008c009806300e226e43d5820280e31c9c3b0898f131a16744c2406380660d9c30f803b0baa0b2c01380230026018c03881d7018615142a184e70a4a2472038c833136d018e3998689130a018c48b4067852203dc21980cb0179013623b8cda806715542ab8088805711fc12e40138596009c015803300e20e040f7836305161ce400980fd0e220abc0b385b301a603240268ca70e4501361458381055e188c2d382590efd004e00581ef18e20d8c1458623070202bc07f8101024e019c14d8013094a022a009cd1b02be004c02682170a222e42093c10101fe049c2528784824f0d8c1458b650ade049a057c333001607bc6388623015d049e1b1828b070207bc05780ff02021dea057c3810426091c2d3407b8a4a148c464403380660b2c013807b005603f4311838115ae330464185e1194e162c28f8333100d024656f872880670ccc1658027005601ec1c0862301fa00cc0f7836715ae176409381f706b20a4401280910eee01b465340338a5a0eac0af8249006602bc25784870fad049e160812a815f0eac0af881f08d1029623680a50fcd01ee03d807180562b5c1b386230596009c2ec85d500460154038812b07020d9c0f783590522188c19982f316da08dc01281030eee01b42f3407186ce17642978ad707020b040fb810100d606a41d5815f04bd015629781ef039900ae165802700aa00ac038838103de) (ReplayFast.packedGroup 6 0x1d401d80011bf6381c643812d021e02fc063808f003613d40c8818503c60c64038804b0a46018c1ae87e30de21ba401940638002274c03f89cc80970aa44f789db13ca148427186dc8037003c01d807506e6022404c835d003600fc03183408037003c6438e07021e023c00d84fd030a277200dc0890036003c03a808906e602641ae85230a861ccc34487e306321c9c64380bf1c0e043c0968dfb0002012c04e807f13d6276457289be813b27140cb89de8133148c6438e07021e023c05f812d1bf607d400089d301a2275403f82d9139a05f427e8185139502260078c871c0e043c000804b00ea00ec15489cf13e200fc13389da80ff148c237839709c63614385870f088d01c670381411c66028a01dc03b111901b61b9800107d61c9c39983b70d12221c3f18319045e220a035c3750455017e1a38208808b171419b8098807738240074025814e2c92007c04500ea003c0768373042231743758b5706321acc3568c51025a1c9c0128001110a14a41a0888f110e027c01d80e511790096022800f01da01d40128373042231743938088804b270c076837304221acc3568c51025a149459984d918ba1bac5ab831916722cdc07b85250d5a2d7405f8c51025a11b400089d10a5227d42968ce5075600942448e5a808b01ac00780ed06e6084435b876918ba1bac000892b06ba0d0449489591272380c2f1817e80831d943598729013a1502007c00f111900ce2a1801b88de279a00bc66506f606ec00b400f938601d4038800f00360d7c29280890e4e1ca43998c5d0d5a1a246278c5116ba1f8c0b680ae80370004498892b00821462007c075001e01c4499806709b2000400d89fb13a227dc03680330772277200dc4df0036279a019c0a9074a11dc56684250782017a007c071006601fc00783a100890206291896a801f003c4c0407f806601c400080a500fe1494291894d0082052c2a2407f814a011603f8045010102be18c812d017e06ac23c8250814b003c05285250a46247a052c001001e260c035898708e615143998689131e0d044c28375142a0d441c980618bc618b40ce403380e202bc0588439091e018429280a5008215142928032814b123c21c80610a4a0202030c1af16660eec2a080610e521ab4052804518a22d7409c812f01661f340d240b1801e2604057c07100ea02bc292893280831c9c3998c5d0d12313c1a080408067006c01940af8872123c057407f89f601fa057c5410e661a2439486ad06e60b640b68b33035e0294022834118a22d7409c80b31ca61a4c00281c30fb10296030800112561f4c6288b5d006a047c09f80b304e5028662e8761013b074c56c406d86be0d0403686ea810b02fc128407f86be14941b983a905b2150418c816d0e521ab40fc812d046100fe18d803e80e301d4499807113ea149429486ab0d5a31743b086ed0e52313c1a0816d0a8617dc70189e303862722024c35f0a4a1c9c394873318ba1ab43448c4f03f201243f1404182da010203ac00f131101ae0078920808b0dcc1ae82d9045605b418d80419252070c496401f817e0aaa008c16903e235fa007c01f001e011445e873502aa051405a8882801f007c6fd80110a4a007c27d800f008a041c23e806b1802229c0c58bbd09722cec4604011808a21ba007c01f049e010402288a70316011400f84fb065e003c008888280d701d405688c08083007c30e80451106007c03f84fb05ea12cc05880af003e12cc17a84fb00fe02c41c080410a4a01140c1807700d608d410c80bf0a2202946b58c5b025a117c0b5835b1c4207f2020c0450142220a008c237028a077a007c4fb0022003c0aa83ab013a021423f804119c9028600f861d003e13ec17a84b300fe0284058c0b1046e05142448d6a81630e040c1810300d635ac28882188143007c03f84fb014202be11b814503b9028600f807f0702011404084fb030601dc035823504320cdc052851118b6115c18d8be280ff05541d584d680f338a407c80f500be063427781b900fd011600f84fb00de277402280a1016202dc03c831b068202bc031c6f10dd2018a05bc01f030224ca03cc083092a01e2058c0a1003e13ec5008485037e01fa050c9fb0b3a1dac344834100e300044e84045803e043400f84fb008a006c0388a2500ff12140e84071803e0114507801f008a020c05689c88037187427d80a904f20e9423b801b0bb60492022c60d0f7a019c28881890306035a00fc9f5003e01c403f81051c5222f471580a109b6148402287690dd2041c29e40a180e2224203fc071003e033c4414071803e270c30687bd01fa14242898189030602ec088814d0049007e038801f117501c60588521003e01c404185290d561ab43b08729043e2242038c0b1003e01fc0c580a100ea14a4355876100e237da050c001016e1ab439483d9033e22f203fc521017222f403f80750a521aac35687610e5237dc2a085430c5a1364271846d0db602d44448107074e028203fc001016e1ab4376807f0002290a05cc00107b21c9c39487610d5a14a405b859d113902de29488a28163007c4374057825a063a00fc01f00ae288a057ce2706de0d340c68e290a4a17cc1d4812d09b2381404d81dc815b167462b8340803f015c000838108b6029c3de80fd003e05b40c48183015a27f40f78525000227fc1ba80af079a)))) (q (q (ReplayFast.packedGroup 6 0x3040b68275004a2bcc453405d80960064190835d018205b413a838d002a017453b8a5d09da011c06c85350c7e358469f8093040d017600c832106ba03040b68275071a22f452e838f0049012e00c832106ba1f8c3758761009637dc31683730de21ba44198b3501da09d40128b2714ad012e00c832106ba1f8c37886e9106603040b68275071a009452f838f14f5011636a8acd05ae2b1201cc37d0a6a095c01c8afb01be056c02f403f86fa01f201cc32d00720b84708401980460062018c007000a136426f820511c9006642f800f00320b9c44f40198596009400783690a6e05ec00c861d02a2012c27d84a502d6135c0668baf04aa35c4244804501dd00660078025006221f4007802502f62d440368031007e02b41ae81070a861c9c00c88a6807f009444082c911720d74291803f166e06f4456402789ee0172012c025004e020c514839d0dda1ab41a5806f128100b61ae802c80df009400a8e09112d01b6007800507ad019e39a891480b7230c439804d809a14a2013c995004a06cc4a088971452009402d8027000e019c512804700e61bc43748149142d019e1c6802680b708041bd8a2300b6009a012c025112d016e1ae8314808f036423b804680b3001448840218a4a14844bc400986c60c9c0048021057e2dec55a81a0809b1ab40f34043800e299c1d2804313ed011e0268433008d015e00788d0808f2b3427583a501e2011c184805a809f1ab4155404b8a622ca2024ce090029010e2ef8464807b0014017808311e6001c11e80008077019c15e80d91bce087201ac0db0bbe0dac63b402f800e38241658007000a14cc01a88cf0076136426f81db005e241201dc007000a0f3439486ad0a52244c58588ec805f18740174035815a001401280fd11f203a4474402f840a0e9435280d51b6e129a016c32100d5009600288ee80473824003c007000a0054488401981422b9418c806a800f001400a8907004a0014009801511e6001c002800b002a0d7400c85190e4e0edc4758a0d11f90066002800706ba00540388a870a46150c39380a100d60c6457288f8800f001400a88d9000e0094002801301fa18342848513003215b43de838103da0db4703804301ce00bc0114007800a005446c800500da004c00a8025000e23c423988e10e22178c5b388f4800f00140058015000e23ac002800701fa00544838005002a1464393876111da066413d40078e220e0407e828b055e16cc2f181ef000a01b4005801506d603a4003821b00e2329c2848b6702d619ac3038192805302b4463402380b634040118c7f0bc205aa012c00503a9001e14580e9038100160078005051608a40078025000e0dcc01e8525005202a427e804b063200b42a1846d009d00b6393872918ba1ab46278c5102da04b40244029800e00f42928479011a2cdc2a180ed0e521ab40428b5c800b001c016800508da00d4054800f01b6082c2ef853318ea119c04b86130ca210c4219802916d20f0c0848116806b001c012802d000a11b400785df18ea11940708c64800b10e41b9803d06be14940f48b370a861c9c3948c5d0d5a313c5ae8c51016600d47298693000a331433287fe805b00ec016404f845a085462a823b076901260548a82805b00f429285430e521ab45ae80bf166e03b40ec4025804a001c016846d06e600f4007836b02d61cd419885dd0bae04b40a280a902e6314418586ab00b2317441c4025804a001a01dc473143100b627d803d0a4a01242a1402586e600f4292800f06d605ac2ef80250a8611b404680a900960c642e28283160e325c04a4025801e0dac0b585df0c3a13ec01e87270e521ccc62e86ad0d12313c6288b5702da04b418c84ad03c206ac14f4011801e0dac0b5861d06be07a439387290e661ab43448c51070604b416782cd05a60044143829516421b92003c00f000e0a2c1148007004a00f400781fb135a26dc28c87290d5a14a4027899c804b009427e803d001e07ec292861d135a26ec2398b3b0c5a0cdc3e84025807a0094046803d001e07ec29285430e521ccc356868916ba02fc4dd89a9136e2fbc140831902462672012c08d001e0a2c2928011025a31ba008c36b0c3a0a7426b4007801e004406d80e30452177c14681d901c2001c0124011801e0044165803b132900464ca801109fa01bc054803d001e00ec1b0882900ee00f439487330d5a1a246288383025a0c640164011807a07d4007801108f20234007803b007a015c03c401189ea07447148011091a026a03cc829142e289414084df0752300418d84fb1421004627a81d11c4e38a429c807900f6142c28b848d068a0d3c07c801100b22c7a03bc03d0a4a003c2a1854108da136408d811d01ea02fc0698077167a2eda02bc03d065e1494037818b09b2150439486ad00ae314203dc18d03b9001e03b8006807b003c6f0807b007a01fc00780810a4624fc63a861d05e10206007828b0452020203fc941001e0a2c114814b166e150c076873301d21a241a08958807b00f4490407b804e253c027800e807b003c04381fb12810086193803c80330064010407584ca243a038c7dd121d01b600a807a80d307c40344063835e022a00ac1af0029012e1af884080430084088403b83f6020a019c3610a4204f400dc0910a81003e00d8519001e01d40368890803700ec445800f801e) (q (ReplayFast.packedGroup 5 0x5400b8059036a006c5ec8a768037001401280ab0541005e00284e111d9005600c8017169a233c00a84e109ce25f40298968802f0064007806d06d6136c26f897912d20cbc30e816b0bba175c0328a4d004d004600b85250a821ca4356834b0e661a240178011068200940038035000a238a00bc02b002e00bc008804b0cca009400d850300460de415d8037063a00b4026838101fa2afc0b6835d073a2a3c32286eb0bc6093456886e4805b00644b9401b805a012a00bc033009207ac29283610036150409c812f0e4e1ca400b804e809300440178033008e0e74375801918ba33644ac4033805e004400280390a4a0d84019801b0a8204b4099872711fe244c62e86f500cd00be0128011005601240f4852506c2150439387290d5a0aac5768139025e005c1a58007006a00140128057005e2f64475401798ba005a025c00500320094462802f092a2332024c011004a0064025804917b225ca024c049005600641ce86eb124200fe3b08df70c5a009462e803e8097004401280eb0096013600c892080970e34024c011008f0014014402b807214940238049002200e401583610a4a00140b289148093004401c8007004a00d400281a311d900ae292802b008f388c1a5402b800a00cc48940298032232a011c01912b1008600c804b0f51004601188c10042004401485250a821ca439986ad0d120d2c1a088588053230401080230022011c01488bd001618742768ac5005500a63ba801900510046007836b00da14bc00c8c230a821c9c39487610d5a16744358aed06ea0e4c351812d063218b430e8b0b09f605ac25586630bae004424383848047008c460403b812e175c0328a4d0cc616fc16a4039803225d2010c019004200e4024806d00760d740258c2300d5012e1908158809302b4024804d115101260568047803221aa01dc06d003214942a087290d5a04dc57640398042008e00c8c2306ea0d7401286a300d6018450a40218032008401c88731c46008a01cc01900b5008e036834b10c5007618c81290049006600c8049003a0064031889e803b009400c8015004600ec01c8023003200541b68055003900e645e804700320e7437587611bee18b43ba8023004a007400a8039114d007600e887c808f0064011801516162242011c023003223041ce86f10dd220cc45d401d80320c841ae87e30dd60054012804b00ba017c037804709da0f4c69f801c80df00641ae8275071a296400c801500be0364190835d0fc61bac3b0805d1bee18b454785e306e6012c0128b3501da2b4c060816d060a087202fc01906420d743f186eb0ec201746fb862d151e178c1b98b3501da) (ReplayFast.packedGroup 4 0x136c05688c711f6187400b400b801e00540088375003a007c1eb800b0a4a1ff4429400b802a003c008801d06ba008437886e90032007c45e800b0046187456287e71846150a00fc01d09c202b442c401d80da02b445340178a4a0dd43fe803d00ae14941ba87fd0142005c018401b8a4a0dd43fe88e8801f006c292801506ea1ff4012800f000e00d400288e8802f1aac00f400f8036149400a800f06ea1ff442980150036003c00b852f0a4a0dd43fe836106d62c2c04b816b00ea175c5b3854300ca178c3998689003a1ea200bc52506ea1ff40088853054a0f5a007c01109b2003c1b5832f002e004403684db1175006e00a80110032009400d8005000e009c014861d1196139c1ce86eb007e00ac5ec8ac5123900ae00c800712ce11dc021402980320eb4023402780221384023401b804a0df400884d90032006c03688bd001614cc31f8023090a1cd430e8ac518b60e540288d6102c234fc079402380320eb4014401b8022006427088cb0022136c26c8019001e0cbc4b8836b002f14bc30e803b02d500560088025118200140038035002a006c00b802306961ab4376834113c5008e00d852511fe24541a086ed0d5a2bb4294812d0e6a244a00dc01912c22d3446782bb06820c6c1ae84e109ce1bb44be804512d100560038025006a))) (q (ReplayFast.packedGroup 3 0x14004800b00da21dc0e5887a801b001c0008549001600240078525000e004c036837b00822a1c0f48665000a018c165835f198a0034452400f800e004c002801910ca00640038013001601b4543800510d60026003801300020024012400b800e00042a4800700260014440800b000e004c036800500c60b2c3c8800d1171002e003801300da000400c8025124e00244b086f518ba1c9c2a4851912dd00260348008800f003c0038025006a002c4e8400f913e002e01280150016001c01a800f000a006a007c011002a003c0058017000e001400c802911961874273802d158a259200bc025000e00d4002801909c2) (q (ReplayFast.packedGroup 2 0x40014005917e000600685250016001c0008013004a0a2c03680050b3a1d9435683be800b001c0098001000a002408c88a6801b002c003800100260014004811900da0064611886b0a9218cc0db886c8017001c30f80010026152419a80390a4a00140ae88b88013003c0038001001a152429280070026) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21948 : (runProg 6 (evenMask 217) (s21948,get4 s21948 0) p21948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h32 h39 h47 h56 h80 h84 h103 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u32 (R u24 Z1210 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1216 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1221 24) 32) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have good : Claims4 f s21948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),(R (R Z5498 u22 22) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1846,(R (R Z7461 u16 16) u80 80),Z1846,Z1846⟩,(R u113 Z2921 113)⟩,⟨⟨Z141,(R (R Z4783 u8 8) u127 127),Z141,Z141⟩,⟨(R u84 Z1039 84),Z5958,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R (R Z2082 u112 112) u120 120),Z3325⟩,⟨⟨Z343,(R (R Z5013 u39 39) u103 103),Z343,Z343⟩,⟨Z1381,(R (R Z6314 u16 16) u80 80),Z1381,Z1381⟩,(R u45 Z2298 45),Z3645⟩,⟨⟨Z538,(R (R Z5208 u22 22) u23 23),Z538,Z538⟩,⟨(R u93 Z1593 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2532 49),(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4558 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5558 u23 23) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,Z7525,Z1862,Z1862⟩,(R u124 Z2987 124)⟩,⟨⟨(R u84 Z181 84),(R Z4831 u8 8),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1145 u88 88),Z6038,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2176,Z3417⟩,⟨⟨(R u65 Z434 65),(R (R Z5065 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1425 32),Z6391,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u45 Z2330 45),Z3737⟩,⟨⟨Z558,Z5251,Z558,Z558⟩,⟨Z1736,Z7089,Z1736,Z1736⟩,(R u49 Z2589 49),Z4087⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4632 u39 39) u103 103) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z924 84),(R (R Z5626 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1940,Z7742,Z1940,Z1940⟩,(R Z3051 u127 127)⟩,⟨⟨Z256,(R (R (R (R Z4882 u8 8) u39 39) u103 103) u127 127),Z256,Z256⟩,⟨(R u93 Z1286 93),Z6126,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2211 u47 47),Z3495⟩,⟨⟨Z486,(R (R (R Z5107 u23 23) u39 39) u103 103),Z486,Z486⟩,⟨(R u29 Z1476 29),Z6541,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3799⟩,⟨⟨Z581,(R (R Z5422 u22 22) u23 23),Z581,Z581⟩,⟨Z1800,(R (R Z7305 u16 16) u80 80),Z1800,Z1800⟩,(R u124 Z2668 124),Z4203⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4744 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,(R Z5697 u127 127),Z979,Z979⟩,Z1971,(R u124 Z3098 124)⟩,⟨⟨Z292,(R Z4953 u22 22),Z292,Z292⟩,⟨Z1347,Z6238,Z1347,Z1347⟩,Z2249,Z3585⟩,⟨⟨Z506,(R Z5137 u127 127),Z506,Z506⟩,⟨(R u29 Z1506 29),Z6638,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2512 113),Z3880⟩,⟨⟨Z615,(R Z5448 u22 22),Z615,Z615⟩,⟨Z1826,(R (R Z7435 u16 16) u80 80),Z1826,Z1826⟩,(R Z2783 u120 120),(R Z4334 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4435,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z722,(R Z5514 u23 23),Z722,Z722⟩,⟨Z1850,(R (R Z7466 u16 16) u80 80),Z1850,Z1850⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R Z165 u20 20),(R (R Z4803 u8 8) u22 22),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5978,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u109 Z2116 109),Z3339⟩,⟨⟨(R Z352 u103 103),Z5022,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1400,(R (R Z6326 u16 16) u80 80),Z1400,Z1400⟩,(R u109 Z2313 109),Z3656⟩,⟨⟨Z543,(R (R (R Z5214 u22 22) u39 39) u103 103),Z543,Z543⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6994,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2554 113),(R (R (R Z4019 u8 8) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4568,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5565 u23 23) u39 39) u103 103) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1868,Z7547,Z1868,Z1868⟩,(R u126 Z2991 126)⟩,⟨⟨Z185,(R Z4842 u8 8),Z185,Z185⟩,⟨Z1191,Z6058,Z1191,Z1191⟩,Z2184,Z3434⟩,⟨⟨(R u65 Z447 65),(R (R Z5088 u22 22) u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1443 124),Z6422,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 Z2336 45),Z3759⟩,⟨⟨Z562,(R (R Z5269 u39 39) u103 103),Z562,Z562⟩,⟨Z1753,(R (R Z7173 u16 16) u80 80),Z1753,Z1753⟩,(R u113 Z2603 113),Z4100⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4655 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,(R Z5642 u127 127),Z929,Z929⟩,⟨Z1948,Z7798,Z1948,Z1948⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z276,Z4912,Z276,Z276⟩,⟨Z1304,Z6142,Z1304,Z1304⟩,Z2223,Z3501⟩,⟨⟨Z492,(R (R Z5114 u23 23) u127 127),Z492,Z492⟩,⟨(R u93 Z1486 93),Z6558,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2492 49),Z3843⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5430 u22 22) u23 23) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1813 u103 103),(R (R Z7401 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2708 113),(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4755 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1018 84),(R (R Z5789 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1975,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z296,(R (R (R Z4958 u22 22) u39 39) u103 103),Z296,Z296⟩,⟨Z1354,Z6262,Z1354,Z1354⟩,(R Z2266 u60 60),Z3613⟩,⟨⟨Z510,(R Z5156 u127 127),Z510,Z510⟩,⟨(R u93 Z1534 93),Z6690,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2516 113),Z3885⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5466 u22 22),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1830,(R (R Z7442 u16 16) u80 80),Z1830,Z1830⟩,(R (R Z2835 u120 120) u127 127),(R Z4343 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4468 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z5525 u23 23),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1854,(R (R Z7477 u16 16) u80 80),Z1854,Z1854⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u84 Z173 84),(R (R (R Z4812 u8 8) u22 22) u127 127),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1082 93),Z5998,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2150,Z3359⟩,⟨⟨Z392,(R (R (R Z5035 u39 39) u103 103) u127 127),Z392,Z392⟩,⟨Z1409,Z6350,Z1409,Z1409⟩,(R u109 Z2318 109),Z3710⟩,⟨⟨Z547,(R Z5222 u23 23),Z547,Z547⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7054,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2558 113),(R (R Z4045 u8 8) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4595,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z905 u20 20) u22 22),(R Z5593 u112 112),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u109 Z1905 109),Z7581,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3016⟩,⟨⟨Z194,(R (R (R Z4860 u8 8) u39 39) u103 103),Z194,Z194⟩,⟨(R Z1196 u88 88),Z6074,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2188,Z3460⟩,⟨⟨Z466,(R Z5093 u22 22),Z466,Z466⟩,⟨(R u84 Z1453 84),Z6442,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2362 109),Z3763⟩,⟨⟨Z567,Z5279,Z567,Z567⟩,⟨Z1761,(R (R Z7196 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2613 113),(R Z4134 u23 23)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4734 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z5673,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,Z1960,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z284,(R Z4922 u22 22),Z284,Z284⟩,⟨Z1322,(R (R Z6174 u16 16) u80 80),Z1322,Z1322⟩,Z2237,Z3517⟩,⟨⟨Z498,Z5120,Z498,Z498⟩,⟨(R u93 Z1491 93),Z6578,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2502 49),Z3850⟩,⟨⟨Z595,(R (R (R Z5435 u22 22) u39 39) u103 103),Z595,Z595⟩,⟨Z1818,(R (R Z7405 u16 16) u80 80),Z1818,Z1818⟩,(R Z2731 u125 125),(R (R Z4316 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4761 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1025 84),Z5796,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u56 Z2042 56),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R (R Z323 u8 8) u23 23) u39 39),Z4982,(R (R (R Z323 u8 8) u23 23) u39 39),(R (R (R Z323 u8 8) u23 23) u39 39)⟩,⟨Z1358,Z6282,Z1358,Z1358⟩,(R u124 Z2276 124),Z3618⟩,⟨⟨Z518,(R (R Z5165 u39 39) u103 103),Z518,Z518⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z6786 u16 16) u80 80),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,(R u113 Z2521 113),(R Z3983 u8 8)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5475 u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1834,(R (R Z7447 u16 16) u80 80),Z1834,Z1834⟩,(R u56 Z2841 56),(R (R Z4368 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4487,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),(R (R (R Z5551 u23 23) u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1858,Z7494,Z1858,Z1858⟩,(R u126 Z2979 126)⟩,⟨⟨(R u84 Z177 84),(R (R Z4819 u8 8) u23 23),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1140,Z6018,Z1140,Z1140⟩,Z2159,Z3378⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5059 u23 23),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1413,Z6374,Z1413,Z1413⟩,(R u109 Z2324 109),Z3722⟩,⟨⟨Z554,Z5235,Z554,Z554⟩,⟨Z1729,Z7084,Z1729,Z1729⟩,(R u49 Z2578 49),Z4070⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4624 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z920 84),(R (R Z5617 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1924,Z7690,Z1924,Z1924⟩,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z4875 u8 8) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,Z6106,Z1200,Z1200⟩,Z2199,Z3488⟩,⟨⟨Z476,(R (R Z5101 u22 22) u127 127),Z476,Z476⟩,⟨(R u29 Z1469 29),Z6506,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2421 109),Z3774⟩,⟨⟨Z574,(R (R Z5286 u39 39) u103 103),Z574,Z574⟩,⟨(R Z1787 u39 39),(R (R Z7296 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2628,(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4739 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z968 84),(R (R Z5681 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,Z1965,(R u124 Z3094 124)⟩,⟨⟨Z288,(R (R Z4929 u39 39) u103 103),Z288,Z288⟩,⟨Z1335,Z6198,Z1335,Z1335⟩,Z2242,Z3572⟩,⟨⟨Z502,(R (R Z5130 u39 39) u103 103),Z502,Z502⟩,⟨(R (R u93 Z1499 93) u125 125),Z6602,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2508 113),Z3861⟩,⟨⟨Z611,(R Z5444 u22 22),Z611,Z611⟩,⟨Z1822,(R (R Z7413 u16 16) u80 80),Z1822,Z1822⟩,Z2770,(R Z4321 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4774 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1035 84),(R (R (R (R Z5831 u39 39) u103 103) u112 112) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3320⟩,⟨⟨Z331,(R (R Z4994 u39 39) u103 103),Z331,Z331⟩,⟨Z1369,(R (R Z6309 u16 16) u80 80),Z1369,Z1369⟩,Z2283,Z3639⟩,⟨⟨Z525,(R Z5177 u127 127),Z525,Z525⟩,⟨(R u29 Z1566 29),Z6857,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2526 49),(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z5483 u22 22) u39 39) u103 103) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1838,(R (R Z7454 u16 16) u80 80),Z1838,Z1838⟩,(R u56 (R u24 Z2853 24) 56),(R Z4386 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4423,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z719 u80 80),(R Z5509 u23 23),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1847,(R (R Z7462 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R (R (R Z4799 u8 8) u22 22) u23 23),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5962,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,(R u45 Z2084 45),Z3327⟩,⟨⟨Z347,Z5014,Z347,Z347⟩,⟨Z1383,(R (R Z6318 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2301 45),Z3647⟩,⟨⟨Z539,(R Z5209 u22 22),Z539,Z539⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z6939 u16 16) u80 80),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,(R u113 Z2549 113),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4560 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5559 u23 23) u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,Z7532,Z1863,Z1863⟩,(R u124 Z2988 124)⟩,⟨⟨Z182,(R (R Z4837 u8 8) u127 127),Z182,Z182⟩,⟨Z1146,(R (R Z6042 u16 16) u80 80),Z1146,Z1146⟩,Z2177,Z3422⟩,⟨⟨(R u65 Z440 65),Z5067,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6410,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u45 Z2331 45),Z3741⟩,⟨⟨Z559,Z5252,Z559,Z559⟩,⟨Z1737,Z7092,Z1737,Z1737⟩,(R u49 Z2590 49),(R (R Z4091 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4647 u39 39) u103 103) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R (R (R Z5631 u39 39) u103 103) u127 127),Z926,Z926⟩,⟨Z1943,Z7749,Z1943,Z1943⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z265,(R (R Z4888 u8 8) u127 127),Z265,Z265⟩,⟨(R u93 Z1287 93),Z6130,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2212 u47 47),Z3496⟩,⟨⟨Z488,(R Z5108 u23 23),Z488,Z488⟩,⟨(R u29 Z1483 29),Z6542,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3823⟩,⟨⟨Z585,(R (R (R (R Z5423 u22 22) u23 23) u39 39) u103 103),Z585,Z585⟩,⟨Z1801,Z7314,Z1801,Z1801⟩,(R u124 (R u84 Z2669 84) 124),Z4215⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4750 u8 8) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R (R Z5701 u112 112) u127 127),Z980,Z980⟩,Z1972,(R u124 Z3102 124)⟩,⟨⟨Z293,(R Z4954 u22 22),Z293,Z293⟩,⟨Z1349,Z6242,Z1349,Z1349⟩,Z2253,Z3587⟩,⟨⟨Z507,Z5148,Z507,Z507⟩,⟨(R u93 Z1531 93),Z6658,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2513 113),Z3881⟩,⟨⟨(R Z616 u80 80),(R (R Z5453 u22 22) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1827,(R (R Z7436 u16 16) u80 80),Z1827,Z1827⟩,Z2787,(R Z4336 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4439 u39 39) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z724,(R (R Z5516 u23 23) u112 112),Z724,Z724⟩,⟨Z1851,(R (R Z7468 u16 16) u80 80),Z1851,Z1851⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4804 u8 8) u22 22),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1070 93),Z5986,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2121 109),Z3351⟩,⟨⟨Z380,Z5023,Z380,Z380⟩,⟨Z1403,(R (R Z6330 u16 16) u80 80),Z1403,Z1403⟩,(R u109 Z2314 109),Z3672⟩,⟨⟨Z544,(R Z5215 u22 22),Z544,Z544⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7009,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2555 113),(R (R (R Z4020 u8 8) u39 39) u103 103)⟩⟩,⟨⟨⟨Z35,(R (R Z4590 u39 39) u103 103),Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5580 u23 23) u112 112) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,Z7548,Z1869,Z1869⟩,Z2992⟩,⟨⟨(R u84 Z186 84),(R Z4843 u8 8),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1192,Z6062,Z1192,Z1192⟩,Z2185,Z3451⟩,⟨⟨Z455,(R Z5089 u22 22),Z455,Z455⟩,⟨(R u84 Z1447 84),Z6426,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2338 45),Z3760⟩,⟨⟨Z563,(R Z5276 u127 127),Z563,Z563⟩,⟨Z1756,(R (R Z7188 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2604 113),(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4671 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R (R Z5646 u112 112) u127 127),Z934,Z934⟩,⟨Z1951,Z7824,Z1951,Z1951⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z277,(R (R Z4913 u39 39) u103 103),Z277,Z277⟩,⟨Z1307,Z6146,Z1307,Z1307⟩,Z2224,Z3503⟩,⟨⟨Z495,Z5115,Z495,Z495⟩,⟨(R u93 Z1487 93),Z6562,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2494 49),Z3847⟩,⟨⟨(R Z590 u16 16),(R Z5431 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1814 u103 103),(R (R Z7402 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2713 113),Z4227⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4756 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1019 84),(R (R Z5790 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1976,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z298,(R Z4960 u22 22),Z298,Z298⟩,⟨Z1355,Z6266,Z1355,Z1355⟩,Z2270,Z3614⟩,⟨⟨Z511,(R (R Z5157 u39 39) u103 103),Z511,Z511⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6694,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2517 113),Z3886⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5472 u22 22) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1831,(R (R Z7444 u16 16) u80 80),Z1831,Z1831⟩,(R (R Z2836 u103 103) u120 120),(R Z4344 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4479,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R Z5526 u23 23),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1855,(R (R Z7481 u16 16) u80 80),Z1855,Z1855⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z174,(R (R Z4813 u8 8) u23 23),Z174,Z174⟩,⟨(R u93 Z1083 93),Z6002,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2151,Z3372⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5041 u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1410,Z6358,Z1410,Z1410⟩,(R u109 Z2319 109),Z3716⟩,⟨⟨Z548,(R Z5226 u23 23),Z548,Z548⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7068 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2575,(R (R Z4048 u8 8) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z5597 u127 127),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u109 Z1906 109),Z7590,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3018⟩,⟨⟨(R u1 Z195 1),(R Z4861 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z6078,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2189,Z3462⟩,⟨⟨Z471,(R (R (R Z5094 u22 22) u39 39) u103 103),Z471,Z471⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6494,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u126 (R u109 Z2363 109) 126),Z3764⟩,⟨⟨Z568,(R Z5280 u112 112),Z568,Z568⟩,⟨Z1762,(R (R Z7199 u16 16) u80 80),Z1762,Z1762⟩,(R u113 Z2614 113),Z4156⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4736 u8 8) u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5675 u112 112),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,Z1961,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z285,(R Z4923 u23 23),Z285,Z285⟩,⟨Z1323,Z6178,Z1323,Z1323⟩,Z2238,Z3524⟩,⟨⟨Z499,(R Z5122 u112 112),Z499,Z499⟩,⟨(R u93 Z1493 93),Z6586,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2505 49),Z3854⟩,⟨⟨Z600,(R Z5436 u22 22),Z600,Z600⟩,⟨Z1819,(R (R Z7406 u16 16) u80 80),Z1819,Z1819⟩,Z2734,(R Z4317 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4767 u8 8) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1029 84),(R Z5801 u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u56 Z2044 56),Z3317⟩,⟨⟨(R (R (R Z325 u8 8) u23 23) u39 39),(R (R Z4983 u39 39) u103 103),(R (R (R Z325 u8 8) u23 23) u39 39),(R (R (R Z325 u8 8) u23 23) u39 39)⟩,⟨Z1359,(R (R Z6294 u16 16) u80 80),Z1359,Z1359⟩,Z2277,Z3619⟩,⟨⟨Z519,(R (R Z5166 u39 39) u103 103),Z519,Z519⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z6791 u16 16) u80 80),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,(R u49 Z2523 49),(R Z3984 u8 8)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5480 u22 22) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1835,(R (R Z7450 u16 16) u80 80),Z1835,Z1835⟩,(R u56 (R u24 Z2844 24) 56),(R Z4381 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,(R Z5552 u23 23),Z776,Z776⟩,⟨Z1859,Z7495,Z1859,Z1859⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z178,(R (R (R Z4825 u8 8) u23 23) u127 127),Z178,Z178⟩,⟨(R Z1142 u88 88),Z6022,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2164,Z3382⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5061,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u32 Z1414 32),Z6378,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u109 Z2326 109),Z3729⟩,⟨⟨Z555,Z5238,Z555,Z555⟩,⟨Z1730,Z7085,Z1730,Z1730⟩,(R u49 Z2579 49),Z4073⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4627 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z921 84),Z5619,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1931,Z7713,Z1931,Z1931⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4876 u8 8) u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2203,Z3489⟩,⟨⟨Z477,(R Z5102 u23 23),Z477,Z477⟩,⟨(R u29 Z1471 29),Z6518,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3793⟩,⟨⟨Z575,(R (R (R Z5291 u39 39) u103 103) u127 127),Z575,Z575⟩,⟨(R Z1788 u39 39),(R (R Z7298 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2652 u20 20) u60 60),Z4164⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4741 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z969 84),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u84 Z969 84),(R u84 Z969 84)⟩,Z1966,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z289,Z4930,Z289,Z289⟩,⟨Z1341,Z6202,Z1341,Z1341⟩,Z2243,Z3575⟩,⟨⟨Z503,Z5131,Z503,Z503⟩,⟨Z1500,Z6606,Z1500,Z1500⟩,(R u113 Z2509 113),Z3866⟩,⟨⟨(R Z612 u80 80),(R Z5445 u22 22),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1823,(R (R Z7416 u16 16) u80 80),Z1823,Z1823⟩,(R u126 Z2777 126),(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4775 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5842 u127 127),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,(R (R Z2079 u103 103) u120 120),Z3321⟩,⟨⟨Z332,Z4995,Z332,Z332⟩,⟨Z1370,(R (R Z6310 u16 16) u80 80),Z1370,Z1370⟩,(R u124 Z2284 124),Z3641⟩,⟨⟨Z529,(R Z5178 u112 112),Z529,Z529⟩,⟨(R u29 Z1569 29),Z6887,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2529 49),(R (R Z3994 u8 8) u23 23)⟩,⟨⟨(R Z695 u16 16),(R (R (R (R Z5487 u22 22) u39 39) u103 103) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1843,(R (R Z7455 u16 16) u80 80),Z1843,Z1843⟩,(R u56 (R u24 Z2856 24) 56),(R (R (R Z4390 u23 23) u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4424,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z720 u80 80),(R Z5511 u23 23),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1848,(R (R Z7463 u16 16) u80 80),Z1848,Z1848⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z163 u8 8),(R (R Z4800 u8 8) u22 22),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5970 u16 16) u80 80),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,(R u109 Z2110 109),Z3328⟩,⟨⟨(R Z348 u103 103),(R Z5020 u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1394,(R (R Z6321 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2306 45),Z3649⟩,⟨⟨Z541,(R Z5210 u22 22),Z541,Z541⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6944 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2551 113),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5560 u23 23) u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,Z7533,Z1866,Z1866⟩,(R u126 Z2989 126)⟩,⟨⟨(R u84 Z183 84),(R Z4840 u8 8),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1147 u88 88),Z6046,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2182,Z3427⟩,⟨⟨(R u65 Z441 65),(R Z5068 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1441 84),Z6414,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2333 45),Z3756⟩,⟨⟨Z560,(R Z5253 u112 112),Z560,Z560⟩,⟨Z1749,Z7100,Z1749,Z1749⟩,(R u49 Z2591 49),(R (R Z4092 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4648 u39 39) u103 103) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,(R Z5633 u112 112),Z927,Z927⟩,⟨Z1945,Z7751,Z1945,Z1945⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4904,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u93 Z1292 93),Z6134,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2217,Z3498⟩,⟨⟨Z489,(R Z5109 u23 23),Z489,Z489⟩,⟨(R u93 Z1484 93),Z6546,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3830⟩,⟨⟨(R Z586 u16 16),(R (R Z5424 u22 22) u23 23),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1811,(R (R Z7398 u16 16) u80 80),Z1811,Z1811⟩,(R u124 (R u84 Z2674 84) 124),Z4219⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4751 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,(R (R Z5753 u39 39) u103 103),Z988,Z988⟩,Z1973,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z294,(R Z4956 u22 22),Z294,Z294⟩,⟨Z1350,Z6254,Z1350,Z1350⟩,Z2255,Z3589⟩,⟨⟨Z508,(R (R Z5149 u39 39) u103 103),Z508,Z508⟩,⟨(R u93 Z1532 93),Z6662,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2514 113),Z3882⟩,⟨⟨(R Z617 u80 80),(R Z5464 u22 22),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1828,(R (R Z7437 u16 16) u80 80),Z1828,Z1828⟩,(R u56 Z2789 56),(R (R (R Z4338 u22 22) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4444,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z5522 u23 23),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1852,(R (R Z7471 u16 16) u80 80),Z1852,Z1852⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R (R (R Z4805 u8 8) u22 22) u39 39) u103 103),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),Z5990,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2122 109),Z3352⟩,⟨⟨Z383,(R Z5028 u127 127),Z383,Z383⟩,⟨Z1407,(R (R Z6334 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2315 109),Z3707⟩,⟨⟨Z545,(R Z5216 u22 22),Z545,Z545⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7017,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2556 113),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4591 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z5589,Z883,Z883⟩,⟨Z1870,Z7554,Z1870,Z1870⟩,Z2999⟩,⟨⟨(R u84 Z187 84),(R (R Z4848 u8 8) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1193,Z6066,Z1193,Z1193⟩,Z2186,Z3452⟩,⟨⟨Z459,(R Z5090 u22 22),Z459,Z459⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6434,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u109 Z2360 109),Z3761⟩,⟨⟨Z564,(R (R Z5277 u39 39) u103 103),Z564,Z564⟩,⟨Z1759,(R (R Z7191 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2605 113),(R Z4130 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4672 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R (R Z5664 u39 39) u103 103),Z936,Z936⟩,Z1954,(R u124 Z3086 124)⟩,⟨⟨Z281,Z4915,Z281,Z281⟩,⟨Z1310,Z6154,Z1310,Z1310⟩,Z2235,Z3505⟩,⟨⟨Z496,Z5118,Z496,Z496⟩,⟨(R u93 Z1489 93),Z6570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2496 49),Z3848⟩,⟨⟨Z593,(R Z5433 u22 22),Z593,Z593⟩,⟨Z1815,(R (R Z7403 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2714 113),(R (R Z4313 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4759 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1023 84),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2030,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z300,(R (R Z4965 u22 22) u127 127),Z300,Z300⟩,⟨Z1356,Z6270,Z1356,Z1356⟩,(R u124 Z2271 124),Z3615⟩,⟨⟨Z512,Z5158,Z512,Z512⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6783 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2518 113),(R Z3976 u8 8)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5473 u22 22) u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1832,(R (R Z7445 u16 16) u80 80),Z1832,Z1832⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z4350 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4483 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R (R Z5531 u23 23) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1856,(R (R Z7484 u16 16) u80 80),Z1856,Z1856⟩,(R u124 Z2976 124)⟩,⟨⟨(R u84 Z175 84),(R (R Z4816 u8 8) u23 23),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1128,Z6006,Z1128,Z1128⟩,Z2156,Z3373⟩,⟨⟨(R Z401 u80 80),(R Z5046 u127 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1411,Z6362,Z1411,Z1411⟩,(R u109 Z2321 109),Z3718⟩,⟨⟨Z550,(R (R (R Z5227 u23 23) u39 39) u103 103),Z550,Z550⟩,⟨Z1712,(R (R Z7075 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2576 49),Z4052⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4603 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z907 u20 20),Z5608,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1917 109),Z7615,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4868 u8 8) u39 39) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1198 u88 88),Z6086,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2197,Z3463⟩,⟨⟨Z472,(R Z5095 u22 22),Z472,Z472⟩,⟨(R u124 Z1455 124),Z6498,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2364 109),Z3765⟩,⟨⟨Z569,(R Z5284 u127 127),Z569,Z569⟩,⟨Z1763,(R (R Z7200 u16 16) u80 80),Z1763,Z1763⟩,(R u113 Z2615 113),(R (R Z4158 u39 39) u103 103)⟩⟩,⟨⟨⟨Z87,(R (R Z4737 u8 8) u23 23),Z87,Z87⟩,⟨(R Z960 u20 20),(R Z5679 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1962,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z286,Z4925,Z286,Z286⟩,⟨Z1327,Z6182,Z1327,Z1327⟩,Z2239,Z3564⟩,⟨⟨Z500,(R Z5126 u127 127),Z500,Z500⟩,⟨(R u93 Z1494 93),Z6590,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2506 113),Z3855⟩,⟨⟨Z606,(R Z5437 u22 22),Z606,Z606⟩,⟨Z1820,(R (R Z7408 u16 16) u80 80),Z1820,Z1820⟩,(R u126 Z2768 126),(R Z4318 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4769 u8 8) u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1030 84),(R (R Z5810 u112 112) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u56 Z2047 56),Z3318⟩,⟨⟨Z328,(R Z4990 u127 127),Z328,Z328⟩,⟨Z1360,(R (R Z6298 u16 16) u80 80),Z1360,Z1360⟩,(R u124 Z2278 124),Z3632⟩,⟨⟨Z522,(R (R (R Z5171 u39 39) u103 103) u127 127),Z522,Z522⟩,⟨(R u32 (R u29 Z1557 29) 32),Z6840,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,(R u49 Z2524 49),(R (R Z3990 u8 8) u22 22)⟩,⟨⟨Z671,(R (R (R Z5481 u22 22) u39 39) u103 103),Z671,Z671⟩,⟨Z1836,(R (R Z7451 u16 16) u80 80),Z1836,Z1836⟩,(R u56 (R u24 Z2847 24) 56),(R Z4382 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4556,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5553 u23 23),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1860,Z7522,Z1860,Z1860⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R u84 Z179 84),(R Z4826 u8 8),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1143 u88 88),Z6030,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2170,Z3385⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5063,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1416,Z6386,Z1416,Z1416⟩,(R (R u109 Z2328 109) u125 125),Z3733⟩,⟨⟨Z556,(R (R Z5239 u39 39) u103 103),Z556,Z556⟩,⟨Z1734,Z7086,Z1734,Z1734⟩,(R u49 Z2587 49),Z4074⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4628 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z922 84),(R Z5620 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1936,Z7733,Z1936,Z1936⟩,(R u124 Z3034 124)⟩,⟨⟨Z244,(R (R (R Z4877 u8 8) u39 39) u103 103),Z244,Z244⟩,⟨(R u29 Z1267 29),Z6114,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2209,Z3491⟩,⟨⟨Z478,(R Z5103 u23 23),Z478,Z478⟩,⟨(R u29 Z1472 29),Z6534,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨⟨Z579,(R (R Z5419 u22 22) u23 23),Z579,Z579⟩,⟨Z1789,(R (R Z7299 u16 16) u80 80),Z1789,Z1789⟩,(R u124 Z2662 124),(R Z4188 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4742 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z970 84),(R (R (R Z5686 u39 39) u103 103) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1967,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z290,Z4931,Z290,Z290⟩,⟨Z1343,Z6210,Z1343,Z1343⟩,Z2246,Z3581⟩,⟨⟨Z504,Z5132,Z504,Z504⟩,⟨(R u32 (R u29 Z1501 29) 32),Z6614,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,(R u113 Z2510 113),Z3868⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5446 u22 22) u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1824,(R (R Z7421 u16 16) u80 80),Z1824,Z1824⟩,(R u126 Z2778 126),(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4776 u8 8) u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5875,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3323⟩,⟨⟨Z334,Z4996,Z334,Z334⟩,⟨Z1376,(R (R Z6311 u16 16) u80 80),Z1376,Z1376⟩,(R u124 Z2288 124),Z3642⟩,⟨⟨Z531,(R Z5182 u127 127),Z531,Z531⟩,⟨(R u93 Z1590 93),Z6894,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2530 49),(R (R Z3996 u8 8) u23 23)⟩,⟨⟨Z696,(R Z5488 u22 22),Z696,Z696⟩,⟨Z1844,(R (R Z7458 u16 16) u80 80),Z1844,Z1844⟩,(R u56 (R u24 Z2859 24) 56),(R (R (R Z4392 u23 23) u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4432,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z721 u80 80),(R (R (R Z5513 u23 23) u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1849,(R (R Z7465 u16 16) u80 80),Z1849,Z1849⟩,Z2946⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4801 u8 8) u22 22),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1042,Z5974,Z1042,Z1042⟩,(R u109 Z2115 109),Z3333⟩,⟨⟨(R Z349 u103 103),(R (R Z5021 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1395,(R (R Z6322 u16 16) u80 80),Z1395,Z1395⟩,(R (R u45 Z2312 45) u47 47),Z3651⟩,⟨⟨Z542,(R Z5213 u22 22),Z542,Z542⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6951,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2553 113),(R (R (R Z4018 u8 8) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5561 u23 23) u39 39) u103 103) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,Z7546,Z1867,Z1867⟩,(R u126 Z2990 126)⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4841 u8 8) u39 39) u103 103),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1186,Z6050,Z1186,Z1186⟩,Z2183,Z3430⟩,⟨⟨(R u65 Z446 65),(R Z5072 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1442,Z6418,Z1442,Z1442⟩,(R u45 Z2334 45),Z3758⟩,⟨⟨Z561,(R Z5257 u127 127),Z561,Z561⟩,⟨Z1751,Z7130,Z1751,Z1751⟩,(R u113 Z2602 113),Z4096⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,(R Z5638 u112 112),Z928,Z928⟩,⟨Z1946,Z7770,Z1946,Z1946⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z275,Z4909,Z275,Z275⟩,⟨(R u93 Z1293 93),Z6138,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2220,Z3500⟩,⟨⟨Z491,(R (R Z5110 u23 23) u112 112),Z491,Z491⟩,⟨(R u93 Z1485 93),Z6554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2490 49),Z3842⟩,⟨⟨(R Z587 u16 16),(R (R Z5425 u22 22) u23 23),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1812 u103 103),(R (R Z7400 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2681,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4754 u8 8) u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1017 84),(R (R Z5762 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1974,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z295,(R Z4957 u22 22),Z295,Z295⟩,⟨Z1353,Z6258,Z1353,Z1353⟩,Z2260,Z3591⟩,⟨⟨Z509,Z5151,Z509,Z509⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6666,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2515 113),Z3883⟩,⟨⟨Z618,(R (R (R Z5465 u22 22) u39 39) u103 103),Z618,Z618⟩,⟨Z1829,(R (R Z7441 u16 16) u80 80),Z1829,Z1829⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z4340 u22 22) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4448,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R (R Z5524 u23 23) u39 39) u103 103),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1853,(R (R Z7472 u16 16) u80 80),Z1853,Z1853⟩,(R Z2971 u62 62)⟩,⟨⟨Z172,(R (R Z4806 u8 8) u22 22),Z172,Z172⟩,⟨(R u93 Z1077 93),Z5994,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2136,Z3357⟩,⟨⟨Z386,(R (R (R Z5031 u39 39) u103 103) u112 112),Z386,Z386⟩,⟨Z1408,(R (R Z6342 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2317 109),Z3708⟩,⟨⟨Z546,(R (R Z5221 u22 22) u127 127),Z546,Z546⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7039,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2557 113),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4592 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z904 u20 20) u22 22),(R (R Z5590 u39 39) u103 103),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u45 Z1879 45),Z7555,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3011⟩,⟨⟨Z189,(R Z4859 u8 8),Z189,Z189⟩,⟨(R Z1195 u88 88),Z6070,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2187,Z3454⟩,⟨⟨Z465,(R Z5092 u22 22),Z465,Z465⟩,⟨(R u124 Z1449 124),Z6438,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u126 (R u109 Z2361 109) 126),Z3762⟩,⟨⟨Z565,Z5278,Z565,Z565⟩,⟨Z1760,(R (R Z7195 u16 16) u80 80),Z1760,Z1760⟩,(R u113 Z2612 113),(R Z4133 u23 23)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4733 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z5672 u39 39) u103 103),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,Z1956,(R u124 Z3087 124)⟩,⟨⟨Z282,(R Z4920 u127 127),Z282,Z282⟩,⟨Z1321,Z6162,Z1321,Z1321⟩,Z2236,Z3506⟩,⟨⟨Z497,(R (R Z5119 u39 39) u103 103),Z497,Z497⟩,⟨(R u93 Z1490 93),Z6574,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2497 49),Z3849⟩,⟨⟨Z594,(R Z5434 u22 22),Z594,Z594⟩,⟨(R Z1817 u103 103),(R (R Z7404 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2719 113),(R (R Z4314 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4760 u8 8) u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1024 84),(R (R (R Z5795 u39 39) u103 103) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2041,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R Z4971 u23 23) u39 39) u103 103),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1357,Z6278,Z1357,Z1357⟩,Z2272,Z3616⟩,⟨⟨Z513,(R Z5164 u127 127),Z513,Z513⟩,⟨Z1553,(R (R Z6784 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2519 113),(R Z3980 u8 8)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5474 u22 22),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1833,(R (R Z7446 u16 16) u80 80),Z1833,Z1833⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z4366 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4484 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R (R (R Z5543 u23 23) u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1857,(R (R Z7486 u16 16) u80 80),Z1857,Z1857⟩,(R u126 Z2978 126)⟩,⟨⟨Z176,(R (R (R (R Z4818 u8 8) u23 23) u39 39) u103 103),Z176,Z176⟩,⟨Z1139,Z6014,Z1139,Z1139⟩,Z2158,Z3375⟩,⟨⟨(R Z402 u88 88),(R Z5058 u22 22),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1412,Z6366,Z1412,Z1412⟩,(R u109 Z2322 109),Z3719⟩,⟨⟨Z551,(R (R Z5234 u23 23) u127 127),Z551,Z551⟩,⟨Z1723,(R (R Z7080 u16 16) u80 80),Z1723,Z1723⟩,(R u49 Z2577 49),(R Z4062 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4623 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z908 u22 22),Z5610,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1920 u103 103),Z7616,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u1 Z207 1),(R Z4869 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1199 u88 88),Z6094,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2198,Z3465⟩,⟨⟨Z475,(R Z5096 u22 22),Z475,Z475⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6502,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u126 (R u109 Z2365 109) 126),Z3773⟩,⟨⟨Z573,(R (R Z5285 u39 39) u103 103),Z573,Z573⟩,⟨Z1765,(R (R Z7293 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2617 113),(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z4738 u8 8),Z88,Z88⟩,⟨(R u84 Z967 84),(R (R Z5680 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,Z1963,(R u124 Z3092 124)⟩,⟨⟨Z287,Z4928,Z287,Z287⟩,⟨Z1330,Z6194,Z1330,Z1330⟩,Z2240,Z3566⟩,⟨⟨Z501,Z5129,Z501,Z501⟩,⟨(R u93 Z1496 93),Z6594,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2507 113),Z3857⟩,⟨⟨Z607,(R (R Z5442 u22 22) u127 127),Z607,Z607⟩,⟨Z1821,(R (R Z7409 u16 16) u80 80),Z1821,Z1821⟩,(R u126 Z2769 126),(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4772 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1031 84),(R (R (R Z5827 u39 39) u103 103) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2069,Z3319⟩,⟨⟨Z329,Z4993,Z329,Z329⟩,⟨Z1368,(R (R Z6306 u16 16) u80 80),Z1368,Z1368⟩,(R u124 Z2282 124),Z3633⟩,⟨⟨Z524,Z5172,Z524,Z524⟩,⟨(R u29 Z1565 29),Z6848,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2525 49),(R (R Z3991 u8 8) u22 22)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5482 u22 22) u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1837,(R (R Z7453 u16 16) u80 80),Z1837,Z1837⟩,(R u56 (R u24 Z2850 24) 56),(R Z4383 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4557 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5554 u23 23) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1861,Z7524,Z1861,Z1861⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z180,(R (R (R Z4830 u8 8) u39 39) u103 103),Z180,Z180⟩,⟨(R Z1144 u88 88),Z6034,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2171,Z3388⟩,⟨⟨(R u1 Z408 1),Z5064,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1419 32),Z6390,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2329,Z3735⟩,⟨⟨Z557,(R Z5242 u112 112),Z557,Z557⟩,⟨Z1735,Z7088,Z1735,Z1735⟩,(R u49 Z2588 49),Z4084⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4631 u39 39) u103 103) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z923 84),(R Z5624 u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1937,Z7741,Z1937,Z1937⟩,(R u124 Z3035 124)⟩,⟨⟨Z247,(R (R (R (R Z4878 u8 8) u39 39) u103 103) u112 112),Z247,Z247⟩,⟨(R u93 Z1281 93),Z6118,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2210 u47 47),Z3493⟩,⟨⟨Z483,(R Z5106 u23 23),Z483,Z483⟩,⟨(R u29 Z1475 29),Z6538,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2457 u16 16) u47 47),Z3797⟩,⟨⟨Z580,(R (R Z5421 u22 22) u23 23),Z580,Z580⟩,⟨Z1799,(R (R Z7300 u16 16) u80 80),Z1799,Z1799⟩,(R u124 (R u84 Z2663 84) 124),(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4743 u8 8) u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z972 84),(R Z5692 u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,Z1969,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z291,(R Z4936 u127 127),Z291,Z291⟩,⟨Z1344,Z6218,Z1344,Z1344⟩,Z2247,Z3582⟩,⟨⟨Z505,(R Z5133 u112 112),Z505,Z505⟩,⟨(R u32 (R u29 Z1503 29) 32),Z6630,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨(R Z614 u80 80),(R Z5447 u22 22),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1825,(R (R Z7434 u16 16) u80 80),Z1825,Z1825⟩,(R u126 Z2780 126),(R Z4330 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4777 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5954,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),Z3324⟩,⟨⟨Z340,(R Z5001 u127 127),Z340,Z340⟩,⟨Z1380,(R (R Z6313 u16 16) u80 80),Z1380,Z1380⟩,(R Z2290 u112 112),Z3644⟩,⟨⟨Z536,(R (R Z5186 u112 112) u127 127),Z536,Z536⟩,⟨(R u93 Z1591 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2531 49),(R Z4004 u8 8)⟩,⟨⟨Z714,(R (R Z5493 u22 22) u127 127),Z714,Z714⟩,⟨Z1845,(R (R Z7459 u16 16) u80 80),Z1845,Z1845⟩,(R u49 Z2895 49),(R (R Z4417 u23 23) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21948 ok21948)
