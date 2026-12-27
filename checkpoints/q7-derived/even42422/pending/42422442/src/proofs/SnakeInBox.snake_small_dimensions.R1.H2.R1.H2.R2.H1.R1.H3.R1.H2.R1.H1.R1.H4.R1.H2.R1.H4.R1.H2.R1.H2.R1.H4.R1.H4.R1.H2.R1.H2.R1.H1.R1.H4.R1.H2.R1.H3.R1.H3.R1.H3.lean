import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s36270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 1071984265065775208) (lf 57349)) (node (lf 8486322024707295297670) (lf 1008913530592428078) (lf 882802288551657504) (lf 8486322024707295297670)) (node (lf 12953559213) (lf 6715425583125804515368) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 5905801224) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 3522871) (lf 882796790993436680) (lf 42334217805837)) (node (lf 130304007577765) (lf 109959484866627) (lf 1071946878650351652) (lf 130304007577765)) (node (lf 5839069255) (lf 9371810775139363586092) (lf 5839069255) (lf 5839069255)) (node (lf 7852597349) (lf 882790749048438804) (lf 7852597349) (lf 7852597349))) (node (node (lf 1237015) (lf 3408241) (lf 828739303156154380) (lf 1237015)) (node (lf 3691405331) (lf 7084324429206577840156) (lf 9002947957855609290808) (lf 3691405331)) (node (lf 112713566560397) (lf 819754096549871668) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 134150821412896) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302559) (lf 810737553727979550) (lf 792716001010778134) (lf 1302559)) (node (lf 9076653869361651826838) (lf 8264916051025648255006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 1008911877969543232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 101165472350264) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597587) (lf 3162383) (lf 76971719622664) (lf 1597587)) (node (lf 57728185999397) (lf 1008913530995081268) (lf 1062957271447273504) (lf 57728185999397)) (node (lf 12953575607) (lf 8265006128515753967656) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 698140415009931276) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980775231620) (lf 3162439) (lf 1098975073886666760) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 963886881576763476) (lf 8707691956389057855526) (lf 61026184060943)) (node (lf 40136939708425) (lf 963864886579478572) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 85222217744406) (lf 16443547845) (lf 16443547845))) (node (node (lf 963870385950048390) (lf 3219847) (lf 6789194530728616263694) (lf 963870385950048390)) (node (lf 93091568025198314593337364) (lf 6715425576528734748700) (lf 1071964470836396100) (lf 93091568025198314593337364)) (node (lf 7449862215) (lf 8265096207105371308084) (lf 7449862215) (lf 7449862215)) (node (lf 8523735087) (lf 1130504672680280102) (lf 8523735087) (lf 8523735087))) (node (node (lf 6509830175) (lf 1008913529518686238) (lf 6789194535126662774806) (lf 6509830175)) (node (lf 12953526455) (lf 7379517371482252951582) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 7896161338824648720460) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 107762542116932) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 747680004065902600) (lf 13221798021)) (node (lf 828759099802173604) (lf 1144014371850010678) (lf 1071984262045827104) (lf 828759099802173604)) (node (lf 869299194305118384) (lf 954855488301465640) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510288929) (lf 1062934733606715404) (lf 6510288929) (lf 6510288929))) (node (node (lf 114361021612172) (lf 3539279) (lf 936857579513495560) (lf 114361021612172)) (node (lf 131403384938639) (lf 123156242071648) (lf 882802289893998640) (lf 131403384938639)) (node (lf 57730333745161) (lf 8264961095818015064110) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 85222218203158) (lf 15638257863) (lf 15638257863))) (node (node (lf 3825377289) (lf 756694358065217564) (lf 81369766297620) (lf 3825377289)) (node (lf 9002839869819446395028) (lf 9371810766343270563868) (lf 1062963868517204048) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 7896107283534492270646) (lf 6510223437) (lf 6510223437)) (node (lf 909393) (lf 1107976778201088038) (lf 909393) (lf 909393))) (node (node (lf 55528894341157) (lf 954870334661230632) (lf 891795195497594902) (lf 55528894341157)) (node (lf 417835) (lf 7896107270340352737310) (lf 417835) (lf 417835)) (node (lf 5973385289) (lf 1144037459111149664) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 1044943975603830854) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 3522861) (lf 129749620097032) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 1008911876090257472) (lf 7231952429390097743908) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1044920335231418382) (lf 1925349) (lf 1925349))) (node (node (lf 5704491029) (lf 3539291) (lf 1071984262045827080) (lf 5704491029)) (node (lf 4362477613) (lf 7526983236581629083676) (lf 9003056039848619868208) (lf 4362477613)) (node (lf 13758980235) (lf 8265060175009817395246) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 101165472088096) (lf 15638241449) (lf 15638241449))) (node (node (lf 1302683) (lf 954848888547205148) (lf 8560081965106489327636) (lf 1302683)) (node (lf 101717107957911) (lf 6346436652957855711262) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1130531061630828592) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724216359) (lf 963864889196724268) (lf 828752495148040224) (lf 30239724216359)) (node (lf 1400987) (lf 6715389554328785485864) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 10402136072) (lf 1810587) (lf 1810587)) (node (lf 1148555360443547838) (lf 1071971070926241872) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 1108013062084804712) (lf 1138821)) (node (lf 22542605918217) (lf 1144009971319988270) (lf 1062946276330831904) (lf 22542605918217)) (node (lf 12684992669) (lf 810740300225347624) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 138004279394312) (lf 6241755165) (lf 6241755165))) (node (node (lf 13758472331) (lf 3473723) (lf 1044926379994693640) (lf 13758472331)) (node (lf 130303739076749) (lf 954875276826345539) (lf 9003056033251550101540) (lf 130303739076749)) (node (lf 127008023060679) (lf 900814491796176940) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 936833944576983060) (lf 7315693637) (lf 7315693637))) (node (node (lf 5838725143) (lf 3178869) (lf 936825694213242892) (lf 5838725143)) (node (lf 16308936883) (lf 7895981168451274506268) (lf 8707908139066776682552) (lf 16308936883)) (node (lf 121509793800333) (lf 864790092823658548) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 882795697320525860) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86441664369572614550798358) (lf 878301993499017246) (lf 1044917583901622294) (lf 86441664369572614550798358)) (node (lf 31339772813353) (lf 7379481342685233922078) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254343) (lf 8265060189303468556360) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1062950674377408539) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 738671705165299720) (lf 1409359877)) (node (lf 57727649128457) (lf 1144013269854871604) (lf 108857557303328) (lf 57727649128457)) (node (lf 12819292335) (lf 7822320299542938452008) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 1130494775330652172) (lf 1040479) (lf 1040479))) (node (node (lf 10671480971) (lf 3457353) (lf 101160975794184) (lf 10671480971)) (node (lf 91276186993368266130636814) (lf 116556554731587) (lf 1071947978161979430) (lf 91276186993368266130636814)) (node (lf 57730333745223) (lf 1144008871808827436) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1130494776001740822) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675913) (lf 3473789) (lf 675621310113693716) (lf 1543675913)) (node (lf 101716973740181) (lf 810733703155580956) (lf 8781713136357328388164) (lf 101716973740181)) (node (lf 12322920481182422974478) (lf 963869284625989684) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1144045712696983726) (lf 1130512369261789222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6510092321) (lf 1144001175226966046) (lf 792716003695263766) (lf 6510092321)) (node (lf 12416622761) (lf 8264961087021922041886) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553951382) (lf 9371909871923351961676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 1062957274601717828) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 82469277843464) (lf 1543577607)) (node (lf 1044936280432255140) (lf 900827140743299136) (lf 6789149506826970382372) (lf 1044936280432255140)) (node (lf 106115624272048) (lf 9371909852132142661672) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095056) (lf 698139315632504846) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5570224147) (lf 3539285) (lf 1071965570347876360) (lf 5570224147)) (node (lf 8781505959783715651726) (lf 1144037459110920259) (lf 9002893910262034235440) (lf 8781505959783715651726)) (node (lf 128107132035271) (lf 7822284274044454305838) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1130533258909286422) (lf 16040911015) (lf 16040911015))) (node (node (lf 5972959241) (lf 878297595318222876) (lf 1098959680723746836) (lf 5972959241)) (node (lf 31339772698647) (lf 900805695703154716) (lf 8781695128555888640080) (lf 31339772698647)) (node (lf 15101206733) (lf 7896125297933001785398) (lf 15101206733) (lf 15101206733)) (node (lf 7315726417) (lf 882802294390292528) (lf 7315726417) (lf 7315726417))) (node (node (lf 95119098552453) (lf 1008898681950724136) (lf 8560226081394077073430) (lf 95119098552453)) (node (lf 1564861) (lf 8265060166213724373022) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 107762542403652) (lf 1007709) (lf 1007709)) (node (lf 1007723) (lf 1071965573368102982) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4899282953) (lf 3457327) (lf 792723697592205320) (lf 4899282953)) (node (lf 59926672416805) (lf 107215269625920) (lf 8781478931584518651940) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 810742499248603180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1130534357884059662) (lf 1925351) (lf 1925351))) (node (node (lf 99516339626131) (lf 3514795) (lf 1108015258624950280) (lf 99516339626131)) (node (lf 106114751783081) (lf 711654511353249820) (lf 7305793459875714990136) (lf 106114751783081)) (node (lf 42336231399437) (lf 8265096203806836424750) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 138001997414432) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143888187405) (lf 1008892084880695324) (lf 8707691946493453205524) (lf 18143888187405)) (node (lf 135802505339063) (lf 7379454321087469649950) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 9371846814931498893376) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 1071953478740197424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88858040197222780681601030) (lf 94568939749420) (lf 1044925280483049504) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 7895981175048344272936) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 137999849668616) (lf 1826971) (lf 1826971)) (node (lf 8523849825) (lf 127553751547992) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1130537662727225452) (lf 1138823)) (node (lf 57727649128487) (lf 864790095440904244) (lf 101160975794208) (lf 57727649128487)) (node (lf 4362592303) (lf 7527091329569755938856) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 138004682096648) (lf 15101304989) (lf 15101304989))) (node (node (lf 11610988677) (lf 3408193) (lf 828759092217905160) (lf 11610988677)) (node (lf 8707709976289488486540) (lf 1008918477656555596) (lf 7674638259462424887334) (lf 8707709976289488486540)) (node (lf 963880284776317062) (lf 8265060173910305767468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 1044920335634071572) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615985488019) (lf 3309941) (lf 8781713105571002810380) (lf 100615985488019)) (node (lf 31339638579237) (lf 6641611578635998052380) (lf 8560181070686570725444) (lf 31339638579237)) (node (lf 8707800064226900869260) (lf 7896107282434980642868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307833036972) (lf 1044925283906158628) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 999886538786652302) (lf 900827138461597726) (lf 6493992586751244533782) (lf 999886538786652302)) (node (lf 3825655849) (lf 783713204902936606) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 954873080487510088) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 1130537659237564472) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 882786895388639240) (lf 4630618117)) (node (lf 128104447402149) (lf 954870335600754742) (lf 1107994367903711264) (lf 128104447402149)) (node (lf 17114325167) (lf 9371846801737359360040) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 882790748511567884) (lf 17114603743) (lf 17114603743))) (node (node (lf 11745353871) (lf 3457357) (lf 1098979471933243400) (lf 11745353871)) (node (lf 91277957943850287122137102) (lf 1008923970718318659) (lf 8781713119864653971494) (lf 91277957943850287122137102)) (node (lf 57729796874309) (lf 7822230230848925761582) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 1130500273559961622) (lf 7986864231) (lf 7986864231))) (node (node (lf 3825475607) (lf 3441023) (lf 6789077440436839301140) (lf 3825475607)) (node (lf 101716973625493) (lf 8264961085922410414108) (lf 1044943972181147718) (lf 101716973625493)) (node (lf 1712209) (lf 1144013269855338548) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 137999850078246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 417827) (lf 878300894658461736) (lf 9002803823975835500566) (lf 417827)) (node (lf 499763) (lf 7527136360068471586846) (lf 499763) (lf 499763)) (node (lf 53332287348821) (lf 963886876812034132) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577798329) (lf 1098986071620747332) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 90162369658888) (lf 2617434119)) (node (lf 7181017131) (lf 954868685058244672) (lf 9002758795676143108132) (lf 7181017131)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 15101296848) (lf 747682759824424974) (lf 15101296848) (lf 15101296848))) (node (node (lf 12013723795) (lf 3473751) (lf 1062963868517138440) (lf 12013723795)) (node (lf 26941189365801) (lf 139651063988348) (lf 8781541988576371720240) (lf 26941189365801)) (node (lf 1044949476249747652) (lf 7527172397661583638574) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 1130537656955863062) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330573015638220111880) (lf 819740898585133084) (lf 8560027921910960783380) (lf 10330573015638220111880)) (node (lf 65424633159703) (lf 918820094212669468) (lf 1071986461069115480) (lf 65424633159703)) (node (lf 5839167571) (lf 954863184882860086) (lf 5839167571) (lf 5839167571)) (node (lf 7315529777) (lf 1130512369932877872) (lf 7315529777) (lf 7315529777))) (node (node (lf 99517413499013) (lf 783720904101576748) (lf 1071939182068957206) (lf 99517413499013)) (node (lf 2056381) (lf 9371900839435329765406) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 85221546491912) (lf 680011) (lf 680011)) (node (lf 8389566573) (lf 1107994370387132486) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 9597722763) (lf 3391797) (lf 936838887815544840) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 954873083104755784) (lf 8707745998485074772004) (lf 90673421184014633310388236)) (node (lf 117111478853765) (lf 8264961094718503436332) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1130485979774369812) (lf 1990891) (lf 1990891))) (node (node (lf 117110136348821) (lf 3309923) (lf 747674506507845644) (lf 117110136348821)) (node (lf 11879686313) (lf 7084306414808068325404) (lf 8707746009480191049784) (lf 11879686313)) (node (lf 59928551661581) (lf 963865986091106350) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 10402594848) (lf 16040943819) (lf 16040943819))) (node (node (lf 85837127663781805736280076) (lf 89620667662364) (lf 7674737328758622568468) (lf 85837127663781805736280076)) (node (lf 100617327796375) (lf 8264898036627138740254) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 9371864829330008408128) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 1130537658700693552) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96218610196615) (lf 864786790463569966) (lf 828753594659684384) (lf 96218610196615)) (node (lf 8389140541) (lf 6641611585233067819048) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 101165472088072) (lf 2056395) (lf 2056395)) (node (lf 8523620417) (lf 130852286480472) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 1130538762373087342) (lf 1204363)) (node (lf 31339370061861) (lf 954862087988478004) (lf 891820483057057824) (lf 31339370061861)) (node (lf 8523341879) (lf 819747499480105000) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 138005219033096) (lf 1826911) (lf 1826911))) (node (node (lf 13758734477) (lf 3195205) (lf 96762929217544) (lf 13758734477)) (node (lf 26941189349415) (lf 112158508154947) (lf 9002803832771928522790) (lf 26941189349415)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1071941933398343700) (lf 15638241445) (lf 15638241445))) (node (node (lf 118209782210711) (lf 3277175) (lf 1044913185855111182) (lf 118209782210711)) (node (lf 64325255864341) (lf 7895990175650529263644) (lf 936856480538820676) (lf 64325255864341)) (node (lf 7449747527) (lf 7896125296833490157620) (lf 7449747527) (lf 7449747527)) (node (lf 909419) (lf 792724804284579878) (lf 909419) (lf 909419))) (node (node (lf 2214846493) (lf 963857187447791646) (lf 6494001593950499291158) (lf 2214846493)) (node (lf 4362543145) (lf 7822230222052832739358) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215052822) (lf 9371909869724328706120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 1130512371275055172) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 1044916484389896200) (lf 11074117765)) (node (lf 101716705222821) (lf 1008906378532118582) (lf 127550328864800) (lf 101716705222821)) (node (lf 4362543137) (lf 918826691282436136) (lf 4362543137) (lf 4362543137)) (node (lf 17114587295) (lf 1130517865075179532) (lf 17114587295) (lf 17114587295))) (node (node (lf 14027202703) (lf 3408207) (lf 1044942872669356040) (lf 14027202703)) (node (lf 97318524477583) (lf 117660831416406) (lf 8560118009296671146032) (lf 97318524477583)) (node (lf 57729259970569) (lf 9371756733043346669614) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1130511268676403222) (lf 7986798631) (lf 7986798631))) (node (node (lf 5973155863) (lf 139651063988259) (lf 738671705165398036) (lf 5973155863)) (node (lf 134702322458773) (lf 7822284264148849655836) (lf 8707908146763358076998) (lf 134702322458773)) (node (lf 6510223433) (lf 7896071254737473241142) (lf 6510223433) (lf 6510223433)) (node (lf 7449976881) (lf 1130533259983028262) (lf 7449976881) (lf 7449976881))) (node (node (lf 1466531) (lf 900827139132686376) (lf 8707691947592964833302) (lf 1466531)) (node (lf 516147) (lf 864777998195752990) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 1144030862041382996) (lf 6510288983) (lf 6510288983)) (node (lf 16510779576) (lf 936857584546742342) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 108856349032456) (lf 11208351879)) (node (lf 11611234443) (lf 963875879145463872) (lf 792723700276658212) (lf 11611234443)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 1130511268139532302) (lf 843811) (lf 843811))) (node (node (lf 1946329107) (lf 3391835) (lf 130849266401288) (lf 1946329107)) (node (lf 3288719401) (lf 6641539521041959993372) (lf 1071953475720118320) (lf 3288719401)) (node (lf 630859) (lf 900815591307804718) (lf 630859) (lf 630859)) (node (lf 15638257865) (lf 91269867290656) (lf 15638257865) (lf 15638257865))) (node (node (lf 253979) (lf 900809546141335580) (lf 9002758786880050085908) (lf 253979)) (node (lf 93696104703966975552176150) (lf 9371909845535072895004) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 1008906380411404342) (lf 14295916691) (lf 14295916691)) (node (lf 663601) (lf 96767425839152) (lf 663601) (lf 663601))) (node (node (lf 8412490009117514285188) (lf 900814494413422636) (lf 9003056025554968707094) (lf 8412490009117514285188)) (node (lf 2056383) (lf 1008893186271871006) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 85222083428360) (lf 1827037) (lf 1827037)) (node (lf 8523800687) (lf 1044949473161969744) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 7453250302387237781643) (lf 3408183) (lf 1071946878649925640) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 963880284506996808) (lf 8781541981979301953572) (lf 97318390292621)) (node (lf 8412634141899923931268) (lf 7822284272944942678060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 792718756500865044) (lf 1990819) (lf 1990819))) (node (node (lf 954862087519248530) (lf 3309929) (lf 1062926485121400844) (lf 954862087519248530)) (node (lf 1466419) (lf 7895963154052764991516) (lf 8560181064089500958776) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 1144009971320455214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501035) (lf 138004279394336) (lf 8389501035) (lf 8389501035))) (node (node (lf 990878240020267148) (lf 756694358199435294) (lf 8781713109969049321492) (lf 990878240020267148)) (node (lf 7010591510958326464662) (lf 7379472335485979164702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 9371900858127027437632) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 891813891691561016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6715398561535624495238) (lf 900827139535339566) (lf 1044926379994693664) (lf 6715398561535624495238)) (node (lf 4094009373) (lf 7895990182247599030312) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 108862053597192) (lf 6510321749) (lf 6510321749)) (node (lf 794689) (lf 135250333057112) (lf 794689) (lf 794689)))))) (node (node (node (node (node (lf 548875) (lf 3219847) (lf 1130534363923857512) (lf 548875)) (node (lf 1384489) (lf 95668451377198) (lf 891809487940616224) (lf 1384489)) (node (lf 12953559197) (lf 7379508369780556333096) (lf 12953559197) (lf 12953559197)) (node (lf 8389369941) (lf 10402594824) (lf 8389369941) (lf 8389369941))) (node (node (lf 9887797121270128132100) (lf 3359035) (lf 891803990382395400) (lf 9887797121270128132100)) (node (lf 103915728511117) (lf 109964250021960) (lf 1098968476817227812) (lf 103915728511117)) (node (lf 6912925767) (lf 7527172396562072010796) (lf 6912925767) (lf 6912925767)) (node (lf 7047258181) (lf 1130511268542185492) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080563219) (lf 3482023) (lf 8707691942095406694412) (lf 2080563219)) (node (lf 7717969971) (lf 7379472334386467536924) (lf 1062950674377670712) (lf 7717969971)) (node (lf 130306155323589) (lf 7379562419573154644020) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 747687708499165220) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 18144022421519) (lf 810734798842003486) (lf 828744798566613014) (lf 18144022421519)) (node (lf 9076653868811560468630) (lf 774706005648179230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 9371954901322555981888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 138001058037816) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7158066364012550996100) (lf 3391763) (lf 78067473170440) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 98966986260532) (lf 1071964470836232224) (lf 57727112224777)) (node (lf 12953575599) (lf 864783495753891880) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 85221546655756) (lf 778327) (lf 778327))) (node (node (lf 1171471) (lf 3211591) (lf 882806686598234120) (lf 1171471)) (node (lf 25841409253391) (lf 1008922871206674499) (lf 882796792335859750) (lf 25841409253391)) (node (lf 48933703852103) (lf 9371909854331165917228) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 738675561106538518) (lf 16443547813) (lf 16443547813))) (node (node (lf 963870386419851398) (lf 3391869) (lf 8781478919489890746382) (lf 963870386419851398)) (node (lf 93091568025196665124454420) (lf 7084360458003596869660) (lf 1098986069003272260) (lf 93091568025196665124454420)) (node (lf 7449665551) (lf 954862085371232308) (lf 7449665551) (lf 7449665551)) (node (lf 140203773485231) (lf 882796796832153638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 53330676293663) (lf 89620801880094) (lf 7231916392896497319958) (lf 53330676293663)) (node (lf 12416639145) (lf 7527091324072197799966) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 8265096220299510841420) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 138001863344196) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 882795696851353733) (lf 3178789) (lf 792716001010696200) (lf 882795696851353733)) (node (lf 1044931881915957412) (lf 900825483422728227) (lf 1071986461069115424) (lf 1044931881915957412)) (node (lf 869299194305118384) (lf 9371900844932887904296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510223393) (lf 1071941932861472780) (lf 6510223393) (lf 6510223393))) (node (node (lf 13960085646) (lf 3375445) (lf 108857557303304) (lf 13960085646)) (node (lf 7010555477762724118670) (lf 123153624596547) (lf 8560172052492199690288) (lf 7010555477762724118670)) (node (lf 99135754527527676485877768) (lf 819750798014988334) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 137998776336406) (lf 15638257831) (lf 15638257831))) (node (node (lf 5972860937) (lf 878294296783290396) (lf 1044916484389994516) (lf 5972860937)) (node (lf 9002857884217955877012) (lf 7822320292945868685340) (lf 1071971067906162768) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 8265042165009354391606) (lf 6510223433) (lf 6510223433)) (node (lf 909361) (lf 1130538757541249062) (lf 909361) (lf 909361))) (node (node (lf 88255274378863047984037892) (lf 963862690173468712) (lf 8560181045397803286550) (lf 88255274378863047984037892)) (node (lf 417819) (lf 8265042151815214858270) (lf 417819) (lf 417819)) (node (lf 6510288969) (lf 137998641618964) (lf 6510288969) (lf 6510288969)) (node (lf 1024123) (lf 1130531063107223622) (lf 1024123) (lf 1024123)))) (node (node (node (lf 891803995751956615) (lf 3359023) (lf 130849265942536) (lf 891803995751956615)) (node (lf 1417261) (lf 1008913531800387648) (lf 828752497295687716) (lf 1417261)) (node (lf 55531042086981) (lf 7379508371979579588652) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1130531059349127182) (lf 1990885) (lf 1990885))) (node (node (lf 3556941829) (lf 3318163) (lf 1099005860212703240) (lf 3556941829)) (node (lf 4362477609) (lf 7822131141761518780444) (lf 9076843016143592292400) (lf 4362477609)) (node (lf 15772246155) (lf 918829989817319470) (lf 15772246155) (lf 15772246155)) (node (lf 15638012073) (lf 107762541953056) (lf 15638012073) (lf 15638012073))) (node (node (lf 1269907) (lf 954870333855924252) (lf 8707655917696434176020) (lf 1269907)) (node (lf 135802102669491) (lf 6420223629252828135454) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610181) (lf 7896107289032050409536) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 1062946279485440048) (lf 16443662547) (lf 16443662547))) (node (node (lf 25841275035655) (lf 1008900885470511148) (lf 882795691481792544) (lf 25841275035655)) (node (lf 2056363) (lf 7379472340983537303592) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 16844587016) (lf 1827027) (lf 1827027)) (node (lf 1148555359906676926) (lf 1130534362313244752) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1130538761970434152) (lf 1204357)) (node (lf 57727112241189) (lf 1144021519413788718) (lf 1071953475719790624) (lf 57727112241189)) (node (lf 864795044384964764) (lf 9371756729744811786280) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8389369885) (lf 129752774836232) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293049483) (lf 3506491) (lf 1062940778772611080) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 954875284275494988) (lf 8781713118765142343716) (lf 6936768500368374268044)) (node (lf 118210990497927) (lf 9371846803936382615596) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 1130517865612050452) (lf 7315693605) (lf 7315693605))) (node (node (lf 5838921751) (lf 3195253) (lf 8707800028486463782924) (lf 5838921751)) (node (lf 16308953267) (lf 8264916049926136627228) (lf 8781713129760258621496) (lf 16308953267)) (node (lf 130305886822541) (lf 9371810779537410097204) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 891802896575283236) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 86441664369572614550798350) (lf 864780749256523806) (lf 1062931982679539734) (lf 86441664369572614550798350)) (node (lf 3825655861) (lf 7822203200455068467230) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 918844283468480584) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260727) (lf 1130533261190987832) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 747678904554258440) (lf 2483101701)) (node (lf 57728185999369) (lf 864791194952532022) (lf 1044943972181000224) (lf 57728185999369)) (node (lf 12819292319) (lf 7896107275837910876200) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 792718755963994124) (lf 778271) (lf 778271))) (node (node (lf 11745222795) (lf 3375437) (lf 1044936275599491080) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 116561319788628) (lf 8707908129171172032550) (lf 91277957943850287122169894)) (node (lf 48933166964745) (lf 6715425586424339398702) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 792716001010737174) (lf 7986815079) (lf 7986815079))) (node (node (lf 3825393685) (lf 3539325) (lf 6051207677487115059220) (lf 3825393685)) (node (lf 99517816152213) (lf 9371756723147742019612) (lf 936857580050448454) (lf 99517816152213)) (node (lf 12322920488879407054862) (lf 9371909858729212428340) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 131407344877742) (lf 936839992360697894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 303139) (lf 774711505823563816) (lf 8560081966206000955414) (lf 303139)) (node (lf 12953526441) (lf 819742001921966110) (lf 12953526441) (lf 12953526441)) (node (lf 1108003719927611542) (lf 1008918475039309900) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372058511608756486326) (lf 1130533261996294212) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 1044917583901540360) (lf 2617319431)) (node (lf 1400875) (lf 918839888039215168) (lf 747687704002871332) (lf 1400875)) (node (lf 106115490054320) (lf 1008898683830009896) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101313244) (lf 698140415144149006) (lf 15101313244) (lf 15101313244))) (node (node (lf 82814444134824463330082835) (lf 3359063) (lf 1098987168514752520) (lf 82814444134824463330082835)) (node (lf 8781505959783715618958) (lf 1144037463741677664) (lf 891809489148756016) (lf 8781505959783715618958)) (node (lf 128107132035269) (lf 8265006131814288850990) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 1071941933532561430) (lf 16577781959) (lf 16577781959))) (node (node (lf 5973155873) (lf 810737553593761820) (lf 6125057704176870785044) (lf 5973155873)) (node (lf 65424767508519) (lf 9371846795140289593372) (lf 8781713142954398154832) (lf 65424767508519)) (node (lf 15101206729) (lf 8265060179407863906358) (lf 15101206729) (lf 15101206729)) (node (lf 7315726385) (lf 882802292242808880) (lf 7315726385) (lf 7315726385))) (node (node (lf 125905692598437) (lf 1008913530189774888) (lf 8707800033984021921814) (lf 125905692598437)) (node (lf 1548467) (lf 918821193724297246) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 114359612170320) (lf 778315) (lf 778315)) (node (lf 2089211) (lf 1130534361642156102) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9740205152082650513412) (lf 3506479) (lf 828752495148040200) (lf 9740205152082650513412)) (node (lf 59926672416781) (lf 1144019869408149568) (lf 9002839860469435924516) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 7084369473998944649260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1098963530759962638) (lf 1990887) (lf 1990887))) (node (node (lf 117108525670547) (lf 3162467) (lf 1099009158747635720) (lf 117108525670547)) (node (lf 11879702697) (lf 9371657643955939688476) (lf 7674728341350577111096) (lf 11879702697)) (node (lf 59928820162629) (lf 954858786836348974) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 114359611818016) (lf 16040960235) (lf 16040960235))) (node (node (lf 85835946946058649289785356) (lf 1008895937198424092) (lf 9002839851673342902292) (lf 85835946946058649289785356)) (node (lf 101717107859607) (lf 7527028273677414498334) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 7896125303430559924288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 1071953476592713776) (lf 2007157) (lf 2007157))) (node (node (lf 88859811084653856798556166) (lf 94566322036780) (lf 1062939679260966944) (lf 88859811084653856798556166)) (node (lf 4362575925) (lf 8264916056523206393896) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 96767425511432) (lf 1728715) (lf 1728715)) (node (lf 8523849793) (lf 138004279394392) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1099009161364930670) (lf 1204359)) (node (lf 31338833174537) (lf 864790088998453300) (lf 1044936275599491104) (lf 31338833174537)) (node (lf 4362592287) (lf 7822239234749645635624) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 134150821412872) (lf 14832804045) (lf 14832804045))) (node (node (lf 13758472325) (lf 3440961) (lf 882802288551657480) (lf 13758472325)) (node (lf 8707709974640019669132) (lf 1008918473160097859) (lf 792724799788285990) (lf 8707709974640019669132)) (node (lf 1035937878814244998) (lf 918828890305691692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 1130531059751780372) (lf 15906709733) (lf 15906709733))) (node (node (lf 118208171532435) (lf 3162487) (lf 6493929531958414721038) (lf 118208171532435)) (node (lf 64324987412517) (lf 7084333436405832597532) (lf 8707755023276515573828) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 8265042163909842763828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 1062939682415673380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 999903581552459926) (lf 918821190502998046) (lf 6789140491931134230550) (lf 999903581552459926)) (node (lf 35737953542185) (lf 6715425577628246376478) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151174) (lf 9371900862525073948744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113039213249465437307715638) (lf 1107986673805738040) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 891794094777597960) (lf 4630683653)) (node (lf 101716705222823) (lf 963870386754863158) (lf 1062963868517138464) (lf 101716705222823)) (node (lf 17114325151) (lf 7822338313941447966760) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 891797947766325260) (lf 15101321375) (lf 15101321375))) (node (node (lf 783713206178758790) (lf 3490125) (lf 891820483057057800) (lf 783713206178758790)) (node (lf 97318524510375) (lf 1008923977362178134) (lf 7231952435987167510576) (lf 97318524510375)) (node (lf 44535120437257) (lf 7896017207143898185774) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 828747553654112278) (lf 7449927751) (lf 7449927751))) (node (node (lf 5972959255) (lf 3473791) (lf 675621313871790100) (lf 5972959255)) (node (lf 134702591025317) (lf 819740902410338332) (lf 1062958370959065158) (lf 134702591025317)) (node (lf 5436448841) (lf 7379562420672666271798) (lf 5436448841) (lf 5436448841)) (node (lf 7449976937) (lf 1044926383417786406) (lf 7449976937) (lf 7449976937))) (node (node (lf 1351843) (lf 878301994170105896) (lf 7674674279463350894614) (lf 1351843)) (node (lf 499755) (lf 7822284265248361283614) (lf 499755) (lf 499755)) (node (lf 48934106603593) (lf 9371909876321398472788) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580601) (lf 1130537660042870852) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 91262015504392) (lf 4764917767)) (node (lf 3154468875) (lf 954868679756505152) (lf 6789194542823244169252) (lf 3154468875)) (node (lf 614467) (lf 7379481350381815316524) (lf 614467) (lf 614467)) (node (lf 843877) (lf 792718756098211854) (lf 843877) (lf 843877))) (node (node (lf 14161207443) (lf 3490135) (lf 1071971067906097160) (lf 14161207443)) (node (lf 35737416622125) (lf 6198817663272125448220) (lf 8707800048277673082928) (lf 35737416622125)) (node (lf 127556839325892) (lf 7822320302841473335342) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908841) (lf 1107970730551590934) (lf 1908841) (lf 1908841))) (node (node (lf 10330573028833030750228) (lf 878301993364799516) (lf 8781388850795878055956) (lf 10330573028833030750228)) (node (lf 93694038668630720082395158) (lf 7896161312436369653788) (lf 1099008059235991640) (lf 93694038668630720082395158)) (node (lf 5839151123) (lf 8265105215404137693238) (lf 5839151123) (lf 5839151123)) (node (lf 860241) (lf 936845489918836784) (lf 860241) (lf 860241))) (node (node (lf 125906229502117) (lf 878297596391964716) (lf 1098960780235833366) (lf 125906229502117)) (node (lf 1564851) (lf 8265105202209998159902) (lf 1564851) (lf 1564851)) (node (lf 1007691) (lf 137998104625160) (lf 1007691) (lf 1007691)) (node (lf 8389566557) (lf 1130538759688732742) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 13624254603) (lf 3424565) (lf 90165859352584) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 954873077803057219) (lf 9002893903664964468772) (lf 90673421238059478307651596)) (node (lf 125908377247941) (lf 819749698503360556) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 738675560972320788) (lf 1925315) (lf 1925315))) (node (node (lf 117110136283269) (lf 3342691) (lf 792710503452639244) (lf 117110136283269)) (node (lf 12953460909) (lf 7379454319987958022172) (lf 8781532985775163473976) (lf 12953460909)) (node (lf 100344827939109294114947140) (lf 9371909855430677545006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 8255111200) (lf 16040943787) (lf 16040943787))) (node (node (lf 85837127663780156267462668) (lf 85770229014556) (lf 1044916484390453268) (lf 85837127663780156267462668)) (node (lf 135801968418967) (lf 756691607138664478) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 7896161332227578953792) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798484) (lf 1107982275759226928) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 127005875314855) (lf 900815587817930787) (lf 882796790993436704) (lf 127005875314855)) (node (lf 4094074925) (lf 7084333443002902364200) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 138001057775624) (lf 1663131) (lf 1663131)) (node (lf 1024097) (lf 138004682096728) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 1108019659154571380) (lf 1335435)) (node (lf 26940786647049) (lf 963877534721294388) (lf 936856480001851424) (lf 26940786647049)) (node (lf 4228243487) (lf 7379562412976084877352) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 698136016963354636) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049477) (lf 3260741) (lf 1044931877552914440) (lf 95118293049477)) (node (lf 26941189349391) (lf 1144026463994478659) (lf 7674674288259443916838) (lf 26941189349391)) (node (lf 44535120453701) (lf 954857687324721196) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1130534358286712852) (lf 16443613413) (lf 16443613413))) (node (node (lf 819742003734659206) (lf 3309943) (lf 1062927584633028622) (lf 819742003734659206)) (node (lf 64324987297813) (lf 8264925057125391384604) (lf 8560226106682844512324) (lf 64324987297813)) (node (lf 5436399631) (lf 8265060178308352278580) (lf 5436399631) (lf 5436399631)) (node (lf 1040495) (lf 792724802137096230) (lf 1040495) (lf 1040495))) (node (node (lf 35736342749213) (lf 963877533244899358) (lf 6789149499130388987926) (lf 35736342749213)) (node (lf 106115288719541) (lf 8264952079822667284510) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 1008916276016054344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 936856485035114564) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 1062930883167813640) (lf 13221601413)) (node (lf 128104984289445) (lf 1008913531129298998) (lf 129749620555808) (lf 128104984289445)) (node (lf 4362477601) (lf 9371864816135868874792) (lf 4362477601) (lf 4362477601)) (node (lf 1843297) (lf 85221547114508) (lf 1843297) (lf 1843297))) (node (node (lf 14027202701) (lf 3440975) (lf 1062957271447273480) (lf 14027202701)) (node (lf 131403519221927) (lf 1144031961552699459) (lf 8707691961886615994416) (lf 131403519221927)) (node (lf 57730333810761) (lf 7379517380278345973806) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 891797948437413910) (lf 6912794663) (lf 6912794663))) (node (node (lf 2214764553) (lf 734173611149213724) (lf 792714901499150356) (lf 2214764553)) (node (lf 6936804533563976614036) (lf 7896071240443822080028) (lf 8781695123058330501190) (lf 6936804533563976614036)) (node (lf 663625) (lf 8265006136212335362102) (lf 663625) (lf 663625)) (node (lf 909417) (lf 1071947981182058534) (lf 909417) (lf 909417))) (node (node (lf 1351717) (lf 918826688060915747) (lf 8781478923887937257494) (lf 1351717)) (node (lf 516139) (lf 9371810767442782191646) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 1008923972597448790) (lf 5973401673) (lf 5973401673)) (node (lf 135256306679992) (lf 1130517868967493702) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355835527) (lf 3440941) (lf 114354578259976) (lf 13355835527)) (node (lf 15772000427) (lf 963877535526600768) (lf 8560081973902582349860) (lf 15772000427)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 891797947900542990) (lf 942187) (lf 942187))) (node (node (lf 3556941843) (lf 3440987) (lf 134148203937800) (lf 3556941843)) (node (lf 4362477615) (lf 6715326497336932417564) (lf 1098975073886994480) (lf 4362477615)) (node (lf 876619) (lf 9371846805035894243374) (lf 876619) (lf 876619)) (node (lf 15638257833) (lf 137999849668640) (lf 15638257833) (lf 15638257833))) (node (node (lf 221203) (lf 900805692213452828) (lf 6789194534027151147028) (lf 221203)) (node (lf 93696104730989123407757334) (lf 1008892086760243228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 9371954895824997842998) (lf 16309215443) (lf 16309215443)) (node (lf 13577299093589848621104) (lf 138000521166896) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 8412526037914533249156) (lf 900827139401121836) (lf 8781713111068560949270) (lf 8412526037914533249156)) (node (lf 1466539) (lf 9371954882630858309662) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 137998641561608) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 1130531063778312272) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1155085) (lf 3424567) (lf 1098968476816801800) (lf 1155085)) (node (lf 130304007577771) (lf 1008916280780783688) (lf 936838888352776228) (lf 130304007577771)) (node (lf 8412670170696942895236) (lf 7896071249239915102252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1130500273425743892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 954862087049461892) (lf 3244397) (lf 1071933684510359564) (lf 954862087049461892)) (node (lf 3691421747) (lf 8264898035527627112476) (lf 8707755016679445807160) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 7084369478396991160372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 129752774836256) (lf 7315693613) (lf 7315693613))) (node (node (lf 990895282651873428) (lf 878294296917508126) (lf 9003074038853966594068) (lf 990895282651873428)) (node (lf 9076653869361651925158) (lf 7527046288075924013086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 8265105220901695832128) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936101521842143284) (lf 1130512370469748792) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 8486322024707362447522) (lf 918841538044854318) (lf 1062940778772611104) (lf 8486322024707362447522)) (node (lf 8389107757) (lf 8264925063722461151272) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 138001997414408) (lf 6510321741) (lf 6510321741)) (node (lf 1729451534465105984) (lf 138005219033176) (lf 1729451534465105984) (lf 1729451534465105984)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 1099005862830047336) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 95665833664558) (lf 96762929217568) (lf 26940786663461)) (node (lf 12685058221) (lf 7822230227550390878248) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 16845045768) (lf 6241820701) (lf 6241820701))) (node (node (lf 10537246859) (lf 3391803) (lf 936839987327189000) (lf 10537246859)) (node (lf 130304812916909) (lf 1144024264971190339) (lf 8707908128071660404772) (lf 130304812916909)) (node (lf 5839052807) (lf 7896107278036934131756) (lf 5839052807) (lf 5839052807)) (node (lf 7047258149) (lf 891797948303196180) (lf 7047258149) (lf 7047258149))) (node (node (lf 5838659603) (lf 3506545) (lf 882782498684698636) (lf 5838659603)) (node (lf 12282405043) (lf 7527046286976412385308) (lf 1071957873766629432) (lf 12282405043)) (node (lf 114912724033677) (lf 7822284277342989189172) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824868412175078228012) (lf 792723704772952100) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86440483642843358226989070) (lf 878300893987373086) (lf 891795194289324054) (lf 86440483642843358226989070)) (node (lf 1515577) (lf 6641611579735509680158) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 1144019866925105216) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443416757) (lf 1044936279022436408) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1089541) (lf 3408153) (lf 675621309442588680) (lf 1089541)) (node (lf 31339370061833) (lf 98964368547892) (lf 1098986069003108384) (lf 31339370061833)) (node (lf 12953575583) (lf 9371810772940340330536) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 738675560435449868) (lf 8523604055) (lf 8523604055))) (node (node (lf 3154370575) (lf 3293511) (lf 891813885987192840) (lf 3154370575)) (node (lf 34637770711055) (lf 1008922877850550356) (lf 8781532975879558823974) (lf 34637770711055)) (node (lf 57729796874311) (lf 1008900882853265452) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 747680004065943574) (lf 15369543845) (lf 15369543845))) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 1044913185855569934) (lf 7896026205551422750854)) (node (lf 93091568025198314593222676) (lf 7379508363183486566428) (lf 8707908145663846449220) (lf 93091568025198314593222676)) (node (lf 12322920488879407054918) (lf 9371900851529957670964) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 140203773452463) (lf 1130511269750145062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4362346525) (lf 86869740642334) (lf 7305703369191469744150) (lf 4362346525)) (node (lf 106115288703145) (lf 7822239229252087496734) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108007568553951430) (lf 954875279510765644) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421687) (lf 1044942876092203076) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1105927) (lf 3195173) (lf 828744798566531080) (lf 1105927)) (node (lf 1044936279962468516) (lf 900825489529700416) (lf 1108015258624950304) (lf 1044936279962468516)) (node (lf 106115624304824) (lf 8265105207707556298792) (lf 106115624304824) (lf 106115624304824)) (node (lf 106389051217826615441096736) (lf 1130534357749841932) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 13960085644) (lf 3391829) (lf 1044943972181000200) (lf 13960085644)) (node (lf 8781505959783715651750) (lf 123158389555296) (lf 8707746005082144538672) (lf 8781505959783715651750)) (node (lf 114912455614661) (lf 7379562416274619760686) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 1044920335768289302) (lf 16577847527) (lf 16577847527))) (node (node (lf 5973155861) (lf 774708756574732316) (lf 1062930883167911956) (lf 5973155861)) (node (lf 9002857885867424645268) (lf 7896107269240841109532) (lf 1098992666073038928) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 900819989354315830) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449747505) (lf 828759098861748272) (lf 7449747505) (lf 7449747505))) (node (node (lf 88255274414891845003001860) (lf 963877533915988008) (lf 8707754997987748134934) (lf 88255274414891845003001860)) (node (lf 1007667) (lf 900806795214782494) (lf 1007667) (lf 1007667)) (node (lf 761939) (lf 90170356359204) (lf 761939) (lf 761939)) (node (lf 1040507) (lf 1062958374113345606) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2751537159) (lf 3408175) (lf 134148203479048) (lf 2751537159)) (node (lf 24741897609229) (lf 105564056027200) (lf 8560118002699601379364) (lf 24741897609229)) (node (lf 46734412128261) (lf 7527082324569524437036) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 1062934733740933134) (lf 1876163) (lf 1876163))) (node (node (lf 5704687637) (lf 3375457) (lf 1071986461069115400) (lf 5704687637)) (node (lf 106114751783085) (lf 7895918118056491204636) (lf 8781713125362212110384) (lf 106114751783085)) (node (lf 1053954476615417994) (lf 9371864819434403758126) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1049465172316979368) (lf 138001863180320) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1269899) (lf 963856087936163868) (lf 8781442893991406600212) (lf 1269899)) (node (lf 105015777091751) (lf 6715371534432717832222) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 8265042170506912530496) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 1062946277337956400) (lf 16577880275) (lf 16577880275))) (node (node (lf 56628003282983) (lf 1008900880973979692) (lf 936838887815544864) (lf 56628003282983)) (node (lf 2056347) (lf 7527046293573482151976) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 90170355646472) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 1130537660848177232) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1071986464089030764) (lf 1335429)) (node (lf 31339370061863) (lf 819754099167117364) (lf 1098975073886666784) (lf 31339370061863)) (node (lf 1564735) (lf 7084369471799921393704) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 138004547862536) (lf 15101305045) (lf 15101305045))) (node (node (lf 112710479093899) (lf 3350935) (lf 1071947978161569800) (lf 112710479093899)) (node (lf 8707709976289488486564) (lf 963882476215304259) (lf 6789194543922755797030) (lf 8707709976289488486564)) (node (lf 127008023044231) (lf 7822338316140471222316) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 85222083985428) (lf 7852564549) (lf 7852564549))) (node (node (lf 30238650327059) (lf 3228021) (lf 1062926485121859596) (lf 30238650327059)) (node (lf 8929043885775664726162) (lf 774704906136551452) (lf 7674737355146901635140) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 7527172400960118521908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833233580) (lf 1130512369127571492) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86441664369572064459407374) (lf 864777994370547742) (lf 1071939182068498454) (lf 86441664369572064459407374)) (node (lf 35737953558569) (lf 7895990176750040891422) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426915254295) (lf 9371864833728054919240) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 1071957876786708536) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 792714901499052040) (lf 4630585349)) (node (lf 97318121824421) (lf 864791188510081078) (lf 1062958370958917664) (lf 97318121824421)) (node (lf 17114325175) (lf 8265042157312772997160) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1130500272888872972) (lf 8523603999) (lf 8523603999))) (node (node (lf 10671480967) (lf 3391821) (lf 1062950674377408520) (lf 10671480967)) (node (lf 91277957880799342247591950) (lf 1144030862041055299) (lf 8781695105466144456742) (lf 91277957880799342247591950)) (node (lf 57729259986953) (lf 7379508373079091216430) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 792718756635082774) (lf 7047274567) (lf 7047274567))) (node (node (lf 5972877333) (lf 3383707) (lf 6124994653782087483412) (lf 5972877333)) (node (lf 103916265447589) (lf 7379517370382741323804) (lf 8560226107782356140102) (lf 103916265447589)) (node (lf 12322920488879407022094) (lf 1008905280899776564) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139654017663150) (lf 1130517866820010022) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 319523) (lf 783718697226534947) (lf 8707655918795945803798) (lf 319523)) (node (lf 864792845495992488) (lf 9371765731446508404766) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108007568553853078) (lf 1144026463994871884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577896681) (lf 1071964473856475204) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 1062931982679457800) (lf 4764803079)) (node (lf 3154485291) (lf 918839882200670272) (lf 8560036937906308562980) (lf 3154485291)) (node (lf 1597507) (lf 9371954888128416448552) (lf 1597507) (lf 1597507)) (node (lf 123709958095056) (lf 137998239006734) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10134659219) (lf 3408215) (lf 114355115524104) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 139648916504700) (lf 8560181059691454447664) (lf 8781505959233624260750)) (node (lf 1044949476249747652) (lf 864786794288775214) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 1130534358420930582) (lf 16577781927) (lf 16577781927))) (node (node (lf 5973155849) (lf 810733699330375708) (lf 6493992585651732906004) (lf 5973155849)) (node (lf 65424767508503) (lf 7896125283639350624284) (lf 1062977062656868440) (lf 65424767508503)) (node (lf 123159329734856) (lf 918834387863830582) (lf 123159329734856) (lf 123159329734856)) (node (lf 893009) (lf 1130511270421233712) (lf 893009) (lf 893009))) (node (node (lf 125906229469349) (lf 92369916493864) (lf 1044917583902081046) (lf 125906229469349)) (node (lf 1548459) (lf 8265096195010743402526) (lf 1548459) (lf 1548459)) (node (lf 1007711) (lf 130852286586990) (lf 1007711) (lf 1007711)) (node (lf 2056435) (lf 1098987171132375110) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006739467) (lf 3522863) (lf 882795691481792520) (lf 1006739467)) (node (lf 59926403915789) (lf 1144019866924638272) (lf 7305793448880598712356) (lf 59926403915789)) (node (lf 117111747322053) (lf 7379517379178834346028) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1107970730014720014) (lf 1892547) (lf 1892547))) (node (node (lf 99516339626117) (lf 3195235) (lf 6493920523659648335884) (lf 99516339626117)) (node (lf 12953460911) (lf 6641584557038233780252) (lf 882806687940509752) (lf 12953460911)) (node (lf 44535388872717) (lf 9371900848231422787630) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 114357464334368) (lf 15906726091) (lf 15906726091))) (node (node (lf 85837127537679366701088780) (lf 1008892084880957468) (lf 7305793440084505690132) (lf 85837127537679366701088780)) (node (lf 135802102669479) (lf 7822176178857304195102) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 8265060184905422045248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415221) (lf 1130534360165761072) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88859811120682653817520134) (lf 1144008874291871788) (lf 1071946878649925664) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 774711503206318120) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 96765278027784) (lf 2056403) (lf 2056403)) (node (lf 1040481) (lf 129752774836312) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1130537662861443182) (lf 1335431)) (node (lf 57728185999399) (lf 900818892459933748) (lf 1062950674377408544) (lf 57728185999399)) (node (lf 4228309039) (lf 7896026211044618059816) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 138005084798984) (lf 14832803997) (lf 14832803997))) (node (node (lf 11611119757) (lf 3547567) (lf 891809487940616200) (lf 11611119757)) (node (lf 8707709976289488437388) (lf 1008918479804039244) (lf 8560081975002093977638) (lf 8707709976289488437388)) (node (lf 8486466154191170060422) (lf 9371864818334892130348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1062934734143586324) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615985488007) (lf 3211639) (lf 882783596853854222) (lf 100615985488007)) (node (lf 31339638464533) (lf 7379481341585722294300) (lf 8781541999571487998020) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 900818889842688052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307430383788) (lf 1071946881670430756) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 999903581552459918) (lf 954849988058832926) (lf 8560027923010472411158) (lf 999903581552459918)) (node (lf 4362543157) (lf 7084360459103108497438) (lf 4362543157) (lf 4362543157)) (node (lf 103366625961301253300994070) (lf 8265105225299742343240) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783987) (lf 1130538758749208632) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 936830091722391560) (lf 4630814725)) (node (lf 128104984289447) (lf 963877534855512118) (lf 1071971067906097184) (lf 128104984289447)) (node (lf 1581121) (lf 7896125290236420390952) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 1130512367516958732) (lf 17114587351) (lf 17114587351))) (node (node (lf 11879440525) (lf 3539277) (lf 936856480001851400) (lf 11879440525)) (node (lf 97318524510351) (lf 117658683932758) (lf 7305739412282139934768) (lf 97318524510351)) (node (lf 57730333745221) (lf 8264952088618760306734) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 1130504671606538262) (lf 7449927719) (lf 7449927719))) (node (node (lf 3825393673) (lf 3506559) (lf 8707538824106122330132) (lf 3825393673)) (node (lf 134702591025301) (lf 7379562406379015110684) (lf 1071965570348023878) (lf 134702591025301)) (node (lf 6510223437) (lf 7527136373262611120182) (lf 6510223437) (lf 6510223437)) (node (lf 909421) (lf 1130531060959739942) (lf 909421) (lf 909421))) (node (node (lf 1368227) (lf 864783498371137576) (lf 828744800714293270) (lf 1368227)) (node (lf 499739) (lf 7896071241543333707806) (lf 499739) (lf 499739)) (node (lf 5973401685) (lf 1008922873085821012) (lf 5973401685) (lf 5973401685)) (node (lf 16510779624) (lf 1107993270875504708) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 101158828113928) (lf 4765048839)) (node (lf 7181033515) (lf 954870336271843392) (lf 7231916400593078714404) (lf 7181033515)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 942181) (lf 828747553117241358) (lf 942181) (lf 942181))) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 127550328864776) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 6346391615862070296604) (lf 1044931877553242160) (lf 3288719405)) (node (lf 127557309112518) (lf 7896107279136445759534) (lf 127557309112518) (lf 127557309112518)) (node (lf 7047028777) (lf 1130538756467507222) (lf 7047028777) (lf 7047028777))) (node (node (lf 1269787) (lf 864780749122306076) (lf 9002749779680795328532) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 954848891231698972) (lf 1108015258624950360) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 963870384137617462) (lf 14430150867) (lf 14430150867)) (node (lf 860209) (lf 936845487771353136) (lf 860209) (lf 860209))) (node (node (lf 6641602578041397330052) (lf 864785697394393132) (lf 8707908120375079010326) (lf 6641602578041397330052)) (node (lf 1564843) (lf 963857189998084126) (lf 1564843) (lf 1564843)) (node (lf 614427) (lf 85221680726024) (lf 614427) (lf 614427)) (node (lf 114852565098911132447113276) (lf 114359611883600) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11476787339) (lf 3522869) (lf 1044925280483049480) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 954873085252239432) (lf 891802892078989348) (lf 90673421238059478307602444)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 747682760227078164) (lf 1925283) (lf 1925283))) (node (node (lf 810733704834072708) (lf 3178857) (lf 828739301008474124) (lf 810733704834072708)) (node (lf 12953460905) (lf 7527028272577902870556) (lf 9002893914660080746552) (lf 12953460905)) (node (lf 100344237589254090412032012) (lf 1008901982364893230) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 16845045792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 103914386137229) (lf 1144000075715338268) (lf 1062930883168370708) (lf 103914386137229)) (node (lf 105015642742935) (lf 9371702681051725103134) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206597) (lf 8265096213702441074752) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936101522781798452) (lf 882806692436803640) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 127004935774343) (lf 900815593925050414) (lf 936839987327189024) (lf 127004935774343)) (node (lf 4094074909) (lf 7379481348182792060968) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 107762541953032) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024065) (lf 134150821412952) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1597579) (lf 3178765) (lf 76967961526280) (lf 1597579)) (node (lf 57727649128485) (lf 1008905283517022260) (lf 107758045659168) (lf 57727649128485)) (node (lf 8523341871) (lf 7822284270745919422504) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 698139315498287116) (lf 794719) (lf 794719))) (node (node (lf 112711552835717) (lf 3293509) (lf 1062946276330831880) (lf 112711552835717)) (node (lf 26941189316623) (lf 1144026468625399884) (lf 828753596807315494) (lf 26941189316623)) (node (lf 48933166964805) (lf 9371900847131911159852) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 1098963531162615828) (lf 15906676933) (lf 15906676933))) (node (node (lf 963857191810515078) (lf 3449251) (lf 1071934784021987342) (lf 963857191810515078)) (node (lf 93089501971846011145191444) (lf 783712105391308828) (lf 1044942872669519940) (lf 93089501971846011145191444)) (node (lf 7449747471) (lf 918833288352202804) (lf 7449747471) (lf 7449747471)) (node (lf 8523735087) (lf 1130500274633703462) (lf 8523735087) (lf 8523735087))) (node (node (lf 53328528793629) (lf 1008895937332641822) (lf 7305658333195195957270) (lf 53328528793629)) (node (lf 101717107974313) (lf 810734802667208734) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164807) (lf 9371954905720602493000) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783927) (lf 1130517868833275972) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 82465519747080) (lf 11074183301)) (node (lf 128105521160357) (lf 100066497888310) (lf 130849266401312) (lf 128105521160357)) (node (lf 96716463925156082222497824) (lf 7896161319033439420456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6510288977) (lf 1044920335097200652) (lf 6510288977) (lf 6510288977))) (node (node (lf 11812323468) (lf 3457359) (lf 1071964470836232200) (lf 11812323468)) (node (lf 131403519221903) (lf 1144031966183538774) (lf 9002839867066505691184) (lf 131403519221903)) (node (lf 48933703852041) (lf 7822239238048180518958) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 1130512368188047382) (lf 16040927463) (lf 16040927463))) (node (node (lf 3825475605) (lf 711654507528044572) (lf 828743699054985236) (lf 3825475605)) (node (lf 9002857885867424759972) (lf 8265006121918684200988) (lf 8781713137456840015942) (lf 9002857885867424759972)) (node (lf 794705) (lf 864791192335286326) (lf 794705) (lf 794705)) (node (lf 7449944145) (lf 1130534359494672422) (lf 7449944145) (lf 7449944145))) (node (node (lf 29140078370853) (lf 918841537642201128) (lf 8560172038198548529174) (lf 29140078370853)) (node (lf 516123) (lf 7527172388865490616350) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 9371954913417183887446) (lf 53332287332425) (lf 53332287332425)) (node (lf 16510681272) (lf 108862053744710) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 5905842184) (lf 11208417415)) (node (lf 11745452171) (lf 1008911876090232867) (lf 8707655926492527198244) (lf 11745452171)) (node (lf 1728707) (lf 783720901484331052) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 936833944174329870) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1946329093) (lf 3473755) (lf 135247849783304) (lf 1946329093)) (node (lf 35737416605737) (lf 7084261378811794538524) (lf 8707908134668730171440) (lf 35737416605737)) (node (lf 614411) (lf 7822338317239982850094) (lf 614411) (lf 614411)) (node (lf 128108608430249) (lf 96767425511456) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 221195) (lf 900827138327379996) (lf 7305703368091958116372) (lf 221195)) (node (lf 93696104730988573316399126) (lf 9371954881531346681884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 1144014369366966326) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1044931880975925296) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412526040113556504708) (lf 918828892922937388) (lf 747687700647411744) (lf 8412526040113556504708)) (node (lf 1466523) (lf 1144001175227432990) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 85222217662472) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 1062963871671484496) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 24740957888523) (lf 3473719) (lf 792724797103849480) (lf 24740957888523)) (node (lf 103915728511141) (lf 109959484866595) (lf 1044925280483475492) (lf 103915728511141)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 828747553519894548) (lf 1876069) (lf 1876069))) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 7305703363693911605260) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 756690507627036700) (lf 936849883469054008) (lf 3557187603)) (node (lf 100344827939109294114897932) (lf 7527091336166825705524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 130852286480416) (lf 8389501005) (lf 8389501005))) (node (node (lf 990895282651873420) (lf 774708756708950046) (lf 738672804677025814) (lf 990895282651873420)) (node (lf 9076653869361651925142) (lf 7822194193255813709854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 963875881695756352) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662549) (lf 936849887965347896) (lf 16443662549) (lf 16443662549))) (node (node (lf 8486285992611741450374) (lf 1008901984982138926) (lf 1071947978161569824) (lf 8486285992611741450374)) (node (lf 8389107741) (lf 783718702461075496) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 114359611817992) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 1062977065811017832) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1130537662458789992) (lf 1106053)) (node (lf 31338833174565) (lf 1144009973803499566) (lf 1044931877552914464) (lf 31338833174565)) (node (lf 12685058205) (lf 8264952085320225423400) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 127553751547912) (lf 8389369933) (lf 8389369933))) (node (node (lf 11610988683) (lf 3440955) (lf 91265370996744) (lf 11610988683)) (node (lf 130304007577741) (lf 1144024269602144328) (lf 8781695104366632828964) (lf 130304007577741)) (node (lf 98531217821732469624815622) (lf 8265042159511796252716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1130512368053829652) (lf 7852630117) (lf 7852630117))) (node (node (lf 3691241495) (lf 3539313) (lf 891789697939456012) (lf 3691241495)) (node (lf 12148170899) (lf 7822194192156302082076) (lf 1098979471933505592) (lf 12148170899)) (node (lf 130306155323533) (lf 8265006135112823734324) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 828752501791981604) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86441664234464075638292494) (lf 819741998096760862) (lf 82469277925398) (lf 86441664234464075638292494)) (node (lf 35737953558581) (lf 7084333437505344225310) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 7822338331533634011208) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 1130531062167699512) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 872488965) (lf 3424537) (lf 81366008102920) (lf 872488965)) (node (lf 57728186064937) (lf 1144013272338382900) (lf 936857579513495584) (lf 57728186064937)) (node (lf 17114341567) (lf 7527172394363048755240) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 747682759690207244) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448981879698046982) (lf 3342663) (lf 936849882931986440) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 116559172304980) (lf 1044926379995103270) (lf 61026049777679)) (node (lf 44535120453641) (lf 9371954890327439704108) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 747682760361295894) (lf 1892455) (lf 1892455))) (node (node (lf 2214780949) (lf 3441021) (lf 8781713106670514438158) (lf 2214780949)) (node (lf 101716973740197) (lf 8264952078723155656732) (lf 8781695121958818873412) (lf 101716973740197)) (node (lf 12322848423588385046542) (lf 8265105214304626065460) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139654017663206) (lf 891803996086911014) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 6509830173) (lf 1144003926154002462) (lf 7674638250666331865110) (lf 6509830173)) (node (lf 12953526453) (lf 7896026205547059920926) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 963882478765523020) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310323383) (lf 1130531062973005892) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 891795194289242120) (lf 1006706695)) (node (lf 1044936280432255142) (lf 900825483422752832) (lf 6494001601647080685604) (lf 1044936280432255142)) (node (lf 106115624304816) (lf 963862687556223016) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095056) (lf 1130537656284774412) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1543675923) (lf 3424597) (lf 1062958370958917640) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 1144037461594194016) (lf 8781532981377116962864) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 7527136368864564609070) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1130531059885998102) (lf 16040911047) (lf 16040911047))) (node (node (lf 3825475593) (lf 878296495806578716) (lf 1071938082556870676) (lf 3825475593)) (node (lf 1499191) (lf 8265042150715703230492) (lf 8707908152260916215888) (lf 1499191)) (node (lf 14027432137) (lf 9371846809433940754486) (lf 14027432137) (lf 14027432137)) (node (lf 893033) (lf 1130504673351368752) (lf 893033) (lf 893033))) (node (node (lf 99517413531813) (lf 1008898686447255592) (lf 936831191771381782) (lf 99517413531813)) (node (lf 94905178124558540946620442) (lf 9371846796239801221150) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 137999849668635) (lf 761931) (lf 761931)) (node (lf 1007731) (lf 1130533262130511942) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2751537157) (lf 3440943) (lf 747687700647411720) (lf 2751537157)) (node (lf 26941055082509) (lf 105561438314560) (lf 8707691955289546227748) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 8264952087519248678956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1071941932995690510) (lf 1876131) (lf 1876131))) (node (node (lf 46732801187861) (lf 3408225) (lf 1099008059235991560) (lf 46732801187861)) (node (lf 11879702701) (lf 8264852999531353325596) (lf 9003074054247129382960) (lf 11879702701)) (node (lf 1679437) (lf 7896161322331974303790) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 108862053597216) (lf 1925227) (lf 1925227))) (node (node (lf 1286173) (lf 963877533110681628) (lf 828743701202665492) (lf 1286173)) (node (lf 105015777091735) (lf 7084306415907579953182) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327403610133) (lf 900825486912454720) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 1130533260654116912) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239321546759) (lf 1008913530458210348) (lf 90165859352608) (lf 30239321546759)) (node (lf 9224227824150015983770) (lf 7822194198753371848744) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 91269867290632) (lf 2056415) (lf 2056415)) (node (lf 1040509) (lf 1130538760359821392) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1130534364192292972) (lf 1597573)) (node (lf 26940786663433) (lf 878301994975412276) (lf 882806686598234144) (lf 26940786663433)) (node (lf 4362592311) (lf 7379517376979811090472) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 130852286480392) (lf 15101305037) (lf 15101305037))) (node (node (lf 10537246853) (lf 3375425) (lf 1098969576328445960) (lf 10537246853)) (node (lf 8707655931444491223180) (lf 963882483530252364) (lf 7305703377987562766374) (lf 8707655931444491223180)) (node (lf 1035945575462789314) (lf 7896125292435443646508) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 137998642118676) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832447049751) (lf 3277173) (lf 8707908114877520871436) (lf 47832447049751)) (node (lf 1482805) (lf 9371720694350722990108) (lf 891820484265033796) (lf 1482805)) (node (lf 8117504253868195217548) (lf 7822320306140008218676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 90170356072484) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 855771350710796430) (lf 900806791725080606) (lf 1107967979624333334) (lf 855771350710796430)) (node (lf 4362543159) (lf 8264925058224903012382) (lf 4362543159) (lf 4362543159)) (node (lf 65426781003847) (lf 8265096218100487585864) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798732086116386390102) (lf 1130534360702631992) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 828743699054886920) (lf 2483134469)) (node (lf 101716168335525) (lf 900827140072210486) (lf 1071965570347876384) (lf 101716168335525)) (node (lf 12819226783) (lf 900812292772921384) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 828747552983023628) (lf 15101321431) (lf 15101321431))) (node (node (lf 11745222791) (lf 3440973) (lf 1071957873766367240) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 1144030866671910996) (lf 9003056034351061729318) (lf 91277957943850287122169870)) (node (lf 48933703852101) (lf 7527082325669036064814) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 792716006044074006) (lf 7047274535) (lf 7047274535))) (node (node (lf 2214780937) (lf 3408255) (lf 6493929535256949604372) (lf 2214780937)) (node (lf 103916265447573) (lf 7527091322972686172188) (lf 8707800060372300988486) (lf 103916265447573)) (node (lf 12322920488879004368910) (lf 9371954894725486215220) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139654017630382) (lf 91269867700262) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 352291) (lf 810740302842593320) (lf 8781442895090918227990) (lf 352291)) (node (lf 516157) (lf 7379562407478526738462) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 8265105231896812109908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896633) (lf 1130534361507938372) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 1071939182068416520) (lf 2617368583)) (node (lf 3020251147) (lf 918841539252813888) (lf 8707610890496253411364) (lf 3020251147)) (node (lf 565315) (lf 1144006672785571880) (lf 565315) (lf 565315)) (node (lf 15101313232) (lf 738675560569667598) (lf 15101313232) (lf 15101313232))) (node (node (lf 14161191059) (lf 3424599) (lf 1044949469739221000) (lf 14161191059)) (node (lf 1450033) (lf 139646433460291) (lf 8707755012281399296048) (lf 1450033)) (node (lf 114362699792580) (lf 9371810776238875213870) (lf 114362699792580) (lf 114362699792580)) (node (lf 15503777959) (lf 1098963531296833558) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330428900450144256008) (lf 878300893853155356) (lf 6789140490831622602772) (lf 10330428900450144256008)) (node (lf 65424633258007) (lf 8265060165114212745244) (lf 1071984262045827160) (lf 65424633258007)) (node (lf 1728595) (lf 7896161326730020814902) (lf 1728595) (lf 1728595)) (node (lf 892977) (lf 891809493645049904) (lf 892977) (lf 892977))) (node (node (lf 125905424130181) (lf 1144006675268616232) (lf 1062931982679998486) (lf 125905424130181)) (node (lf 1548443) (lf 954849990743326750) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 138005084799003) (lf 778267) (lf 778267)) (node (lf 2056427) (lf 1130537660177088582) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2885787659) (lf 3375413) (lf 891802890870751240) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 1144021520621748288) (lf 882795692824231972) (lf 90673421238059478307651620)) (node (lf 112713432342661) (lf 7896026213243641315372) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 698140415546802196) (lf 1892515) (lf 1892515))) (node (node (lf 117108525670533) (lf 3260771) (lf 738667307118886924) (lf 117108525670533)) (node (lf 106114751766697) (lf 6715371533333206204444) (lf 8560172056890246201400) (lf 106114751766697)) (node (lf 59928820162573) (lf 8265105211006091182126) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 5905842203) (lf 15906726059) (lf 15906726059))) (node (node (lf 85837127663781805736280084) (lf 1008913529384468508) (lf 7674728321559367811092) (lf 85837127663781805736280084)) (node (lf 135802102669463) (lf 7895963155152276619294) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 918839885421969472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300533) (lf 1098975076504469552) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 100617059377319) (lf 864786796906020910) (lf 792724797103849504) (lf 100617059377319)) (node (lf 4362575901) (lf 9371720700947792756776) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 138000520839176) (lf 1728667) (lf 1728667)) (node (lf 1040449) (lf 138004547862616) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1108016360619688046) (lf 1597575)) (node (lf 57727112241161) (lf 900827139937992756) (lf 1071957873766367264) (lf 57727112241161)) (node (lf 4228309023) (lf 8264961092519480180776) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 135250333057032) (lf 14832738461) (lf 14832738461))) (node (node (lf 13758603405) (lf 3178821) (lf 936845484885409800) (lf 13758603405)) (node (lf 1433647) (lf 112161125793868) (lf 8707655927592038826022) (lf 1433647)) (node (lf 1035945575395639430) (lf 7896161321232462676012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1130533258775068692) (lf 15638241477) (lf 15638241477))) (node (node (lf 118208171532423) (lf 3252619) (lf 78071231414286) (lf 118208171532423)) (node (lf 64325255864357) (lf 7822203199355556839452) (lf 9002902928456405270596) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 9371846808334429126708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1098968479434702884) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 963859941058854942) (lf 8707601875600417259542) (lf 8191210140077751713934)) (node (lf 3825639465) (lf 7379508364282998194206) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 963880279742267464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 891820488761327684) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 81369766199304) (lf 10000375941)) (node (lf 128105521160359) (lf 1008906383028650038) (lf 1098992666072973344) (lf 128105521160359)) (node (lf 4362543153) (lf 8265060171711282511912) (lf 4362543153) (lf 4362543153)) (node (lf 14967038111) (lf 936833944040112140) (lf 14967038111) (lf 14967038111))) (node (node (lf 14026924173) (lf 3359055) (lf 107758045659144) (lf 14026924173)) (node (lf 131403519221931) (lf 117656066375747) (lf 828759094365454384) (lf 131403519221931)) (node (lf 48933166948361) (lf 810743598760230958) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 882790749182656534) (lf 7986798663) (lf 7986798663))) (node (node (lf 5972877321) (lf 3211649) (lf 9002686729286012026900) (lf 5972877321)) (node (lf 103915996881045) (lf 7527136358968959959068) (lf 1098987168514900038) (lf 103915996881045)) (node (lf 663629) (lf 7822284278442500816950) (lf 663629) (lf 663629)) (node (lf 7449976913) (lf 1062940781927301158) (lf 7449976913) (lf 7449976913))) (node (node (lf 1400995) (lf 900812295390167080) (lf 8560117995003019984918) (lf 1400995)) (node (lf 1007677) (lf 8265006123018195828766) (lf 1007677) (lf 1007677)) (node (lf 53332287348809) (lf 9371954912317672259668) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306679992) (lf 1130538759554515012) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 107756703186952) (lf 10134610055)) (node (lf 11745468587) (lf 963875884313002048) (lf 7305703376888051138596) (lf 11745468587)) (node (lf 1614019) (lf 7822203208151649861676) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 882790748645785614) (lf 843843) (lf 843843))) (node (node (lf 1220629) (lf 3359067) (lf 129749620555784) (lf 1220629)) (node (lf 35737416622121) (lf 6420178592157042720796) (lf 1062946276331159600) (lf 35737416622121)) (node (lf 127557309112516) (lf 8265042160611307880494) (lf 127557309112516) (lf 127557309112516)) (node (lf 13282128667113555558440) (lf 90170355646496) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 237595) (lf 864776894858919964) (lf 6494001592850987663380) (lf 237595)) (node (lf 93696104730989123407855638) (lf 963856090486456348) (lf 8781713156148537688168) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 9371909859828724056118) (lf 16309199059) (lf 16309199059)) (node (lf 7047094321) (lf 1130517867491098672) (lf 7047094321) (lf 7047094321))) (node (node (lf 8412526040113757855906) (lf 878307491996762156) (lf 8781695096670051434518) (lf 8412526040113757855906)) (node (lf 1564827) (lf 9371909846634584522782) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 137998238859272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 138002668650576) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624270987) (lf 3359031) (lf 1062939679260966920) (lf 13624270987)) (node (lf 97318390292645) (lf 963880277192015939) (lf 8560181053094384680996) (lf 97318390292645)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1130494775867523092) (lf 1990851) (lf 1990851))) (node (node (lf 954848892909928580) (lf 3211625) (lf 1044912086343483404) (lf 954848892909928580)) (node (lf 864788446912544936) (lf 7822176177757792567324) (lf 891813887195267128) (lf 864788446912544936)) (node (lf 100344827885064449117683724) (lf 9371954891426951331886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 127553751547936) (lf 1941613) (lf 1941613))) (node (node (lf 846763051944411276) (lf 1144021518205829148) (lf 8781695095570539806740) (lf 846763051944411276)) (node (lf 135801968320663) (lf 7084324430306089467934) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 954868682440998976) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781667380) (lf 1130511270958104632) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 100617059360903) (lf 900815587818102830) (lf 91265370996768) (lf 100617059360903)) (node (lf 8389107765) (lf 7527055300772736909352) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 138001863180296) (lf 1810525) (lf 1810525)) (node (lf 8389402689) (lf 138005084799064) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 882782497342062600) (lf 1335443)) (node (lf 31338833158153) (lf 1008905279020490804) (lf 1044942872669356064) (lf 31338833158153)) (node (lf 8523341855) (lf 7896071247040891846696) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 1130484879725854732) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552966797) (lf 3342661) (lf 1071953475719790600) (lf 112711552966797)) (node (lf 61026184060967) (lf 963886874261880899) (lf 8560118003799113007142) (lf 61026184060967)) (node (lf 57729259987013) (lf 8265105209906579554348) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1130538756333289492) (lf 15906676901) (lf 15906676901))) (node (node (lf 963870386419851410) (lf 3187075) (lf 8781388847497343172622) (lf 963870386419851410)) (node (lf 93091568025198314593337380) (lf 9371729701549977747484) (lf 1062957271447437380) (lf 93091568025198314593337380)) (node (lf 5033746447) (lf 7896161325630509187124) (lf 5033746447) (lf 5033746447)) (node (lf 909359) (lf 828753601303609382) (lf 909359) (lf 909359))) (node (node (lf 4362346527) (lf 1008893184392585246) (lf 8707610882799672016918) (lf 4362346527)) (node (lf 12416639157) (lf 7084369466302363254814) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1144024264971616328) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 107758045659163) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 738672804676943880) (lf 13221666949)) (node (lf 128105521225897) (lf 100063880175670) (lf 1062977062656868384) (lf 128105521225897)) (node (lf 106115557171377) (lf 8265096200508301541416) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332287299617) (lf 1130531059214909452) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13959807116) (lf 3490127) (lf 1098986069003108360) (lf 13959807116)) (node (lf 131403384971407) (lf 123153624596515) (lf 7305793455477668479024) (lf 131403384971407)) (node (lf 57729796874249) (lf 7896026214343152943150) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 936833944711200790) (lf 16577798375) (lf 16577798375))) (node (node (lf 5972959253) (lf 878288799225069596) (lf 882786895388737556) (lf 5972959253)) (node (lf 9002857885867424759956) (lf 864776898684125212) (lf 1044949469739286608) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 7527172402059630149686) (lf 5436448841) (lf 5436448841)) (node (lf 7449944113) (lf 1130537658029604902) (lf 7449944113) (lf 7449944113))) (node (node (lf 24741763391493) (lf 954855490918711336) (lf 8707745990788493377558) (lf 24741763391493)) (node (lf 1007679) (lf 7822320294045380313118) (lf 1007679) (lf 1007679)) (node (lf 6510288981) (lf 1144031961553010774) (lf 6510288981) (lf 6510288981)) (node (lf 16376463544) (lf 138001997561926) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 13355901063) (lf 3506477) (lf 127550328406024) (lf 13355901063)) (node (lf 15772016811) (lf 1008911880586788928) (lf 9002803831672416895012) (lf 15772016811)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 85221681332238) (lf 1892581) (lf 1892581))) (node (node (lf 3557007381) (lf 3490139) (lf 1062977062656868360) (lf 3557007381)) (node (lf 3288703017) (lf 7379409283991684235292) (lf 8781695110963702595632) (lf 3288703017)) (node (lf 15772262603) (lf 7896125293534955274286) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 138000520839200) (lf 15638241481) (lf 15638241481))) (node (node (lf 1286299) (lf 918820090991370268) (lf 792714904183635988) (lf 1286299)) (node (lf 101717107957927) (lf 1144000075715805212) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 7527172407557188288576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 1044931878828441648) (lf 7852679251) (lf 7852679251))) (node (node (lf 1368103) (lf 918841537910636588) (lf 792723697592205344) (lf 1368103)) (node (lf 2056371) (lf 6420241649148895789096) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 137998775795720) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678910) (lf 1130533262801600592) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 42333143932939) (lf 3506487) (lf 828753594659684360) (lf 42333143932939)) (node (lf 97318390243469) (lf 109962102538312) (lf 1062939679261392932) (lf 97318390243469)) (node (lf 1630279) (lf 864785694777147436) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1130504671472320532) (lf 7315726437) (lf 7315726437))) (node (node (lf 954862087519248516) (lf 3375473) (lf 7231952416195958210572) (lf 954862087519248516)) (node (lf 7717953587) (lf 6641602571436743295004) (lf 8707800052675719594040) (lf 7717953587)) (node (lf 114912724082829) (lf 8264961099116549947444) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 138004682096672) (lf 8389500973) (lf 8389500973))) (node (node (lf 8117414155484147122316) (lf 878296495940796446) (lf 747680004065984534) (lf 8117414155484147122316)) (node (lf 9076626847213796245654) (lf 7895981169550786134046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 9371909865326282195008) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662517) (lf 1130517868027969592) (lf 16443662517) (lf 16443662517))) (node (node (lf 8486322021408760414342) (lf 1008901980485607470) (lf 828759092217905184) (lf 8486322021408760414342)) (node (lf 12953559221) (lf 9371729708147047514152) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 138002668584968) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 1130533264412213352) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p36270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51bca1cc1ad28714d6e374935aa92b0ae49f0549388a20d4440c948128df51bc452549188b21a4c01d84c70a13142c23c45018a1214042fa459d8b3a17d2a47c6eb28131c9c490c7950cf5246e026947c91db0a14a04489d924223b432e47938d6e114440c8591114a1e4c471891a83ff06d40ff4807900e2272489c91f1225125e3d08496a91b06b402594398d7250e2a45c6eb0e1d52261b681fea90f113c0168468a90b1bac3955423905a20e244cd4231131520e01685aca90306b435d81eca7cf1b0c9f3547f853a07aa93dc297016547968f2927aa8fb114435b8589090d51ee15d93e0a8f310cca3bc639032551d647c86d6a8e70a0c13c83e6a8e34e9c451546f91c6214aa36c5e50a1951ae33f86d6a8d31b143d586710e61519ea0c88f4a3cb05248f25465853e07aa2d6c44f0d1a158c23445ab8b56178c2d653bb80c24eeaa31c5550b511d863b086a10cf551862b2846891d7115c47553a586a24e9240cc6b70b22121a1c0c8e310310dfe1bf83d307014e960d693a4a8bf0a5c396545d8016001c08d545b800e04729d2c6af00a207b2247c459091d124e02d8492868b1e6c3ce811e86830d141e58340922b01849d2478f8cba1e3c4768921122951661f883eb07da31a2a2bc5df0bb210b43f05211824644f40a19210824705040a69140823f048c009811ea8ab1e742ba5453a8a651548f4821f24255156111822b23c1514e82f905504424142a28d02720ca0c6c828544f836600e40ea412ba89e4504908812b230d513ea27913d027244a2a27c145025a460a38ac0cd01e91c4638a86610e212176481885c90c32254430544d8d5a1b5aa25c24d055d15ce35281dc86d315cc2fa4195879e0f24319819486c70da41b183e6840310ac2178200a893033408e54478f961cb2a22c4250889510e34e9392838706ac017826d0385510606680faa6ff05849bf85f4a87f1b34100465187561122327c6510bb2193a43dc91d10f550f622b86a108fa18542bc817a82fb057c0be543b875611022abc5570ed1242e4518921121550e61a581eca86f108c2205435802a19eaa19c6c90e5550c615d872aa85f114402a8486a85b2124487c8fd121d50ae1e783e1051550a60da86c90cf5509e3978814a84b01ac422c8452847248440b54218e5e23d2a0fc06b1142247c40a541d84ae0b0aa0dc927118f247446347658cf61f343b285f488cf113c2335419923e2282a0bd417283247e410291e8a833087410891dca82f477c903820b23dd50562f085f30a1d504e1a58c0ea82306ac0e1540f966a067c56f5131827604bc0a39130a81b0b0c39547638f9a1d8aa05c44f0d0612c4233540984f60f9a3b1c7630be9501e34184b50dad501606680f6a807064c219842f0e59500626c85fb09e94ffe31c84330fc54ff6309846d0a1d1ea63e586350f521f829fdc159082e041c0c453f982b2106c052818aa7ef109c3e587950fc1064e0b0819289fb18c49fa44f789ee171c27e53f58f96109c3f153f38b2e112e406883a81ff03fc6c187e71b0103fe3f787f51b8103e607c800b01fd112622583c90891200e01f8476900300144018800a7e31bc427253ed80be4fb29f7c7cb0f2a1f842f18768a7130b949c44827923a209a9f6c4590b461b2c24b53eb8d2e11d29f4c69904621b929f3c1b506d608dc0ff53e58d0a070a9f1c1b504660dac0ff4575885a1f7a2b8c5710aea17d29f0c1b50d8608d40fe53df8c26144a9eec45909921b0424a53db860a0dea9ecc03f01f54f5e00c811ca7ab247c47a53d3819a04823f2c7cb0fc94f4622b81b30082008a488c5550be9201e4038910a79f39a473385f4a79b1a940208478a797238c44e53c9924221129e3c4c9109b1b049e2480b9016213203cc16500f1124622c8490a78b116424953bb88b24eea9d9c60b0bfe329241bd3b3106d4f0e29393c1901e20f29dfc6eb0e4d4ef63e582010d921b343f253bb8d9e124a9dcc6cd03fd4ede0da8200a76b033408d48338c2220ca9d9c92d11c94ec607780eb00454ebe22c8496a75b11643678496a73f057c9cf53ab836a1b3c10049178806111a40fc917103d4e760af939ca753215c45bc92d116d23ee48b88fa90eb18445a84813902621d29d3c92111314e9636781fea7472394465c92d119522f641688e6901f203c45e4859924a2162469c8e911a5203640688cea743234c474887ea73f185c9cec40302f94e6e44e88e31095027e30b809ea73321cc48e882ea6b719749ad8896a72f0eac37187bc8fbf1f2c3ef53959132248447b53938dd61c329c8c873123a249a9c7c25705894e3633586710e4d4e2e32f86610e4d4e262008440a70f06dc0dc83e6a70b095c148536f881e4dba9c1c891105b24944165381838e1014145537f81a6064a438c92510e14df622d845d0be94dee2a88596a6f31164363805f09254dde37f8272a6eb0c149b9c257080a0f9a9b8c1570c1605ba9b7c2fb06ad23ae350847a8e5f247c427472d8e5a19a4397486d902621b23ffc7ff11d619729b6c2af126621a64818868a6d723fc431c92d10c54da60668022a6cf05840ca53658aaa15fa491c92512454d8e4479361925a20da49ac935107f23a441f535f87960dea1d2c3a526bb0ffc220535b923e23aa04fc15f013e20ce204817c90232044419417b82be05ea9acc4df0a19) (ReplayFast.packedGroup 6 0x5132aadc6a90dad5566013804700d5555e11c833303b55556020847aaaa723e4aa8c38100d5553e2738466a8eb0e04a3a554d898a240aaa5c6970996240a475c03f11d5240e01d8902aa9311a423386010aa2551e27c88b11115519635a9464aa8b08f434c95438662076aaa0c6b511e1491618b9244aa7f017c426553d89ce54d63488466aa5f1b04a9753558d6a009ca9a52458d1e0712874d355248a43a2a5bc691296d54ee26586e4aa73227c40d806aaa6f1ecc2c0524582924912a9ac2a72a6701aca98d42703d554be2648492aa5b1b04372552b8d9e07f240ec81d010554a601782672821549e46388d6aa4b17642d4552381321442a90c69903b1547e2f18648862b00d4348951d062a227c40581c4aa3b1594234551b8f0a1602a8cc58b0946121aa8bc6a503b554561ea8290aa271a940ec551184fe0762a74c34929d1543e203950d8c2e05eaa85c6af042e07aa28bc87906ad144628885dd0a2d0a560668295289124961608924a973014ca5c48dd8eba16b43c888dd11355426185855684bf097c33d55078af211f2a82c6690e15540e10688e8aa03109422354ff8f0a15eaa7ec6bd290953ee2f1857ca9f310b41f354f7879a05f2450c051114153d619a857aa9e71b1c9d754f1886653be31c9366a9db1a0c36b54eb868e07b23b0c6eb0ec153a634181eca9cf4e9c47b9406a9cb1a0436b54e38d1a11a2a70d4e11782041c6a054e1821604245d054df853a07aaa6ec40302f5536e212818ea9b30c1c06a51e5a3ca4994924821124a5535e3298466a9ab179432454d38c660642475c57911d5533e36186e4832f18e40cb54c389c201e2786cf0b1e1a17d2a5bc4ed08cd524e34986e4a8ff013c14e86af03d54d7e9af8442a8c31a7423c5401810a008a9f2c63326cd4ef63089377880e05f2326c60f0c994dbe2f1857ea3cb479492d820d2499479610a8227248d24b615d89258d9207f224ac6cf0929247e35794c28f27014c3c9491d836a4ef248cc3fb26ed240e22b94ce91fb12a4a5848f3808e52da478c04b28fd1d8622b876091df0154a49481988a22062474c05523c9238e0d593e48247051c09148e18a6a50020b7c15702dd06160ac8184831705640c547d58f861f520e2c1ab038905c60ab817082e7055c0b9416b82ae05aa0b6c15702d911ae227846a917f0e1c9b7418d82b206320c4c1590311061e0ac818683d306b40f4448788a2121a0f5c1ad03d51f6e3e287da912b12d4a304881912a2202420c895108120d644a88349053225441448b391d222fa446c8e91165202644688089037223440d480591c62012452c8e3114922c648188b09153240c4544873923a21ca443c925110d1ff649287fc8197249406548ad924a22b2444c92d111121de496887691bb23f448c4005923e001232ec8f30cb9236e478865c91b323bc32e45d791c2175a46bc8db0bad222e46e85d69113235c2eb488791b2175a1e3c88b078d221644383c6904722241e347fd910a0f1a065c823019500163fe8004900b2014002480990120012a68c6710e1952760af949ca9031b1c247491b80aa5202345c4ab1235124e22c8492840306d41004573836615ca2abc7cd0aad070e34581c2a7e3116c9f853f98c564fe2401c45710054e262119388a7d7115c9f553e380ba4f8a9f4c6c327d120ce0af883290eb183c43a40d582c603523b4c7cd0ed109860db82608fbb1f2c3ee47e18f961f823f1c7cb0fc507f60da81fc83f706d40fd44e588b613920bbc15f02ed05e60af817882ff057c0bf41dd836607720edc1b303b5075e0d981d683b306cc0ec41f9836a07e223bc45708ed11f622b847c8deb1f3c37a449588b21252186c1b90619157e22e855e83ab06cc0ea419182c206420cbc161032d063e0b0818e88f3115c23c447588ae11d21bbc05d06ed52b636594aca7cf01749f3549580b252523d4c42d0f514ffe3e593fea75701849d553cd88ae4f32a67c50508f153361ed83d506f55326011866d03f953162aa85a4a77312d4a6242958152008a0f6c6af035a4ee40f6428f851e0f3414a48df8bae0f1ca6488de892f116424b546180665182a65c6c727894f56375870a909f1ab442793d52899142634e8508a6eb10a49ba54c991d2222aa4bc6c90e4d2156446885491430854a4b484f835a114442788a103da121c1a385870241531e1af83e6a98b00cca03939528c1530e10a94392773508436b4377836a0ddc9dc54c1836a0db436681faa91306d4a4448c5924a2312a30c44f0d065182a5fc23312294e0e9c1843ca9731144a5c457780c24eb21b4c57706d111a62278468a97b06b40f65497835a1abca4b54bb8d8a5212a1fc05d036a0ddca1f4915836a2452a5cc58b090d51960d69464919f175c467891d11b524561b58914a96f1abca3f54b580e617d2a59c05b275d52c6340944ca9131b34a44459d8b3e1672a57c6c109324f12a56c45900be168c24a54ab8d7a1b92a54c68d0ad21de2410c91f1041529e318864c910724b444183c6a8ff06b4107947ea94b1a4ca4554a38ce21caa8f2c349290141c68f290708b0b06d448a45818b02176c2c2546f80aa51baa50c8070ef1527e200828aa8e351c42d6447b88ae11eaa4ec61502f1526e330872aa93317ac2f285a4a92f0d240f6450988ae00ec2844329865e0ca41f3546fa8fa)) (q (ReplayFast.packedGroup 6 0x18b420f878d126958ce3089602ac6301640fc562f85aa09343809629810209cab13c24d014a0abab0ad615124d58962a4864eac3721cc18f55e9884e1112af3d5e71b3b367c3f98d9cabb31a7c0ec55a988361c7c31584d9014a56a2ad2c0a5190b0abcad2852a98db0fe4adb8771106a24acb0d4c538176193a58ac36b00ba4ed24acc3ff088924d608787db126a0632411c88310ae09ba1d8c95915be57640d088230762100caea95c12b5a303c5fa8c2d082e041c12682d50c2256e46158627014a1c7c58a485babda0aba1d8d5d915be25640d0882305be0ec2411c4032baa31b46438417020e1844aca95b92b82025c6428c5310b6320a1d8cadf0342256420195d52bb2208c0be83b11a86570404b95b9197634fca708d410836216e31380a50e3e136429b95a88763100c0be95e902f6035c03d95d50722041c42d83b12b82025c66b8cad19a256e41d3811f089214dc05d91b2ac3f108c9fbc3a708890ec620b824d03c20ec49fb55e98dfe1c0404b8d8aa7ef029415443b190ca219c42c887b2c3a0ec41a948238406068420195d50c2e18446c487111a86366c38095c10722041c3e183fb19ae09340f0882305f6344c1d391b925422cb602e81f890b70fcc42d4b15ac3e0aba42dc2fb071206f418e885b04e92c0e34f81d692b32b7cb1795d9162a11241d08b2d074e58941d596290332041c581895d12b20fcc0de82df2c4e2d2421186ff0fce2d2c27e86310fc24fdc3928723068a19ec8c8869f23592c5617a82ed2c522c54aea95e9165a0e9cb12819916060fccb13562f833206845a355e9962a111421381992bd22d2a58ac2f52c520bb416783e907fe2c52b16c79d0fc12c56b12819916062d2458a962b837a106c12686ff04de215c43180a50e3e0abab13c3892c4d58a60cc8af2965b0664596562785f606645818b49162a1f0c12682d103c2208ab12c199164957ce3e287c31b3d208e20b8159110a208c43d88692be5588e3fe887906a5587e0c695ed907e21aa9c8c4032ba9474e9c8831e9d4b1834adc4adfabb22f14b0b8baf15be3a9421187e70fe62f1c5e183a1074e18c45cb87e12b621ebc3cd8345177e2f04a7087710b6a474a752cb7907f61f0c5c4824d05aa1f9c5e384270fe62f0c1d083a7075618c427e8ba1172e2da43f08717082a0784a60879b068a575ca708ea4aaf7100c06b817695bf585c5d78449178a57645bc86ff07f6585c5d7961f16d258845e384272af61fcc2228bc308060ffc3188adf172e1f84ad881bd0f3a2efc5d0877101ce0becaf687d4aaf7109c305957b15bd58863f38bc4ac3f585c17a8baea73f025c9cf561d849a0b54139561b8e06181c3ea485b90e6216ab0cc4d909f15856463856eabb35764b0a96178fea2f12b0ad5d9178a5764b0a87e7178d5856aec8baf2b93100417995c8ac270bcc223561197861fcc5e2464d8a921932b07c091010e008ab06c5e50a25232634e847a90270c8440988c8ac174e841ab560981320312b03c4d909e558163f38d68ac0718c432556018dfa13caaffc87b107557f636481faabf7016416455f5881257d22acc55901a957e61049294abef07dc05782c2864b23244098324abeb1844acf55f386a6060c15455e58c565792af8c69f03b5579e3f695e6ab7f100417295beabdf15542d355ed924e21cc19155eb83c20d52af0c4d90a555356a6a8512abb721a443e55d9833e06640d095d92bb65784af395eb2b3e57a2af5c6112bd31f9c5a455e78fce366aaf2c0a50319576ea0795db0c223592af0c2f32bc257246ce55e380be4ed2af0c2f32b922d2c04a9594abbf4f0429555dd88420e8422055dbabb2567ca0755d988021024a07d40f034a06645d755d785f6078441188690555575621083a1088956ce21795b2aba71b2c24755a9ab5214aaae8c0df02dd573e1ed828cab9b15542bd55cb88820f5414655c9884e111aae3c6312b615716078817aab870e9c22455c185da56fe2118446ab7b12042cc55bb8c225372adcc62f0c9556de1f98601010256d60738172ab6702c49f255b18c1a192a261c481098556be27c95a302e556b617a8650ab574e2ca5555a9a7820632ad3c6c303f5569643688c0904b20940a755a3916220c2ad0c6a303ad567e04a817c904b20b4412559d807e51829aec42107364d72acdc03d03a956661d08448ab2f1a640eb55958c224e72ac9c1d703aa197c00381fca33b18440be504180be1242166c429298e0b32028d19d00a20154029904080a346748418051208d4676024804b009a4672a94c6912a514da602b9368819f033c01155918d7607aaac7d4252a51559601594252ac95546aa88852ab1b0abc4348822ab1710cc31c87e0ab1318c43f0558780b6532aac2c6990dc9560e19880f8a9c715a4a71492580b22492ac0c38111f255fe35786d6aafb517c0f548df8d5e501a132c26511bd55ee2018444aaf301b40f480a7021a2002152c68500561abc0238817102a4f2439788e3038a23cca8594bd05f60fcc15182a51106215c13954a38cd6528aabbc029096e5472abac4b929d955563529554aa8b00f4aa255738c6e4d9aab8c00703b555be11881daaadb01741b581feaad700f4351833903b555a64668592aacf00ec23b45a18b424ebaab2c6852a51558e352804108f9558603993f0aabf1bcc130555d895a) (q (ReplayFast.packedGroup 6 0x140c23c4f639eb211647a784571e9217a42f085ef0f661ec47b7857b1ee616942b1858915413cde25b8817102a4e9ca0c94830d163dbc3d68f729e2737ac7ac81491db93a560a18e789c833d3c28c8f52901705841d88edc898f131c720880b1e9237ac01f8e64901739047158f63098e202c1368f05007a37ac732ce7902863d62405c5e10be6117c28a8e411c563d8c27884c7079e0f84148880b007a39e422f85e10bde59c47ac4b15896e3d62405c5e10be6117c28a8e411c563d8c27884c7004a0f3c1f082911e0a37ac0218b1510160cd47b787d119252c566f58f0509e21a247a2821f03862f9442582492796119c24c84a1109a3d3a405c4f102c21a240af80f90ac211ac44f880b0386082478c8b151d5a04dc7ac4e418e9e382c3a784c72ce63ea40128e411cca3c4c01e8e949ccb086ca94884b070239947fe8fdd1f8a0134250806a9ccb086ca94884b070212e4aac806b0e7e3994025900d2cfe0b0479b4fdd843654a442593cb070252bcaac94b71cca54bc7ee5673807e382c74ace9502863fb2b38c57d0aca3232b37d66f1f7212f47de566f894e12ac7ea4e9d8ee2039c74e566daa72119a70dc16502c20b0405949fb87ba17bca4496690ed1277e6fa80411bc927661b5945c93a738c425084991c661b3c249497f9e1212847854949acfe02f24a3c6c303f9131e1e783e10522058c0b284c713a606cc9e8967b2ce6008c4a3894904d659d24a4c5e10be614541f0815f07ae3904806897f058a3cdc14f89fb010225224bfc2310e7e3ff24a3c3cf07c20a444e9816502c606cc011866503ba59ec0af83d702c225fc4a389d91df60e940cd89d693b30f3c1f082910bc217cc0b2816313a64f4428a81b3004659cc0dd84c707ae59bc162967893a7131c1e783e10522058c1eb816513b259f4b3689df13a60b140da80231c3659c4b3ac7391c8559c627896829c373904b3a8f1293a759b40b1816513a6386cb3c900d1e260a7c79b81b5004619b40fe82032ce159e64e9816502c202cc0b181652d0206d401184572cf15a0e22b87391f59386e4e9816502c2390c15080b31c3559b6b41966d1c8159f64ec84c7079e0f8414885f302c60f5c2f081650a2a115c01181b5058a59fcb4089d32d0659f4720568384ce09ac7895681ad020a8414e8f3aad0317cc2f485e10bde394414f93ceacff05940b080b293b3131c1e783e1052217cc0b183d70bc205940b08f631c563da4782967f04da145422b8023036a0b1478c89d3054e02cc72944c7879e0f8414885f302c617840b2816113b23d8c71596731e0a09b4b3f85130a2a115c01181b50cde25f478c96810406131c0e18f4f10861aec02a872f03d60a5c05980a51ca55a060da8f190cde199c4d5820b2a763d72b3fcf0504da058c0b289df09de13c47a98f4908ae008c0da86671e3211e42658deb048608244d556739c563d8c1e783e10522058c0b281b327a259ec0118f4904061164278868900623d3cb3f8467113e37ac40d9672acff12846f5567d9c4e386c712829d04d2274ab3dc16302ca59eaa99c16502c202cc14b9532acf707640d986650045277e0b1816513ba277c011567982c2277c4bf80a51cae13c470d527ba4f6081410d8de6a4f73c0c1078de493c3278410e82111e05278678882051e6527663a783cf07c20a44b3c81630bd20f5c0b28e411e6e59ec01181b30cde19d47898267040a26ac93d8fa9098e3f14b3e89d909022784393879b0fc159f60d983cf07c20a442f985e12cfa277428984cb048559f60d98243099614dc7ee44c7a78a131c121527b879e0f841488f3703663c4c1028e4104ce26ac2f985e108be54a428a884313ba1cbc2768fdd24f63f149e38242a4f705940b086bb00aa49eab3dc3cf07c20a44b3c8f371c8205940b0845708b23ea47e280310d760154b3e8f1304ce1a4410294112cf6210ab3ecf3708b23f1402a86bb08ae3ea4018866502ca05840ec82031c16128403588152cf71cbc93dd4df03d649ec732567982c605940da802308ae1164332874f1c823ea47e280312cea3c4c0ec82030462382c7fe84b92cef0134356868328eb51d40355675ace2086c705567188ae3ea4348803108b23f1470584a12ce159ce026806aace30134ac7566f8cca115cb37826b13be13c478481d904621d2c7d2566f9c4a0764118874b1c79274e0b1816513a62744011566d84d23892b35c109030d59a619981d6accf02040b8566388ba11642d355a38a6a17ec04081712b46598a449c87b112559963e786f10be901de30a807700e217d41e8817caa3717fcae840f381e6546a08bc113022e008ab31c5fb2c31598621586370232064ab2fc5272837203c4684275885604540c7427184ea0ecc138531ba636433c250932c95bf4acc95b84b721210ec656f819f0761503e30187710faa506cb2d43b18762503cb2cd64d1ad1503e56f83b103425964318940f2cbb1844325565b8aa216d42b75659833e3592b2bd077250a085c92756558d460772191c3c10645594e21882cb8f3618d43f042c785960f5416356518d421ed2b27c551111159363f38d66ac9707bc1bf56498fea367ab23c0230cea1392b22c1ef299a0b12b21c6112b715906318963f88621f8ab1ec0a52c771c841575639812e05e29b6c72126da1f6ab1bc6cd03f558d63b88320926b) (ReplayFast.packedGroup 6 0x2cab5bc15f02c2308457d819b16e15ad67a98fe128ca3caab59cecb026e3fc2b58cf69041e3ceab57cf5d095a3d3ab56c4b909823e82b55d6a31a8d5a9e0cc898aaa570184a9556a38a3a540e28d8fc8a97f018436794bf1ba34ebca4485a89a8f17cc2f485e10bde39749e785191cb531ae6358f1904523cca635c20f042e3d72628ccdb1ad20b5c78c81e11a8d1e8e1128f1e84d703f4b518dd500b2379c02b8ddd2d4e540cb55823d1be20d246e88deb0f46382c13583cf07c20a441ee83d706f202bc62882db088231aab55d50301fa001c6f596a31baa0164b5383cf07c21e8c14896ab1c16374402d8df91bce015c6ee8de50482070c421872f2d5a246aa81c0fd000e37acb518dd500b25a9c1e783e10f460a44b558e0b1ba2016c6fc8de700ae3774a908de50386210c3979503123637c4b56c3510f62385ab55c2032a4249ea3d1cdeb0f465a9c07e96a31baa1bac35e80af0e555aa600a80170d7a3c02b53cdeb0eaa381ab52c6c729095a8e05180bcad431bac36483d707ba1a4c9e894290f2e0df2b4fc79b0b4910de21b8a48ad3b3c542918e4ead371cfc721567d9c7a099c7884e31acfa38c2775c6c329253b9e7758ee70a323bf2a07c0e5281d5a660af816112f206644a056979cc20a7479956959e060a7472749e19e062784a3f8f1092ff0f841eb897eacfb099c78456738a36395aa94c96f03322682a5bcf151f1a551474c5427a7ce3b2a9e8c1b51e01406e80d8fa109663f5280dc4b7097a3e6a809cf75029a3e827dac3b11dc53c4e3a28e0e9e031a4c1ee85ef0dd619ec3d987b10ed103f607e80c49de301aca139464898f050c79740fdace6131c78980fd0e864002770c2251f09131e07e8f13098e1e8a750cf3b1e4e25262918e50898f02f41e783e1098e0a2c07e83d7129212649f4897f858a59fa4a4d52f02ca058c1e783e1098e0a2c9e889d301fa3c4c1eb89492cfe0b1436182311d4225fc02680491f2e3ef47e68ebb290655b444f8f7910360894b4b497f8bde17842bd82310d8625fc40a94191dc23eb47cb8fa10d6651f4a5c8fb506ee3ada770c6c3046225fc40a9419102e4e9c77894831dc23f32778c817274e3fd4a5b969a9dc3520ca3e901320361acc1bb94b91d9d3a8611886c303fe058c2f483d707ba17bc0b087b318eb1eb4b4c49d3804e00b4718497f80d6089409781491d8255b47c04949aa5e05940b183cf07c2131c14593d101fa3c4c7718ee7005a01344a488a3114e4e9c40d806b044a3b843d995452d363c024a4cefd2a5e3b9c359816302c253d42c3811d1d42162c77844c781fa131cb3e95292d3a151c3498f1307c20f5c0b08949058a0b2436193e92a5e1b9471282372d3e15244bf83b12d2a3b5c7118267086e31d24bfc15f02c2274c4bf82672d4210ec63e8b01033a2ddab50cee309423b9ab4fc3cf07ae1102b4ec711098d5a6ea7194831d195a5e035804d029a3ef2b4ad6851c5e3de47ba8f07009a1a44ac7568584360894783567d8a061c42b3dc523278e37e2a94c0fd1c1e1d0c789541f879e0f74acb967b007a0cfa3d1c7431c1d03f626386eb01fa507c3d14e258056009c712541f8d261c3274ec21b2a511e8e26380fd2cea59cc7898e3d1c0e3e9401387a31d3a3c44a94869110960e04a0f958f2ab2012c7308e1b1e65507e24c84a129963f0274ed6950d3e522c0b08547281127ee39788f11cc11e8e3758203041e086c1128f331e223e140da86c90d3e59ec4fd81c9801e19ea07ec4c72ce63c4c1f083cf0516072407e8e3d1fd21e8c101820f044a3ccc7c286c92ada04dc76247a38dd61a7cb4a816502c64f4401381b302c23a743d184d328130ec477b47a38d8a11649d7867b0f461c9a74ecfe90dd617a41eb90091a3e3f04363967c9a3f0134a0f868a81fb03f426386eb0bd20f5c3f0820d8d7a1c9a07ec4c70dd60f3c1f0828b0d3e5a540b2816327a206cc2f083dd0bde1ec43d6857b041a008c07e94b7067d03f60b1815f03b603f43718a751506285c74e895c841b1af40d9800f281107267899673098e1bac1e783e105161a7cb4a816502c64f440d983d70bc217bc6fa8e070d7a4f1c70196852d2e008c33d803d039207446ec857d0aca5a6c6f38d1f0f62110c6f88437041a307268fce031bf2057c2f485ef1a3d5a6e7018df902be17a42f781ff0f2e347e70b85a50b12347c06f8b52ad2f380c9e386bd02ca058c9e88df50d3e0f3c1eb85e10bde003cb4b8de7046207fcab7839f1be25a6c3d684430af6384c21b856314a95a6e0b185e907ae0f742f781612d33169408e837cad2f003c7018df90d3e17a42f786e303b65a5c70b85a50b122714171820d14b60e9c6f856979c0637d42f085ef0f621eb46f8857b1c2608342b189c0ad0b0584b42569582ca058c9e8849929965a4c6fc8df5093a380ab49d693094212dc7de56939f2e12ac7d056918e7e3eb2b47c5231cad5a3639f8ff0ad17011c72f56898e7e3f22b3ac69d2ce95a1e1d88ed6ad0b0ec46f056838e7e383ab3ec7e10e4d59e601f8714aceb140ca4556738eaa3c4ab38d6710d921b147a05671a02e1b3479d54f5809a121aa5bc16302be00f407b54af8dd650a29e5c16302be17842f780f729ea03d2806cf491ea63ea634e8fa89ffb1a0c3428f4900823c127eec6ab0dad3f160e8828a9f53)))) (q (q (ReplayFast.packedGroup 6 0x1e4c07e800703b6005c13581b307c20f5c1ee85ef06fa1e8c02c81fb05921bac33d877f0ed11e8e48a87a31e31245610782131e891e4e01c96cc869b0d3436187931bd6379410c8df127ce08646f88ddd0f661ec47098e171c06080ca4989150eb237f248ac4990992132c6fc8df500a6206401a94708f270d343c98f052d0a4f9c75181371e1d1e4e101821f04363d143c986570cd30f841eb94c12bf6522232bc3d70bd21e4c3f18f6927ce3ab40d586c3036a1a4c1ee85ef1ee6195c3d986b10fb23d3c2d78f6f0ed211442c8875d0d1e19a23c9c6c3036a3d8c78046698f1e2af4373867a869b49ec78c8f05041237aa15cce0b122a277c15c834d0f26052433447939e5e082478746699dae082476c434d84061a4c140834d092f19a4386434d85025764767803929261c442a3941485730ae410184971fe2277c1a68f15043e04dca138f8c892f1b0c49682bb002e0174b5081fa869b1a4c36195d90502001c0eb947b03fe0e7c7f8814d1f190ae634982030d863bac0b185e907ae0f742f781610572576414080391d9e001c0eb81ff2dca0e7ca0a941f099231d215cc2030d860ae44ef834d0f621e4c03084970b091e4e2f985e90bc217bc78f434d84063bac15c85f30bd217842f7834d1c9e3c1c72784c90a3a41c21a6c5e904061b0c77582b913be17bc0b0821f069a116403084c9275e5af42d489d91caa14747be434d93be087c15c834d27ce39ba1a6c9df069a3ef409b8eba869b080c4ef82b91dd6126410f8e6f0f660d342918e6d1c9639ac3ec875d0f250d3610186c30572277c1a3858503fe07ec00382bb2bb20d346928fcd1cda148c7e84fcd93be1b0c101834703f60aec0ff80072bb20d3469285e90bde161415c85f30bc21ec478fce6f043e393c783c5231e1939be72a85231ef1349678a9017043e1ec47c6434d84060ae42f483470d8607ec15d81ff000e576402e89df07ae1e243f296b30d86080c1a381ff00ba16143ec85e90bde169c783834d1a4a3de43d987191cdd3c1e72585231d7539be3588d251f7a3f34785858d0eba06ac3478abb0f1d34960b08591020e2f5a4efc20313be0ae43618dd51a4a39bc1a3858503fe37e4b5496d89cdf080c69287b11c2e277c3d98e130eba17a49f38ddd0bde16a47758499057239bc03096a91bf2383c3ec87929a4b080c4ef8eeb057237542f485ef1a4a377402e837728f6383c73785a5099214746fe4e6f9baa1b0c9d7947b1c1e148c6fc4d259be204e470149df9c0634946ee89df025a37624efcd251bba379c70182030bd20f5c1ee85ef1e3e3c1c3d885a90706385c35c83510b1a277cb6596a91c1e1f9438d8d5693bf1ec470b8e03004a00fc6fa89df294134966f382031a4a39bc7838f1f807a5762737ce0302c605843d895451c2e379435c8e6f068e3c7c6fa93cb13be00d4003811d0b0e52863d988dd1c253c7e0b1815f007e0e7c07a4e6f8bd217bc0b093b5023e017c2d24d259c06080c1e785e907ae17841ee85ef1bb239bc7678f071bca1ec43d983431c2615fc2b3831b0fc234943f38d229d9f0104aec4e6f9bb2380c6fa8e6f0f6605146f84e6f93be380c6ec8033089e379c0d686931c261a342d688971136243c73787b11c2e1ae43ae94a90ffe0c6c3738f1f1bc939be10183cf07ba3c1c19f82812b2d277e701820309321274a968df8922b382c101816302c25b4ca5f81bb0d3e5764140803d2cd2001c01281d7061e245473789df1c0e380c6ec8e130d0612d4a8e889b121e04b4a548ddd0eba385c1b7811a9cdf39bc76781431d213b3e10b81431ce939be7f482171e5d245670594bf0d3e080c14081d7061e5b4cb3495d9008200f4003891529125b54b6b8ec51d6e39bc7608ed31d9e1a0cabb85650eba5282b6bc13702523a32b6ace031bb204b46ee54bfada65b5ca5f82031c0624546ee81331bc152fe10196d32dae2454b7094bf026e3fa248ac1630bd217bc0b0805d06ee0dac48a85a5024952fe1118f0f2dae5b4ca5f9687028639cab43c4571e1e06d40b18165007e008c02e81371d4552fe1118f0f09825b5c10185e90bde52fc0b084d32d0d5b4eb7396d52da65b72b6acdf12daa381ab73c2032bb200f4b738df11bb2051470156e7adce3fa40a68f84adcf08ac73e81431f015b9614087109e0f3c1c6f28de7040e37c2b6dc51b1ba95b5eb6d96d71c0d5b46b688f8cadc71b2415d9484adc33b141118ea29c43388c0978e20adbf1b24a424f1f85021c32783cf07043e084c7814f079e3e082478356dd9f0a088c78356d384565b4ab6dd6db1e66082478856db842e088c78156d98a46383ab6bcde704163792b6ac22104563792b69ce07043e3c42b68c5231ca95b3e35f948ead9b1a7c14481d8ad47351cb5185231fc15b2e0b18165146628d401156c99c963aec2918ecaaa5b1a4ca9656c782c60594339867500455b16362872aabb30a04aec55579e5e04b473a4fed8d46555a77dc2972d89382e7f68e0b02923beab62c72f03d55b0e013955900da04360868814ad831a6411d86e4ad7f14c406156bd82c605940da806100455ae63488035284b5094a0842b985725ae26e8c20900d5195e9f386c30bd217bc0308dd083d3555c0ed83310afd04360d688210e5e07ac0f480a70cae0434002567f80b659fab5dc00701655ae60b2816100b2) (ReplayFast.packedGroup 6 0x4f2473794e3112a371415c8e0b1e1e3fd4471869b04c6522a6e2d68d1eb131ae030806b008e050c09d968b1c36278439f8edc93c317cc2f485e10bde4f3c05b8fe090971d5c42587a3007614c40b08edd09ae0ec2425c7a313c2212c18d84592d7a0ae46e28c6b00d537167058817274e1d5c72a4c6b809638c2425c31b08b25af44f087a30572382c0b1815f02ca02841318289048631ac471884b070201ac022804b00465a6476c4c6b9c1605940af80a105121d5c78249e18f46382c3ab8dcc908b3c24740869f0f260a240ee8331048d0c6e3d18e0b02c231ac720831b004a00b401580291c7a211429889e10a16399a4f0c15f02ca02841448f0909aa1422422c2b91c16057c0b28e6b1ca602841448f091ce61a7423e85791e1e5a1c78b89e1284223f218dc75706360ae47058845009a01ac40b93a71b8a39be2738e211cd5371615c804d00d6205c9e493a71c161bac03d815f02ca0284131828911c63714784869d0e15211615c8e0b02be05947dc8507016e028472d82630512011c785806b108a238a733c4d11f690c6e70586eb0122024c01c8037007601ec15c81610636205c035804d009601247428f271d7605044ec8f7886370ae470593c91cce3a047848685038a1c3c18d869b1f61399e9d38dc51d0a22547de4dc58d06113c15c8155009a1ab403588152832121c73787c70f9237140d587fe9c830ae4705815f02ca3d3c0268dcd00d6205c1c093a7279223e47208e5501423ff4a264e5589ce141c2858f5328163d22720c2b91c16098c14488e31e0937360af81651c8131ae3d18c6b1cce5a2403d82b91c1605540af8165009a1ab40358817102a4e9c9e49419090e1cfc6e68ea31cde3eb472a850b11c63ace13180a09cdf188c34187571cde119a751cdcd0c4601ec0aa803b00723eb478a86832a6a1d5c737c4d92a91394e735815f02ca394c05080b71cdb0a248384e6b8a0e142c7cd4e679c160094016802b0e7e395271ec5f302be17a42f085ef02ca3c3471e8f969cab057c0b28fad1c7a3c52729c15f02ca395c71e8e4e98d731ac3d14e41804a3902635cf4f1ed2148c6358e529c8300b40158f491e0a38f62858e2785120282635c0b71c81277e0258007004a54ca3d1c0fd017a016463587a31a4a3c623d1c2b901fa02f402c8c6b1c161e8c4ef8e271c7a009cb4d8e2a9c7b03f402282b900d62054397950b0e3e38de07e80572d65389e07e80451eba38f47999001004e3bc2635c7a31c1638dc4efcc6b13be389c7e04e37817a382c37580fd00ae01643d18045057238dc72a8e331e4e3aec013806b102a1cbca8593a5052e5b147e84e55857203f402287a3017a016402b8e0b0dd638dc72a87551c55395670586eb0572009c03588150e5e506472a8ea72a160a5cb628ed31a3e3b0272ac6ad1c161bac40c94b91caa542c14b96c51ff139563aa8f189c6f3f0471e8f331d8a009c35d88ef00d6402440a8efb2d8938c63ab8f189c4f12fc7dc849909720d347cb4e218d06119a3b0c761200931aea1596af13be3f0425f84b91f723e5cb3a968893bf12b42558fe88f4703f402d80c101fa01843d1824307ae016c1f082c3008a001c15c8e0b2d4a355c4ef8f331e063c647138c6b1e45355e2628fa893bf03f402289df1ed2400478a8e431f5a31ae25c956493bf3894a1580fd008a2454429838100d6277c1538bdf18d638c425c967c98d73d7425c8f48922b1ad4a3281eb054e394a3d1c3d701fa016c1f080610586017c02282b91c161e8cb528c75122a3da47a48f191ca63d7471584b926a9245615c8c6b122a399c39f8e60922b245440a872f1a4a23ccaa090009a4b3ccc39f8f3a98eb13141a64c6b9c1612641a696ad18a33e9425b8fe893bf398425c8e568f4703f43d189df18a212fc2608fd498a33f6425e8fe893bf016c02f8061008a0ae44ef8e3d1d8a398479996972d85277e15c804500c2017c02d8757021b397475f8e371e562454013806d053a043248ad5591c411e8e7ae87531ea50d3628193cc8573382c15c80638406018c3d189150d3e1e4c07e8007069a076c1988c6b00ba277c1148e9102523b124efc0630f4631ac10189150f2603f434f8007069a076c198805d1cf204a47564915922a3d741118f04922b08a410d8f108f47018c101826b1bd6381c3c9821d1bc90d361a6822b04523d121a6cee11eb9018e1018693069a06cc3c980fd002e018c35f948f04060d343c9826b122a1e8c7b482251f191e8e101834d0f2609ac48a80fd0f46018462880590a46277a628cf4f044a3de24efce55044a394a48ac7b100c724541a682030f2603f4003869303b609ac0318f73044a083c7c98f412d521b0c1cf89de922b080c1a6879304d603f402e805f00ae1e8cb5496b1122a148c7a7820f1e4d2456729820f1ca123261cf811e80c7080c1a6879304d603f40318ead044a083c7598ea72d52018402c96c880c7018c1ee83d70d860e0c2f486bd0fca0d3410186930f2603f400381db04d61b0c3d183332a8a1af4b5883e107ae0b1436085e10bde1b641d3857f11925a4c3ec8c5080c70d34101879301fa001c34981db04d617a41eb85ef0b522454aa296a90fc2524c1cf89df2d621f64031805b2aae083c1a88f4f0b22355a031c0fd00c6132406049df87c20f5c02c82c903f524561018693069a)) (q (ReplayFast.packedGroup 6 0x1cbc3958727052e564475388190f2a3d021eec6bd0dd60f841eb940d01fa005434986bd002e1bac33d83dd0bde19643b4877f2ade50ac3864659802a1a4c35e8017291d031e02682b900d62054397881701fa114404e82a50be617a42f085ef11e623c402e89490ca619643598e43279e3b2cac7806d1002031c09a94b69293013403588152832121c4a48ecb0b163fc24a4c5231c96162c72f48f3809a01ac40a94190e5e03f402c805711e6121c71b94651d4e162c79748f38d661aec79d48f188fe3a84b40959090173bf4a328ed8813b382c04e880a8caf119c9cd9410813b23c47a98e0b004a02747a78657054a1a4c15c8f59099e115c47980fd1c56005401385191a3e3da4b678f7291e7382c012809d1e9e195c02682a50572057c0b28dcd0a16028413182891e0a01ac68f88171ee64f24a08868f0f5a3dba478ce0b004a02747a78657054a0ae43b08f491eb200b47a7804d1e6e01aa405c025013a3d3c32b880a8ec3132c7d4465789321284253900c813b3d6404e805f0cad027622c80252d7a3c6402582a50572382c0b1816501fa008ca488f49162a371404e4657826e3ab2263c4e71d6502767ac8f5303660f3c2f483d70bc2027412084411dba192431f96b6813b3d649e58e94804b001c07e803b013a3d2458a800701fa00dc04e8e7900723c1401d8f49054a0ae47058025098e3d1418a8f58804b027400380fd00763d2401c8f050d2200dc73c802505723c64025806b102e4e9cabb8f58898f08dca448656813b001c07e8037054a0f841eb84c7013a1b0c3b088f1059207f411b88f32da205044a449d9ad1e3eb24a4c00701fa00dc74c85231c9123ce74281411ef123c600380fd0076131c3b088f102c202dc26783b11dcd23c600380fd00765a4a3b0c2a5000e03f43b08e0a813b23c4263800701fa382c1528693013a001c7938f3b12fe2522478c4c7000e03f401d82a50572382c0ef804b2d2621144bf968111e22054397946503d61aec7e448f1804a01aa425c5e907ae1f8a422c0070ec203f23d1c04b03be01ac40a872f28ca540cb5a44c7800e03f41528e0b098e077c18d804b007200dc01d80251c160ae480d8c6b0f4639cc03596b9102e205413193a70e5e54d4a3284e7294a3a623d1c03b2036012c01c80250572382c0358817102a4e9c39794650f4655dc2338f0f1fe2139cb5c826329491e8e01c8e0b0d223c543b0c693013b1bac385809d0e19131e15284c70ec219a40a181411f0119a62f780070d82003c70585e90cd11d86152800701fa131c70580370d82003c2f485ef1d1a053473e8669846e4f9c9e886690b524eb2263c00701fa00dc2638e7486371b0400380fd0072058c2f485ef02c213249ee949304821ec41d1811b0b510a9670587a3054a126428496ad054a1e8c70584990a123142152c7a305720a947ae831b1f4a00b44258f33108a3f043b086bb009601ac4ef89fb10291d86152884b1e66012c3d18f5d06363e9401682b91c161d840358f11102e1a7c3c9828903ba4e9c123833106663a44a719004908b0a944258f3300961e8c7ae831b1f4a00b415c8e0b02be0594422800700b61d84730806b1e22205c40a8289274e1cbc05094df11c7139ca6b484588b20a943d1816302ca211478881b30072008a422c7a310960a947998f5d0572012c18d8fa5005a01ac40b93a70d221d8401b88451d21212e15287a31eba058447184592d7a00dc748814110963e1402489d91d89212e15287a31eba0c6c7d288e308b25af401c8f110d2200dc4258e9091c70c6c705815f02ca05847e088e31e220a2401c80a10a0e1344a0448e3809a0c6c7d28761006e3a44348804d109700b415c806b102e4e9c422d51d1fd11d8618d8fa50d2200b415c815f02ca01acb5c881704c64e9caa780a086370ae4705816302be059422b803b0a161424050826305123c44015831b1e6606d4b5e80231f82011402c805d00d639847628817102a4f24a0c94110a4620643479001201259c43b0431b8056012c0358817102a4f2439794110ca623c40f58e61052e02dcb3f84d4854b1e8c705815f02ca0c6c22c884b054a0094016802b00525af473588450142278473642a590960c6c3d18e0b11c60a944798e1b08b25af401d803718d73a040a18fa091e71e8c18d88e308b223ccb5e803b2d223d22479c7a30636212c47182b91c1623cc4f08fe10e7e3d4a479cf491e4631ac02588f300d5278634e954c91e73d24b408d24854b382c735807b057205540af8165000e0114030805b014223cc1448d571e1201ac6e48f23054a395a471c84b06361e8c15c8e0b07c2057c1eb816511c62784003804500b60b0c47985072d4a0284131828900d65ae478296951a4923ce7a988f31e552786471884b06361e8c70589e11c3738c4795804b1c3538c61f083d72d4a02dc1614e1b8d5e386a479ce5d2aa223ca70dc2b91c160f841eb96a52a660b0a4f0c8e310960c6c22c87a30572278478c8f530096371401b8e649b8b382c28382b902c6057c0b28023014206cc13196b91e092786635968113c2011c0358d25902a1cbca858d2498d7028c4f0c73f13c1238e3d1831b08b25af401c803700c2212c15c8e0b11c639e47398e890e7e141c74c8e1b1c92011cb5c82630e21238e15c831b08b25af43d180391096382c6358817274e) (q (ReplayFast.packedGroup 6 0x222a0c1c6230aa2597c2ca41658096542a0aac03f2a0d04363638726820711b426b40fd8e4e031e3cd95d281670d240f6409d8a061c2a022c0570165009670583e107ae00940638dd5008a37f404e80fd1bf21b0408182c30a3a52147074103804a380c0228dfd013a09ac70580fd1bf252446fa84af08b20ae4b5e897f006e37946ec83150cd237c207ec025008a37f406396da813b009404e4045804a027470580c707c20f5c02282c90dd6009413585070d261c2a022c045018e009470580fd02061b0ca428dd52cf6383a081c0251bd6381cb4180fd2dbe382a07ec045004a031c6ea8e031bd60ae47058de7053a013c07e8df92b22214c45281031c0e12a4291947d1c1e52ec70b4103804a382c02280c71baa03f46fc852329fa383a07ec26b0a0e37ac7188e0f0e7e381c349831b2d8e1c2a022c02504d6382c28380c71c0637ac15c83e102be0f5c0b28017000e011405082630512379407e84990a1237d424e84b500da37e470388432d7a1cbc6f382c328ca1e8c70740fd804a09ac70580071bc20594283815f01420a2400b80c71baa37ac15c83e107ae05841d880fd020637e4b5e805f09920b0c6ee824303062d8a081c025018e375470182b907c217a41eb85ef02c211fc08182c300ba07c46ee85a70b16060c5b741039c1600946f580c71baa03f40228e030572040c02e8de70a46564470788530dd62294b62947d1c2d040e23f8e030bd217bc0b08ddd0b4e162c0c18b8c81fb0a5c150829d1c1e5b7c6f340c7804a09ac05b8025018e016c6fc8e0300ae37742c580591bce1aec2f485ef0b4e011415c85e11bfa128ca8c88ef114e229470b885511f223a46f887af0c8e384c31e88fd188a36543718e06818f0094701826b1c1617a42f08161016e37f46f086490c7e03f46fa84af0762133c26b845902c2380c31f816302be05940638deb108a3c4a07ec16302be05940b084570076031e011896b03322672053c691014d030604c870a814f00d432b409d9c0e00943aa8dea80db00d43489410804b382c012806d013a0a94b4987612cdd027604e80fd00b60304152806d004a027407e805f1c161d8436084990bd217bc05387b10b52123a053c0a7096e404a053cec1026a3e0204ec06d0932382c28482a5013a54bc80d409d9c16116401296bd054a0f841eb82c30f4601b424c82a52a7e01b424c8e0b0a12027406384b7014d031e771812f1d6d029e3a18ff080db02740128e0b054a0ae41f0816302be0f5c0b28161021a1d840aa806d08b25af4264952f05860ec4b52968113ea008c022805f014e141c0508263051223c2053c3d707c20b0cb4089f313ee01ac40b88150e5e20843a185f30bd217842f78e431e764f3cabc8eca80db382c1528025021a05543b080c7013a1a4c15c8f97098e03f4022806b102e20549d3872f00da016479394651f921bac35e872b052e1c2c47181ea80db17a406385e10be617bc70582a5004a04343b08f97098e38cc04e8155057203f4022806b102e4f2474e8f0d102a2084397844f07c20f5c72d83dd00da3f24164891505423c9c053823100ba26b475d81031001131e15c8e0b02be059428380b70142396c1448047098e3c2a086c09d018e04343ac8fb8898f00ac0358817274e057c0b296b9098e54d2086c10d004a0a9415c8e0b08b25af4a48880b0d6623cc2908ee302923e82290c4592d7a05940b18023036614840af802d00d6205c9d395330ca6119c27380a104c65ae429b90708a43148479148f380963b640a48f2e8d67116401296bd0d66012c0238e508d670f5c22c80252d7a0f84161809d02ca058c405802303665b1c08682a51c16524436082b90e561aca290c15f02ca3c0c29084c72d71202e08682a51c16524422c80252d7a027415c83e102be0f5c0b2804500be016c16187a32d021acc3c98289047a0284273880b005a01ac40b8815274e1cbc23396b50ca607ac728851d1e75202e75b81351ee91e8e36094848d671acc3a28f9b2d6a00b4aa846b382be059478a8fad00565ae40358263102e02849d3953c8a433c0c791802b2a7254d2086c2b9004a027406380fd0a42011400b8fb92d7a017c02d810c8a431d6404e40c7854a031c01380290a42389470e95451c7605347174521818e00ac2908f0f02923b5a290ce0b054a00940638155005a11fc0af816502c20a24050850b10163b8a0aac02b005a057c0b2876113a63c242838e26818f013401282a50572382c0af8165018e23cc0aa87610a0e02dc050826305125a74b5c89d882ab23cc063847f013a009415282b90f465a8c705897f036a01ec0b1816500b2008c22b8949009a0ae403588152832205c9d381551fc2372c7cd90710d6654d4348848709b21484aa4497f84621e4a4a4c16502c606d4011845708fe058428c8efd1017133c1d847a3809a1e8c4bf805700d62054397880b2d6a14640978eca8f4711fc6a396ab0f463caa479c0c71c160a9434982b90dd61af4385870d0a0e098c14488f31c16142c28386bd0dd6013415c872b052e252416096b92ce63e6a4a4ce0b0a160ae4026806b2d722054791872f2b2123ce026907100d62054397851b0e56393c14b82c12b223c0a478cee32d723b5a32cc0172869031e07e8e0b054a009406383dd00ae016400a86930d7a005c375867b009a0ae403588152832) (ReplayFast.packedGroup 6 0x1c9a9e5c38b0639040e3718102a48f0f0417c9246a75b1c6c38f8cf69fc3039c7f053998cbe1ca29bfc401088d4dee3c488be910b586c44253718d8219ea9b6c3cb06f94d7e72f82ae9043587472a8820a6ab1b8c123527b88421e749af525b882e21dc9b08353030a3de60ef80a305850afe7bc882e80eb0afc03a524786f6077c15551218586077c1a9507d84ae4e1414680390aaf1a640ed42b18efa155a156c2b107760ab2833c699051d414e44988bea037039cb1a50178f021df46e54893912610f2809c7810f7d40361fa860501ce05ba68fc4171a3d4026b1b95fd0fc940163cc86e4a0030104a8b4ffd905e21cc18e4ff9821e189c1ab95ff03113fd6439883a9fe33fc467f83931a753fc61c4838d1a0d3f869cc83209fb31f9c6974fd58f0219ea495c60b07fa24ac1e2477b88ba115c2bd4777820e34ea32ac77b0caa1dda6e5c7231b953f4600380f69f9b047c8c14e859d0a34ec1c88c209f930e448c14fc19c2a1f447064fbd85765152046c25d011a530a7dcc40f08793ed62dd8d7a9f631a6434a834097a7042c0838bd29f5b1a6c3864fa9abfe0d4a7d2c69f0e19241e43089069f431554309846d0af53e6e08a811100453e5e7c9805d05853e4e16482c31f1b1b240ff49118c2624427c2d05f20a6082c828407580ea557a7c0c1e122ad3df641d8f79904e054a7bac42d2c593dce02f81209a8f0c146a34f6f849a3c9a7b4c7a91b753c0e31385b51e053d8e30386fd0fa93d4e41f83c69e9f18a49b64f499076209c0a742739caa09ca7a2c1df06f53d0634f93929e7714ac2e885969e6f1074b1d4f33884a4d9a797c6130a190546417882702a13cae20a841d1ab53c9e38f885a9e47329478fc7e7194d3c661109294925720d44954ed39da633d278bc41b083a2f6a78ad07f20ce08848444f138bda177c2be4ec59d8a41548f8821724253b8635e8ee08bdf154431385ee9e1f18147874f0d9e1a496cafc909a9e1b3c3410b8223248d3c4630283ef1e1f03840b74f0da0d2082c83e4f0b81c2596a784c66d0ce61c9a783c6c90e513c161fe93709e0715442f74f01aada37f40c74efd893e4302495c92b0fa93bee85087d121393bc60c9805726cd3bae7738df3044e3822773cdef1e8e08ac7b04ee18d7e1f9276ec3db05153b663c487b89da71f9c67b4ecb9d96087c10991dc9d97414c10390509d8b3b1410a821320bd3b168fc822b20a53b063e890b0904b0ff4412937086570cac1f34ebf90ee20aa75dc7e718993ade182879d06f53aceafe96370fbd3ab6aff835c9d4f4b6496a873325ad3a8e24c86d69d431e74ac54e9d8b6a4dea74cc10706ad3a5608081929b9b18546e64e918c5a4fea746d637275607e402e85aa9d13041c8c04e8587320e3c60b4e81a85a1de248ec6390866247273ace751ab139f638b94549cf30f541494e3b9c7610f273acc4b03c233d2739c1b91c3539be080837c9cdb1764b064e6b8f9e096c1f34e67880a074c3c1833c9ccb1bfc126826e9cc31e24ac54e5f8866028ca774e5d821e189c21e93630311396e0b1830726e5395e89096312519395642e88309ca7028c0cb4e5180ba07f2727c0e901da008a725c62b27f537963098de49c9315442834e438822104c5c74e41822e064a71ec6eb0519247648e805929dd38ee447936127f138de32f949a9c670f6c1e683e104bd38c61ed83cd067938be0c9937f0241354e6a98109175138ae30187d483b30cf419f803d03b1389e37f8c909c4b0c243bf93ee9c3b181c3058b4e9c370c1c0114dc9914a35d242dd3f90836216a3d3c7a71b91385e1628dfd0591097e9c3825f07cd384e209840f1751383e01c95209bf310446fc4dfd80b207fa6fcc40f198137d61f3938704b619ea6f8d3630879006600c81209bcf0f041554de588da14326eed58b2d8a4ffa193c32707cd376631c84330fc9375637f92089b9b03c40bf4dcb8e4a19ea6e4c7a50cf51d8630a87609b8b1fd46964d578e2e4ffa6a3c42b07cd349601c9510914b101c4524d1f821e31ae313818898a311b42c04b6387b60a4a58ac32b05252236446885e93f7101c0bd431b893e0c6a03bc15f00ed27de22d964693eb0fe4ad149f38956347a32bc6150cad278621296128a43186c29049df87ee503a4ecc1a72a35274e313966a935b0fd4ae848df842a237a4bfc6972a752526019951c8197056c065492187f220821e2c3fd0789245611a8eea91e70154ac848f18d4659a2474c4b72905238e01994e28b431b1c2d048a78812567a452c6152b892066108947e80a7014c40c4855884a4f921adc69f06b505563508154908b0104a89449580c212522b9c0410ae520863049666901718249c196668f4718cc3254509a79a1424145476182f605f403893b08d67180c07083fd02dd19a6318842d0fc1195e07886538f0a15fa31ec40502be02549ba85df02fd17ce3ce837c8bdf4fcc0c445a987aa0f24178828c8b4f189c08481888a4316c49bd450789b218042eb44c9a6ce0ec2263c3db0796071c14643dd880a573c19e43c58c1605c21e1c61702f90ede31587e10fba103438b95df03150ed63cc8920832f10cc0cb435b80720a240ee43598d3652ba18dc6ad0d06513401688f711ea4e9ca0c8469062b16d4a7a42a586b60ee41ac42018402064a150c3c50786222a135c3b7076a))))) (q (q (q (ReplayFast.packedGroup 6 0x5a2c614969718561e6c3f38c30ad2f277c6018c3d87fe599c2224bf788925a2c5fb96970dfa30f4981923b028e2fb261ec5bb187a1e6c3f38c42ad2f11842e0968897ef30cc2e082f305da2f943958bf70dfe1c7c9a85689a6461f4498f4beda1ae1f4486d406d8f5a1a4c37086970d321b7c3d88c2f2d1230e40369697185e1124b458c4108c24c7c38082f317d95a5e2e085bb1882311cae6c60d2b995a2e306968a80db30bc625806d0b6e311c3cd96918fda313a036cc39185e153403653458e022fb2036c53f20e24d049a2931925fa1c0418b846100da5a3ea168654ad131b8436f87ad0d261a5c34c87b12d1e5a2462086130af617ac79796910a295a5645e8644ad2302ec2245689985e312cb448543273e2bf430e81a70bf21914473882d201a30241ff83412cce110c06b82f302de0fe45f6568f8d261a5cb46c5490c8f183ca368646ad1715ec2f1864aad1316dc2de8c471882184cae64e41884a3902b43cf0528460622b42c9ad2846169ab41c4310fbd5a06360848eabbf1b642664f27814a577a4a3c0a51e4d016602c8946a5f34be425c84ad257d55c60fd81f90cbe55c2b3fc1d503ae001c32f81fe9d6f0e7c75b565f87de597ab39c19f2ce5559620b9564a88b100ca224e1d8bfa38724f0c60d0f45276620089e08b430fd44ec43e180be16821e7c3e1004a1bdc1e78290909f015442755d7882a575a14ac0570529202e1fc880a81e706840d3893e819f1e143bd80f329fe033c2c0567d8b86359a475c33d11d60ceab2fc3f92cbd00460088007014159ee2db85bd154153260da94c8aceb187c310861b17ad59ce20985a6ace31b3c33d566f86ee1692b35d0a3093e429297cd2c309424b32977d2ef09424be2b18d62d216e58c486a52a7a54e43541089086acd3426c849849f2129599e1e983c9067958ee0d9963a9dd73c341938f611bde085c78e4ee79dd63b9aa1bc3ff286d597e1fe8c7e9b9b101c6e64d4782c2351a775ceeb044a08a47c3564787de05c2b16d62d263a1284998563b836e0a32b1ad62d216e58c624f90c2ac5b12b425c930eac374adc84c821f24b1584e34f8712ac1b1a5434c833ca54f083c11492a6abff17f42fc8d76abf716fc2dc8d72abf316fc2dc8db0abe3101c076803b02ed57ae0498022abb317f42ff8afc97e7106c5f955d18cce19d438955cf8bfa17fc2fd8b509beb10146fa55c58bfa17fc2fc8b54ab6b0f243f254f99a7a347c6be53d1905a248299fd32b267e12b48665265834206a40d38adca49b1a7423a47a5885a1e949e8432d906e0622193c32d064d41d63e5830529f13c5683a9265249a082c1118f14a4cb41d411582151e2949368358217249141d683a924d040e087c78a524da53e08248555075a4ca49341099074a4fb49f4ada820b0446421aadad073042e492a93ed27d21aa082495355a3a6c24feaacfc40702be386e9c38e1b07cd0f0e04b83c2ab23170c6444355881e0d52ac7d293069246a2abcc4152bd5457e8d490990252457aabbc61b0b2500660088018aadf18544534d538db6354a151c41b02b20a8aab2c627021e06327eac77d1fa9557e1e487e0904302043808820aaaf4784acb921285570b44155555190b209baa52c41905be0fcc3e294a4aa9f0bcc48b4de7852200f4af8488383323a4441e88690e3a0b640f08de711050aae12682aaaa9306f416f914caa83513c28854bb83322e027fac2fb0332037c7fa8883041252ea7fac2fb07ea066406f8e911fea0c72441c41f0332041c4415473a8e651fa441cfa91d210a8e9b08877110606141518352aa7b1c74316815905f610643e282d529060934497883910ca1f6c0c483510555509ea138c20aa77513cacd8176aa731bfc4ef55358d261a6c3db5533a3121d1c8c54d5383e6091a5e9cbd31aa5522e20b948aaa5b1cac9fa551d8d264e4aa8dc6a30f0d546634f81dcaa2f0dcc1f34ff19fe2305c60383871841544e3fa8ac0aa2318542be550b88663a8416581208ecf1bf44ef437386e61d9a829c40f20a551ceac58403288a10cc31c819306de3bc4a7893ff02be1f2c3b383e700ea51cc0bb82cb27a5541e3d89416a937366c3fa8d64a6ff109c9bf4fed8d7a526a0e4cfed0d460722a81c30d07cd1d9e0688767061954061be8101031953f617d8ff9882e3fe2a77d21516064782a71c7470fa24b82a6bc3f529ad537e0de8c20a9af1814ada54c382ae05645734fd99fb234b2720c6371c81496e083925aa97f05fcab5828aa977106431681071e933d240c454b78f420472a54c1091b75529638e824d2bad528617d8fe0a923426484d84a921290a6614c83528ecb1b2c3b2548f81ca596aa45c83b10f63a62a41c24d07e61ff2a3fc4032a013a6617d838b1d3151ee1fb87d4a8e31a7c124432187160c82a1dc72d0da150d636d87bc862721643fe831304dd4e669c986eb27310c4612683fb0f8621643fe83111cc93d163d087b8855320e441e87fd10d20be47a282a8a857389c6d587011949389e37e8e26a84f1fd46255421870e37c2a0fc4df2d89414e1c39052a82b1cec903541185161baca07c69f0e153f861fa8fe1201950363cd9462a8170e2c1ab5409880257522e7c40105de4f72157c2af190a21942e787fca7e70fd406f8ffd13594f76213943aa7a30c2c1bd431f85f60c7a9e7c66f0cea) (ReplayFast.packedGroup 6 0xb0a0dfc0c71a0601b437086970d261a6436f87b10f5a06fc16f82d9044a086463f8ccd07ba41f468483891a7a1e84622969720e506fe0638d0300da1a5c34986990f621eb4b0d81bf18fe0f7468483891a7a1e846be85b30b6e11ae6bb968b1b0106fe34c86971a061ec4b0d846b0d2e1a643d69069220206fa235c21f096e4952063cd030d2e1ec4171846b018e16f456f838d18e61e743f78ca88b7b031c1718d030d2e1ec456f8693018e1eb434c87b107ba0e4c1c68d010f3a1fbc87f40c788d6340c37086970d261a6436f87b10f5a16f406387f923c23264713853f0c8e548c6d546478c8e4c1c6d282e7236a54ac78f4e279c4e4bac25b90a6a36b1d348da8e26a3c30e4c1c691e10c8e4c1c90087ef21fe1e743cd8d4d1aaa14fc2d98e26a403348cb4d8d50a3c334b4b4d8d58818f1eb43d886df0d321a4c34b8d0308d616f435f87ef018e32641c9838d21fe1e746808e31080a02ec14940c78fde031c17190ff210301a484050ff87260e34698969b1ab9420633090a9215e4e2c3cd9080a14b47848f8820920a93cbe8638735219132664038c9925da12848544c99a4da420a403d2f725d212dc85245bd900e16f464d8f2f2d1615322dec5bd2d1a324c23087ef19521e743cd8c731942574c1c6848125d1201e3fc864f194916f63fc8ca488d70b8c681806d0dc21a5c34986990f621eb413185bd21fe06fc17b8c990e02201c3fc846a99333c7c15d8c9926064af48574c99843e10e48304807ad1a5a2c6d2446b9b6a3cbc6d541bf9a061a5c34986990cfa1ec43d681bf2576326484e41bf837e06f43808adf043e424c850846b100e195287fc2e321fe480492a84b720d1480617b920124e212dc83b52018e6a480493084b720d5480621c8ecb057647b287fd2630872479a2decd030d2e1a643d887ad0b7a49ac21c91e323ce12dc2b1907a8b7b1eb43d886930d2e340c17185bd043e10e482e90ff2402158c9065101a126158c85050ffa1fe02ec80e826d20c143fe87f84af0ac648da87fd2210e9a42d22ded101256616f48da874d095e4bc22ded0ff04da16f495ec4b725e14ace95e8563256543fe05d90ff096e16f28dad3010ac64baa880d303256e09b43a6910101764bf2681c06d0dbe340c6b387ad0f621b7c34c86970dc2340c8da56058866064a8dac7ef0ff2367c3ce8d45185e0e343cd8d9b1b2e5a2c8da8d90a4d749ac930856324c546d608585b524c646d41bb929d041242a2681c06d0dc21a4c34c86df0f621eb435f96050fea19846818c1b0f121fcc3f38d651ad21e743cd8d331ac60e2417d96672d3b5a749ff566787623fe45d756058cc20d0406b87f51836581469987e71ad21e6c6b196672d422cd40788d61072216d461f5667acce1f9c6b487f31aca18c4b4e87e2ad430ec45d78417021e189cb43569dab661caab02c79d2c095a6e1828e66a4e749cc938821f21755a6630795b8a5eb183cb0150b1a5ea1f449784c3f987e4c0a622c3c9079652b424a83788b7b428c2b190b080db1b4c35f87ad0f62198436f86990d261a5c370806d188a16f2857d0ad0e6a42ba842c2072109420639595d32d2e420c10390810576555e849849d2129420e851849d21494206841849d21014cbe06b8580a50341cc86b961b040e1cd484390d905761ca22ded32f0b7a32249408c3d1a2a06f41cb9557029241aaac8c1bd072e494a940d32f19120b7c940961a8b7b16f49978449250330f4176872b20a24a0438f9305043e4362940cc5d037a32da828d27f0e6a4a02713d071219a087c97e45bda65e56442de806920d6052c82845bd889230f42de8e26ab2356442e08ca52d16326a2dec701037a3474b468f2f1a5a16f46915697a0da127483752738fa242fc939821f25e95a261768448a4db12dc25592e9043e49b2a8fd51f2a5a081c760552d8fa241eaa8fc7d1217e423c24e8495219517ae2f585dd0af54c1e306951f0af5493e1ff966708853c7e78f9077215a081c8454f1f9e3e087c109924e9e3f499c10492a09c4f389c0a681492429389e856814b20c13266112821f24b9311603686e10d261a643d893072a5a389c98386970d261a6436f87b10f5a1bfc622968d08923cbc3f98c99190e16cc64f879b1e3d3cbe309857b0bd63cbc05d8514ab971f4439a90b120f643ac10382bb211d389e98386970d261a6436f87b10f5a572c37e86ff1c4e1124b4582f3191a17046414e278fe6389c997c2f3265d572e983806d0dc21a4c34c87b12a5b4e6ca96814d24cd54b610f820925420ddc09b91b8a73741dc856820721160ddc09c904ca60f01b434986990f621eb49838bf797ee2fb2983c06d0d261a643d887ad250730fc941821f17d94a0e3e89282987f1f449834bf7a4fe087c981406d8dc21a5c34986990dbe19843d887ad0d7e01b45fb968d187d3f460098fd0a65f1004ae54c3f8d7e1eb43d886610dbe1a6434986970dc201b45fb867d187e4cba622c09905e60a3a61fc7e70fe630b4626879b188a16cc61f86130af611242f182ed2a594cbe27396892d2e4e6c9975697a6a61fcc3a786ff25b60bcc5f5539b8ee21f9c3f99698a65f1f4493f9303006a49149cd846a97ef2fdc9979696ad333134603842712b14cbe37e87e70fe630b4626853f0f3631142a695d309024cbab4bc7f3186d2fde5fb8c270dfa)) (q (ReplayFast.packedGroup 6 0x1d1c7c541359be604d47bd84a11e420f8c1ec87cb036608ec34c8f4714161b7435e82c51f1e0a7c75ec71b19b5282e7a38f210f9e0f8c3e683d90f9619ec1a482c51f1e0a7c38d8a0a86931f2c78441358f9e1f340d98459026a3e1c34c9370826b3c840d980511be6012c09a8f9508b21b4c12383490d8e3ad67c7873311423e2a1a4c6830d7237cc227804b035a080c3e787cd0f9606cc33d869f0d463e2c7c895750eba23dc47a889d0e5e1ba40f590511f1d04d622c82030f9e17c43e683e50bce177c3e594ad0b461b2c3b284990f5619f4370834703da3e1a028c0511be63ad409b8f82816713c42334051869208ec02880b3246e0d240288ebd114202cc39981351d913af602883490166080c35588a11d7a3ce47548f3d0cfe46d436b88f52832014c76651b5895a3b367688f289d7b2284355804b28721cbc47a81351d9a3b24a3584ad1da23af2450c7cf11413b463e787cb021923be7df8fa31fe61b1c83640b38476080c7048de91bbe02cc5178e110d8e37ec4778eb989523812517c7cf0e663834450c2811f4902ce10193a50e5e23d43e787cd0f9606cc8368df717da37ec22c867b0d3e383439987271c2101461a4823b040601440598e091bd2377c70c86af11421b2c397906d11ea37dca038e048167480405986cb236902ce22c87cf0f9a06cc836867b0cfa1a8c51792370d5e012c05986d71d723b44761920d11ed48de09a8ec6a443205c7f5920da74e23a2517ca2f1f4e3b5625b8fea945f130425c8fa280a30d2411d83df07b20de41018a2f20da47840288ed5241a38246f494e91bed483609a8ed58f9a1f2c7638ed51d7a3ae46e887ab0b0e121ca338beca40304d47544a2f945e1b1470c91b5826a3b52517c349047628bc763873b1d9928be51781351c2128be39d81351c110d2612386db03660f7c1ec8379048e1a648da87cf0f9a41b433d845923c21b8c2f385ed08b216bc1ef83d906f21f2c5178a79150e1e347ca8f4306923b528f0d1e11c0a3efc2508fa2a3c347846fb84ab1f31478624e84b71bf546d63e787cd0bce1f2c35f87ab2cc619ea841cf211f1e420ca325107a4ca4406880819f03322cf2880cbb7034a2b9a810d0211e9943fe39f8fe2a1d71e7c2d250bf8eaa3d32858c7391ffd42be36585a30f55420e7bd80551e41420679680551f7541f639f8f3c8e631b1c39850798e7a3d443638f6ca0db1f3c3e681b308ae1a9433d5051852e1cc2713c4590f9e1f340d98e270cf61a9c36394ed20431cfc7d74f6f8e7e403a713c69f0d46389c3578ec18e963ce2713c74b29ca40426e8c6ad0d5e3ca2681c7571e59326639f8fca988b1d5c7f14c3f987e1cfc7344c3f8e5e206479e85231e51303634186811f652fdeaaa85452ac508061b5820097db1a0c24f944c95bf100c0bb48fb8d7a1b2412148cf9f0a088c10b91dc9093104c1f582fb087a0a8c447484781c20afc7874843814a3dba32acd030ca91dd621387e08e0b18cc21281928d77041c9fd838b1ef9196e20293731cd61caa2cfc59f2ba5195635f86e48387009c0e14647847606fa235c02b1ba10f7613f8844862f012c0e1c20f00d506fe13f8e0e81fb233c2cd40c78d7650ba036c29711e500d60638d030d2e1a4c34c86df0cc21ec43d686bf00da06fc01a90b724de4c7c99187350e9e00ac99092c1248a03f4421930f0e5e1cac14b82bb11e64a8a01ac6bf0f62198436f86930d2e340c03681bf038600d43a690cd09424caca568135238d070e86b84a1266652b409a91ce806b1afc3d886610dbe1a4c34b8d0300da06fc06386990cfa1eb40e18bed21b641cc18b80350e9e071484c8847109223ec48786550eea118432d870504da02ec81041c38d7e1ec433086df0d261a5c681806d037e031c34c867d0f5a128401681c324ea4cdc1ee874f062e49149658847109223ec48786550eea118432d870504da02ec88341c3a95a03f439a813523a106fe98192ed21521cd4250930501fa4bda036c0c71a0601b437086970d261a6436f86610cfa1ec43d686bf037e11ac32381c3093a2fdc6068adf215e03f48414c0dad2e1cd407e907897ef432c39a80fd21d52b7e01a8563062e5a3c92241c38d7e1eb43d8867d0cc21b7c34c86970dc201b468180c70d2606fc2358647214641b485f874f0e9a0c5c84990b50386212448785c10ca9070e0e180bb203d191e25584b7029a1cd497480fd25e511ae23584b7029a4bc2235d0ad21ce41dc85d8563062e00d432a942d038906fe0df846b215a42ec3f387f5093a3094863879d295a30342c2904d0692422a235c4b7029a42c20dfc1bf095612dc3f387f50fa2309498b879b091d06fe3f387f50fa2309485f879b093a574c86540c79a061b8434b86930d321b7c3d887ad018e06fc939846b096e4e6ca8f952d0f4208641038efb0fa2572c746908e88d74a0c5fb43dda6661f4499b41bf8f5a1ec434c86930d2e1b840638c3f1a0642c425b8ec12735031e68186970d261a6436f87b10d7e06fc06382cf2101031e0df82cf018e340c03686970d261a6436f87b10f5a1afc1ee846b0f3a0e4469e45bd8902430a235c6612502087c9c5905087bb59f42e0846a837f031c681806d0dc21a5c34986990dbe1ec43d681bf15be0b7c16c8c7f199a0f74147825720fa02641e48d6f0a7e389c64c80b72776) (q (ReplayFast.packedGroup 6 0x18042a8856f09b2188ca93435b8d461f343c3856117da4e5433f4165826a3ecc3518001045a3d343e687cb0e963eac39f8faf1e1252ba09ac001045e04d47728f76826b080c256804d005a554ca5840018406000411c813502ca3c746f4835b1e4a0e04794831b1e610e0679884590f9e17c41f285e70bbe06cc1c08f430eca1a7c760438189721a0c01687cd0d563f749dc88f71cee4e9c198867f0b5a1584a8d8f3e86b7059400082391e3a04d41ad8f2920da1b1c83e435b82ca000411c8f1d026a340c0b28203000204d411c8f1d1bd23cc4256847f20da1a9c020845703660d6c01380291c5239dc28281551e7e23f447a941929ea1a2ca5c85871e863aa43628295187d0d6e0b28203000204d411c8f1d1bd23cc483689f31e861b1483e416582ca000411c8def0eaa04d2144c7cf0eae1d2c6ff809d1c19059609a80010472059442893a706b61b4409a835b181a04d40b2872f11ea080caae828886b704d414484ad02ca1cbc47a80010472080c2bc835b29623dc21adc001047204d40b2885307021cbc47a8289095a15e4025820303861d2c23488fd1c8e142c1ad901088d304d4101944d0d023fda144c1650e5e23d442893a7026a000411c820305121cc4234906c85130a24398c6d10e623d347ad88e91ee11cc6606957f098212e439f88ee8da31f3419986a30f0e158485f867f8d0612e4a4342898a620a242bc867e85130a242bcc7550af10a26357873105121b442628f508e633a8c1a646d1851213143a58fc685131a941f183d10bbe17b4aaa89030afe0a44144446988d21d5c83c44699eae3eec36390fe82cb012c09a80010472080c0b284c1097212b4234467f8cfe1a048088fe518ea3f3a234cf5b28ca23ba0b2c135000208e410181650eaa11a22d1c7cf0f961cc2234c6af1e9a00b434184691ee21b5c34188f7274e521c47185611cf600f419880fb019a3ac40978ede88d31a0c3e683330d461e1c2b084690b2f4e54abf4165800208e40b285968af31a943e683330f0e15e473d81431eb5165e7ad81491dbd05960258135040651942cb81651889142e35287cf0666071c8088e470a161c4a0b2c1650269165e10181351032012ca32859711f20e040e185a302cb059414b94468b4739a405b8e448b2f080c025946520da1a9422b8135000208f43e785f107ca179c2ef81b30b2e1b143b28fcb1fe623f43d790148b2f1d2c025946520da168c36385968b4741b43688c75201d165e8368165052e1f2ca1d4289866215ca0aec15d1f85056e76a8e08826b000411e8e091fd6052477c4051a0da3d84363900300a238fc14490b080a341b436390031ec20f8c1e8807b052231d43a28fda80030144000815b086e04d2243c735200510de0a68fea82bb12ac7f540518db606cc34c804f0476056c09a87cf0f9a41b433d815d23c201447a8415d82ba12843e586e315061f9c543415d9e9a0f441ec86e30886478421b415b800204d40d98e0904761a6436d906d009e1f3c3e6867b23c237bc028c3d107b21b8c2218436809f1f3c3e6845926e1000609a805104061b4c1238eb502b637a46fb868302ba37ec2438001009e375c9f68e190696165cabf8499145e561c70845979c321a0c35782030f9a23dc47a93a71226165c2c387911c0a1d7425a93b91c2a11a46ed86a324a9165e02f9051275d121e0ae8dfb0d5e080c3e687cb090e23d43979439297a38641a390ae890f237c702415d84062fb4341849f00aa247c70c86af0f9623d4397941903d652f42438297068e161ca348e110a4614646eb80b91bfd056e75a813500a2040410187c10b461144356804d095a3b94016868306362fb447b88f511f2051c9d3872f2832521c23384870c02154426c862302b6235c4068597291a3b6a0adc15b02ba371c0d688048b473ad43698247026a014410181b31ba23c9402585a3291a1cbc47a8fb709823e8a7dbc6af28d622847d545a39f321f343e58fb7241a168c36594ad0cfa1eac24c94ea9ba304d402882030d0612e491b924524c24e9c47b86d72afe37449f68f42a4c304d474786830972521c2b0820300a204d491b9245036600f4066814d028e03ec0e68ee90f9e17c41f285e70bbe11643b28ffaa48b12e434186ab0dae23dc47a93a70e5e523479f88e91e6148de25c868304061f3435192370d561b5c47b88f5274e1cbca43948d0ac21e1c19c81411ced48de35184b90d061f3c2f887cd07ca179c2ef81b3248a116433d87650d4e1b5c47b93a7290e48dc92ac56106721e1a922c14d1f7d48de0a08e9ea41b1f3c2f883e50bce177c7db8f9908b21d92772c1471dc93ad609a8eb5029a051c77a4e8f829a05047475201829a3cc28dac2bd0e593ad675a86d3048e04d46f4906d04063814254946f1c321b147664eb5a0da1b4c1238eb51bf641463638ecd945e384275ac1350da6091c836845f1142282c7948fc7009619fc3998fcb0d8a3ad47e94a0ba0da1a9422b87cf0be20f942f385df03661d943638a0b20321ccc8744a0ba0da1b1c22f8a0b201e3cf433f804b1d6b247c26088ee94171ccc36ec14d1fdd04d609a8f7720da1b747bd86c10d8e091c75a8f868dbb04d47bb906d0dba1b6c7c346dd826a3ddc8368df31e42012c10186d3095a091c35387cb11423e2c3998f8f28d623d4397957c826b04d41238f871142) (ReplayFast.packedGroup 6 0x11fc0018c0d06361b5c47a94190af20c546fb45798bda177c2bd8003000215e218dc1cf0bda177c2bd81390106014c23f800300020c6c2bc85631c2904e604181cf00a611fc00180010bbe17b47d381390af6401c2b1857989a630a209cc053039e00043e686a32ad63c4c3c383330af1020e0e78053000204e4704808300a604e47d38e09039e11fc26980030002177c2f6857b200e158c4748d91112e5064345813720163b1c1bb8f35041e3d8445087d11ffd04e609c8df7042e08a47928f4d08d222847d787331f5504e609c805300021f34329867f0da31a8cab583331e261e1a33fc053039e11fc26980030f9a177c2f6857b0cfe1bdc34f88a10da238540df8563042229d46f494af0e7e3842368c7cb04523dc42b18d910fce364a33fc1cf0bda177c2bd805308fe134c001867f0da238541148f708da31b342b187d11b211b3670682291ecd19fe0e785ed0bbe15ec029847f09a6000c3e58747202238342b182171b263ce4234871b201d194e7738df31142085c0678f210e6611a47c7413980a6073c23f84d3000600042f885df070a08ac10a82271dce37dc6f481bf114204e4351956b1a4a3c4c6ed85151ba615942788d8682730e1409c8ddf06ee1eea2bccf131f4e3a4c2b28ef91f0e0f442f383d90bbe11143258641087235d22b7d3a30c8914366178c290ee2300a285c37b0426504a264c055123d073e02981cf1fd511a63e787cb07bb0aec78341cf8eaa1d1c7ad88a11fdd06fe70688a11bdd056e01e9542819f3e2c1158e0c80a700043e787cd0bbe06cc34c815b00a6151c04e86d90cf6196400e800f0aae033c0e787cb0f9e1c9c7f981b30f9a06fc33d41cf83661f343e786990cf6007432c85df0002003c2ab80cf0f961c9c0e783dd08d206fe38d81be88d33ebc807856315161bf455543dd87ba40643d6901487bb0f743d6873520210f7639a90e8839f11fc2f387cb0bda1e242c485a5039e08c638d8abc839f000c0008faf1fe6403c80c802d0d121a2c45193a70b5a25240e1d0152ad63a6a0dfc0010f962a745688aaf0dfa3eac7f785650ac63a5cab5901080b330c438e8bf480a7000434c94ab02b6013423f800307a2177c0df80b9016e05f402986c30d7e01647b68f3d2032391477f820f03862bcc40a81690e5e3a6ca1c9545210501661f181bf0172000434c94ab07b2014c36182c502b6000c3e580590e3e073a02ccedf1db60a7c02c8bf5041e3b6a0e7c3b101623af20dfc5e700021a64a5583d90006132477f85231c99056e0df88a10f9e1f2c106815a837f38346fb8689037e38546fb86990f9e1f342ef85ed0366073c70c86bf0cf615ec7028fc10ac62aaa0e7ce151bee000c3ae81cf1bb6551476c422d8db219ea0e7ce1511c615a444d890f1f821dca0dfc0012ad6376c70287b3028a37ca04ec7cf0e15014e00095848007014c0df800120021264aaa8003013a55140e7822d1c0a378c0a58df2845b12ac77a81471f05073e6fd8fbf02923ba20dfc00323c1057600085f10bbe22840df851482b738443a18dee826b00042f885df0a1e1e4c286409d8bbe17b4329405380a6000c0ae8e0880a7000c0298eb91bf5014e256809c809f07349e6400380a6013c0248499000204d47d393cd00a23b3c0e68fff00061a1c803815b1fd50146024800100a221120e6c0010be2177c76783dd0a25000e09a8049009e3e9c83686c72006179c22c81b30bbe1f3c2f883e50d4a1d9480583391e6a1a9c000884504c61264aaa93cd200231d44818fff1c7e1ba47f5815b0006401a0adc001010755ac0a18e928007009c0d6856109ce0c3c3ae8779121224343ff881f0006020a09ac04f098204d483686c70e763fca09aced11f5e1ccc39f8fab11423d32029c04f1bee41b43638e1109320124704873d1bfe41b43638e110002211435280491c120f8c1e88c75120628bc148404f809e12d425c8e04809f056c024c1b30d32013a000c001009212649dd804900a600041188dfb1f8602762608fbe80930004118805300923f0c1168f51013a3262024c1b300020ce434f86cf045a08c40248f611ece1f3c3e587330e4e3db2024c1b300020ce434f86cf0f9e1f2c2bc8203000208c4117813503660ce434f86a308d2142c36781cf039a15bc01690071d8e0124910806a8adf1f3c2ef87cb0bda15ec2b785798e961cfc393900e8adf3e1ca208e8e8a1711a40298001045a08c40d98f991f4e3d3419c869f0e963eaa234c053000208b411887cf0f9a06cc22b86a528520ce47e58fc30e7e3d4221bc6cf00c20e0626b93c486b71d5c7a843398f9e1f3422c967083eb1f2c393405380a604d600082311c1208b46f787cf0f961cfca4b8e1080a700041188053045e10dc7c3409d8f9e1f2ca4b4053800208b410187cf0f9a1ab4256813508ae1a94a1480530f9e51ac0b281f50e7e3f8c04e900e83eb1f3c7b3809d1ead05963ab873d1ed9014e0b28001026a41b436681f503e612b435688f5283253d42c3814d00a604840668e8e80a73b0c0298ffa82cb000409a87cf0f9a1a9422b9429045e08b47a3873f1f1d04d6256804d000208bc10181351eee2fb40169552826b04d425686ad04061f040b2802d06360ce46e7814107010ce6101835b06720c6c01684ad0d5a1f040a08dc307032fb447b88f5274e506433f8e2129ea)))) (q (q (ReplayFast.packedGroup 6 0x3d4439c87271f95057634c80331f3200040ae8d25137a13c471a41eb800206cc3e687cf0d3219ec00795210042007432c8033044a084c7a88f2905ce53220e4cf7b0d32000c00087cf0f9a06cc0e496c10cf63d4411289b883933dec1ec83df0d7e1b0c7e9850b1e51070e029809d009206fc7688486837f014c3a3809c821b00043e686d0813b00cc0418f991f8e37ec00087931c6a00c404e8fc311423d4400187cf0f961cfc7e58139292e139c7948e21019f226418b409d91423d4434f8003013a37ec0678f290a8e4fa2067c7cf0f96083c0258317102a1cbca3280b3841a3f2a041c00300021f3c3e681b308b2012402a8fa71ffe1e4c34f88a11c7e0ce433d8f6100623cd435386c720060a7c7048061841e012ca98831680ab1f3c3e5810d00aa22847d5900f0d52383401680611f56000c0008fef01064044ab593b91d2d020ea7385ac80c322840008e0d005a000c3e787cd0366033c10b8f390d9e16149f181c9068e0db4764901121d23fbc2c688dc80ab06cc02a806106721a7c366406180c23c7410b81be80c3084418d4055a042000c0d9805500c23dbc34f83391c4d018634180032ab63db202ac003000223dc9d380551ece1e4c71680311c42139c09c405591ee4e9c00180010e7e403c3c98e4500623fcc44a85ad0385014e3e7813503d600cc7dd80491fb608b40298f7f00663eec0248fdb00aa3e7434180030f9e1f2c36381f50e961ca47ab827f057638e479685970165014e0198fbb00923f6c00080531e5a01843998fe3125a0cc2029c0331f76020c7f28f9d062a01247ed87cb0e66014a18ac0491fb61abc0d68683089e116400180010f9e17c43e683e50bce177c0d9876502b619ec7f38e8b0d8e1d74471935b1fc5020e0198fbb00923f6c22c87cf0f9a06cc351867b0d8e08b202ac0331f7601247ed8135010601520fac22b1bfd020e3e7961280ab1d1c7ef4053a7163f8a019c053026a00cc041805503ea3f6a116c7331fc507d63e787cb03ea3d5c0638fdf0e663f8c1ee8f2d042e37fa0fac2291bfd015602981350d32027434c808300aa00cc029847f000600043e787cd03663f7c0fa867b0d7e1b0c7f38f2d210208b471c8e0f04fe3d5c1078dfe845b1a240598897283251f47eb41f58106014c7ef81f51fc6015434c813500021f2c1168d251c7213c438d8a9c845b020c0298fdf03ea3f8c39c8f5683eb1f3c35e81f481071f3c3e58083041a020c029813502720c547ff822d0ea23d82116c7cb236a08b218ac083062a11a40298135027200cc3a48f39042e383218ac083062a1f3c1f183d90f961c9c39686c905850c560198001124a0c5478e831b845237a218ac033042e08446f7422d8a36398a041c51900a600cc09a8139201e020c801822d0ea23db2116ce110a3639a4a4a8f3d04263e3caa28e9b02763bfa041c51900a604d409c8749201d015602981350f9e020c7d3869900aa020c7d380531f3a1f3c3e58737041a3eba063c7cf0d3e0a04389408380a63e7401980010a32146c7d78e59124a3c9410b8df680ab1c2c7d5403380a600cc09a87cf00aa503c7d5405580a600cc7ce80550e923e9a02ac69900a600cc7ce87cf0f9a06cc39b8faf0d7a0d2433d403380a604d400180010f9e1f340d9805500661a6404184eb045a309a041c0330d3201540418053026a000c00081b3018e1ecc7eb81451efd031e06b87cf0f9a177c2f685831fca0c6c2b4822d0dfa3102019c0550106035c02981350002177c2f680330d46160c06387491fca15a418a40c79fb6401c2758569186500ce02a8689010600cc029813508a2000c00087cf0f9a1f2c0d980c71fb613ac61c89bd137630ec23386f90cf6225c39b86a70e5e400c3ff94290d8a3cd4805878b1235031e02a874900aa1a240298003000213246928e39018e02ca264c05500a60cc63a58f5680ab014c09a87cf00aa07aea078fde80ab020c06b8053026a11fc00180010f9e1f340d98f1303d61a8c19885651852270402a43318f9e1c2c7f741eb8106035c7898053026a11fc001800109920cc42b48c29099a04e40f544c981ae00041e885df00f613b40bf8c3301c22bd2063d3a711ee2fb2041c0010bbe17b4063956b0af6020a198c00120221e4c723422d937a08b218dc7d1185d020e04180c700a604d409c8fdf000255ac7f28fd70ac60c5662086fd186502ce01880b282731f3ca0740838002031cab58053026a1f3c09c84eb01061a6438581eb8d3200043e787cd036640440f5867b0d7a07b628c900e83d727042b18fee839f1464722408389da13ac00080030106073c614846503d638fcb3b8dd283d700043c98f8b0dba38320e7c05308fe1332041c0012ad6014c23f800302b60cc434f8083202104e60008053026a26f40018c2708fe1f3c3e681b3099a1a6411640c780a604d423f800300023a2c06384cf184d031e00084eb09da3a5c3c98e1e810713342864055abbe19ea029c00300021f343e581cf010604e435680530d4655ac789878706660c543419407277223d473f872f283252e4738831b1d3e0ddc73b805503da07ac0638347052e161ca34873b1d350c6e23f87cf0f9a179c3e585ed0f12162426485a5138a312473b94290e363a6a18ac0530d461f340e780012ad63c4c3c383331d0605147bb405382721ab404181cf00a6) (ReplayFast.packedGroup 6 0x12d486286e50ce6152417882eb0e561c3c797413580aa115c22c84b70292486202ac45708b2478424c86730cda199409a81390362056cb1680550a921b94ad681bf149e1c2c53486fd266506fe21c843b25ee08fc965405588ae1164b1684990942015430786730cda199422b86e50e164c7c339866d08ae1cd43a7932125820bac39540558942115c339866d08b6117402a85f50c5e1c9c9908481046106c622c845702cb487491484a120b90576393871b21b1056e22c90c308ae58d486a90b70272126433686650a921b94ad6815b08c2293c24087f5034a2a3c43a95b882b712040ad8aa114aa18bcadc809d0fde0694308897682b73a9452d87f5157104e622c8457027242dc861849b219904e622c84570272129c259930e8273116422b931909424caa09ac45908ae5a4c70140cf885e4d9a029c05308b2115c067410d89723bf2067c0cf2166128c85a40cf895e12748604053896e014a063c1af03621ff2059c2f1038e0a3a04ec45908ba5a7a041c6130ef501b641788c70ad901861ff844680b320d428340558f9618c49be405388b2115c25e84ab261901461b294c6809f039406f8af6809b30140708aec809301340159424808345d40a093028067479c902821b20b900a697c9668804f009c8c2858d2461009e2c58589231d000e001913f0ac64522001c5670aca4892000c041004e00047bf8fd7029a37fa000c02700823f5c000803320020c3c83686a50006177c2f6833302b63f942bf8e8b2ac6159c0e68f5700923f6c34090ff0d8e1b243628fbb210200a47f34049800200cc80083330d4a056c2ef85ed0afe555436c906c808300cc0298041098a0122020c0010066400402085030f0a558a024c05500a2013c024800100664004020906d108a1a9422b87cf07c61f341e885e70f9617b43c295630a0a0a448758059045608546f494291d99016602c80610b6a01ae3f38c4680c331242d88c4c80b3310c3f38c4080a70104000803300a6400202ac0510092000401980412ad60154aaa84cb028a3a4a02ac001006640043c2804080a71e14aaa405180020104ab5803320020ccc73f8df302860122027c00100664004020878517ed01260008033200201041998f832ad63a3c7024041800200cc35285df0bda01040ad857f2aaa151cab140418066010426587be80831efc000803307a221141a683e30d4a240c148906d0d4e000c02486bd0d7e1b0c0208df31ef63e2c7c18f8f1f2a3c8422886e90d1606b44518f910d0e1d7444e404187be0f6435f86c306f61f2c02780c70082303c02c838f05ca306a027c5e70bda16946f48e191bf638141a585891a8101063618213240100a63ae947d12161de2013c08300661a940008027009e056c02a8041005201240288ecf1ffd00a6019906d0d4e000c0008fc71f863a1c76786bd0d8600a47a88fcb013a3ca2020c0010066009c04180411f8e3b3c1ad4041809e14c40198053039a0104ab14055800200cc013808320da38346fd8ecf00921b1c0b28e08809f013c013803320da01540288fc31ea21af43a28fca80ab013c013835b00a700cc83686c702c9013e013808300661a9400081b31d9e3f1c7068f8b00920ce45058ffe804f020c298803320da000423f8027009e3b3c0f686bd09a9009e3e7803308ae1f343528027285241b4361816500a9009e019906d0d4a009c6f782890e8a382435e8e10804f020c019906d0002014c3ab874500c2400c80780cf0d7e1e4c0e79019004e27cc7f94061806641b4353800300021f2c35e8fff1e6a1e4c71f802700c1014e0268083006641b4000900100061f2c7b38f1d0f2638b401380531ec20594059806b102a1cbc036872c80a71af40294061a8be0182041c08302ba00cc041906d00921af46fd85191c21033e7b6820f1e79020e019906d0e92020c3a887371ec21af47b640838a6200cc836804f039a558c0208737018e13543638082818f1af47f9814d1f1d010601986a5008200042ef85ed03d102ce1f183e507b23b9c1148eea81071d2439b900280ab146480140538a323db2019c0530a6200cc0248437010600cc024805500a6000c05987491f4e3d8479a802d0d1213ac06784668167020c019804900aa014c00181b301663e9c79a802d0d1213ac0d6804b08ce225c44f881b00d6084c7c3810d200e04e480181350d6a031a09cc4590f9e1f343e586c7271619ea09ace630a3a400a063cfa70d12113c298805b018e400c37487ff0eba402c3658380818f0af42d140b3837e020e0418032813b0a7c03040338066014c0e1874d1f8d01560198055009202747a880530a6204d43a881391f8d027602a80330092014c29881350f9e1f2c0638fc70e6e02ca02ac053006601547e181c30e923f1a02ac09d00aa38220e1c0530a6204d409c409d88b2014c29881350f9e1f342ef85ed036602740df8fa7200613ac363867b0d46401c7f5857b0ac63fac29885e70bbe3be4324863f1b4506fe3a4805282bb1d24704409d8e6e014e01981bf00a638240248dfa80a706fc029809d0066000c3e787cd0bbe17b40d981c31f323f0c22786890d320574aa2810d1d0e160c7e788e30ad2225c0e4867b0fa22aaa0e4c6a70d7a1afc3618fcb1fa63ca4374875d035a1ffa0aec03303921b640198f7b0d3202743e787cd0f9606cc33d81eb02ba)) (q (ReplayFast.packedGroup 6 0x211a1bcc93f12ce254c4a789630b720f720edc45708ba15f209ac1350c3a17fc0ed898514364fec2dc82318a7a0de20edc0df05f64fcc8978205225904ae00786650756076c336801703fe008407a84570f5e1ec42c084af282e27144bd89b307ca250a00ec427046256b421382cb0042005c08e84c50f9603cc339866d0e561f7c3f185e9276e132c332800f0cee0c340ed80f5003a10e40959507089104ae21f812a803b19cc00e844707ce0bcc13044cb8ce6008433b801d099503ce33980210cee007407984cb82be100c48b95c1088a0bcc1d384c984c2540a262c4270f3a0e841be83cb0ce619b43ce945507425774a18837e895f17fc2fc8962890f12b485a44698bd24dd2233d50b0325116ea85960488b31204292444da7a2239a1c0c1a7070110ee21982ca887303cc21bc97b2bb2250c4d989c507cb105cb4289b087bf082483843dd81ca1aea1c0c645117a16821bcc8370c890d9621683a10f3a4db4aee41bf885a18e40c9958b06de112204ec41b2d09014e1c881bd05f64fca020c1bf14c601044b784030cda005c02995d505da28ec9db81bf14c60bb4500804112de100c339866d0cca1cac38f83c305ea1c2c04e89cb067307849584053837e298c020896f0806577451d80530cda008400b844928fe111c1d589a10236108c4e581ff020e28040f0919906720b444f34053837e298c020896f074e100c029431b86364bbc855435b8ee2452219cc021001e102419c434d849a029442d4339812a55bc07d8176845b07848fd41dd8a6e586202ac003228101060b380410cda008400b800f045a0154500833903ba0eac1d080f5139607f451d82d91f010d2e16c8f0c83bb0154500822d1442059c02086730cda19940ee43398cca19b4339844900aa28041168a2102ce01040eec021001e1cac38f82f505e6272c0ed89e7037a03d48a9405586722b2c1168665001e0bb4adf844913ce077402a8349816253c202ac22d1442059c0208021001e03d402a9139037a0eac4e5433985da108c1168a21002e1124223838507560e841e689cb14763e4c7fa80b1134108b61ff822c85130ffc144422d874e014eaf481c88083035c22c845700a629ec26784d30a8e08b44b78339154a039451080410ce6199422b870b013a42ec2b290d68673115c22e95108083050c116896f00a629ec2a3845d0cae2a9402086730cca115c385809d26a615a498f40418286035c33986650f661c2c04e8040845b035c22b822d01be16043c28a20862b0ffc18a43338c2e58e2198c305085a17ca18dd66b095a12e49744317a4be4944107907a862b0c141cd833e853f10841bc4289884a4fda118c3a712b108b60708aa484533b2c8524033885a3ada013c64f004e19b43328032844b17a432540338a961b94ad68032841b22cc48241f5a6964cf428d912683db027c3864027804e116422b80330a961332019c05314921fd45414027804e1124019864e804f193c013803380a6152c16780b905da0bcc42a89f913b626441d88842804f152c2a481ed016e21541d58053076219b43328459002e003c4dc83a703b6505c019956d2912009c2d58a7883db014c1d583a7137256544ae86730cca00840078a1701ea076c06f954913b61c2c14741eb884a55ca0f4d2cf24ae09b487e41cf87aa0a2a0e6c4232839070e319965c80ab03cca944053893219b4332845908ae01540ad80530dc906c696084a12595014ead6805302bb1fe43f98a68826b041c085899a80a7014c0ae81350756070a09ac13500aa116422b92f709424bb20aec13500aa051c0d8413580aa115c22c84ab026a0534403413588ae116402a815b0932199433686e500a61ec41d581350b7605720add62d0956130425b93108107127425490b880ab014c22c84570106056cb1a90c321aa1eb40e6848100a90736240815c8393072456287e71595056e22c808302b6127425a90c50f5a014c2dd815d0c82416202ac7ed0fe62b4402a8ab882bb116422e8ab3158a16943f386351595027654a86fd1589020e0ad80530ce6199422c809d0b0e057424e85b7039e020c54a870b158a1bf4863415d88b216f404ec053013a2acc3f98ab8813b19b404e845921b6430c0ad867308ba057486e85a50c6a1c9c86c875d0d6e1a34226871b12721c643c7415d80a6027433686730f3607240ae8aca83931fb43f98ad0813b056c02986730cca116424e809d039e020c38581c9218d0276332845902b6127486580530ce6115c22e81cd010615ec2ec809d0e16431c3e88ac50fda2b420e6c15b0ac6014c2e18aa482b7115c22c84990cda199485990b7095242e4372815b039a0bd484941cfacf62acc2d98aa4839b0b3c24c86650cda115c85b8459216612a485c86e50ca2056a0e4ca8f0dfa2ae20adc05302b6070e53181bf8fea2b120adc457216e04d62db87f914b61fb453780558c6a0272029c45708b21264339866d0cca01540298135093a12a425590b920ae1b940ad8549037e424c11f96c105e202ec85196970e1e407c21c90bb04da275a0dfc05502b604d424e84ab08ae19b482b867308761d0c24090bd14b61c9c317809c82b7015409a849d0956115c25490b90932199433695ad0dc904e625a90c4826b116409a805500a604e484a86650ce615243a7870b218d04e622c80530932199433684572166) (q (ReplayFast.packedGroup 6 0x15a40d481a712a915a64b581a514bd0a7e02a835b0cce19e42b48787001a007c07d870f08f61c3c3378667036a06cc09183ab0dca1ed42db829f295a116c348927d1037228c4e64691836a005400f81b3027e05248149033207240ac81886910106082c4274123824604fc0a4814b205d048e09190a9027a40da091c1230276459a14fc5b7002a007c14f83a1023516de2db881b025e04ec899481b8b6e40dc0939048853f005400f829f023616dc898851d026241222dbc13f029204cc8124569802a0154752866f2b624ebc319864f0c1a580c1ad86750cce003400f95ad0e1e15a42a483b101ea1b949e784790e1656540ad80bb00521d3c3a190e486b701543378667036a003400a81b32b5a1c3c1ad861108060f0cadc8479275e059437288cf136d0d6e02a870f2b5a003400f80f506b615a63878667001a1834ad8864f0bc6152423c857c86b7007c00680f50cce19e43c3804f11d2199c006849900d211ec2b4404f8cce19e43c389cd137e26bc027835a88fb1c2c14940c1ac760304145405591de015423e860d112d11f65328a110cce003400f86790f0e03ec2db8a5080ab1fd4477800d003e288c23e80f512e2037c02a860d2c062b349e7871b228d0156477801f001a03d4511897101be2a9c02a87a7103511f630888a080ab288c333800d0cf21e1c23e8aa701ca0152477c8ef11ea18443fa88a091eb23bc3088897ac06225a477c8ef11ea1fd44aa48f5834a06644c5845b112d23be53281a512e115a60d99057204e51448328569143123a6006801f01f6199c33c878714fe285453885b781ca0d6a0b2c5b702c9227633a866f1139116e00a801f0c66116a44ec7e1113a1f72471c89711371fd444d48df8c1e5352467c8cf1f0a47e410491e891bb19d4333809f08121c2cb1d48bd92e21bfc4a248a38fce273a450d603113520de38f878a853f06d400a801f0372108441b81b503720a7a44fc78d10412276218872a9037007c00680f51036255444ac7f512e1206e40d8a1113023c444159361112a392c5064895944619a43f58a2690374034415936110361dc453288950cd2226e3f78acc912b268c7258a3c9037199c33c85610f0e005400f8895023644dc44c81071036262a44cca2b0fea28f244ac669112a225e53287e714d522560da915903664554806882d11220fd41ca916b1fc20e8c1dc843d040a21444e6449b893622548b884b322d9225625084a722dd126e8199031093640d242dc1590c56216a43ac3971fe9216e26c954690a718d4a0648518fd6273a41bd4b706f50f7e1ef91f490430beca05481f870e53f240dc3872941206629b95e0900f0fac171839308791ffe36094b28f9f07bc9ed46498592192416146b7810642ca266c5ed0d6e1af426643818c4217fc2e183808f9b56c43c347c18f86180c44347a78c6619323c9c4810a5910be21780b1031d1e463cc87252d050ba621182e907491e2e05291268ef702a40074765880618448ce876502f51dce9b38ef10ca51d96382803710a90c4e189947a8dd3596c37485a68ec712042ca47618c621dd23abc57f2cf215ea3a8c46109e51d2631a87dc8e8b18cc9f2800f03251cde7be81888e6312048e047299e4e4fe2387c54b0c9d1be60848f028dd3231c41d46dd8dba1f9c3f78c228dbb313c3fa8c248daf18c43964071805a12cc025966c806f01c401b800e8da34d9c367c3c902f91b36a1387f90fe6308a334c79d0cd11afe02d84908d6f1bac36385ec8d6b1d8c2b887868d5f14442b990708d5b154430d85948d5318bca6246a7a6de56c2196c621065a1912007c00f26d11a2e0078e408d13003c6fa4687801e39ca340c00f1c3519fe007959e8cf7003c7274677801e3f52339c00f1f3519b60078dca8ccb003c80b425f801e097a32cc00f1c65195e00787a68ca7003c3b043b5801e0ed2324c00f295d0d660078358822f003c08b463f801e4ec22f9c00f2c1d0a5600782948be3003ca1445ed801e19ea011c00f004516f631a879b0fb916de2db9059093a415a2dbc4b7095648622d6c5ad0dfe1bf463245ad9a3a1c04634446b809611aa285c50b29762c2a2d1d4831121165e9da839d0e29160e38f871b19e515e638f8ebc8acf1afc01a86e484e306f41384565801e0224af54563801e023ca00451d8a3a460c82a812922791476898902f024e4112026c04f00991466afd85188a37002ca2d44ef8a3613bc88484eb220913be27784f12631146e9a0910d09da4c7a28ccd750b6a35ea285c1a1034e2b52283c8c7115d141612b82e70591132e31b80ce898b18c43ee44af885a1f8a233c39b27b5117604a828a88af0fe47874441883e169a0edd1e503b6086410e8205253d076e0ed82071e31072621387de80830b7c9724027834e3c3a007c0270082003c0e444398132143a0f6c1ed0e1510de215819287cb086c102821d21110de69249253041e41aa0edd28d04164ae20e6c1e122fd05b66f89672819f02c4067415d81ae01ec0b6413587f22082095c70113e9008617281cc802f100c220400f801e10cc31c8021002e119a079c5ff070100761d1964a801f0574213801d05da018400e82ed08921f2c2138021002e0b2c08e84c50996003c07a801d05da03cc3368385075607fc09587750bb210dc0ed861d06f204d451a89891462283c2dc810907ea) (ReplayFast.packedGroup 6 0x4b3c1d8849d25ad09060508569009e1844a53404f809e0284060845b041e06cc0da824086b702842b480c10ca22512120c24101820d6a328c20f036e06cc22e87cb0182003400a801b0ede22822b4c0a10182238a22dc89d109d068e2a380c48183083c4b840a1809e028410786508143068c4a28055041e028448480c08143299410786750cce2754050870d0dfe152490487592465028633a8667001a006c4ea80a112aa1c4c45e90f88347068c47e88948347083c133856908b6238a027c9cd041e06dc0d981a3138e1fdc4da804f08020a3437b80251209068e4e681a3041e19d4333881b136a015446e89ab11ee1c346ea481b841e013c9bf881a834723f44da81a3033e25e20d1c8fd136a068c4e6845b10a123f6107826791fa013a0d1c20f12d6068c1338971809e02544b8496b938e25ac4da87f7139925ae0b0820f009e10044e68905920a25aa4b8c20f036e06cca4f804e92df595c4b3c9672556082486f49678446082c845489d835222744ce48bd94ca1c0c525489d833e213a44bc40707851dbe218896686f3093479b420f841e19bc33381b50366238c17a88970e1e0de43728f15103508a61f5876e841f19d4337889d05da0bd4179872b09fa4fd49ff85e9120a10fc45e86670cea1c340da81b3041e08a245ec9cd0fe6271a44ec6750cde199c00a894512de18c444e879b275e1934ad8870b0c9e152cb198055117a299452b8a51148a1bf424085b32665225e44b8ac70fce2b024a2c96f2a26297a0d1c9b512f2068c4e348bd94960154548484f9316068452f420f9e3e213c10789e912fa25c437e819d13aa27749cf8944841f213c10786ff134625dc0ce8a65273e22f24bbcac10346268a4aac9d512aa0204525497192fa068c4f1496f8ff21fcc53248978fe6225a4b5c9c70fd2273a4b3c67f053d225e3f68acc86f30e9c14f4205836a06cc1bc8205112d257633b895c92c7211401e858092bb185431f93648b0b1614b374959abfa58dc3ee437583a21a1a1b8c37506e20f9a4a9c03520251b3e0c8818f0bb21b3a1b5c00b000e048206ac36b06be03522f9c2f12c11058e0b185f3079d1ab63568ad3034a2d9a356c199033e2bc2102c2cf040912c62d886ac810712ac041410d89620432421c2d5108524d616a8934929f069478844678842119a198c39f06610f8e1ea83e292973bc47174883882a220a4a4c3b9248d0c4616a831092871024a5f49418e9e538a49fc3eb20a524ee349947092730ff480d493587f63992495c41d1e9d0c9e0008326923f105c74c4659874249ea1f1c3e30cb10c2e18587689227109c165477ba8ee1deca78490d88262fca485c05513f92426202829e920b06dc0dc87cb084e0f9a47ec401018123e621883e688bb102422e40c18cea199c0db81b301810d6e1ad8a650fe623e452f435b8fea1fe41d4835b158123e61d4829e91ef0b844d54895912a06940cf893a912b5a9c4aa4205836a06cc1bc8205043641fa3b7c4132842347a23ec63508f91db61cf833c8cbb19d4333809f0e1517863b7876d0cb9015602a862f113611f63cd889c844b178411240558fea226c44a86750cde01540cd969d1345015621a8055156a226c44a81b511ee101445189a311f211f441593611a3e00cc51e447d952e18241f786750cce06dc0d9817100f611f247cc89b11ee101445189a308262ad444a83ef036e06cc04c829305161bdc16782f1139a0ae483a8a3d1a3e0e346f847cf873a1f3a47bc89b13d20b8455a8631112a003400d8669147a193454b80a11242020441593611a3e268ca7890f30172193a46fc54911bd23d6319819291df18849fd42d385a610f2451c161114523a6080859491471f2c219938684db4534876826d22c5228645089d105c227ba450c2d505b62752027d5c3009d1a4616895d687cb1c840528934809f013c2118421084e10941f2869113d22b3451189a3147a280c0d0953c8d230f9402784230842109c20687c30d22056431088a1144e27b45208a0707ee093417d87fd107206849fd48a18fd20f92348c3e5009e109c21287e9134d0f9614f804f084610842138425081a278c563899d146e27f450e82fb02b21f14a418879020e0e2c1a981e12b5a271a18bc60b033226b2027c04f07a2111a134c20f13d21bf44ee4267928225e40ce89c6841f1bfc3808a96809f013c223820f089108460f0919a841f100c1ff800d003e0eac107829f01ea084413489aa842306d40d982670f66233c78683e5254e04fc1084269803e003407a81b3128226bc4e380df114209a2107c20f0fa2288c06f8970841f003400f80f5041e1f444f4420f836a06cc3e88a23139a06f48a6914b041e40a2134d13b04d244e2027c025009e4e1a133c3170d224a6410490a0809f0ffc14f804f08920eac1ff840304cd22860d3894084cf2284133894a9143228c00f800d01ea06cc45089c712d6037caa448a3928a069c4f14211836a06cc8a6914b04224542450c1a70fe625c2133c1a71439013e133804e912f4244104928c84cf19d43338267112e19d433381b5040a1c348fd4267836619d4333870d23d5013e20183ff0ca226ac4e689af1282003400f81b3053e271c07a804f01be44ec89c91452282099cae885b91256184c4e1876b26c9225e3869208909f2b0437f89e28d23086c102908e8ad3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ec0858419113e4e842ca477b8e3614922d3c64f0a6219d4329866d0e1e169a345c6070cf5169e20f845108a61c6c29288c1108222ec406863f0b4e16ec1d8467589e61f9c55b466d89e61894316896504822662329c89b02ae1f14279870f0ca62a7c539876f0c4a19b44ca870502021a2c33d466d8c4a107c33688948ca7055c3e284f30e1e115422884532b62193c30c86330a62194c4cc898f134a16ec30588871172233429287d90b25194e0cc864f0a62107c0b381570f8a13cc387845508a61524329877b110e20e433a8665109d226e045889b14a510de21b8a2c913713cc0458a590c4a1c3c523845108a627844c6841f0e3614ec29288c11082225244cc7e714cd22560cc85a690c31f14312867a8cdf180427a85070ad9195e26f801e89e718bcb2e862f2d32195c045870f089e1154229866f10c2255c5238a4d14da055c29f8a670f861bf427988ab111210ec315898c90c318bcb4c866f0cae244c54d8975159e055c3878a850a7e113c22a84530f861bf41fe84f3115622c4752888912522ab43158f6313521dc41448a288cdf18bc32b866f02ae21463f389728cdf1c6c31487c508a2114c2b488b90cdd194e32989730c122a6233dc45508a219ea40dc0a9009e0cca3a2d41b0a5d022e045881b0c6219343a2481b9036193a427cab70b762a02419c10f1a3e112e22585949037022c2a487ef15351eae45b85248ef7113c2289229243a1dce24784910cbe001c23c476f8b8216ec54f47658ad255a2389d479129600649f844f7916e230a134d5270ad9022e3f787f5159e58cc04584e70ec9026e313863f089659ca045c7f50e261dbc387844f12e62a04308853f01161dcc3008aa9013627ac38084f70fde01ec5678179086603bc14f409b8c6610243bd826681171dbc3fa89730c221c4c319870f150214fc45a88611156022c4f5870107da026c36880a3116e114422987ef0a52355c567409b93d601ecb0e95b31409022e30884091066022c0bd809b04d21dee21987ef159d1dce3878a810a7e113c22984f309ea1c0403d883313d51dbe0d2876f0fde1fd4567476f8a6e1c4c21986310fc61f84362870f08a24d9cac392272b6602e4a4292030e9e48b23b2c7f515321fbc56784130e1e18c44b9819b150214fc3348a3f08a2114c315818b140a10c4b1f82cb0e2e2adc29293c11a3d062e052818a8e93042c49f47458fea2a62389c7f513491bb611f84d680db1814070806d129d1a2e3058605155119ee2b488cd0b2919e6462856c8cef26a4120897483171144229862b2786062a33ac5a71519199e313815908aa114c2da87c10ccd19ce22a84510f1a166a2ebc15908aa114c2eb8841031119be2f685248cdb20ec406863e8ccf233431f4665889e11542298607111222acb00465d8fde299a32bc5f70c95194e305860712bd1946313863f11aa2104b3988c502b2113c22a85690f860efc5548a670b4e15b40cc80d72b7625ca31fc45508a204242ca45ed8a62193a2c8c6372bdd0db61b682bb0fc9162e4d68ebf104115a62298455110d159621496448ac72cfc2afc7e71681133611294f700f111f6281924c86b715d41ad4207840e42a41049262840f081c109907288b7492c10f929c807b00f42ab43b5881205f21adcdd90e92047a19dc33b01be03945a1433b964a0384687432f9d02071216ec69b0dda007a006c00d12b9058e0068162853f00343bd4037801a00da14ac00d099909a6006874484cf00343b94241801a1d92112c00d0ac5083e0068564801f00340074205801a1a2a0dcc00d0cf506de0068676836b003433941b3801a19b2092c00d0cc9046e0068656822f003432940f1801a0ed202ac00d022d013e006863e8047003414a401f801a17b200dc00d00450056218842d03f500361078267128a0034078801f009e19bc333867903720a7c47187cb08620b7c112868913a900360788945053e015444d800d036e005400d87cb086219fa078c01f009e083c0db81b301e20b7416b89d1140611743fb890a81e3007c02782d913dd007e471847d024a0e1408d8945053e0e7c00f8997156a28cc52b819f07e218ac20b80a1887a4d8c9fd401f803e19e44a2829f0142035c08d8125070a0cd41cf88c9036a0154078855f0c22057c197866f002a4ebc10786750cce00340db81b300360f0c22e89f70e2609a4107866f0cf23d9c8d692cf0bea164431887ab21d106d6027820f0cea199c0da81b314ca262c515862b082e043c8c89199236208243e88f49235a225432e870c824b19bc00a93af023609041028945009e083c0da8015003e06cc4718669024a2264ac7838d14ae162c8c88207233108161078205009d046e08d89448483013c10781b50366495c94782072569046e050800d003e18ccad881c301ed02864a280a1002a007c14f8241073e046ca8588e284830a7c027820f036a06e40d981db06760d041e487ad2b12238a050c0a1009e06cc0da820f1e190286027820f036a06cc05092592526082484c40a1809e083c0da81b3048245348ab820722b61ecc3d880a08483083c060c12d0286410a050c1b903662514471829f0c62557c1a1404f809e028412080c1053e101c45188e2848303044a2404f86b6083c0db80a10366117433a866f0cce003400a804f0e1a09042a5854908f209a49e292c52412) (ReplayFast.packedGroup 6 0x1154228883284eb026c2158615031e4d9c08885e5044a13342ef409b815a09d200bc0170212026c49e8343020251e43f6897481370d0c00b810901361fe4080898d28f2169c536409b8202042404d4315816a577204dc651084a51fc0c781930bb202d49ce401786860c542b5809b002e194427986530fd22aa43b288a50a0e2892329c7f3159d19463f989a48ad70c541a1809b002e114422a861b0b2a2344407856b08a2115430d859511aa220432887f70fe22aa44d28acf114a18e47ba958b144a4dec51f46518c36299c3e185fd1dde19ea2b5c1a9131a299c3f48a6d1aae15aa21bc70309f50ef621b94f08137005c04d81538ff2255a04dc93d0136054c4ba863908a2115430d859511aa2204750877512e625443c487c30cee0ef441082891299054e3f48972813717f44b9401788a2115430d859511aa20a44208159013606840c483bf0cf617dc2fe89730342062420d840d0342299ca6e80d702a60e1400b82ed14090d0e18a808b12da2a8c1a18ac90ca2267c0ac809b0c4e0424530840301160f0c5498ac30f861a2a328c08b0c722b0c133863f8fea29822efc04f29390d0e31287c50c2a022c1a1899f02b2026c084867b14c24e7404b8a930c0e2b0a1a1c08b06862b0a283c62508321e34085867307160becb05434381160d0c3324437815a206a1a1d39f01162a4c303808b0c4a55bc4f287030cca1854227845508a2114c9ce94dd084a01ec04284fb009e22ac05688cb11d2063a133c403084a099a18ac08b062a10dc31f896d133e1944045866715262b0c30185070bb2177c1a18a1f13be1c0c3f589e513b229821a1c5612ac6113c22a84072be250f432988c30ada035c1a1817707a60f6c0428ef10cfd194e312845508a2232c32985951dde04bc70045078c06022c227845508a6229c4f2870313be287c20389fb02fa035c03d856d0a0e13ea333c08b15864e7c332c7eb14c11946045863f086e199432886250f8a113c22a86530cf6230c2b68127243919962278f9e8ca3180c561463f8fda10da2d3c7e914cd15aea7880a308a2114c30d852e89e70a24a394437862a022c21b84f30ad31fcc56444f389e6022c3f9899e89e74ffc38b958b0f12115422884530c46164c468880f1cbe14ba21bcacf134a022c56185f9089e1154228958b0f1255dc46688c50ada039451282890ff2299a152c1e105490c56045845508a6056404d8627021218fc33388d5101a210418a8189077e235c2fc860112da29849cf8a92862b022c0d08ac2811713cc2b58437062a17b404585a70ad225d4308959529ba100c03d80d70ca20f0c54d4651889e1154229866e8ad315ac2f68569011515ae21b83150b4e1c3c27985b3150a58cc4ad44f3886e0c542798abb2c66259221bc5a70ac213cc387843714ee1dbc32885a70c0a113c22a86790ad5194607085a68ad715ac21b84f301160c5455d84fd0e2e17b445c845108a614a431580a329e226622b5c43709e6022c18a8abb156e13f438b81570bda169c22a845108a61f0445c8524886f0c5421b86270ad6194408485a70c0a055c33d87c3159d194631385a70c0a022c2b0845508a21d843c485930ca223322b5c5b50b4d10de2d3870f0ad6263c2da84368ad7169c18a85ed011616cc2b584378bda022c2d3845108a6215421b87048ad726a42b4c4fd0cda1d8218ac08b0b4e113c22a87c50cea189433281570c0a194c46185690ef616cc43086770ada15ac080878d01ae039c3b58705130e0c544c1477b8116169c387898f0e0a04042da88608ad319d431287c50b4e199430281570ad220e420f88948ccb58943bd86750bda022c2d3884f0cca257c1208667132519963bd86750c4a022c2d3870f089e11543328159113222ac45788cb118e226c308824129ba263c06b85b30ad9226e04585a70e1e1154228895b127a16cc4748704913317b422784532c01199633a86250f8a17b4332484f8116113c2298a9912e65654120807b134a13d40ac865311551dee33a88990c4a17b42288453109e2344407877a9133169c301870f0b662a02427c5a70c0619d4312808b08aa11442c9878d0ecb25cc9c88a3e8cdb1c5c3c48764886f040405181828117022c2798a59086e255c0ab85a70c0a0384227870f148e16cc22a856d1186114c53387c30c462222329c45508a61f143128888886f169c279808b14b21c3c52385b3089e11543368437119a23142b6860314cd10de279808b14b2194c53686250b4e1c3c52385b308aa114431f8595131a04040858633086d194e33685a709e6022c52c870f148e16cc227845508a2194c4c694790202299c301856d1186232c31185948cdb18442d3808b01ae03944fd8a128ca7169c279808b14b2199c53345a78ca6022c2d38a6d2b8e294a329c5a70ca619b4ae3897502ae1c3c54284f3157616ecad886190c662b3c4d487c30c16042433d476588aa114422986230a4a506c2c9467788aa11443b2466d8b4e2ab455487c30ca62584318815709e62a7c32785310c96183c54486230cc9194e2d38653080618440b3870f08a2114cb19864b0c9e19dc54286190a6216ec31f88d1101e149c05295c11411194e2d384f32c662aea2d3c5a7011622622d3c6530b4e18cc12095b112c1169e33a86530cda1c3c22a84510b4e263c4ca893d114a100c4c195d5130e)) (q (ReplayFast.packedGroup 6 0x2ee2074c43b0919015631b80e90ad6023c04284cd00aa06422b5c63701d203b42b58055099a1772076c40701da05da3e0c24d05aa32123cfc7ed1ae11e3e37e8ca88bbb4d9c1ea85dd0da11dee31a87a912b10c8e2df83228ef31de43954509a79a142414643df87be416a3bcc25b1c791dd634990668edf1764a36466fa90a19bc395476585220a2c38547458d82091a384c24311f64eda383c63b2bcd1a2e838868b214e082494d468b843e421222dc7f319c5081e345820708b51b7e3e88d4c8db31fccb484145a422409c82a814520b91b3e32f95048d97071c71893808d6b1fcc6ae468b840e421a344c5db0cd6578c2d2428b85221a7c145467b9d8a55c4a294679a3a651ea190c2fb01be0c821dbc4d9014a0eda246c7f90fda1fcc6c244898bb617643cf90eb0f6a1224246884c8be317c4a664677a8ba501233ac5550b4a017ca31467380aa51e2338c5fd0bfe2cfa337c25b052119b63e5825711f10a9e15391f68ccb2494332466b8bb65492333c3db162919961828382890f1c24383801e8657399c344400180020caa086d31b021a121c986465d8db21b7c00f45dd8bba01e22adc55b0ed1194e0f083528ca31fb431fc7f317b918b6009800701f518a607896828bc31e540d945d78e3e512a2eac71f103115f64a980f08adf198ca6844f588c213d2237c46f0a210c362be830c8a8b15142b745b18baa56322d3d1f12b4e484a2c8c27704fa0f9a2bec66b0ce21cac6ec45698ef2243c2b440178afa005a227c413089d005e00b85e08afb005c4044005802e00122b7c01711b515a600b88d88a8b005c402450f802e2002283c0170f1d13ee301877128f513de20b810709170384b4344718c1e1514a5344558c1626b2229c2fb2af111462ff8b56889f103c5d344378fe61fe46be43d98fe62f521e8c42727ed0d0e3f687f31b7d0c8e083832c8043028c0104299907220ec3fe887b05310a7e315871f014a4fe49e0881884d3522c9fd412180ba04820c5c1d52b42258a0bfc85d10e60c8c137408b85ca01de1d39436806f1b2c03b401d8f0a3e8200bc017003a069c00e87ed0ad2199401b89130596022c2068431053e062c4f84037803a1fcc33286670cca00743f985b9003a14f401b817f002e00742ff82690c8a1e2447283d9039100de01b817f002e00742ff8a59131a0a7c1e883430c8a28b4472945507b322dc32943d194b216e400e429f8a7a007201bc6670c7210cc9b381930146040401b4269802e00742ff845508a215bcabb417f8c3a0072045c9130876263203bd3af27da016c0cb401d81162b0c045801d02fd00de311845508a2114cac593ff0f121c5c3a2859a803b022c561808b003a10cc31c87e10fc61e243cd8717006e2ac200ec08b133e022c03b8a610826005c0cd860b0f86055c22a84530c56222444385d7111e20e49fc89ff0862040420980170336022c1658ab1021e28e43ce8331003a287c40389c880ef005c30587c302ae022c22a845108a6244c5588077133e189c444888b110e20ac407883904d20f1468f93f900f628e44ff8f750f3a0e84a2a94572712179438b89e50a4a24842988a930a1e510c28942698332005a07ec71f0836589a03bc08b12262ac49ff958b0e2e1e2401bc0170c161f0c0ab845508a2114c311888b006e203c0808e530a5d00de00b860b0f86055c22a845108a603f200bc08b00ee00dc5518269156216d400b426980ee022c561817f011601dc56189130c7d05fe3f38ac882a7102404a817e806f01dc0458ac3006e25b430a94dd0c7d00de03b808b158625b400b845102a600dc1348ac929e2267c0ac862b00f61f0c045807712da113c22a8453012e025454985a7086d00de0ba8037022e016c14f8133026e416214fd1850292411a134c08b00ee19d20a9c08b00ee25b430a8153273a29820bdc1b5031d054e03b808b0fea2b0a03bc6510fda005c3f98077159e2aa42d8815280ef1fcc00b8077159e16e40a9c7f90ccd01de3f98077002d03be23685470bd6143a03bc61500ee03bc9ce865c81df01ec4d281590c3e1f14227845508a6025c54c85fb02a501de03b85b9156d01de03b85c3150103ae219829e80ef18dc45285550c2a057c03b936502f615f40bc878107920f4423886b5032601cc02a40778c6e155407580ef04d201dc02a801b09161642134c6370aaa18540af819126ce1b4402a83d92969005e00b87ed0cd9054e44488ab11c1005e04581530cda005c558808b1586141c530866f13ca09a44cf863703d6109405181930226022c1338aa3084a3bc42288453019e08944ff8adf0c521c8406b852f09ee19ca134c7c50116113c22a845302b218b49cf8a930b4e1c0c44488ab09f601ec9ce8adf0c2a035c134466f8116141c53087c5013e27644cf81590c5a55bc04a957b04d1141e045866e84d3022c227845508a62a8c28382688ceb1f9c56144379112279445584368ce7113c22a86030ad919be3f58ac28ca71c5c329466d802e022c2b486650cce1fcc558891314c1199e55b891314cd19963fa808b0ff22b0a2b4c569159d03a62ae811301d253622b4c08b0ad1054e045896d02a6005c4b28851122625d2329c45108a614f429246518fe625ca2d3c08b0bfa181c54945078116141c5518601152515ae26686ce8a0f17e42fd8a88899b02b4054801a8687) (q (ReplayFast.packedGroup 6 0x3ca090c22d0bf6044c419861b0b720b940d38121089a194a172c7f3167d0486095822d0c7603fcac58789022620cc2dc861b1d4217ec2a087f30c8a2cfc69e88e511ce03cc0858877119620b46848e9d024235dc6668785109222f436642ab91963a72116c12b022608b4a2289d909e60d0c14483ab07421fb43f986d9195234c46ae84690e02042c13a863e845b04ac11681a70fda1fcc39094f11d420d244ec82aa845b04ac2fd8113045a15043f989d905ca186c2dc864511ce20b475085fb06920a24a7883370557028c1558b1c85cb32845ab8349026a33c2116c12b02260d0c30d85b90a6a1fb43f9872101e60a24698412b82560b942fd8113045a20cc2b5861b0b7204240d085410fe6191419688e50836105c45b88cb199a34f43ce94550e2e1c8c39284d90702149429084811aee359c47481252a121972116c113084e100c11681a1088e11141ec83ab074e0e843f98b73173a2eacaa782ed021620245c18275172108b6089822d07b21fcc3cf871110124e4408f8bab0216462a116c5fb022615043f9822d0b720424196841b082e4e442348cc28f3f109caa7422d8fe6100c21389172a9e0bb4ad695d50e2232846788eb3188e3554380822c88d3100cae0444d90a22482095c2e50bf6044c3cf812b106616e430d856b08d215043f98645167e113463f446982260b943cf812b106616e43e585fb0c4204242a087f3065a2cfc20d841701e6333469e8d0908d23dd2419c7f31af91e7e3f988da825757243888113025616e430d85fb0f3e21443f988328f3f04ac29a879e91af5154019881b06611e7e08485b90c36109c2fd8645065a239c20d8417105a1fcc3cf8921066e317417680608f3f2c3459987010f3a51548748717070104ae213879f11ae1fcc5ab812b1941235e1ec879f0bf60bcca048061120a508c46b49058c424fec44448d78fe6235a15fc0df057d0b960898651068616e408482e50a6a18ec07f81a10bf60cb4206841b083e18fc176891691fb0ffcaea42e582260d0cb3a8651021216e40d0863b01fe17ec29a8645065a239c20f882d0e4224843f687f305c923e617d81d091ef109c3ce95d507424db2474c1b70f690e060ac861b0bf6136429a8645065a23941df88b7070115660858109173d09d612682fb07e606f40e882d12aa221e208bc09b04ea02a408b85df009e0f2c0478225036a1562471c1e123b908461c8821091c306f41cb914e906720cc5c148dd8ee2523a46dc1a703422ba2172c5b90bf62f745af81090a6a068419680f30836107c20b82e51ab9008e20480950045048621981610f96095c72d82e701624dd40cb81210585199605182ac8ca71fcc63f40d581aa0892011d47929e20dac011817683a31054329411b838e1f2c2028d4704b210b418281611cd6074c0e8811b036a3764332819691b3515c45348d796ae26b469448bd85e20ea40ae46538722194a138c2df04e10d062128095114e2b7c2ec8ef127a6064a0aec1c70d9605741a042e59a6233e41728ca891131fcc6aa4381870214923cfc1a703422b92217c0b11f2e10ba1c0c58f1111044e3fc8113070222f4b29879e919b06f416f86ff24b922f61c0891306731fb419c48af837a09ba451c43b01fd0e061c08637019e044a450c461263d227e16f81bd24b91ad63f686b4913b102404a82e7270a1c2c44dc40904ae0254145489984ae117244ac0ab015e006a31ec3a305d607bc9aa461f88c2581a000c63d000211721c0c3810226594c24643818226108c176891702261fcc48983810fda2f721c0c91307020f763f68b5e87030bb40d086210846018448987ed1a6215042d0838110561c1c9b093fb1aba1e841d08f45272e4e24ad086d919520ede16f95908737068431083dc866f26b44908c6885cb0e6c1724113876e244c08942ab96662c342a084150c3a136438f87c084cf105413341138fda044c19c426783c20aaa089c11310c107e616a824d0836136438f95a482270edc30f840303f2225421286371de2064c13381130c82276419b8289044a1c4456f93d909dd22560fc81a10ca1187e0fc83b7111607ac05181a713b2187c390c7f316bd187e30f86432b5a1c82445c1a1034e1fb4575488382ae1a42390c41d0fd22bf4586824d05a213643908c84910306f441141f9876e244c0fc88618fda18fe3f98cf883f31fb41db81f912260ce63f98dac83f31fb41db8913053e18fc21286372cc2276477895ad0e5a1c440fc86d90fe632a46ae87010e3e0ce2139c921010209ca427c3d52b5a213a428c5352d290f762df83dc909f100c04a845d1bce2b7a348c24d0d2121261c882a49067248457448298d0a12b4024481b8d923942153d117054e48f2008c0110179202637e870117050e9637e870118e50db617a83a4866f111c05c81ea81df184c077414588620db2091c12302890c861fa832080030cdc0004667880a199a1bcc2d506f103fe24680fe87a30ffc1e847cf88521f3a172c2e5286d20161c38848852b1bac14a48018722220a353c60d0d4d02760cc809c8bbb0664b4244658c5a4ed42d743b78a7a1fe43fb87f9091a177407486350f3615ac1db87f088c711942318544873b0bc41ce81c727b607cc3bc45698eba15a23fbc7f319991fc63f98d6e8ce7024404386728fd7038468245dd835203a40d0856b8fe6) (ReplayFast.packedGroup 6 0x2f240cf8d6c876b0d7c23282f112c20b9c485921513423b141da867a8fcb4c24856821725410d7e23282f1075a10b43ce899d06be4404204956f114e05dc2ec862d125a1f921afc46505e20eb44ce82e706be0ed63ce945528ae24b41da8013000e25cc07a89a51352037c3a39142935745048948137204d267623282f1075a1e744ce846505e20d7c4d083ad05ce233c13e8277135526be665829f176d26ae0dd879d085a25843e58f7528ae17a41da83e712e60be44d2860927e626a637e8d2c934f433c99f84a9218126966d587f51ad9268e2e085bb1b5d268662586fd186d267e01f847886bf119417883ad0f3a10b448587cb0d9a26747059061247e085c11191fb23d60d7c2c8499d91b244024cdc4d50e7b1cf4a4d4725a42a258c9334465a856242c392846505d625b44b0c98512c23082392c46528560bac4858725075925c66c0819f17b123a683b814924fd1c963ce843105d60b2c3ef945705761c8c39288e9133625c40be8179079618b4a2483829337418491f91fb042e1b324b1c9630ebe067ca6f8c7c8ebf1d7c5c0446588ca242ca1587878f0e2666460896da15a48540a49302918325b44608d06930f258c0a38395130e4342342d4a30d091e1e3ce87bc8d0b38dc3c3446585ee242c119823908ca02e410183a30d09265e86f814926991a16a15854d0932264c165879b0c6a0f24342910102ee1a240be4685a23648fc8f5906121f247ec342955893272f4c08f919f232e41348ea846b0d0b1a14ac0473d8a76265a232c2f7074650ac48582cf0e7a1c5ca51899329362654165879b0c6a0f244cc9101017e05f40bb95870bb618542324999931e14cc4cbd0d1268e13049a0499597a6047c8e591d5097e41324c9c3a30e7a382c3768bd3023e472c3a991d48ddb1f2c3cd86350dda1ed426a86a10d8e007c3c386f10ae11cf62de8bd3023e472c8ea873d23b526466338cb5069a2e6a4c7cc9117920d34670498d80125aea4c3cd6d0a7e3592485c7110d9e261c4c582e712160eb2095cd9b190e344c6a18cd71aca1f0c095498b85e21c424c3c71105ce0bc414086cf0d9a26144c386930e161baca2a85bd03f62f4c08f919b2326082482249898a6e35b24c3c71105ce0bc43678987121607ea4c3c71105e21b341408f14930b0e5c1cc8d069307441ca2949819702029462d497d8f862012060d15f018244bc09b902c92f73ed46b24979816a53c245ec8bd19960b646104977882e17724bac00701e925ce5a78b1b053e2b9a4b8c349220125b61c7839519fd1afe92686be92d7197c9c58e1692cb15ccaa045a38b463a724b1cd07033e2e6a4b0c395180d257e0528bfa92bb1074b1e495b8722211a4abd44f0179255658d8199171d254e5cd8199164d25461fc962e929b0fe438080810baa4ea4b0e417b885605ea088c1150222083a497d1ed295647a2461d2b92b2e494a03bc2ed00ed23061c58d3a90db17142ca479389be252a3afc1bd16e115162a28b9a8a2b15cc58185148ea314ec3c9468d814a1c7cab295ed289515164218cb48a5f16d4423452b8a7e1d421edc3db0612192212ad5b701ce3ff20f2c1bd182d032626c87c50c12055c073855110a2221c41588c3125e22e4a6b87db0a5614bc27685890ad900c616c871f0a6e136437e86070f860564315841b1032321445c88c10766094c12a88ad1246221c420886d03ba581c7b1818d055a00c4346875f0192078c0f28544928b4f04ab2493f98ce07e465a493d8c56243e05285d492175214a2a490985f23fe245ec2e305b62fea449cc7d01022cf2441c80d0b312146311964e8a6b19a429a44f58c02136429984f488b3188c26c853308b107e629b862b03f10b1e163848e8b47234c435412b88220e1c17d85a3025518fe30487010c7d1fc617393848f831f043a194148f83482c3aa92408e271824b2346bfaac60a4a163c6bf058d1adeb18815b0d6d0b1e36393bb058d135e26b86c1099d194ead694928c7f248404088311162077229ad3ff0876184431f45218f36131222dc211055604843cf87c10ca6116c1e8852088b71e7c279871311de20ec43d8107084e0bec3cf891708d20bd422d81d10a691f06090879f27220842389c7f3179518fe31c84330f961c4a108c1210422069c31f4211824208443cfc7f90fe10cde2dc833685af0e3c16b889310911c86aed8266844b2d4437f8b04842308441448211055651e408084270c724d9c4ec93ff00ea1c5cac580cf02c2573c3e5812102260dcc1f383e91d4256b411285b90e4233f46088b2f0bf70e5c15f42259b4e2d346478cdf1a32352461a87c31105084615584270242044c22685fb074e018417a82ed11ae3acc08f82250ca61fcc61c821119c51c8631f85210cb70e2c15f46538fe635322fdc113024211342fd863f8fe62d422fdc5210a8316e430d83368a6b1fcc61c45218fe6347215fc2bf135911363f98da680331f2c2198639004651e477894f100320dac33f807527fd08960858109174503b6a3c809b29e2044411280ed09990e0624184850a890ce63ce8dd900661b241828161085a1f2c32d42d38a7a0cb2155c121067108b6155882a82431fe4090412b87da10441694121824208b409581130c7603fc41993ff1d42186c38b853d0fe634f4a7880a30162008c6668c7f082a13643e043378a7a)))) (q (q (ReplayFast.packedGroup 6 0x4666e280ff059e046417882eb025651e49ff958b1d42040438b87891bf21fd46528cf51ab2093445f887d10d24d7a095c11905d60bc407f8003059e1fd46528bd919ea104c0958d59074610b47ba879d28aa186438b834d014a066c2eb8b5b10d60f0c41f83cb2a0104ae209884303362d6c1e183c905961a346dd411981fe0b3c08c812b28f24ffcac58ea102021c5c3c487f5194a356417388bf19ea39d443e88690cca53c2095c1190d9a0e4c1f58003059e1fd46528bd905ce104c67a8e3b0336027c5ad411981fe098c17b834901fe098c17b96530d9a1fd45ec8dbb082625c4b399363100d045e0cf816c822b1dc471540d1890249e202bc51127be11cc32b4009801241ec944821724a1000e001805701a20bd475d8c4a81a3000c07f4057800603fc17982ed0e2250ac39693ad00ae4a2c7ec81bd1e45015e10195972b264d5c87282172561005686490e1093e42f2001c003042a005402b82f505e20bac4c580d128563a8446090ad25fe23047c486e32606052425e812a81a3000c02b82f505e2262c1758015042a25e4a3c80d1123a07cca1f8dd9123a05843e5872b0de60dc420581170d0a1eea086d0ad242a04ec8b440d1a856080c31c82450ae603444608119022a12bca7984d1293604342998989072a346a068d0ad2612440c97f92a125e21a0c276807080af0054001821512f251e406882f306921c44a1594f1028a015cacb94951e3d0516a15871117d630dc29b910b0102511457d405781aa015c728865f03ad034600180d128f2051410982e70c7210cc7708e510d9a562c0018015042a51e421981610f960dcc2c882339e3e1d343454213886605843e5828504f61a4c1f3870b06e61bac6ec40d18006051417386cd002a51e40688115042650fc4968dd88427000ca3c8015028a1b3406881150232258410a843302c21f2c78a90010b220dcc6ec94f306361344a4d40d185ce51e421981610f96247478a859101a20dcc18640158006005417982f11d420eb200ac01500060854a3c81fb028a08fc1094215817253c2109d58b28564fb44cd41fba8f210cc0b087cb087e53c4ac593ff02eb01d4a8b4145800600e631c80cf05ed00560019479086605843e5898b0e220a1413d82f307ce0d841d640098012082c111908e80134abc10490e28007000c17982ed05ea005400182f305ea00e4acb80090e2250ac1768f1f0d8607ec72888f681ab1f9406a82150456422a06ad2ab0426437a02bc05701aa087c11090de81ab42b411193088073002400182f328561c4417a82ed002a00e402b81d703aa566c32f8661000e1cac0fe81c927ea1f942ec94dd0f3a19ec1cb895280af499c942822b20ed002600182f328561c4417a82ed00720024acb803d91d247aa004c00305e60bb417a8015087e50ac3888008807300540d58039037a1d7c6528c9118b6260401840399a3624fc5cd40099c16109c3e58039007a25bc0eb81d50cbe1984004872b04c20d8c0e4403d8f96530402881c90de650ca01cce0b0f963acc4b3965703ae075433186610012002c264401597d630dc5b881f917f5000e00180bb002a0bc44c5942b007208fc11a86e313321e741bf949b2a7e015c4c390612466129c9164039802a0bc4a15898b000600f411c8039133259543ce87b6807b0054178942b13161e1c00a898b05e250ac1758203000602ec11983a3007a16f4a158e0b29461bb439e403d932a264a00ac00312c20054323803d05ce1c44a1586cd0e4a50ac38883ad0f661ec47ba94550f52515c2f186bd0e460c2c32e801f29361a5c034857b1346435a01ec003002a191c4b080bb0f960bdc36680950506024413c803d27c21b0c009805d03f603d428e80510bd23dd201ed10707be14dc4d2401592c2000c3e5801505ce1c44a15944f1c161b3401e896d075a0b9c05a87cb05660aec0fb8145059a178c205817501a900f646789632cad005617b8095050609e413f91070d9a233c00a898300a20eb200acef71bc2088c76b400386be242c0018971133a1bf400a82e705d6565c4b188e8802b000c4ce89710dfa44041af890b002a00f437183b10a7e15344c392fe807b1b3417b84092ade05dc01e862d27c23c7a00ac23f0f620bdc46c83ac80070d7c48582cf00060bc4175823f046a1b8ca1580150f3a0dfc2a6949b2a7e015c2ba87171322263c1ca89ae80af42b497f84a725f50056a1588c12429000e485896100060054173942b24290056001835f12160bdc02b93e10d86394400381fb002a155c3ce837d07962d8a02bc2f700060d7c4858057085a1e74a66837b06fe0f2c14985570f52146a02bc00312c20d7c369890b059e015c90a85a70dfa39d202bcdab1a362f246b68ce11a96041c4be400386be242c1d687b30f6210b47ba94550f52515c2f186bd00ae0bdc395800304b64f849f383b50026001c4b980f5070626ac4d280df1351015e1d6835f0f661ec47ba85e306165154a2b87a912161c8c0d9865d0d2e1534a4d857b134613bc4d240038d7a0eb44b082f70e56198412d86e5076a25cc4d2805712fe15ec07c83830dfa000ca548bd8800718244d486fd057e000c6da4383a47641840a1914480af02fc3ff84cf20020a4c1e58383008b015c9eb8044876b10240a9954505250d7e23282f112c2242c1af83b512e2267437e896c933b) (ReplayFast.packedGroup 6 0x377200cc3d10c7210cc3e5863b01d200641088833004e184c08c93ff2b16507c4a5402785ca597c31d81191cc2009a074c3d101d1009e30d82e50fe634f46bb810b045a009a119c51f0961084e3f98c4682d3118427a81690ad9083e144848c81db048468e401981da00620fdc547015a1334107846e83df244400e8675299652620dac5c30b7216fc6cf8dbf003a36e20bfc159020e0a640c2829d0536588a0bad5352725045e2098116828b07bc1d1879d0f4a15940d986e1048d046675080fe822b05843e5843327fe562ca78817528f1044617d84152906145a068c41b2bc902c61f182c48127100ca9d408d833e10f202bd44f0a29000e0588fd900ae0bb405893ad05ea000c9cf82f3059e3b4c791808d014602e405a809316b637040ab841d0425024e02b82f30162000c17682f51e46023405a80b907e63b4c3f386ff189a06f449a823910ba14ec49495e7022a04ac6db408d80ae023421293670bca1764a6d81eb05e6000c17682f501624eb439680930a8e02ecaf390410a2a04443f38c4b01a236ea088cc4d1b7a03460de80d08127015c04694db05da02c4001939f05ea3b4c0498b5b189637040ab94a5017e04446ac409380ae0bb405882cf00064e7c17a808d1da609341f994db275a1f0c3f38c4d16ba055c05f95d7012602240da8d5a8163015c04682f505da0bcc001821529e24ffc0fd892502da25940588233180d02c6001808d042a015c17982ed27fe05b44bc958b2d8a137c28985f703f60bd44b294f1124a028c9cf82cf02fe08cc6258beb27fe1c5c37f8f1f15f6055c7508119082a305a046c05705ea0bb4001939f05e60b3c04680a3017202d40a28fd9275a530c7698f170162084e79183f5049a175c43288590426312c0de82390e9a09ba109c60b0231051602b82ed00064e7c179814518ce254c2a24145811a02d405c80a30006015c9cf94c305ea0bb417982cf02fe02c40a28b812766084a0a2c3f5049a09146258bd9037a106c0a2823910ca1d34aa8424587ea182c1228b7108361c7c08c42458f8609340de82390e820464aeb841b175251547ba816d1cd905fe05a80b900ae0bd41768003273e0bcc1678cf518b62fec58d83f7037a1bfc11c853b19ae04ac6748771022a039c493817f125108e68388b030d5d023602b82f505da000c9cf82f3059e02347ec93ad0e5a530c76980b107ea3b4c78b8239194a312c5ec8dc1294a09340de80a50f8a24ac6ac958d223e1e2421083a105f2564c1bd42399e2e182c3f38ca717b6029408c408d80ae0bb417982cf011a319c65a8b9b083602943158145122621ac693883f0d1a063467f810111ed02360018057273e0bd417682f3059e02342a380bb047202c4a61871f048a312c5b88beb12be182c13042458e3e02c41fa8531298609c44c08c870daa142c12242718e3e06f41388bd917861bfc49a86d5120e1d6a138c24d0e3e106c052862b1086051464283b110d6171c2e988b30232575c3a88f691ab108e62988cf518b62fec5c78b1b19ae0fdc30586ff037a1b544898cef090208e438b875b1202216413783bb0bb908e60e493f50b3e159c2ec85e50a2a49da046c05705ea000c9cf82f3059e023405883f5047232946258bd9049a06f420d814510ca216413786f70e9a25948384239859e015c1798003273e0bd404680b10c16530c176871f04722dc45f5895f04c3106c08c4239811a1c7c167805705e6000c9cf82f50162182c3e183f505da530c11c8b810ebe1bfc12689352bae217c42e80bf17522044494807b289e51541d087d502e605b418c926684731c7c305805705e60b3c20d80a50232084e489809d193d05b6a42865f2725046637f824d289605b443240b196b62c2c5738afb07ee58aa046c05705ea0bb4001939f05e633d462d8bfb16360fdc37f860b017e01ec4aa821280eb0ee49f940578232000c0468075013e2cf41788c2105ce332c04c8d071b0203fcac59479042a3a843c487990f2a040469d8ff1054a121c17d887900ae21c449c8d7480eb0234001816101fe228c9ff958b0f9610cc31c94791d421e641b994f1016201d41f3840b0c2e1e4c395408d82322edc001808d05ce0bc466586cd013e08e42a380b91aca1c7c05286d5220e091688e91191fda52aa11cc08d0006027c88381191b020234001809f167a182c5db82e71996106c07f8d070472028c22a85dd105635ec9b087a90eee061211cc099017d07ce17d81e11a3e043c7d4408d81fe04645db8d071b02000c63e86ff03e60bacb2986cd1af606f411c80970666035cacd82450a8e02e46b2808d0902096c6ba85df021201a481f805f20dd096e1fb87710c0604542a885b32c29091608c8d0718fa0bac36681bd01fe02fc83882bd0ea61d04b419455250e3fc43d892688473000c08c8d0703e62edc88381191b022cf4305840b18fa1bfc17586cd0572341c07f96531af60fdc001821300f608e405f85471aca261408480df00d2209211cd6531af610c43e582bd056a5a0ca2a83e70f123fc44848d3a842709c472a817083e731f407f8bb7059e0bdc66581f307860f2c1e482cb1af6189c20d8145014a1a344358d3b107e1e741d1950083e72edc20d824d1b021bfc0ac8b3d0c1605b4432814482db0fdc3e18923062504ae236812b27f9051605285d68257137c2888fad01dd)) (q (ReplayFast.packedGroup 6 0x6a407781f304c200640e68b93164206862dc81a10836042414941cd83e6098420a85870032047c0d4811901de03a42ff81a70b720844085833306720cb441c8531105a07342e782f527ba0fa4787817100f61fcc2a18d23025634520e6c261084e3acc0e6803686671fcc5ce41f381de0ccc0f983df0fe6330a1efc7f3163a236c1eec5ff07bd07ce1998119084e03bcad68eb303e61fcc5998451175507ce2c3811f0fe6236c0f985ff07ba02745b943dd83c2042c8bf43338232109c3e581a901de161c4ec86392b164ffc48e94f128f23774ad687890e2e028c080836b0de207544a585f706661fcc58e846f17f90cce2fb87f3066630642378b3286671fcc2fb841507ba162c57e833311c50f7617d86410c86069c30d8afd07ba0742237c5b9034e17ea232c2d108c907ce57e8ae903e62cca232c1bd049a1f0c20a82fb0712208c3e8888487bf16e41ef446385f2116e73780d08307243c9e080d080ff154426c8157030620642428483117220b446280cb110e05cc2b687c70f9201fc231411981de0b940d487f90fe6069c2dc85ff0c76333410783df013a34f408c823083e70e240f943bf8ff20efa172c7f905c911462ff809c84ab0bec1c4825483e7106c0f9418f881a1faa02dc4912082016c0c7440d81be039459c440b910622ea1efc10b0cb50f7643e887f101e234c79d4333961a2ca40de8afc857b124415ac05b017903be31d83df012e4e7c07f85b9056a0ef4118810903421fe407783dc856b0f7c9cf863b01fe0ad40d4858706660af41184333a8f23a84199836b28810f7e15583d7056a06a4a3987f302422f2c0d0845a87af04843cf43bf8fe634f216ec61b0a721204436832c856b1fe41df82dd08d215ac3c885b9024204240d0879f012e0f741eb82b508da137c0db85ea87bb15ac29e87f30c36161c6b3848107ba171c2e2859511a2235440788410a4a39f4a7c43dd8c360cb4322841711ca34f445b88cb28aa165438b83db8ba214921ebc23304fd0f3e26c88511156187a1dfc46909190b7631d834908d203fa14ac46d052a3792081c547020503be2a3846d01de0ad428884d70efa0b721dac94506f50e760cc84f687271804295437f8b6e26aa1bed5670d7d0dee3118750811b104c04643738c561ca20a2c2eb02890dc63028f0a86c7170c4d1435f8c062372166c413059909160488244869b0b9c44d4339834223ba197c2e711310c8e1308cb483530c3c0d4401d861e0072090c4e702410c7e3e7839c8637176434443198d1e0cba0f4c48103d10c4e3f98d1485a70fcc0de82d2861b1bfc6d642d387120c7a166c41f0836333a13cd5b71caa254212ec2d501f905be1f186f482730b5434640af881e2eaa044c78f192900ce7de8032800310a4173825702be000203bc077061e09e4044845b00361232044c077061e56fc13c401b8f9610c472d840505ce026400d83cf0cd9006e202825705ce0264044824505220a2c057801a80ef116c09c830f04f201dc0b7825d091a2294b2982bd8fe61fe441982331aed097603b8407061e587c13c416fa73e08c203bc139061e09e412e8077091a594c3fc87f305ca31fc33888330a7a10c471286210b7204241198d770c8a0cb43c288e7082e20b469e816f073e1e74a2a80d70f6e3ec40d9425d84620f4432840ab8f3a1f3a044c25d015613840448078856b151c9fe40af815e0f6a159cb571a3e2cca0add3590e4d04e6187827900ee0d242464083ac621adc0ad808302710a96253933083b358340ec416f87f217fc0b7429d80ba090a14dcea705361ce439f934c85374d443a5934e85331fcc57e424585ce095c2028fc4804f017c01341a9803206a413c41ef837205da0d4c1a9034209140f783d1034e1fa4575424583520f449cf82aa835306a40d0863b048a04845d8427387f209ca13cc01904f2098400e83d108b619449cf81130212106c2dc82938bfe0b4a142c3a926a909e600e8261003209e2141c6e3049109e6118841b0ff208c408485b904f219c416942798462229413c427f8fe635da13cd5ff05a508c63fc856a836b109c030419d8fe62d5a00ec19d003a1fcc3f683d11b7d044e3f983dc803b09e40d0819d04f20984089939f122600743f987ed03690076310823127f200749b0870711ca14e432285fd0bfe0f72118c6212b8a08c49fc427b90862c3213cc19d0032244c32841ef834e2ba20cec0190ff220cc08987f30ff212343e5879b0c6a1ea416585bd0ad634f41eb840d03de35dcaff8897167e067429e832284e317f42284031814a00c20aec76b02b9098613882608467154408485bf0bf2068431081590a7a191419688e511ce0efc9b088cb110e08cc4e9427184e20f4443042718ff21fda002c0051039091644b910680331fe400c824504c31fcc65b424585121fda11cc2d50bad00de3f98c08803300dc11c801909e6084200cc037047218e49cf9479020210cc778801902c23dd4489950b2b5a4fd46ee89d9022a034c1f496650c2603a43f98d011a4657e460481a712b508e600c822d8ff2083e3f98d08806f00dc00c872d2b5a0aac9cf87ed1656302c0d3853d0e3e48d42a38d1700d2418a01bc0190ff200da074c7f3165100de3f68d0a804f00dca798dd88033083c3fc8019080a51e4a7880a9086618e4778816108760ce41b586871cd6) (q (ReplayFast.packedGroup 6 0x64709459580322afa2c9c01918b5164600c8b8e8b17006467a457d803236aa2bdc01916b515d600c87fa8adb0064660456b80322cc22b2c01919fd155e00c8d428a9b006469d4545803235622a1c0191ab5150600c8d8e8a7b00645e64539803235d2299c0191b6914ae00c8d948a3f00646bd451d803236ea28bc0191b79145600c8ae68a2700645d4451180322e6a285c019176d13de00c8a5c89eb00646c044f3803235b2277c0191ac9138600c8c6689bf006468d44d780323482268c0191a4d133e00c8d06899b006469644c9803234ba258c01918e1126600c8ca4892300645c0448d803231f2242c019180d120e00c8bfa88e700645f5446f80322dc2229c019182d114600c8c20889b0064625443980322c2a21bc019167910be00c8b5c882700645a343df803225a21eec019164d0f6e00c8c4c87b3006457d43d7803230b21e7c01916350f0e00c8cca877f00645ec43b78032366a1d7c0191b050e6e00c8bda872700646e04389803233da1c3c019194d0d0e00c8d888673006468943338032335a189c019190d09ae0d281990a6e2ec20fec169033e069457441cd84ae50449c241698666359c0fe8d7d0b7600641998d670a7605a45dc81fd1afa12046c0810904d61524150922903322cfcafa8711039a4cca150d041091e1b3c36386c1239e474439991cc84d74cac82091c683d3188c3ed89311266203440783db0b2505a600c8d810c6619346b7826b1aee18040fe8d7d0aa20ccc0f484d92b6633343118d670e3e116445c88ad02d20e4c59f95f5039909ae00c89e11b0107f600c8d810c5e192c1358d770666359c2e081fd0625060e315818284d700647528d8080ff1c7c31186050aa214dc26c85d5101e0a84135807e866f0f8c164433380321c3c6c041fd80323604307860d2ac6126423a84772ace4fac926865f000e0ccc0fe828e866700646c08611167e183c6b78c7f039a020488641fd85ce0bc40fe927d18450c4e00c8d810c1a35dc3078d6f08c20c4c19992c105e242dc0348c2286671d543a78743263a4c7c990832d8d264f520b4c15709b222b4462888702d23bca189c1cd0e224c7a172c7e717710b763f38d7c85a30fbc9c1894e8567078494b42af85320aae218958885331784b2042938792545213fc6230aa216cc3b141a9821e4d8443b81a884f71fd46c542718fea2f3a130ccdb053e363212accb1195a32bc0ab8609079d08ce3f78aea8463183c21c40ef849a03ba116d2db259212dc8504213803231f4a6f8d06842300646838d811a760fdc17d8678841f00243e8896e83ef1fbc69841f38fce342a0f4cd670b6635da0f2c7970615073663f87011add06a6ab28f7906a5069e00c8dc883431bfc37e8c8c833b05641fb87c305f63d4cab24121803204820bcc7e7199d05be37f86fd18ed04aeb198bdc82430794638404f88121fc2006c79b0c6a057c3e585551222169426f84e10cea003402786c72b6a543208cc547025502be20980ae80af0e1c02b41138e4604942be87b880ef1c8403b40f38f7a1efc35180f081df16c415740778712114a02bc3eb1f71014ea27959b02f100763c8816f0c51006607795ad01de01dc22480ef00ae014c00c82ed003a046203bc0ef00ae014c1d3811880af014c07786d900ae4e7c08985a110564d8443b81210d6a014c07780772cc219441d08057273e03cc22482ed27f22182090c07700a603bc19c86510996109431b88611d2a23e2079c1a7022501de02980190685015e155805381de04849cf8913003206740d380770352168406f882b26c207340d0805301e60bb4076861d07b24fec44483a11eea0d940a285d90bca146c38a821300ae23820e6c01901de244c090939f033a069c03b81a90b4220ac9b089d9281224141ec4053803203bc48980532b5a084a029c01901de244c090939f033a16844158863034e09c4213839705a2014c0de888927e60e84a2a879d0e2e25220d4c7f31a51048607789130032048422641a18fe63282079c7f319e103be00c863b01fe10dcb2980ef003a08b2077c7f90c76006421b88a30462188407f82cb07921ea41df879b0c6a0f5c01b93fb073620e413f882d10a619d42d093b52a1a0b92074c3f3037a095201bc3c3220d006601b801901d20bb42118061023206843f687f3003203a4076803701de186c08986510b72073407981090bfe35742a185fb0e0e18f436c41a1803203a4076803701de222a076c42305da56b4ae08449079a0e8421740e9891a00de0748019086203bc30d85870fe60684176834900c206a459480ed173a236c2dc81090bfe184c29e832d0c8a0ebc20b88e71a0220b41d094551eea1e74a0481450cb20d940b8812502ea1794634803700ae07dc2bb944900f6314418982df03d106a60d0801908620bb4030834901d21fcc5ce82331a4506863fc80e901de0b9410781a700ed03a62a0801901de1fcc172834905da0c3c46d8ae9042208cc5aa861301d20e847ba9409028a1794586829900ae0eda074c109042216e430d858716660acc35d841704d220ec06b8789101a072416e812518a22d2200cc019035203a408cc7f30fda34c2074c0ef003215040894019803203bc750811904c206a407481a10665046600c811901de186c19b8ea128121fcc46d8b1d04f62ba209cc417027107360d383dc8033) (ReplayFast.packedGroup 6 0x7a63e287e7093213342a2858b0a760bec20c82d501dd016e07f826d00061124212807f00b60c341d081e8861b276428b848101da17443968389070e0b5496841e98fce151428e853b0e36106424085bb0f1a07a213fc1410ca509e627a82db0b1509b614480fe84ab0e1c3f38498848313d40d2857a83630b5417083c2802b00540d884ad09424c9a0d8d33b09724c520bcc1792aae42620bcc1b1096e12ac95f40c9a922032496584c12599032625584ad25a901fe064807f0c1e05e42a494a680ff032401382551abe0324013825502f2290ca3c810129e2028c02c8633048256c421d8b351ac201fc6b14255819201640bc9479020253c40518633048256c421d87a70fea29f45a48d911b2e362c03fc0e10b6a01fa0bcc1790fde0816b2481798192009cb2c4115ab6203e2067c623103103261db95e70fea18e42778055019e276414495ad1d42104c199831306720f5c2ab815707f2119204dc7ef1b1901b6870813b22ed01369218043a6a2052487240278e1e009cb4c89d90086215432780b92b85010e01389e110aa02a4102805501f201349f5864f016e02e40219597047a1122026c02700aa10ec4f080f90e2256cc39688552cc202b402c806d08ea559caaa865f276e56b432780b905360d2c026809b17c617045f3409b85aa09b2036c711004e2154054820500aa03e403695ad0c9e1ef405b87b511e2010a036c02700aa03e4ad9843b0e5a215438293ed0c9e02e40418579067645943a79178804f1c1402c95b30c6601b427e87612b9237743d3816d0d8a50fc330870f051256b4ad881d70dca11d414481152b5a009c02a80f90136020c1a58c2917c62bcc61382791805026e02a8215087e3c5404d804d0b5a126c6148be315e6309c6368c2e80db1c3cad9872d10aa028c382810100aa109402c805b051227843d389d900da095438e8179019209fc6418535191909fe1bc88670fce20346d2827f1b1505e60dc837910ce1f9c4068b5504fe2d22064c41d0e3a189438880a302f20c3437e85ad0192326a186d33d0fce120464441798e0205e212ac71101121c7c99e825505aa4b9405c830d21ca4d2c0bc84a71b190c362408b4a84ab1204645417985aa020497280b5222101b603687e716b236a46958db318da328a036cdb116ae369c65082791a5101664f0805900aa56cc03687a713b204f40bc8b1719ba315c30583fd0a6e136404084f9116a20d40b980df051232c20bcc06d0fce01644ec87a700da0154ad9817905120954186843b163231646368cb2861b2c7c62f8c6d19710956672843b19bd05e603695b30f4e01644ec813d13be1f0c02a870f05122c44657853704a901b602c80552b6633ac58e860501c256cc02c8055163a1e9c4ec8ce318ba14dc26c83f901021c04ad7405980da0164ad989e119da1fbc664406d93c251e408094f1014601b402c95b319ce188c97a8cdd0a6e136418a830d0b76562c2938789081501b621d95b300da0d04667406d80b256cc3f78ea519d901660bc80592b661fbc3fa8cf880b301640bc95b328f20404387843b19aa17043348241197e2c641c783ef034a211a02cc55102f2125c21c85b500b21fbc2a595b319b61184036856080b305e43f781790aa2188c24b84390a6e17340ab81a5129e3bb402c45cdab6615860e18b1e892f355c0bc9479020253c405185350e1e56cc24b453584fe506c1bd44978fea336221cd5b308721e9c67244398fde05e21a0c7e702d105e6ad9816902f205a4ad987a7198e1bf42b093ff1bba1984375864f0a96331423a85c111410c56ad986330e1e56c4669430d8902339a120c7a70a6907d63158268837306e458787e7161906e60dc8b01122607d45844057820e067c02b8805111e1734ad141f5887218c40dc8b010c9a56c41e88b05161a2c1c3b38afe83731fd4586417d85da05f20c9c3d1000505f60be858b00060ffc22284270fce0e220bec3a7000505ee38b93ff0ba1056e3f38c5e8283197c24b413d8dfe1bf462a410d97ea152c24140c3a77e056a044c0890e020c32042c80916f61bfc5e54055810a090402a800328fd026e086808f20c204f481d408f8282051c8a240858806026c042808f02fa176479980b92bb9026e04d817b29b5026e04d8341273e09040bd8f3329e21764a6e80cd1ee6030c05d947e8187030c176872d0ba216c438881f482f7026c05a947e81371094201817702fa1764799819301520dac007408f8482100c04d808502ee05f42ec8f33015206e400180c4810b100c0478085062a05ea30cc2fb01be4f2a300c11f0b86441c8c4820b22fd17fe1e182b30a9917f62188257013e025420481cd1c2d17ae2bd83ef081e17ac72e83be8bf716c438892d286eb10141f3868106ea024423545f98fea14722fbc7f50af517ae1df84f5033615ea2f0c6cf292512561e181e10a9911ae1e58edc838b123c24a874480934fe41e1402b895600ac104846b0d1e27cc0248817102a4f2439781c511e6044448d45d7841247f42eb923c8bbf1d3492145d7829a04dc90b93e723190ebe1cc839707220ebc26488fd0a85122e31381090915006600c8e428bab00644bd45d180324eb22e7c0191179171e00c875e8007006400145c58032224a2e1c01917a516fe00c8ff08b730064a6145b1803250aa2d3c0191d09168600c8f2a8b3f))))) (q (q (q (ReplayFast.packedGroup 6 0xab406e80d903c6001200cc6cd059e00643fa83bf0b1615ec9fc839907de37c2043c10d0fea00de04383be80630054001840505e20b9c1798031006e026c086c05108a1026e0cf841880a313dc27a83c3062a142a018c031008f53c400a8003080a02b40b0843328f20b9c6ee950b060e39aa018c01505e603fa00ac2e705e657d400a804700a200c2023c04700a20052023c2e7002a011c04d815505e2193c2a483790c9e02ec2a5857900d2407482b905d09e212d483085e120bd026e02380150e2e57d417882e70c6212bc29095b1098a1c3c4ac811f0ace0dfc7629583119d011e00a95f505e20bcc02886ad008d014638f8058808f0bc417980470c1a580c36e404785e60bc436e80150e2e57d417882e705e60b3c31884af0a421192018c0310e3e2b5c0cf8b12806306640d2871f170d00563878047035e0bc404d801505ce38dc028863102aa56c4326864f2bea0bc417382f30a620854356826b021a067c0cc803116250436034810d08c21b5485c410d976606945714015808e026c0aa810d0a421c3c0d781e90029043604d82f1021a1c3c80284c4821b026c01a84c4814f38dc028c70f2955011e2f6809b0f96055417882e7008e488c90d8e37017215242a582152956415c88a921f00a2029c260921c814f043405340519dc6088c115821723c6483c02891f2808f193c17381151c6e026c17882f3017602e42a4854b042a011c0a1819104f6357a0c8c1150a92152c04d82150f960b9c71b82f1017602e4023814303220bcc08682230456085c10790ef1c4643c487a805184ee09f402895fc841f152c2a484e906960dcc1b68cc483230b9c71b82f1295602e405d901d2046029c278906105025b8c467810d821a0a7c5b44143897212d482e4047a956417c87b9119008e12dc91c4047a956417c0238263014e13c491f82812dc624bc46796b8822b026c31882f105ce48d405d80b90a92152c10a906321f6447408a84b92482159c3ee4115808e098c05384f124860a048f696b90412088c8fe89152481029e66880a51779026e0aa82f105ce0bcc39681150bca18bc31981430462083c11980a7246a152c0ca81010322026c12c40a782aa04542f282310466050c173872d0c5e18cc107906304c6029c8f682810bbd029e25980a70bae088c9204233822a18bc31981550bca08c4107814305ce1cb4119923509d613b4921828721f508ce08a862f0c6605542f28231041e050c2f485e705ce1cb405d90fb032a0534278811f06c2490c1b388ec841f57d4179826b041e08ca135c43f04d62b82118c549046108ce17995f505ce0cd411981a505e60b961728bba846708cc19ac19f03322cec58981092b5108ce1198adc84d706945d8420f84d614dc570819f166d050e173872d02aa083c911411582860454173872d02aa083e85e81492641050e2f682e70e5a04540a190d302924d0a0a1c11505ce1cb4afa82f105e602e42a58143032206be03f83b083230644a9f86dd00d2436424e90c8832306bc86c84b9269d050e0c886ad076201a4827813321b10456173872d029a0b9cafa8155041e193c396922320c60dbc91e8143228e0454464839f066a573433b436fa0c6152c91e84b700fd083e173872d032905560aa864e832b48f483181372319053691e9217029a418a0aac5490a964f340ca95f505e20b9c179836f06fe055401f88032b3a11e434b860d0c9618c43df87b52982083c46786dc86df15242a593cd01760654afa836f28c211dc23c860d0d42192c75285e3023e15fc3ab8667080a1db21b7c03f0a365174091836f1d4a11d49f59650832b18cc32780bb017215242a593e5032206549e683d5093610ac1be94611d4a0daa21cc8cf087249f224dc3c91cf1083e356820f03f9125e8c5906102524512232c49b08ca2bc45b38c1d183e125c0b44465871e119224dcaef1826306460a8b65092f2434245446588ca0fbc3fa8b73022e311a232caf915fa1194569443f833e10fa232c3f1022d10fe0cc8b36887304fc0a4902b2072082c814437f8b6e0dfc21c81290286461a21cd05d025a40f220ec50b08331fd41df440b96e61f9c5ba43e98fde1fd45ee43838c5e0dee2d285db2b710de638d871f19c906be25a84b721c100c620d82f3059e1c7c31584d9014a32140d7803102d10db613d87f5053e33621a5d617175d0d062cf83c30836142a18ac03109e50c4e2fc87f50a8a0e342f5430d8e361c7c66742599abe33140c18bae810f15f414f858a80f30964043807909c61d9216dc0df03325a1a136c7850d4d07ae30686310a421e6ca5386750d52152ca6541e9891e574c36384c481f715542ae80fa836306c424682db0b2503be27a827905c60514226405b80b610cc31c807f0fc6562c38b87891d4203bc2a281eb1146147408584810b7607a20f5d58b0f1210cc1a489d929e251e42c584990146040420a823910ce21ec4248821089a0db426640ef80b610ec3fa958b0f1218e421987e30e2e01fc077851f0baa1534085848103d3188c2cc88d1101e397c1bd40ef80b618e421987e32b161b1421d848f00fe0d244ec947902da0dac07583d12b5a000c2b384490f5e03244a08755132e0e0a02dc07f04da000c07f842513b2111c1f4805b099659840f585d1014607a41c984c9070e150c1c487c30a760bec16a85a101dd) (ReplayFast.packedGroup 6 0x2eba045c2450f9610c472d889504ae0014161801b080a01e40b1805d032e02340f88505039a01ec391889d03be1c5c045817302e21fd4285417389ea11341719653062505c62dc8e1d02e21fd427941718f8618ac37e853709b200940ee95470fea19b445596530a9a0be445b88770a3e105c292810f0b1e0d720b1c16306e9038e2fb8436802f0e5c0de820304c60c3c00b9107075a53ba00bc515049a0f3c211817d0ad6041c1e083bb04960e5c071886f002d038e9b0887701c6448200bc57b049a0f3c211817d0ad6041c127825107820eec125839707be06f410183f304c60c3c169831d002e21fc41f80e312ae3e5c8be813b207d038e051862b0319005e06d80e305f60e5c083891f06a61ae40f3801682c3171427941558ad607841e7414387e20fec246412182421592058c84f122d011e9ea8099270100c621881b30161006628f862309de1754ade4015802a00c400c8047218504b63a191d6818704b4ad980d30e1e030c3278549028651741bf414388f211dc35086a681870bb422483ab0846111c1e695bf01a6050c30785490c9a1dbca5381410186385a0a1c2ed08920eac0968423088e0f34ad980d3028625ac489811f06fd050e15795bf05da108c03084490756075c388870f025a111c1e689172b66034c0a1837f023e3e5c31795b90bb6161416295ab271a561c04184390f9a0cec28680c522f5050e30694fb2b6104b621182ed088e0f3403084492b7e245cad980d301f21834752811f0e1e0eac16396030c9e1524388896b133e5a2c3d9808307625384a99411b8e02089208ac12f2075044607c812281db066431f40eb89024b3206cc16702e605c406f80ce81a70e84b4440cf8a2206641ee40c5818a4d1461c40c58dfe1bf45f240ad815a031492e822725090316110821925b902b695d9309043a499a046c4292bed000627a839904060b8c054800f077e03fc000858b128e4fe41d99361111e0232000c7912ca6147408b83ef07da0fac2bd8499099a001400085fc8153067c00783be80e3001417b405b831e10345914039807204b48b084a922b900e68d284a92355008e0d282d0801f01c400794f101fd003e0388023001e03fa011c0711145003ea3c80ad01520314038800f0072033c0d88023086e225c20384f303de14dc05a80b70bf5008e06280710a3e188c08080a300720f0c067848d129a13cc750805b2b164ffc6ee854d0a8e1e240b686f1082a379411c85a30a71003e03888a30072003c03880d30046036437f87f51d42562c1e184cf0a3e15343c487c313be042c1c5853902220ef40ab843681b301c4067800f0fea1232069c07101fe01c401c80cf036216c4388800328f2034c8b180eb1d420daa069c003241204fc96b40cf80e203fc06280cf27fe034c36780392909033e007807101a613cc30380390786033c03d80950ce610dc28f83fd1d42153406c8415099e0bec08580df071605cc41588771cc20d5a06cc40500e200e41e18433000a05842a6891d01b2078422884c71cd600e46ee40d9880a01c400780d309e61bf401c8005252e173c0e38d57256223ec3bc40cf801e01c406984f30dfa00e41e18005051e0364038803907861c7c0078071099e0fdc002828f0376034c27986070dfa3a842a6838b04221dc429c956f086e186443788b729e2028c45180cf0a3d0366059811b08a2173c2a6891d0565034e04c80050346016a062c7f5001f003c01cc349004701c407f400f80e213d400787ef0725003e31c84330f96016c03882790072228c75093ff1bba1bc437986eb018a500c9b38ef1015209044a5836b0046185430b800f0cfe16c429984cd01ca458a062c4f511463a84069958b0f1224742a2851d018a162a069c3ef07da15ec0118498818b13d4208810b0e920b5c26682850d9900e603880c50726001401c80d30dc6016a069c0c5072651e4ac5821500b64fb426a40c580e21fbc27a407180e20a240014071818a10940388061099a03642a280550af6055c1c989d9089212641d580ed089a52942c540c581b20314038805501da1f9c08a842e818b01c43f389d9070d01c6ad680c50c723dd44ec807108e503161e88003018a0b6410184250c723bc4a3c834900aa27640df958b12b201c43cd84e1096206e406f93d31f01031631c8f75069201c44ec859280e30d2402a80710b1604541e7407187a2050c02d80550af653c40518545082a08e4432885912a215f42a381570e3e0b541318349123a51e431c87cb02c2000c26682fb29063c6c7aa8f6b03c205b40fd8f65018a37b406986fb0a0201c47a5414387a21bfca3c81010692015408a95ad0ad60f7413a83d8822b0ff40ab87c30fce05ec14495ad022a0e2426485430d220f6a08ac289000611241c295ad0dfe098c0ab87c328f2045421d958b27fe04041b5878902da075444f84830222114a08ac3d129e2028ca3c81010692000c2b28323082a08e4433958b089221ec3c483ab1092121206ec2df115d036647e83a10006112204dc7ef17b9021e20283090efe0cf2023c031094a4352018c015003212ec25190c4803312fc25e82a4802b269c99f84c109564cb2002c2f3002a03fc0238031002a0bc417382f3059e098c04384e7013e1b3400c84f709ea0f0c2858437128e1c7c05293f907fa182c1298839107a20b443481711e0a)) (q (ReplayFast.packedGroup 6 0x23c02a810508aa26b430496251b1505361d383d10142030c39685790299044604780a100aa04145e284551e0a1acc5cb80d704da2efa047c0a1022220bc463882b26c2015408281970b0e06140a78d15172e0ff4212870513c204040c780f91a1e05442978371070a1f44222808f080256b46018b03043e44e20a7c0a110564d840cb8587030a0a245e2882f118e0a240a783a70b0e1ee43df865505d22e240c08b7905de071c927418180aa0414418885d12a21f9c5de92f50301053e02a81050ed61e140a741978222068c6888289032d068e0e183ff074e06fc06d87a1060a4d743de84672c1a068a0e1c9130222345c3f38d14837f244c14481bf1055068e11a94ce832f34441ff83a72b5a575461594e1032d04464159361014204440d1818501864fe466a41859a3e11040c241a380fe04445e281a30fce06020d1c0a1105e231c5e2811117820d7cae38bbe830b036c3348180829f0dc45df41118222036c050862f00aa04141fa830f105e21cc48980df0716186419081bb0ed6053c0d1842510aa2784adc80f9091244f424983ab1e020dec28686550871053e417887300aa0414190876b2be60fd430c838b01be0bec413882b10ee4d844088157020e105c48f8e9105460d4c0a783c7030a1e2466d81df0412092c05187b50f72108c161823f186106fe9b08e4b034758845e341118142015418783a11d4a0442050c3b701421f9c6ce40a180fe58440d180db082e041c02a8105076e182c21382cb0a561774050862709160ce441d96870a820ffc03083a710f6035c3c2817d05ea0cfc1eb82f903a1068e02a8105076e182c03f961101a60ccc20d87e71b3a1ea429585dd11fa0ce202ac1a3273e01520d1c01b034613ba02ac1a30686006c27780552c220ec40df829f066506fe00d846909dd068eb19807f076257d4308801b2b7206043f38d67178a322420195c11086336200dc1a300fe006c0d787f519b22f1414f8d8a8347068c2a4860f294e070a00dc1c3034658cc0d181bf0a9204143fa801b035e18fc6c541cd90160eec139401b8036070e3f796488037070cb0b801b0fea322200dc7f5034610c431887e10f1206bc00d8d152ca619a46cb881f01b5070ead981a2837f193c0d1c7f5076d066e0dd86a5265e0c720c8cd5f1c92358a0c7c0d72b760cea0c0c191020a066c0c088a51a2d06066ce8191020a06040e18bc68303367c0d18d990212189c0c08d9d032204146cf83f70c22063ca6e939101ae036c08f841707160bec68f91831e9220e441d83ab10e221ec618831d04120d4a0d1c7f51ad1066e6c9819b2c9235a20cdcd99031e06440828d9f0c0616d46ce861100aa53749c88bc701ae036ca708627082e1aec2f787370dd2345c3c4838507221dacae187b7186208ec61e41919b3e063c6cc87f51ad2064468b83a705122f1c08495ad032e30c20a8c5b501c20544787419791fa036c08f8fc8832336743058455105e231c1af8d9313c22f1c04e80c319b5063e10283b082f73674061854904c105ce24e91c282e305c41cc8397099d05c622883950909059e5da81991675058e37985f0820b2d240b184130c62059c59283f7020a2d1433495b101b62d0c19d82fb07160d7c3b8881282cf058c3fa83d11669041608281638fce2d2a082c7f512262cd206dc0db020a34ca06dc1631a7e155c0618cbb00fe0ec406d4163ac4a155a082c7f51a89036e14f8ba08197059c19d8f051a2902be007910681430ec468f961080bb01747c683772d062cb2046d5b3001d01e608282fd01b6154c0654063814a2574495886b0f1220fc22d401b880a1f2c00282450862006c12b8e5b112a141416180790e46058c44e81f1011a01740cb808b0186018c050816916662ba457e82e3033e3a22050c01b086209143e58e5b112a1414391889d0116030c03180a10fea2cda050c7c3003610c412287cb1cb622542828723113a095c00282c3080a01e40b1808b0186018c318805d032e073403d95610c0e1fd456e86fd0a6e009442d854f0bea183459c85512ca62cea031c08b048a1f2c2188e5b112a095c002801b080a14140e6807b014202bc26c806302e6182c1e2883111625afc27c40638332018a057c08b018609143e584311cb6225412b80050586006c202807902c601740cb85050e462274135801b0116030c12b80050f9610c420282451cb6225403c8163011a14140e6807b00c602843fa8d35078a20ac9b08d1f2ca635aa050c0630c56022c06182450f9610c472d889504ae0014161801b080a01e40b1805d032e02340f88169015e0fbc0cd817118723534171838d014105c6031808b018605a40cd8431000a09143e58e5b112a006c2028505039a01ec3048713106222c4045843104ae001412287cb1cb6225400d84050a0a073403d817303b9018e04580c3048a1f2c2188e5b112a095c00282c30036101403c816300ba065c04681f10a0a073403d81df02e205a45d58b7317960e3430482ab0f120a640e9828d0dee018c0ee866d11560be443b835482e3022c06182450f9610c472d889504ae0014161801b080a01e40b1805d032e05c43fa8bb082e71bdc14681d3055d05c604580c3003610140028431048a1f2c72d88950a0a073403d8257058601e40b1805d032e1c5c30586fd03ba1fd445582ab116e1e6c5da84590e1e) (q (ReplayFast.packedGroup 6 0xdca8e8fad0f7d010601080170fea00dc24686ff001e142c07f85bd28aa147c2a6810f00820bdc3c885a7023e46ec8dc873b0e821c448db91b30a8e524a020c017001e00843fa850b01fe16f428f94550a9a043c2d38040806f00843fa801701fe001401b83c308621e4412b80470092515470b4049808e00843fa801701fe00dc1e196530a3e022c267800502e2044c29c851913be1d3c95b4047802e03fc01087f5006e0f0c007850b2ca618ac28f808b099e00140a2854d05f6043c023843700921c8c027801b038a1204089853901ce16cc12d874f2595013e37180f30505012620b825708624e3c164968303be028c3c48ead0319011e00b800f00421fd428580ff006e0f0cb29851f0a9a043c04584cf000a02541a6804f013e4f541c580418b7a047c8d08743237500de00b80210fea003c07f8005052e00dc04a850b008e01242a68041099e102420d862b014a1c7c02e85bd0a3e55941da819d107220f400d824b1246203c148890f0dee13cc27d81030a710176204866f0d8a50d2024c40928aa354c3374047852e01042048095000a03fc366804728aa1e74a2b94a30cde38dc35e816312861eda023c2970b9e16fc24a80a51cad010600280ff0092153408380410b4e1b342e791a1092a01749464041812a057c00287cb038e4e0436580b3010e11ac1ea86ef0f060cac07888fb0fbd00de00b800f00421fd4285841b052e001407f84370c16441c01b91ff0082133c024854d0b4e041c8c08345023e0d6c02382ca8093101421694550f3a0c7c46b40418bba0e2c28f87a90a9900de00b800f220e00843fa84370a160a5c002874f0b9e00dc41c8048806f0ff4305882d124611543ea815d099d0086010800f077e005c07f816900021b3403085f9021200dc175808b015612642a2811f05c2019201bc01702d2003c1df80a90082005c13c816900021b340548037004101961c791a0806f00142c5800f077e00dc4a3809904964e02023c1c7000a0f4c1ea85a91cce011a030c01701fe05a405496530f5209e42a2838f00c200148ff4061802e03fcb2981690152003c1df804181421262010c4cd002e03fc0b483950152000c00783bf23fe03bc13c85452ca6041c7e640178042000c224801700c2113401084cd0082109c00189170af60fd400783bf0c5605642ca87d7086a0e1448983a10aea14742e18545126e037c0cc841705f64fec7a485dd1072019403385c9105a1ff403c850f00de05aa030c3ab001e005c1df8041084e008400189170af60664266862b08860f3420084990142034c2a2838b05f609a492d87891056072480681130a65008600b8041084e018400783bf000a05f41768499014206640fc857b273e15f200bc00f0082032c00b95ad004100e6240801a8043109c48b846f07b20184010862b090a02c42294017836a005a010c0d301b5005e4898427122e003c00b80cf0a220f74268862b0c160ff408480210cb2047c2b2841727f60e74b438839107a135c06b882d1152036403d937f001e144426881090406138416f86ff108618fc8cc91ad0646137c0a08b030232464400d82c729260824105853b0072130a010c00f002e144448984d1021218ac213891707ba033c10185770042138416f86ff108618fc19184df01a61e4408f856503fe37f48d291ad073a004c00391130a4612042b784d701ea46bc00d835918a1008621394092b7e3aca00bc9130406109c48b800f020a034c3c885c3023e005c0ff8013000e03d49bf8203001e59fc010862b022204840de80b103710446895919101be0b7c0dc40218406171c24882df2321005e489800f020a034c08f85c30406109c48b937f002e171c248851505be037c8c8959b225d005e1cb83f7040616e43e1862b004215ac20b82fb03720b7c37f8017110100863058199062e02c416d882b07724d849f9818700420482082c9130406109c48b800f01b6170c08f8eb3022216442b68105079d044616c919902aa0784289862b08360b6a06dd4550cb2206c1b240b1882e02c2065c193008102c608382da8083010405895ad07b502c602087e72b5a1132050c8430b15010606595990196036c1d380a1273e11a405887110b621cb42e8804104a9028606d83a70196003c050842f0726150c1cd84c9020b066406f8417020e18acb4340db81961122050c00f0fce02842a283bf0af6162c43a842300c21332065c003074e0bb40be800511fa032c06d939f0e221cb42e8930b07220ebc3f3854481b7095400780a1073610bc0cc88428197000c47e800504aa05f42d886ff273e0e4c050c00f0fce15141df88010af5023e42288ea81071df40f2406980d2006a00ac4d5002a006a03fc08300350156230801b8036023c27780a11ad201fc6b181eb0036023c27780a11ad201fc6b1843b175e19a406d8d6100aa04146b3862b073901fe00d808f014235a42778669035e036c047801b00fe2ebc68f88391246032c6b38055020a0ff427384171ec61dac37e8627021e5a1c06b88ad1082161c30587c302ae14dcb03819108be16046b040cb8036023c6af84ef0c1e0284b018d688143023c00d964c811f06bc0508111011e0154082828913c2032c0c7900d1e0a3642088c14d029e34540a6815118c60444050864f2b921f9c0bd4151811e028402a810512425894686414f8142) (ReplayFast.packedGroup 6 0x7400b83a3006600941d4800f006e1bac018811f0b8647648e480410f6a47343c4804b0fea142c26785d5082e18ac16d8547086e2274388404b803a005c1d180330752003c0b483bf099a02a40fa4041802e003c1a0827903621fd43e9850b099e147c3b885dd0a7255bc21b4031802e00c407f4037803e00343a78025002e00741d180ff001e00b4018c79b0f6900b608f85c323a9007e006874f003a005c1d180330752000c07f800f046e1ecc3d886e10d7a08f4371801b005a007c01882cb023e123c2e191cf09564712018c01701fe10c42d481b0803f43a43eb90772116439c86b81ab0d720d443ae868f0b76141c82686e7023e007c16583d30ab500b635e86eb27260cb400f809908d64fbc1e481ce801b007400b83a3006600941d48003001e01243fa850b020e003401887b3005a3bea018c3a90006426a006c01d002e0e8c019800f00921fd42858107004a0ea400180ff001a00b401591ab2ca6517401b95190d3e4f5402085f2805b1bac1d4800307461ecc3d886e10d7a08f4371951d065a007c00d809908d6156c158811f06c646a2006c049004a005c00e83a9000603fc007800d006208dc3d986e3003608b43e8802d252d012600e8017074600cc1d480ff001e05a41df84cd015208a402b851d2ca6162a018c01d002e0e8c01980250752000c07f800f1ebe4b74015965305961e6c9718031252a0d4401f8169077e13342c580a9100900fe00b87f50dfe1bf424684f301320a4a019c0170a9a1fd42a24031874608bc9d580370b5500360128017003a0ea400183a301fe003c006803100564a54b29879b0c6a08bc36493ab276e00dc2d78007235603ec094916080630ea40018237252605248f7400d804a005c00e83a9074603fc00781df00621ec400640318006090c2b9802b05960a4c04a9107240d00ae08f85c3235500361d4800307460e143d986e1047a1b8c018847b08f2184c015811f0c6a00349b286750b2d00ae42985c329023abc7559191236246a401591a4806300fca2e80c0805b06b41d187d725ba011c3d987b10dc21af411e858705964b9c874925d07a61a3c3ae86b90ab6141c373801e804b005c00e83a900060e8c10180ff001e1b4c3aa87530e8e00c4012803325a6011c96782cb0f364eac87492971c6e427412186ab009600b496285732a9a0a4a016c02d0d0612e4a3a4033875200ca020d6a5008100ce37580032d4a38dc0f691072405009601887470eaa005c00e83a9074603fc00780250066098c0b6801d0752000c3aa87472139009623f8003004a1b4c3e584ad003600542a38e3727aa011c3cd86350f6a134ca4c85710d09011e08f85c3235900ce019847f0ea61d5400e83a90006425c00e87470eaa1b4c1d48003213a41a43758fa503964f54020c5470a0600a6014801a806711fc3aa8017003a0ea400183a3040603fc00781bb105200cc3cd85ab003a0e8c01883a900061b4c01bc29d0e1100ce08f85c3208500c63a387530eaa005c00e83a900060e8c10180ff001e10c43c896530e46047c2e191ad234e0084131825700624694019822f232220a482140338eaa005c00e83a900060e8c00780ff2ca6170c08f8747235a1b4c1219181039607b405740318aee52cc16140218e22510c2a391a30036520424f91a4803b005c07f80210fea00dc24686ff0066011cb2982eb0a3e0074391804100621d540248247009e15dc00d8481259d012649d93928083011c00b80ff003a00843fa80410a9a594c28f8431006600dc24686ff0dc21b8ca8e81b3003652047128481099e0e2c97d4031809e006ca40848126723d04124401d80421fd400b80ff008e594c28f803305d61e4421880410a9a00dc24686ff001e142cb418795003a1d543ac874300921b8c018871126ad012600d848f09020ed499d80a30dc20cda018c6e30a8e4d2200ec01701fe011cb4187950f12003c01087f50a1601042a696530a3e043c01b848d0dfe00cc17580250c561e4421884170406050c27b87cb003a24ec1f1870d0c9200c437380a303be559441c883b10b2248c43d880d06ba0f0417c82fb06020c0c137891907ce133c0178407086e182c03e87d506321a3c2a883810b350076b4187952c7e1794972801d0e761b8496e4047802e003c01087f50a1601042a68417006e123407f81b10786011c2de868d0a3d011e38b801700421fd401b848d078609340d8800f0a1601042a684170dfe050c0ac87c301fe05b405280fd0d1a5634435851f107e1e6c068834f21d101060198017004200dc0a187f5091a003c28581590f8603fc2169455028a1e7438b81b10786106c12680a52b1a0aa423140338042005c3fa8037091a1bfc007850b02b203fc36682df0082011c3ce817500660f0c17b88d7083603f495d84cf06222192019c017008200dc07f80470f3a05d401087f50f52147c7ba848d0d9a0b7c37f804900ba00cc001405da1d2147c8d683e1259e162496b40498f3a43a4080858d0662000c96b40478082005c01087f5006e123436682df0dfe011c17b84952bfa4a5ca8e8f4103b5011e020801700421fd401b848d0d9a0b7c37f80ff08621e44b2987230a3e011c024805d00c203cc05640618576035202ec6d30cba389400182130b7e230a024c01b29021b5424092cf26720aecb608f1e808f005c07f80410e46)))) (q (q (ReplayFast.packedGroup 6 0x315cae3815a81530bd41768005000202a405589df0fce028409e92f518bd02ae0078b850c4e1f9c65c86692c6632ac1ce8b1081532f7ca9c8bf081470bd417683d1013a0f44176800502b60004387806900ca0bd404780050dfe01ec2a4871121bd02861fd81bd072e03943b8832506bd023e176800111fa569c1ff80050e1e0e9c1e8844504fe0f4c0ec808f2c1a1e143d686e52d1a1b0409183832ad602845fe8cf119d6014410340a1827a3c7c04ec7e717fd026604c87ef05b902666df87f51afd022e33a93c481071c0c303808b111a020a04ac701039901de04a809d0a7a19a45d280a116fa02645cc84fd0ec256b406187170f122db403b8b8a81430254ae4809c813f19343884099813202761388bb281330f4404acbd10fce2f3a045c3f92c51021e1fe83fb0371020e040870309f101f601c922880f7193c0004079ac4a0002037c7ef15b9019e9608049257d006e25b801a80cb1b5400d40618972006a02ec4b50035016629d801a80af16ec00d40518b66006a027c4ad0035012e255801a809312a400d40478942006a020c49f003500fe24e801a806f130400d402787e6037200cc0190329003e013800e8067016400740318d2e267a016c01312e900ae00d817927d60322012c52d0b9614a2010c0010a421e6cadc83830e1e4de4335401f9fa20dfa00ec13b027e436200cc019029204cc8274019a3a204bc86c40178a7e006a006d20b213e04ec8b240038fce3202000c00f002e03fc3e5801d001a212c2de9455006600ac20b8021003e189c087802502d2123400082cf00060ea446482f7086258fcb4185e30bb21e2401688570062246403d803703121be441d8539101a3734a7f801908da058201bc017004200942468001059e05a407f87cb003a00344259455006600ac2de801f0006003c46483a905ee10c4b418789006200b442b891900f658fc2ec9377015d00c61c2824b07820ca42db8ff8805b003400b80ff0042000400e800307520bdcb418789004a00aca2a80330b7a007c0878627082e4d844658c6b1d3a069c05740258056005c07f800d0b7a007c010801d070a1fd424c82e107da045a00fc5f90a3d000600e8017001a03fc00096830f6251542de800f023e170c01640018042005c07f800d28aa16f400781b1023e170c000802d0fea007c8d486e30ba900860128021000a005c07f800d28aa16f400e800f023e170c01687b1003e1f7c11e85a8804b001400b80ff001a515400e84310f22095cb41938f1c2e1ec4117832f00490086002801701fe0034a2a85bd001e047c2e18021005b00b43aa812c805b46bc39d91aa8003005c13c800100921b32015c017001e1072012c00d002e003c88387c08043001400b80ff001a16f400e800f0f661ec43ef87dd07a60f241ea85e30ed2007c36d823d0dc6121c22e801b091e14248838164803f005c07f800d28aa16f400785c3023e1b342e795a7000246643fa8494801b007400b80ff001a1b3400f87b30f621af401096530f520b2c3bd85cf07a6156c012800500021fd424a92990fa24a5c243832c804b005c00686cd0002005c07f80212ca6003417b801f2a3a173c3bd82cb0f521b343fa803f0bfd008600e8017003e1ec43d9800d0d9a03fc0078021004a00b42168f7528ae178c2f4830b00021fd4267802b0a16147c0848001070a1f2c01880e3220e182c04e82bf07861754391865c80631af40a9809508125514235877504be1de2016c025005900aea8e9597119a1232012c021002e0034366801d01fe003c1cf88c90b8600043fa80250116173cafe84952331009600b800d0d9a007400087f5073e008400f800f2a3a123437f82df008d008600e8017003e003436680ff001e001400182f7073e232421887230b863894000865d0fea006ca4085d50e62147a00fc017001a1b34007801f004a00043fa803700421d1c37f802b000a1232010c01d0062003c00b800d003e009436680010fea00dc46480330a16041c07f8041008e00ac36a87530036469c010854701160142020c017001a1b3415c800f003a00c400087f50a16007c01280370a3e189c4648033020e105c0ac87c301fe1f2c0028143091a0bdc21882bb056e0ca41938041080e2294a8783e70a7213cc38882f90c06154426c853710b609948cb4041a20e18048be4037802e1b3407f96530ef6125403880170d9a003c94a86d50ea6006c9488547021900c6012802d802e00341d6801c804b007c00b800d0d9a007407f800f0f523dd43ce839f0bc6179400180010fea147c2678025005a020c3da81250f0204342a38294805b005c3fa851f0a7214644ef874725a9009600d94810daa03aa00fc017001a1b3407f874f05c6173c16f87910e46123404584cf003e14e40db80250f3a1ed2012c01701fe173c3c886cd05c60b3c3a782df091a095c04584cf003e14e40db816907ee594c28f8431001e142c3aa801d070a00cc20b810f05f61ed40d4878901e221bc1ab819b10fe20fcab280a31f2e465410d904a803f005c07f96530a3e277c0b4400d803a0e1400b80ff001e0ea41d18025006600343ac874f003e00c43d7802d2ca60b2c1a0827903620f243e187f50a16133c1e182fb07ee05fc0578095114e0c6c0bb402d823e170c01691c9239a1a6c9ea85030a8e46f400d948102e500c600f800d0eb2) (q (ReplayFast.packedGroup 6 0x40cc96871e0a107c20b882f011e231c1af8d790cd234da04dc19f2ce6045c41c8399072a20b457686b3180901d61678001000a00240378077010e0bac0588075022e0e6436e407580020bac1678005001201bc03b81090c4e02c400480750332158a03ac009000a1f9c0478c2519022d041cb81bd0c1601d416d408f801200140008b2318c2342c0cc83f90cd202c467d8d0527f6508c787407782d2516408b838f072a340433481f680df002404f809b016a01bc0b487ef0002005c095406f8b0e005c000806f15d619a4058811f15b601dc07c808f021616d4899406f8012005c03740b581361fd400b8009016a01dc05882e48137027c00b80090002026c56e8611277a02eca5382e48137027c00080b90cd21fd400b809a817302e42c38017000a047c3fa8ae91756225c1c7810b010a1c448dc40b98fea161c00b88c9073e00145748bab112e229408580850e2201dc2da91ce813f005c04f80b901c2031205cc1a5000a0024b2f82cf0172103c1c7843d112220b406040b9802e02e400040c580ee02c41f440c1834a005c4a78f0500ee02c404d40b98fea2eac3f7866917b9027e00b800905ca002400b800516ee05a437f8587000219a4058811f0ab201dc2da80e1013e02e42388711239d02e600b8077000218c4004800516ee05a437f864d0e222ec44018055237d027e00086310012005c0028b7702d21bfc04f9134816b005c004800516ee2e54a9c8168802b524c247801481674d44872930b026e0e8c08f91da8163571c00040af80fe518405540ada6424c5402590bc815702ac0568049009e435a056d0c7006e4cca055d0df269a012c99c404d809a435c85d805d21bd0136026931f006e4c92026c06100364d32021c043218e435c01f90ba8087010c98f804b2625010e00d8047266500ce0419324802f01ec019871f000202e42a4854b29a6023410a872d002e013401980050156069438880428157418c055922f277654fc15380372481010e05480428157012c91e404d800201ec2a4821500120234186872d000a1c44053804c8147001438880a3000a0004053819f034a0214a6988f5016a0f240bb80a9823606e2053c009000a02960b781688147125c051813b024e4132051c115226902761f783ed0371023e03b80e101ca2b62041c05d007e4ce2040d099008e4b02039c04b007e424a033c06700820174965406985be06f401340659672015459b4063a0b200fc82b405980e613fc27240518e1e0002013d06924b205248ef40258a96000200bc0010c2218cc05d80b90da100260048027001e005c17a800105da001403d85490e22021401286d70e5a029c71b84270cd20f4480481d712de2d92012c00f09fa1c7c8729243004a0e840a3930a804b2eb43f38baa80130004b128027002e0014167800900a21f9c0128421074257541e58059192609340314059800a005c013800900a201ec38e82ed0e5a02e43f380250742029414f81830262448a012cc7303f23532004c00109fa1c5c17682f50cd218c4213900907a2571c01080270e1e005c00282cf014e38dc34281d70e22009406283a50dbe0022012c96f004a3002028c0050e220004387801705da0224028872d00b24d2c05c878a80a31c7c00b4027801e0004387801705ea0bb40028347004e18bc0108ea50c9e3a3432680b90e221cb40288065011220da032c71d00d201940f092ad255242349f5801b254901a638e8711018a1e2a028c711010a1c7c95881e10815009e00b800f00021c3c17a8005059e009c03486230072589402c808500a22dcc5b08b6b049a13643f3808316ea58cc569405180b21c7c03280510eb62dec47f84d90f5501a6013800f00021c3c00b82f5000a0b3c5ea8b7f16de1bfc028c0650e3e0164133936b0eb5009e000870f002e0b3c38f8059014a009c03281e1055a21ac431883f116623fcab2893d0eb6014437f96251b4d014600280012c4a323a013c017014a000438782f5000a01441f28139004e2f9cae38bee80a3005c17a80050002311c5f487e703f2312497a8c34805f066409a40278c5601442a8810f0072112cab2402580b202940138be118de019401c875b041a0092013c0a50c56106c0ac824d07e60974642886510d6174c26d84dd10b2031c3fe88b32c3a009c13782ff05fa00940178c1503820e0200bc01705ea00041768005010201a497a86692b8e0f445fe8c5d163a338c6618ceb01d232da034c081002e0bb40348cf8810300042018c53233901a6040801705da01a458e4081802e0bb40028c5c80d3005c176800100d2193c2a48ce280d3000427387010102314c002871105da1c6c3969110802f00041768005002e18bc01096430c9e193405d8711027a1cb4034871b002e008417680010c5e193432780052c8602ec388813d0e5a01a41bc8ea50e1e0bd45ff8ced18be2c7c0328c6d010232e4047910e80d344443f38c5f163e0204672401780020bb404e801725ea1f9c679401785da0bd404e8bf900021c3c034800518b21bfc0078b8d0e22337c00b80a31632100c8ce963301761cb42c190d281470664830409d801e000438782f505da015c05180a9015a0274000870f00d202aa056d2f50cd258ccae38cdd197a2c5c6588b8b0c0e25da055c0ab05ea0bb400287e719da32e40de818b20e502ae00082ed000a) (ReplayFast.packedGroup 6 0x1ac00187750046022400687ef01490036004806b000600143ba802301121c6c9c595c300f203e400640238cbe0094349869700124e2c00280030046570c03c801901f200543a1800c80471a4c00790e90d2a00943708003000a1dd434c869700124e2c33e806b008a1b74011805526521d0c962402380460b7c44f802725ca4b9c0d586b10e3215a2011cc790fde3272007c025006a00249c5806b0006003c011847d00b5003e32f8018801301040048005000601c43f183d507920a2c0078025006a01ac3888022801f197c03580250006124cae9800f2789008e011802a8083007c0208e3700fe00d402d40419c6e02340358025100600241a2837e805b02c49c5401f800a0094029401b80de090c1248201276d0066002802500a1004e23a899f08f20dfc091807707460daa002c02500060014009807100ea0064b40801100361d3c3a18043277e00b200dc0250026001403a80192d02000c00886bd006d00660098075000a01ac01280030036016c24786cf0e9e0132009c069002601cc032802500322134a9f801e803300640028025007b000c008874f008500660358013004a0cb40028003003254fc01dc011006f1d0c016401980260094035832d00e60194002800306fe3f4400c93c70e860042009c07300ca0014035802500b600dc3678711278a0244009805f01ee0dfa01bc025000a0134001874f003500b604080ad007e020a010c06b010a018c13586fd03f900763aa8066800b552c012806b2ace000c01b89030cc2016432f803b003a02bc3a5802500d6552c00180372ace240c3308059016e00f4862905f21aa381c7048057027e04cc81c904b06d203340378075023e0474002802126ba00b201ec03d1fd2449499892391fd604ec8b983690a4601c49c5934e807b012c0a4922a806f00f4ab3401d80e600747b08f5d21364b54025803725990076039845f003a37bc84c8deb0092425401bd3c50ee6017c03a859d28c500760398037009e3d647ad8041259601d42ce808a801b56b4001800d00ba01ac012874f0eaa01b42f0801d22f10176035802500061d3c3e085e12485008601c80208037017496192d50036426a042c085033e0292041c04721b1020699a80ad00364322022c0450fea1f9c6b8403d80ee1dca011c0ab05361d2c39c933b0096438200ac0150e6a008a019c74f0065000601e8000801f003c000400980120002002c005000101fe155800080fb1e8c0004079ab2a000203bcea5000101d6317800080e7183400040718c620002037c633000101ae2a4800080d3192c00040658c22000202ec05d2582018484c405d806e01748494063abea000202dc4d300fd014e3638051a78a000c15a40118022014403992be802f005c82e9229008e4872028c01100e6006c84a40459ade1fbc6d64041a5821dcc965403d8d7a1b94ad58035001100ce01e808300660124989403da63e4d340209332805f4d4499e803f2651008e96292cf007e4b5a00bc0630036012c90c4015a5a24b1c01f92d880230204965400f8c5e59740084009898a0aac71b4005800618444539633000a003cae18008801f328c3f38ca08013003c0028611114e002400a95ad00d5003e002800f2c4a58cc6d48bd703f2030c67940158006080c049806880131f9c6944005ac660262001c003002a002400280b10131001600a8003002e00240028001008a00840118bb518f635cc59d845710564d8401e86691c9634e2011c0170006005400480450042001400082cf007a18c4334864d00a2008c3fa8b568047005400b8003089e0014167802307320e3c60a8ba718de3524175802f197d014664b8b531a9e36841c78094808b00043089603007b00540018009013100860b3819f034a2b9200ac0010c5e59743268021002e0024002801502d207f43f78b5f195218fc6d640158fea1f9c5dd8c810ac603b46b8400380a201ec2c3806f0212000c00a807900ae0a8400080bb277a01f400b800903fa067c0cc855e802b0004318864d000600f42c38017000219a408f80b100de042400480050e220054053918b0e1e06640518065100646fa00ac00500061c4401e8587002e0004334811f016201bc08482cf033e00548c5403d800218449de80bb294d0056b398839105a02740548117129e0e3c0d08d50800701bc08486270b0e00240028001059e01dc3fa8003002a00f400482cd0fce002404782db168100f600b8009000218c433480b10c9a047c07c805b014644a200ac003059e01bc0008005001201dc3fa8587007a021c00a403d8002184400287110a92025ca539399002e002405f830d008a006200ac0012c6600040048003059e01bc00280770fea00240388587002e0c3439693512486052c0594003859e01bc0008005001201dc3fa858705d601d43088053013602c404f80a1002a1b740de8002802b005401e40a180021bdc053809711bd005600080050e2205042a480970232005204fc0b1001207ca04dc00100ea18441678005001201bc03b809b0fce580c685409b85d6000403a8611000a014c167800900de01dc0848587013631e460e81bd0012001463c86ff002e00043f396251af21c44334811f232d026e00089df010f5894053407585d60b3c0008005001201bc03b808700ea026c04f81b916462bc40508b38813f002402d81090c4e))) (q (ReplayFast.packedGroup 4 0x7c0028003017a01ac01280150582090c9e6800f0d3e007200ac01f000a000c05e806b004a38dc00e800f279a11e447d800700362632007c025000600a40078038802301ac00f80250022005471b899f00b5005600f8011000a000c05e806b004a0b0412193cd00b5004600f800900d6009401886e1003a02c4ad6801700861cb404680208013004400f80250012007403584750079004603580150d9e0064012800908ea000c008806b002a1b3c00c8025001211d401b4015804e000c012806b001211d400a874f0e8600ba013c027000a000ca9780bc804f000c013802b0066007c011c03500464b72019c02b004a01ac0048475000600cc01440398e9e437c9928047267100d6011874326ad00ae012806b001211d400186cf00560064014402b80d61b3c00c8009003a009c012806b08ea1d0c99d802b264d009e012806b001211d4001800f0dee009c00ec06b27a9003e0128003001e007c00e400f8006003601180030eaa1cec9724009800600249c5800d0046009400780278eaa1cec972847d258e018484f400f800600249c5800d0046003c32f8025004e4d5c23e932700324cec015c03f269d009e32f867d0e864b8c96e86b10fb21a7c34d802725c206ac3ae87190a0e161c01c848f2599008e39a874f0e8e4b7a006c009000a) (q (ReplayFast.packedGroup 2 0x4003803b00120014012800300ee0af2003c0010006001c34b869d001a008a003c06b004a267c0048479000e002c03b837f00e601f408e4001801201ac0128001001e267c23c807701621cb4046851b06fd003e01680088003007c012800f0002016a007c00900d60094008800f0dc2048c0099536801f) (ReplayFast.packedGroup 0 0x3d80250006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36270 : (runProg 6 (evenMask 217) (s36270,get4 s36270 0) p36270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h39 h56 h64 h68 h72 h80 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z6658,(R u1 Z3 1)⟩,⟨Z988,Z4404,(R Z7424 u80 80),Z988⟩,⟨(R u93 Z1528 93),Z5340,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),(R (R Z6001 u68 68) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z267,Z3579,(R Z6808 u68 68),Z267⟩,⟨Z1134,(R Z4583 u126 126),(R Z7548 u108 108),Z1134⟩,⟨(R u39 Z1770 39),Z5463,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z512,Z3827,(R Z6985 u108 108),Z512⟩,⟨(R u29 Z1266 29),Z5091,Z7709,(R u29 Z1266 29)⟩,⟨Z1957,(R Z5596 u126 126),Z1957,Z1957⟩,⟨(R u56 Z2750 56),(R Z6338 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z724,Z4202,(R Z7295 u80 80),Z724⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨(R Z2186 u108 108),(R Z5745 u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2986 124),(R Z6506 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R (R Z6724 u68 68) u108 108),(R u65 Z32 65)⟩,⟨Z1004,Z4452,(R Z7448 u80 80),Z1004⟩,⟨(R u93 Z1580 93),Z5368,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6038,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z298,Z3642,(R Z6826 u68 68),Z298⟩,⟨Z1158,Z4652,Z7583,Z1158⟩,⟨Z1822,(R Z5497 u126 126),Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R Z6234 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3868,Z7107,(R Z562 u76 76)⟩,⟨Z1330,Z5115,(R Z7750 u108 108),Z1330⟩,⟨(R u39 Z1994 39),Z5633,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u39 Z2807 39),Z6408,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u12 Z784 12),Z4236,Z7332,(R u12 Z784 12)⟩,⟨(R u124 Z1446 124),Z5248,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨(R u124 Z3035 124),(R Z6542 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R Z6766 u68 68),(R u65 Z71 65)⟩,⟨(R Z1036 u68 68),Z4510,(R Z7475 u80 80),(R Z1036 u68 68)⟩,⟨(R Z1653 u80 80),(R Z5401 u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u64 Z2454 64),Z6082,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3688,(R Z6848 u68 68),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1193,(R Z4702 u126 126),(R Z7645 u108 108),Z1193⟩,⟨Z1838,Z5527,Z1838,Z1838⟩,⟨(R u113 Z2604 113),(R Z6266 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4126,(R (R Z7195 u80 80) u108 108),(R u12 Z579 12)⟩,⟨Z1357,Z5147,(R Z7798 u108 108),Z1357⟩,⟨(R u56 Z2044 56),Z5666,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6442,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z901,Z4288,(R Z7363 u108 108),Z901⟩,⟨(R u29 Z1477 29),Z5271,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2257 12),(R Z5868 u126 126),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3105,Z6578,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3534,(R (R Z6788 u68 68) u80 80),(R u65 Z130 65)⟩,⟨Z1091,Z4535,Z7512,Z1091⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6146,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3741,(R Z6870 u68 68),(R u12 Z472 12)⟩,⟨(R u56 Z1216 56),Z5064,Z7675,(R u56 Z1216 56)⟩,⟨(R u109 Z1906 109),Z5554,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2669 124),(R Z6306 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4163,Z7232,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1389,Z5193,Z1389,Z1389⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z6472,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z941,Z4346,(R Z7400 u80 80),Z941⟩,⟨(R u93 Z1496 93),Z5315,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),(R (R Z5970 u68 68) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3260 u128 128),Z6614,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,Z6666,(R u65 Z20 65)⟩,⟨Z992,Z4419,(R Z7429 u80 80),Z992⟩,⟨(R u93 Z1534 93),(R Z5350 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),(R Z6008 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3594,(R Z6812 u68 68),(R u72 Z277 72)⟩,⟨Z1140,Z4595,Z7554,Z1140⟩,⟨Z1799,(R Z5471 u126 126),Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z6202,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3842,(R Z7009 u108 108),(R u12 Z519 12)⟩,⟨(R u93 Z1287 93),Z5096,Z7718,(R u93 Z1287 93)⟩,⟨Z1968,(R Z5606 u126 126),Z1968,Z1968⟩,⟨Z2779,Z6362,Z2779,Z2779⟩⟩,⟨⟨Z747,Z4208,(R Z7301 u80 80),Z747⟩,⟨Z1415,Z5225,Z1415,Z1415⟩,⟨Z2197,Z5756,Z2197,Z2197⟩,⟨Z2999,Z6513,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R Z6750 u68 68),(R u1 Z37 1)⟩,⟨Z1008,Z4467,(R (R Z7454 u80 80) u108 108),Z1008⟩,⟨(R u93 Z1590 93),Z5375,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6052,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u72 Z328 72),Z3656,(R (R Z6832 u68 68) u108 108),(R u72 Z328 72)⟩,⟨Z1169,(R Z4667 u126 126),(R Z7614 u108 108),Z1169⟩,⟨Z1826,(R Z5508 u126 126),Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6244,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z567 12),Z3877,(R Z7173 u80 80),(R u12 Z567 12)⟩,⟨Z1336,(R Z5125 u126 126),Z7759,Z1336⟩,⟨(R u39 Z2000 39),(R Z5641 u126 126),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2835 u120 120),Z6416,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z796 12),Z4251,(R Z7336 u108 108),(R u12 Z796 12)⟩,⟨(R u124 Z1454 124),Z5253,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2238 u108 108),Z5806,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3044,Z6550,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,(R (R Z6772 u68 68) u108 108),(R u1 Z90 1)⟩,⟨(R Z1041 u68 68),Z4516,Z7490,(R Z1041 u68 68)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5407,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6102,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z421 1),Z3715,(R Z6852 u68 68),(R u1 Z421 1)⟩,⟨Z1198,Z4707,Z7649,Z1198⟩,⟨Z1850,Z5535,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6276,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z583 12),Z4136,(R Z7199 u80 80),(R u12 Z583 12)⟩,⟨Z1368,(R Z5155 u126 126),Z7804,Z1368⟩,⟨(R u72 Z2071 72),Z5674,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 Z2852 56),Z6454,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z921,Z4295,Z7371,Z921⟩,⟨(R u93 Z1484 93),Z5280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),Z5915,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6586,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3540,(R Z6794 u68 68),(R u12 Z161 12)⟩,⟨Z1108,(R Z4548 u126 126),Z7518,Z1108⟩,⟨Z1736,(R Z5441 u126 126),Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6156,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z491,Z3763,(R Z6876 u68 68),Z491⟩,⟨Z1232,(R Z5071 u126 126),Z7688,Z1232⟩,⟨Z1931,Z5567,Z1931,Z1931⟩,⟨(R u49 Z2682 49),(R Z6316 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z682,Z4169,Z7243,Z682⟩,⟨Z1393,Z5198,Z1393,Z1393⟩,⟨Z2156,Z5716,Z2156,Z2156⟩,⟨Z2942,Z6478,Z2942,Z2942⟩⟩,⟨⟨Z957,(R Z4362 u126 126),(R Z7405 u80 80),Z957⟩,⟨Z1500,Z5321,Z1500,Z1500⟩,⟨(R u109 Z2321 109),(R Z5980 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3267 64),(R Z6630 u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,Z6680,(R u65 Z24 65)⟩,⟨Z996,Z4426,(R (R Z7437 u80 80) u108 108),Z996⟩,⟨(R u29 Z1555 29),Z5354,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),(R Z6016 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3615,(R Z6818 u68 68),(R u72 Z285 72)⟩,⟨Z1145,Z4602,Z7570,Z1145⟩,⟨(R Z1813 u103 103),Z5476,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z6210,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z550,Z3848,Z7027,Z550⟩,⟨Z1309,Z5102,Z7735,Z1309⟩,⟨Z1973,Z5611,Z1973,Z1973⟩,⟨(R (R Z2784 u120 120) u126 126),Z6378,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4216,Z7308,(R Z772 u80 80)⟩,⟨(R u12 Z1421 12),(R Z5233 u126 126),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2209,(R Z5772 u126 126),Z2209,Z2209⟩,⟨(R Z3023 u60 60),Z6524,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R Z6754 u68 68),(R u1 Z42 1)⟩,⟨Z1019,Z4488,(R Z7459 u80 80),Z1019⟩,⟨(R u93 Z1594 93),Z5381,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z6062,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z334 72),Z3675,(R Z6836 u68 68),(R u72 Z334 72)⟩,⟨Z1173,Z4675,Z7623,Z1173⟩,⟨Z1830,Z5514,Z1830,Z1830⟩,⟨(R u49 Z2586 49),Z6248,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z571 12),Z3883,Z7177,(R u12 Z571 12)⟩,⟨Z1347,Z5133,(R Z7776 u108 108),Z1347⟩,⟨Z2030,(R Z5652 u126 126),Z2030,Z2030⟩,⟨(R Z2839 u103 103),(R Z6424 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4264,Z7340,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1469 29),Z5259,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2243,(R Z5841 u126 126),Z2243,Z2243⟩,⟨(R u124 Z3087 124),Z6558,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R (R Z6779 u68 68) u80 80),(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),Z4526,Z7498,(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5419,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6118,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z3721,(R Z6858 u68 68),(R u65 Z446 65)⟩,⟨Z1202,(R Z4732 u126 126),Z7656,Z1202⟩,⟨(R Z1867 u68 68),Z5542,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2626,Z6284,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z587 12),Z4143,Z7209,(R u12 Z587 12)⟩,⟨Z1380,(R Z5163 u126 126),(R Z7823 u108 108),Z1380⟩,⟨(R u45 Z2084 45),(R Z5691 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2856 56),Z6460,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z926,Z4314,(R Z7379 u108 108),Z926⟩,⟨(R u93 Z1488 93),Z5297,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),(R Z5954 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3169 64),Z6594,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3564,(R Z6798 u68 68),(R u65 Z221 65)⟩,⟨Z1118,Z4562,Z7526,Z1118⟩,⟨Z1753,Z5449,Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z6172,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z504,Z3773,(R Z6933 u80 80),Z504⟩,⟨(R u72 Z1239 72),Z5077,Z7692,(R u72 Z1239 72)⟩,⟨Z1943,(R Z5575 u126 126),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z6322 u80 80) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z695,(R Z4182 u126 126),Z7257,Z695⟩,⟨Z1400,Z5203,Z1400,Z1400⟩,⟨Z2170,Z5724,Z2170,Z2170⟩,⟨Z2965,Z6484,Z2965,Z2965⟩⟩,⟨⟨Z968,Z4379,(R Z7412 u80 80),Z968⟩,⟨(R u29 Z1504 29),Z5327,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),(R Z5986 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3274 64),(R Z6638 u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,Z6696,(R u65 Z28 65)⟩,⟨Z1000,Z4442,(R Z7444 u80 80),Z1000⟩,⟨(R u29 Z1566 29),(R Z5361 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,(R Z6024 u68 68),Z2382,Z2382⟩⟩,⟨⟨(R u72 Z289 72),Z3633,(R (R Z6822 u68 68) u108 108),(R u72 Z289 72)⟩,⟨Z1149,(R Z4615 u126 126),Z7575,Z1149⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6218,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z557,Z3855,(R Z7076 u80 80),Z557⟩,⟨Z1323,Z5109,(R Z7741 u108 108),Z1323⟩,⟨(R u39 Z1983 39),Z5619,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6402,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u12 Z778 12),Z4231,Z7320,(R u12 Z778 12)⟩,⟨(R u12 Z1430 12),Z5240,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2214,Z5778,Z2214,Z2214⟩,⟨(R u124 Z3030 124),Z6536,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R Z6758 u68 68),(R u65 Z67 65)⟩,⟨Z1026,Z4495,(R (R Z7468 u80 80) u108 108),Z1026⟩,⟨(R u64 Z1625 64),(R Z5388 u126 126),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2424 109),Z6072,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z389 72),Z3682,(R Z6842 u68 68),(R u72 Z389 72)⟩,⟨Z1180,(R Z4688 u126 126),Z7637,Z1180⟩,⟨Z1834,Z5520,Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6256,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z575 12),Z3970,(R Z7188 u80 80),(R u12 Z575 12)⟩,⟨Z1353,Z5141,Z7782,Z1353⟩,⟨(R u39 Z2035 39),Z5657,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2844 56),Z6432,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4276,Z7348,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1473 29),(R Z5266 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2249 12),(R Z5852 u126 126),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6570,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R (R Z6784 u68 68) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4531,(R Z7505 u108 108),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5425,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2498 49),Z6132,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3735,(R (R Z6865 u68 68) u108 108),(R u12 Z460 12)⟩,⟨(R u56 Z1208 56),Z5060,(R Z7669 u108 108),(R u56 Z1208 56)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5549 u126 126),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z2662 124),(R Z6298 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4150,Z7224,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1384,Z5182,Z1384,Z1384⟩,⟨(R u109 Z2116 109),(R Z5700 u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6466 u108 108),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z932,Z4330,Z7385,Z932⟩,⟨(R u93 Z1492 93),(R Z5305 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),(R Z5962 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3216 64),Z6606,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z244,Z3574,(R Z6802 u68 68),Z244⟩,⟨Z1124,Z4568,Z7535,Z1124⟩,⟨Z1761,Z5457,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6186,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3799,(R Z6941 u80 80),(R Z508 u76 76)⟩,⟨Z1254,Z5082,Z7699,Z1254⟩,⟨Z1948,(R Z5586 u126 126),Z1948,Z1948⟩,⟨(R u56 Z2736 56),(R Z6328 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z719 u80 80),Z4190,Z7283,(R Z719 u80 80)⟩,⟨Z1407,Z5212,Z1407,Z1407⟩,⟨Z2182,Z5737,Z2182,Z2182⟩,⟨(R Z2970 u60 60),Z6498,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z983,Z4384,(R Z7417 u80 80),Z983⟩,⟨(R u29 Z1508 29),Z5334,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),(R Z5994 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z6646 u108 108),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3320,Z6660,(R u1 Z14 1)⟩,⟨Z989,(R Z4414 u126 126),(R Z7425 u80 80),Z989⟩,⟨(R u93 Z1529 93),Z5342,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2335 45),(R (R Z6002 u68 68) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3589,(R Z6809 u68 68),(R Z270 u8 8)⟩,⟨Z1135,(R Z4584 u126 126),(R Z7549 u108 108),Z1135⟩,⟨(R u39 Z1782 39),Z5464,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2525 49),Z6196,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3830,Z6987,(R u12 Z513 12)⟩,⟨(R u29 Z1267 29),Z5092,(R Z7713 u108 108),(R u29 Z1267 29)⟩,⟨Z1962,Z5598,Z1962,Z1962⟩,⟨Z2754,Z6350,Z2754,Z2754⟩⟩,⟨⟨Z729,Z4203,(R Z7296 u80 80),Z729⟩,⟨Z1412,(R Z5220 u126 126),Z1412,Z1412⟩,⟨Z2187,Z5746,Z2187,Z2187⟩,⟨(R u124 Z2987 124),(R Z6508 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3403,(R (R Z6733 u68 68) u80 80),(R u65 Z34 65)⟩,⟨Z1005,(R Z4462 u126 126),(R Z7449 u80 80),Z1005⟩,⟨(R u93 Z1581 93),(R Z5371 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6042 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z300,Z3644,(R Z6829 u68 68),Z300⟩,⟨Z1160,Z4655,(R Z7590 u108 108),Z1160⟩,⟨Z1823,Z5498,Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z6238,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3874,Z7124,(R Z563 u76 76)⟩,⟨Z1332,Z5116,(R Z7751 u108 108),Z1332⟩,⟨(R u39 Z1996 39),(R Z5636 u126 126),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2828,Z6410,Z2828,Z2828⟩⟩,⟨⟨Z787,(R Z4246 u126 126),Z7333,Z787⟩,⟨(R u124 Z1448 124),Z5249,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2235,Z5797,Z2235,Z2235⟩,⟨Z3037,(R Z6544 u108 108),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3488,(R Z6767 u68 68),(R Z87 u68 68)⟩,⟨(R Z1038 u68 68),Z4513,(R Z7479 u80 80),(R Z1038 u68 68)⟩,⟨(R Z1654 u128 128),Z5402,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2455 64),Z6086,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3707,(R (R Z6849 u68 68) u108 108),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1195,(R Z4703 u126 126),Z7646,Z1195⟩,⟨Z1843,(R Z5530 u126 126),Z1843,Z1843⟩,⟨(R u113 Z2605 113),(R Z6268 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4128,(R Z7196 u80 80),(R u12 Z580 12)⟩,⟨Z1358,Z5150,(R Z7799 u108 108),Z1358⟩,⟨(R u56 Z2047 56),Z5667,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6444,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z906,Z4290,Z7364,Z906⟩,⟨(R u29 Z1478 29),Z5272,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u12 Z2260 12),Z5886,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6580,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3536,(R (R Z6789 u68 68) u80 80),(R Z139 u68 68)⟩,⟨Z1095,Z4536,(R Z7515 u108 108),Z1095⟩,⟨Z1729,Z5433,Z1729,Z1729⟩,⟨(R u113 Z2508 113),Z6148,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3756,(R Z6871 u68 68),(R u12 Z473 12)⟩,⟨(R u56 Z1219 56),Z5066,Z7676,(R u56 Z1219 56)⟩,⟨(R u109 Z1917 109),(R Z5557 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2674 124),(R Z6310 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4164,Z7233,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1390,Z5194,Z1390,Z1390⟩,⟨Z2150,Z5711,Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z6474,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z942,Z4350,(R Z7401 u80 80),Z942⟩,⟨(R u93 Z1497 93),Z5317,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R (R Z5972 u68 68) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3261 u128 128),Z6616,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z6668,(R u65 Z21 65)⟩,⟨Z993,Z4420,(R Z7430 u80 80),Z993⟩,⟨(R Z1552 u126 126),Z5351,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2339 45),(R Z6010 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z281,Z3595,(R Z6813 u68 68),Z281⟩,⟨Z1142,Z4596,Z7557,Z1142⟩,⟨Z1800,Z5472,Z1800,Z1800⟩,⟨(R u49 Z2529 49),Z6204,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3843,Z7011,(R u12 Z522 12)⟩,⟨(R u93 Z1293 93),Z5097,Z7723,(R u93 Z1293 93)⟩,⟨Z1969,Z5607,Z1969,Z1969⟩,⟨(R (R Z2781 u120 120) u126 126),Z6366,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z748,Z4210,(R Z7302 u80 80),Z748⟩,⟨(R u12 Z1416 12),Z5228,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2198,(R Z5759 u126 126),Z2198,Z2198⟩,⟨Z3012,Z6516,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,(R Z6751 u68 68),(R u1 Z38 1)⟩,⟨Z1009,Z4470,(R Z7455 u80 80),Z1009⟩,⟨(R u93 Z1591 93),Z5376,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6054,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u72 Z329 72),Z3671,(R Z6833 u68 68),(R u72 Z329 72)⟩,⟨Z1170,(R Z4668 u126 126),Z7618,Z1170⟩,⟨Z1827,Z5509,Z1827,Z1827⟩,⟨(R u49 Z2577 49),Z6245,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z568 12),Z3879,Z7174,(R u12 Z568 12)⟩,⟨Z1341,Z5126,(R Z7769 u108 108),Z1341⟩,⟨(R u39 Z2001 39),Z5642,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6418,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4254,Z7337,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1457 124),(R Z5256 u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2239 u108 108),(R Z5809 u126 126),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3051,Z6552,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R Z6773 u68 68),(R u1 Z91 1)⟩,⟨Z1042,Z4518,(R Z7494 u108 108),Z1042⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5410 u126 126),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6106,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z429,Z3716,(R Z6853 u68 68),Z429⟩,⟨Z1199,Z4708,(R Z7653 u108 108),Z1199⟩,⟨Z1856,Z5537,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6278,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z584 12),Z4138,Z7202,(R u12 Z584 12)⟩,⟨Z1369,Z5156,Z7808,Z1369⟩,⟨(R u72 Z2074 72),Z5675,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u56 Z2853 56),Z6455,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z922,Z4296,Z7372,Z922⟩,⟨(R u93 Z1485 93),(R Z5283 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z5923,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6588,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3542,(R Z6795 u68 68),(R Z164 u8 8)⟩,⟨Z1111,Z4550,Z7519,Z1111⟩,⟨Z1737,Z5443,Z1737,Z1737⟩,⟨(R u113 Z2512 113),Z6158,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z492,Z3765,(R Z6878 u68 68),Z492⟩,⟨(R u72 Z1233 72),Z5072,Z7689,(R u72 Z1233 72)⟩,⟨Z1936,(R Z5570 u126 126),Z1936,Z1936⟩,⟨(R u113 Z2708 113),(R Z6318 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z692,Z4170,Z7245,Z692⟩,⟨Z1394,Z5199,Z1394,Z1394⟩,⟨Z2157,Z5719,Z2157,Z2157⟩,⟨Z2946,Z6479,Z2946,Z2946⟩⟩,⟨⟨Z959,(R Z4363 u126 126),(R Z7406 u80 80),Z959⟩,⟨(R u29 Z1501 29),Z5322,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R Z5982 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3268 64),(R Z6632 u108 108),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z6690,(R u65 Z25 65)⟩,⟨Z997,Z4427,(R Z7438 u80 80),Z997⟩,⟨(R u29 Z1556 29),Z5356,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),(R Z6018 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3616,(R Z6819 u68 68),(R u72 Z286 72)⟩,⟨Z1146,Z4603,(R Z7571 u108 108),Z1146⟩,⟨(R Z1814 u103 103),(R Z5479 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6212,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z551,Z3850,Z7056,Z551⟩,⟨Z1316,Z5104,Z7736,Z1316⟩,⟨Z1974,Z5612,Z1974,Z1974⟩,⟨(R Z2785 u126 126),Z6382,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z773 u80 80),Z4219,Z7309,(R Z773 u80 80)⟩,⟨Z1424,Z5235,Z1424,Z1424⟩,⟨Z2210,Z5773,Z2210,Z2210⟩,⟨Z3025,Z6526,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R Z6755 u68 68),(R u1 Z44 1)⟩,⟨Z1020,Z4490,(R Z7463 u80 80),Z1020⟩,⟨(R u93 Z1595 93),Z5383,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),Z6066,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3677,(R Z6839 u68 68),(R Z352 u103 103)⟩,⟨Z1175,Z4676,Z7633,Z1175⟩,⟨Z1831,Z5515,Z1831,Z1831⟩,⟨(R u49 Z2587 49),Z6250,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z572 12),Z3884,(R Z7181 u108 108),(R u12 Z572 12)⟩,⟨Z1348,(R Z5136 u126 126),(R Z7777 u108 108),Z1348⟩,⟨(R u39 Z2031 39),Z5653,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2841 56),Z6426,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4268,Z7345,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1470 29),Z5261,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2244,Z5842,Z2244,Z2244⟩,⟨(R u124 Z3093 124),Z6560,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R (R Z6780 u68 68) u80 80),(R u1 Z103 1)⟩,⟨(R u29 Z1056 29),Z4527,Z7501,(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5421,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6122,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,(R Z6859 u68 68),(R u65 Z447 65)⟩,⟨Z1203,Z5057,Z7662,Z1203⟩,⟨(R (R Z1868 u68 68) u108 108),Z5544,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2628,Z6286,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z588 12),Z4144,Z7211,(R u12 Z588 12)⟩,⟨Z1381,Z5172,(R Z7824 u108 108),Z1381⟩,⟨(R u45 Z2096 45),Z5693,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6462,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z927,Z4316,(R Z7380 u108 108),Z927⟩,⟨(R u93 Z1489 93),Z5298,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2309 45),(R Z5956 u68 68),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3170 64),Z6596,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3566,(R (R Z6799 u68 68) u108 108),(R u65 Z227 65)⟩,⟨Z1119,Z4563,Z7528,Z1119⟩,⟨Z1755,(R Z5452 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6178,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z505,Z3774,(R Z6934 u80 80),Z505⟩,⟨(R u72 Z1241 72),Z5078,Z7693,(R u72 Z1241 72)⟩,⟨Z1945,Z5576,Z1945,Z1945⟩,⟨(R u113 Z2720 113),(R (R Z6323 u80 80) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z696,(R Z4183 u126 126),(R Z7272 u108 108),Z696⟩,⟨Z1402,(R Z5206 u126 126),Z1402,Z1402⟩,⟨Z2171,Z5732,Z2171,Z2171⟩,⟨(R Z2967 u60 60),Z6486,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z971,Z4381,(R Z7413 u80 80),Z971⟩,⟨(R u29 Z1505 29),Z5329,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R Z5988 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z6640 u108 108),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,Z6702,(R u65 Z29 65)⟩,⟨Z1001,Z4448,(R Z7445 u80 80),Z1001⟩,⟨(R u29 Z1567 29),Z5363,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6030,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z290,Z3637,(R Z6823 u68 68),Z290⟩,⟨Z1151,Z4619,Z7580,Z1151⟩,⟨Z1819,(R Z5492 u126 126),Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6220,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3856,(R Z7077 u80 80),(R Z559 u76 76)⟩,⟨Z1327,Z5110,Z7742,Z1327⟩,⟨(R u39 Z1984 39),Z5620,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6403,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z780,Z4232,Z7321,Z780⟩,⟨Z1440,Z5242,Z1440,Z1440⟩,⟨Z2215,(R Z5781 u126 126),Z2215,Z2215⟩,⟨(R u124 Z3031 124),Z6538,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R Z6759 u68 68),(R u65 Z68 65)⟩,⟨Z1028,Z4496,(R (R Z7469 u80 80) u108 108),Z1028⟩,⟨(R u64 Z1626 64),Z5389,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2435,(R Z6074 u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z395 72),Z3683,(R Z6843 u68 68),(R u72 Z395 72)⟩,⟨Z1181,Z4691,Z7638,Z1181⟩,⟨Z1835,Z5522,Z1835,Z1835⟩,⟨(R u49 Z2591 49),Z6258,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z576 12),Z4122,(R Z7190 u80 80),(R u12 Z576 12)⟩,⟨Z1354,Z5142,Z7783,Z1354⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5658,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6434,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z883,Z4277,Z7349,Z883⟩,⟨(R u29 Z1474 29),Z5267,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2251 12),(R Z5855 u126 126),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6572,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3530,(R (R Z6785 u68 68) u80 80),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z4532,Z7506,(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2499 49),Z6134,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u12 Z462 12),Z3737,(R (R Z6866 u68 68) u108 108),(R u12 Z462 12)⟩,⟨(R u56 Z1210 56),Z5061,(R Z7670 u108 108),(R u56 Z1210 56)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5550,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 Z2663 124),(R Z6300 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4151,Z7227,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1385,(R Z5185 u126 126),Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z5701,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2863 56),(R Z6468 u108 108),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z933,Z4332,Z7388,Z933⟩,⟨(R u93 Z1493 93),Z5306,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R Z5964 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,Z6608,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z247,Z3575,(R Z6803 u68 68),Z247⟩,⟨Z1125,Z4572,(R Z7539 u108 108),Z1125⟩,⟨Z1762,Z5458,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z6188,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3813,(R Z6942 u80 80),(R Z509 u76 76)⟩,⟨(R u29 Z1255 29),Z5083,Z7700,(R u29 Z1255 29)⟩,⟨Z1949,Z5587,Z1949,Z1949⟩,⟨(R u56 Z2747 56),(R Z6330 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4192,Z7284,(R Z720 u80 80)⟩,⟨Z1408,Z5213,Z1408,Z1408⟩,⟨(R Z2183 u108 108),Z5738,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2972 u60 60),Z6500,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z984,Z4388,(R Z7418 u80 80),Z984⟩,⟨(R u29 Z1509 29),Z5335,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R Z5996 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R Z3287 u60 60) 64),(R Z6648 u108 108),(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z6662,(R u1 Z18 1)⟩,⟨Z990,(R Z4415 u126 126),(R (R Z7427 u80 80) u108 108),Z990⟩,⟨(R u93 Z1531 93),Z5345,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),(R (R Z6004 u68 68) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z275 72),Z3591,(R Z6810 u68 68),(R u72 Z275 72)⟩,⟨Z1136,Z4587,Z7552,Z1136⟩,⟨(R u39 Z1783 39),Z5467,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2526 49),Z6198,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z516 12),Z3831,(R Z6994 u108 108),(R u12 Z516 12)⟩,⟨(R u93 Z1281 93),Z5093,(R Z7714 u108 108),(R u93 Z1281 93)⟩,⟨Z1963,Z5601,Z1963,Z1963⟩,⟨Z2759,Z6354,Z2759,Z2759⟩⟩,⟨⟨Z745,Z4204,(R Z7298 u80 80),Z745⟩,⟨Z1413,Z5222,Z1413,Z1413⟩,⟨(R Z2188 u108 108),(R Z5752 u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2988 124),Z6510,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R Z6748 u68 68),Z35⟩,⟨Z1006,(R Z4463 u126 126),(R Z7450 u80 80),Z1006⟩,⟨(R u93 Z1582 93),Z5372,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z6046,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3649,(R Z6830 u68 68),(R u39 Z320 39)⟩,⟨Z1165,Z4656,Z7593,Z1165⟩,⟨Z1824,(R Z5501 u126 126),Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z6241,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z564,Z3875,(R Z7152 u108 108),Z564⟩,⟨Z1333,Z5117,Z7754,Z1333⟩,⟨(R u39 Z1998 39),Z5637,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2831,Z6412,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z789 12),(R Z4247 u126 126),Z7334,(R u12 Z789 12)⟩,⟨Z1450,Z5251,Z1450,Z1450⟩,⟨(R Z2236 u108 108),(R Z5800 u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3038,Z6546,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R Z6768 u68 68),Z88⟩,⟨(R Z1039 u68 68),Z4514,(R Z7481 u80 80),(R Z1039 u68 68)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5403,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2457,Z6088,Z2457,Z2457⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3708,(R Z6850 u68 68),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1196,(R Z4704 u126 126),Z7647,Z1196⟩,⟨Z1845,Z5532,Z1845,Z1845⟩,⟨(R u113 Z2612 113),Z6270,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z581 12),Z4130,(R Z7197 u80 80),(R u12 Z581 12)⟩,⟨Z1359,Z5151,(R Z7800 u108 108),Z1359⟩,⟨Z2067,(R Z5670 u126 126),Z2067,Z2067⟩,⟨(R u56 Z2850 56),Z6450,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z907,Z4292,Z7365,Z907⟩,⟨(R u29 Z1479 29),(R Z5275 u126 126),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2298 45),Z5899,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6582,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3538,(R (R Z6790 u68 68) u80 80),(R u12 Z149 12)⟩,⟨Z1101,(R Z4546 u126 126),Z7516,Z1101⟩,⟨Z1730,Z5434,Z1730,Z1730⟩,⟨(R u113 Z2509 113),Z6150,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3758,(R Z6874 u68 68),(R u12 Z475 12)⟩,⟨Z1229,Z5067,Z7678,Z1229⟩,⟨(R Z1920 u103 103),Z5558,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u120 120),(R Z6312 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4167,Z7234,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1391,Z5196,Z1391,Z1391⟩,⟨Z2151,Z5712,Z2151,Z2151⟩,⟨(R u113 Z2933 113),Z6475,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z943,Z4351,(R Z7403 u80 80),Z943⟩,⟨(R u93 Z1498 93),Z5318,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),(R Z5974 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z6620,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,Z6674,(R u65 Z22 65)⟩,⟨Z994,Z4422,(R Z7431 u80 80),Z994⟩,⟨Z1553,Z5352,Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R Z6012 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z282,Z3613,(R Z6814 u68 68),Z282⟩,⟨Z1143,Z4599,Z7567,Z1143⟩,⟨Z1811,Z5474,Z1811,Z1811⟩,⟨(R u49 Z2530 49),(R Z6206 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z524,Z3845,(R Z7017 u108 108),Z524⟩,⟨Z1304,(R Z5100 u126 126),Z7733,Z1304⟩,⟨Z1971,Z5608,Z1971,Z1971⟩,⟨(R (R Z2782 u120 120) u126 126),Z6368,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z750,Z4211,(R Z7303 u80 80),Z750⟩,⟨Z1418,Z5229,Z1418,Z1418⟩,⟨Z2199,Z5760,Z2199,Z2199⟩,⟨Z3018,Z6518,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R Z6752 u68 68),(R u1 Z39 1)⟩,⟨Z1016,Z4471,(R Z7456 u80 80),Z1016⟩,⟨(R u93 Z1592 93),Z5377,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z6056,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z331 72),Z3672,(R Z6834 u68 68),(R u72 Z331 72)⟩,⟨Z1171,Z4671,Z7619,Z1171⟩,⟨Z1828,Z5511,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6246,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z569 12),Z3881,Z7175,(R u12 Z569 12)⟩,⟨Z1344,Z5128,Z7770,Z1344⟩,⟨(R u39 Z2002 39),(R Z5645 u126 126),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6420,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4257,Z7338,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1460 u76 76),Z5257,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2240 u108 108),(R Z5816 u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3080 124),Z6554,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R Z6774 u68 68),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4519,Z7495,(R u29 Z1044 29)⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6112 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z3718,(R (R Z6856 u68 68) u108 108),(R u65 Z434 65)⟩,⟨Z1200,(R Z4730 u126 126),Z7654,Z1200⟩,⟨(R Z1865 u108 108),(R Z5540 u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2616 113),Z6280,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z585 12),Z4139,Z7203,(R u12 Z585 12)⟩,⟨Z1370,Z5159,(R Z7818 u108 108),Z1370⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5678 u126 126),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6456,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z924,(R Z4306 u126 126),(R Z7377 u108 108),Z924⟩,⟨(R u93 Z1486 93),Z5293,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2304 45),Z5939,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6590,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3543,(R Z6796 u68 68),(R u1 Z195 1)⟩,⟨Z1114,Z4551,Z7522,Z1114⟩,⟨Z1749,Z5444,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z6162,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z502,Z3767,Z6905,Z502⟩,⟨(R u72 Z1235 72),Z5075,(R Z7690 u108 108),(R u72 Z1235 72)⟩,⟨Z1937,Z5571,Z1937,Z1937⟩,⟨(R u113 Z2713 113),(R Z6319 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z693,Z4171,Z7248,Z693⟩,⟨Z1395,Z5201,Z1395,Z1395⟩,⟨Z2158,Z5720,Z2158,Z2158⟩,⟨Z2953,Z6480,Z2953,Z2953⟩⟩,⟨⟨Z960,Z4366,(R Z7407 u80 80),Z960⟩,⟨(R u29 Z1502 29),(R Z5325 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),(R Z5983 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z6634 u108 108),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z6692,(R u65 Z26 65)⟩,⟨Z998,Z4430,(R Z7439 u80 80),Z998⟩,⟨(R u29 Z1564 29),Z5357,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),(R Z6020 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3620,(R Z6820 u68 68),(R u72 Z287 72)⟩,⟨Z1147,Z4604,Z7572,Z1147⟩,⟨Z1815,Z5480,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6214,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z555,Z3852,(R Z7072 u80 80),Z555⟩,⟨Z1321,Z5105,Z7737,Z1321⟩,⟨Z1975,(R Z5615 u126 126),Z1975,Z1975⟩,⟨(R (R Z2786 u120 120) u126 126),Z6386,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4227,Z7314,(R Z774 u80 80)⟩,⟨(R u12 Z1425 12),Z5236,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2211,Z5774,Z2211,Z2211⟩,⟨(R u124 Z3026 124),Z6528,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R Z6756 u68 68),(R u1 Z45 1)⟩,⟨Z1022,Z4492,(R Z7464 u80 80),Z1022⟩,⟨Z1606,Z5384,Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z6068,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z382 72),Z3679,(R Z6840 u68 68),(R u72 Z382 72)⟩,⟨Z1177,(R Z4686 u126 126),Z7634,Z1177⟩,⟨Z1832,Z5516,Z1832,Z1832⟩,⟨(R u49 Z2588 49),Z6252,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z573 12),Z3885,Z7183,(R u12 Z573 12)⟩,⟨Z1349,Z5138,(R Z7778 u108 108),Z1349⟩,⟨(R u39 Z2032 39),Z5654,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6428,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4270,(R Z7346 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1471 29),Z5262,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2246 12),(R Z5845 u126 126),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6562,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R (R Z6782 u68 68) u80 80),(R u1 Z104 1)⟩,⟨(R u29 Z1057 29),Z4528,Z7502,(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),Z6126,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z455,Z3724,(R (R Z6863 u68 68) u108 108),Z455⟩,⟨(R u56 Z1205 56),Z5058,(R Z7667 u108 108),(R u56 Z1205 56)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5545,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2647 56),Z6288,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z618,Z4146,Z7212,Z618⟩,⟨Z1382,(R Z5176 u126 126),(R Z7825 u108 108),Z1382⟩,⟨(R u109 Z2110 109),(R Z5696 u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6463,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z930,Z4326,Z7383,Z930⟩,⟨(R u93 Z1490 93),(R Z5301 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2310 45),(R Z5958 u68 68),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3183,(R Z6602 u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3570,(R Z6800 u68 68),(R u65 Z232 65)⟩,⟨Z1121,Z4564,(R Z7532 u108 108),Z1121⟩,⟨Z1759,Z5454,Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z6182,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3793,(R Z6935 u80 80),(R Z506 u76 76)⟩,⟨(R u72 Z1244 72),Z5079,Z7694,(R u72 Z1244 72)⟩,⟨Z1946,(R Z5579 u126 126),Z1946,Z1946⟩,⟨Z2731,(R (R Z6324 u80 80) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z714,Z4187,(R Z7273 u108 108),Z714⟩,⟨Z1403,Z5207,Z1403,Z1403⟩,⟨Z2179,Z5733,Z2179,Z2179⟩,⟨(R Z2968 u60 60),Z6494,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z972,Z4382,(R Z7415 u80 80),Z972⟩,⟨(R u29 Z1506 29),Z5330,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),(R Z5990 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z6642 u108 108),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3372,(R (R Z6716 u68 68) u80 80),(R u65 Z30 65)⟩,⟨Z1002,Z4450,(R (R Z7446 u80 80) u108 108),Z1002⟩,⟨(R u29 Z1568 29),Z5366,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6034,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z292,Z3639,(R Z6824 u68 68),Z292⟩,⟨Z1154,Z4620,(R Z7581 u108 108),Z1154⟩,⟨Z1820,Z5493,Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z6222,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3861,(R Z7078 u80 80),(R Z560 u76 76)⟩,⟨Z1328,(R Z5113 u126 126),(R Z7748 u108 108),Z1328⟩,⟨(R u39 Z1987 39),(R Z5623 u126 126),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2796 56),Z6404,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z781,Z4234,Z7323,Z781⟩,⟨Z1441,(R Z5245 u126 126),Z1441,Z1441⟩,⟨Z2229,Z5782,Z2229,Z2229⟩,⟨(R u124 Z3032 124),Z6540,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R (R Z6764 u68 68) u80 80),(R u65 Z69 65)⟩,⟨Z1030,(R Z4506 u126 126),(R (R Z7470 u80 80) u108 108),Z1030⟩,⟨Z1627,Z5397,Z1627,Z1627⟩,⟨(R u64 Z2452 64),Z6078,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3684,(R Z6844 u68 68),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1184,Z4692,Z7640,Z1184⟩,⟨Z1836,Z5525,Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z6260,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z577 12),Z4123,(R Z7191 u80 80),(R u12 Z577 12)⟩,⟨Z1355,Z5143,Z7787,Z1355⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5661 u126 126),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2846 56),Z6436,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z894,Z4280,Z7356,Z894⟩,⟨(R u29 Z1475 29),Z5268,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,Z5856,Z2253,Z2253⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z6574 u108 108),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R (R (R Z6786 u68 68) u80 80) u108 108),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z4533,Z7507,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5429 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6138,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u12 Z470 12),Z3738,(R (R Z6867 u68 68) u108 108),(R u12 Z470 12)⟩,⟨Z1212,Z5062,Z7673,Z1212⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5552,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2664,(R Z6302 u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4152,Z7229,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1386,Z5186,Z1386,Z1386⟩,⟨(R u109 Z2122 109),(R Z5707 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6470,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z934,Z4334,(R Z7398 u80 80),Z934⟩,⟨(R u93 Z1494 93),(R Z5312 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R Z5966 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),Z6610,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z255,Z3577,(R Z6806 u68 68),Z255⟩,⟨Z1132,(R Z4581 u126 126),(R Z7546 u108 108),Z1132⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨Z2522,Z6190,Z2522,Z2522⟩⟩,⟨⟨Z510,Z3823,Z6973,Z510⟩,⟨(R u29 Z1260 29),(R Z5086 u126 126),(R Z7705 u108 108),(R u29 Z1260 29)⟩,⟨Z1950,Z5589,Z1950,Z1950⟩,⟨(R u56 Z2748 56),(R Z6334 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4194,(R Z7293 u80 80),(R Z721 u80 80)⟩,⟨Z1409,Z5215,Z1409,Z1409⟩,⟨(R Z2184 u108 108),(R Z5741 u126 126),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2975 124),Z6502,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z985,Z4402,(R Z7419 u80 80),Z985⟩,⟨(R u29 Z1510 29),(R Z5338 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),(R Z5998 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,Z6654,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3326,Z6664,(R u65 Z19 65)⟩,⟨Z991,Z4418,(R Z7428 u80 80),Z991⟩,⟨(R u93 Z1532 93),Z5347,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),(R Z6006 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3593,(R (R Z6811 u68 68) u108 108),(R u72 Z276 72)⟩,⟨Z1137,Z4588,Z7553,Z1137⟩,⟨Z1789,Z5468,Z1789,Z1789⟩,⟨(R u49 Z2527 49),Z6200,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3832,(R Z7002 u108 108),(R u12 Z518 12)⟩,⟨(R u93 Z1286 93),Z5095,(R Z7715 u108 108),(R u93 Z1286 93)⟩,⟨Z1966,Z5603,Z1966,Z1966⟩,⟨Z2770,Z6358,Z2770,Z2770⟩⟩,⟨⟨Z746,Z4207,(R (R Z7300 u80 80) u108 108),Z746⟩,⟨Z1414,Z5224,Z1414,Z1414⟩,⟨Z2189,Z5754,Z2189,Z2189⟩,⟨(R Z2997 u126 126),Z6512,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R (R Z6749 u68 68) u80 80),(R u1 Z36 1)⟩,⟨Z1007,Z4466,(R Z7453 u80 80),Z1007⟩,⟨(R u93 Z1583 93),Z5373,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z6050,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3651,(R Z6831 u68 68),(R Z321 u8 8)⟩,⟨Z1167,(R Z4666 u126 126),(R Z7612 u108 108),Z1167⟩,⟨Z1825,Z5502,Z1825,Z1825⟩,⟨Z2575,Z6242,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z566 12),Z3876,Z7163,(R u12 Z566 12)⟩,⟨Z1335,Z5122,Z7755,Z1335⟩,⟨(R u39 Z1999 39),Z5638,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6414,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z790 12),Z4250,Z7335,(R u12 Z790 12)⟩,⟨(R u124 Z1452 124),Z5252,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2237 u108 108),(R Z5805 u126 126),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3043,Z6548,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R Z6770 u68 68),(R u1 Z89 1)⟩,⟨(R Z1040 u68 68),Z4515,Z7489,(R Z1040 u68 68)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5406 u126 126),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6092,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3710,(R Z6851 u68 68),(R u1 Z408 1)⟩,⟨Z1197,Z4706,Z7648,Z1197⟩,⟨Z1847,Z5533,Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6272,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z582 12),Z4132,(R Z7198 u80 80),(R u12 Z582 12)⟩,⟨Z1360,Z5152,Z7803,Z1360⟩,⟨(R u72 Z2069 72),Z5671,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6452,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z920,Z4294,(R Z7370 u108 108),Z920⟩,⟨(R u29 Z1483 29),Z5276,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z5902,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6584,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3539,(R Z6793 u68 68),(R u12 Z155 12)⟩,⟨Z1107,(R Z4547 u126 126),Z7517,Z1107⟩,⟨Z1735,Z5438,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6154,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z478,Z3759,(R Z6875 u68 68),Z478⟩,⟨(R u72 Z1230 72),Z5068,Z7679,(R u72 Z1230 72)⟩,⟨Z1924,Z5566,Z1924,Z1924⟩,⟨Z2681,(R Z6314 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z671,Z4168,(R Z7241 u108 108),Z671⟩,⟨Z1392,Z5197,Z1392,Z1392⟩,⟨Z2152,(R Z5715 u126 126),Z2152,Z2152⟩,⟨(R u113 Z2934 113),Z6476,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z944,Z4352,(R (R Z7404 u80 80) u108 108),Z944⟩,⟨(R u93 Z1499 93),Z5320,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),(R Z5978 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6624,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z6676,(R u65 Z23 65)⟩,⟨Z995,Z4424,(R Z7434 u80 80),Z995⟩,⟨(R u29 Z1554 29),Z5353,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R Z6014 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3614,(R Z6815 u68 68),(R u72 Z284 72)⟩,⟨Z1144,Z4600,Z7569,Z1144⟩,⟨(R Z1812 u103 103),Z5475,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6208 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z531,Z3847,Z7022,Z531⟩,⟨Z1307,Z5101,(R Z7734 u108 108),Z1307⟩,⟨Z1972,Z5610,Z1972,Z1972⟩,⟨(R Z2783 u120 120),(R Z6374 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4215,(R Z7305 u80 80),(R Z771 u80 80)⟩,⟨(R u12 Z1419 12),Z5230,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2203,Z5769,Z2203,Z2203⟩,⟨(R Z3020 u60 60),Z6520,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R Z6753 u68 68),(R u1 Z41 1)⟩,⟨Z1017,Z4476,(R Z7457 u80 80),Z1017⟩,⟨(R u93 Z1593 93),(R Z5380 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z6058,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z332 72),Z3674,(R Z6835 u68 68),(R u72 Z332 72)⟩,⟨Z1172,Z4672,Z7620,Z1172⟩,⟨Z1829,Z5512,Z1829,Z1829⟩,⟨(R u49 Z2579 49),Z6247,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z570 12),Z3882,Z7176,(R u12 Z570 12)⟩,⟨Z1345,Z5129,Z7771,Z1345⟩,⟨(R u39 Z2003 39),Z5646,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6422 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4262,Z7339,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1468 29),Z5258,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z5838,Z2241,Z2241⟩,⟨(R u124 Z3082 124),Z6556,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R Z6775 u68 68),(R u1 Z100 1)⟩,⟨(R u29 Z1050 29),Z4520,Z7496,(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5417 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6114,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R Z6857 u68 68),(R u65 Z441 65)⟩,⟨Z1201,(R Z4731 u126 126),Z7655,Z1201⟩,⟨(R (R Z1866 u68 68) u108 108),Z5541,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2617 113),Z6282,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z586 12),Z4140,Z7204,(R u12 Z586 12)⟩,⟨Z1376,Z5160,(R Z7819 u108 108),Z1376⟩,⟨Z2083,Z5687,Z2083,Z2083⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6458,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z925,Z4310,(R Z7378 u108 108),Z925⟩,⟨(R u93 Z1487 93),(R Z5296 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),Z5942,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6592,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3563,(R Z6797 u68 68),(R u1 Z200 1)⟩,⟨Z1117,Z4552,(R Z7524 u108 108),Z1117⟩,⟨Z1751,Z5448,Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z6170,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z503,Z3771,(R Z6932 u80 80),Z503⟩,⟨Z1238,Z5076,Z7691,Z1238⟩,⟨Z1940,Z5572,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R (R Z6321 u80 80) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z694,Z4172,Z7249,Z694⟩,⟨Z1396,Z5202,Z1396,Z1396⟩,⟨Z2159,(R Z5723 u126 126),Z2159,Z2159⟩,⟨Z2964,Z6482,Z2964,Z2964⟩⟩,⟨⟨Z967,Z4378,(R Z7411 u80 80),Z967⟩,⟨(R u29 Z1503 29),Z5326,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),(R Z5984 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z6636 u108 108),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,Z6694,(R u65 Z27 65)⟩,⟨Z999,Z4432,(R Z7440 u80 80),Z999⟩,⟨(R u29 Z1565 29),Z5358,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),(R Z6022 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3632,(R Z6821 u68 68),(R u72 Z288 72)⟩,⟨Z1148,(R Z4614 u126 126),Z7573,Z1148⟩,⟨(R Z1817 u103 103),Z5488,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6216,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z556,Z3854,(R (R Z7075 u80 80) u108 108),Z556⟩,⟨Z1322,Z5108,Z7738,Z1322⟩,⟨Z1976,Z5616,Z1976,Z1976⟩,⟨Z2787,Z6390,Z2787,Z2787⟩⟩,⟨⟨Z776,Z4230,Z7315,Z776⟩,⟨(R u12 Z1427 12),Z5237,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2212,(R Z5777 u126 126),Z2212,Z2212⟩,⟨(R u124 Z3029 124),Z6534,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R (R Z6757 u68 68) u108 108),(R u65 Z66 65)⟩,⟨Z1024,Z4494,(R Z7465 u80 80),Z1024⟩,⟨(R u64 Z1624 64),Z5385,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2421 109),Z6070,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z383 72),Z3680,(R (R Z6841 u68 68) u108 108),(R u72 Z383 72)⟩,⟨Z1178,(R Z4687 u126 126),(R Z7636 u108 108),Z1178⟩,⟨Z1833,(R Z5519 u126 126),Z1833,Z1833⟩,⟨(R u49 Z2589 49),Z6254,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z574 12),Z3888,Z7185,(R u12 Z574 12)⟩,⟨Z1350,Z5139,(R Z7779 u108 108),Z1350⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5656,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2843 56),Z6430,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4274,Z7347,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1472 29),Z5263,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2247,Z5846,Z2247,Z2247⟩,⟨(R (R u124 Z3100 124) u128 128),Z6564,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R (R Z6783 u68 68) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z4530,Z7503,(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5424,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6130,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z459,Z3733,(R (R Z6864 u68 68) u108 108),Z459⟩,⟨Z1206,Z5059,(R Z7668 u108 108),Z1206⟩,⟨(R (R Z1870 u68 68) u108 108),Z5546,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2652 u60 60),(R Z6294 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4147,Z7215,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1383,(R Z5181 u126 126),Z7833,Z1383⟩,⟨(R u109 Z2115 109),Z5697,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2859 56),Z6464,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z931,Z4328,Z7384,Z931⟩,⟨(R u93 Z1491 93),Z5302,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),(R Z5960 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R Z6604 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3572,(R Z6801 u68 68),(R u65 Z233 65)⟩,⟨Z1122,Z4567,Z7533,Z1122⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6184,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3794,(R Z6940 u80 80),(R Z507 u76 76)⟩,⟨(R Z1249 u120 120),Z5081,(R Z7698 u108 108),(R Z1249 u120 120)⟩,⟨Z1947,Z5580,Z1947,Z1947⟩,⟨Z2734,(R Z6326 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z718 u80 80),Z4188,Z7279,(R Z718 u80 80)⟩,⟨Z1406,Z5211,Z1406,Z1406⟩,⟨Z2180,(R Z5736 u126 126),Z2180,Z2180⟩,⟨(R Z2969 u60 60),Z6496,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z979,Z4383,(R (R Z7416 u80 80) u108 108),Z979⟩,⟨(R u29 Z1507 29),Z5331,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R Z5992 u68 68),Z2329,Z2329⟩,⟨(R u64 Z3280 64),(R Z6644 u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R Z6721 u68 68),(R u65 Z31 65)⟩,⟨Z1003,Z4451,(R Z7447 u80 80),Z1003⟩,⟨(R u29 Z1569 29),Z5367,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z6036,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z293,Z3641,(R Z6825 u68 68),Z293⟩,⟨Z1155,Z4651,Z7582,Z1155⟩,⟨Z1821,Z5494,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z6228,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3866,Z7091,(R Z561 u76 76)⟩,⟨Z1329,Z5114,(R Z7749 u108 108),Z1329⟩,⟨(R u39 Z1990 39),Z5632,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6406,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u12 Z783 12),Z4235,Z7327,(R u12 Z783 12)⟩,⟨(R u124 Z1443 124),Z5247,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2232,(R Z5788 u126 126),Z2232,Z2232⟩,⟨(R u124 Z3033 124),(R Z6541 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R Z6765 u68 68),(R u65 Z70 65)⟩,⟨Z1033,(R Z4507 u126 126),(R Z7474 u80 80),Z1033⟩,⟨Z1643,Z5398,Z1643,Z1643⟩,⟨Z2453,Z6080,Z2453,Z2453⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3686,(R Z6845 u68 68),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1190,(R Z4701 u126 126),Z7643,Z1190⟩,⟨Z1837,Z5526,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6262,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z578 12),Z4124,(R Z7192 u80 80),(R u12 Z578 12)⟩,⟨Z1356,(R Z5146 u126 126),(R Z7797 u108 108),Z1356⟩,⟨(R u56 Z2042 56),Z5663,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2847 56),Z6440,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z895,Z4286,Z7357,Z895⟩,⟨(R u29 Z1476 29),Z5270,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2255 12),(R Z5862 u126 126),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z6576 u108 108),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3533,(R (R Z6787 u68 68) u80 80),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),Z4534,Z7509,(R u93 Z1083 93)⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z6142 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3739,(R Z6869 u68 68),(R u12 Z471 12)⟩,⟨(R u56 Z1214 56),Z5063,Z7674,(R u56 Z1214 56)⟩,⟨(R u109 Z1905 109),Z5553,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2668 124),(R Z6304 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4155,(R Z7231 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1388,(R Z5192 u126 126),Z1388,Z1388⟩,⟨Z2133,Z5708,Z2133,Z2133⟩,⟨(R u49 Z2901 49),Z6471,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z936,Z4336,(R Z7399 u80 80),Z936⟩,⟨(R u93 Z1495 93),Z5313,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R Z5968 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3259 u128 128),Z6612,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z256,Z3578,(R Z6807 u68 68),Z256⟩,⟨Z1133,(R Z4582 u126 126),(R Z7547 u108 108),Z1133⟩,⟨Z1765,(R Z5462 u126 126),Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z6192,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3826,Z6982,(R Z511 u76 76)⟩,⟨(R u29 Z1261 29),Z5089,Z7707,(R u29 Z1261 29)⟩,⟨Z1954,Z5593,Z1954,Z1954⟩,⟨(R u56 Z2749 56),(R Z6336 u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z722,Z4196,(R Z7294 u80 80),Z722⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨(R Z2185 u108 108),Z5742,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2976 124),Z6504,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z986,Z4403,(R Z7423 u80 80),Z986⟩,⟨(R u93 Z1527 93),Z5339,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),(R Z6000 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3318,Z6656,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36270 ok36270)
