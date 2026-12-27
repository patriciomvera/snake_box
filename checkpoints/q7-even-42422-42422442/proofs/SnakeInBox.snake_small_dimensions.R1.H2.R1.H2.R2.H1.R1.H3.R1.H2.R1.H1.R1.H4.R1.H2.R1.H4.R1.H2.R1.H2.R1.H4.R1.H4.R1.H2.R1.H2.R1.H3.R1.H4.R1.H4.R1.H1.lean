import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s37147 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195149) (lf 1108015258960576620) (lf 90117)) (node (lf 11142328850567594852390) (lf 1335374) (lf 9002839852772854530070) (lf 11142328850567594852390)) (node (lf 48933703852041) (lf 9372062974519473537064) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 1144037459110920270) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863536651) (lf 3227973) (lf 891803990382395400) (lf 43433863536651)) (node (lf 9002857885867424759956) (lf 8264952078723155656732) (lf 8560118003799113007142) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 7822284274044454305838) (lf 14295916691) (lf 14295916691)) (node (lf 1941613) (lf 10401988620) (lf 1941613) (lf 1941613))) (node (node (lf 1261056277933621256) (lf 3277173) (lf 882795691481792524) (lf 1261056277933621256)) (node (lf 9150449853405433594024) (lf 8264952079822667284510) (lf 8781695123058330501190) (lf 9150449853405433594024)) (node (lf 5973401673) (lf 8855446060660679245876) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 1130538756333289492) (lf 2007157) (lf 2007157))) (node (node (lf 56628540203047) (lf 1144008874291871788) (lf 1044943972181000206) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 8855220874082240544808) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 7896161332227578953792) (lf 6510338079) (lf 6510338079)) (node (lf 66528306077785) (lf 1130531062167699512) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 127550328242184) (lf 7158066364012550996100)) (node (lf 16174669993) (lf 14362632278) (lf 8707908120375079010326) (lf 16174669993)) (node (lf 13758980235) (lf 7822284272944942678060) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 136353669906516) (lf 15638257831) (lf 15638257831))) (node (node (lf 3557007381) (lf 3178833) (lf 891820483057057800) (lf 3557007381)) (node (lf 101717107957927) (lf 1116978477548552220) (lf 8707908129171172032550) (lf 101717107957927)) (node (lf 119311307530389) (lf 954858784151945262) (lf 119311307530389) (lf 119311307530389)) (node (lf 1957999) (lf 138004279394316) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 3506559) (lf 108857020432396) (lf 1302559)) (node (lf 1548459) (lf 9371810767442782191646) (lf 9003056061838852423768) (lf 1548459)) (node (lf 123709622493385) (lf 8265042165009354391606) (lf 123709622493385) (lf 123709622493385)) (node (lf 1103514964915290292) (lf 1130531059885998102) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 57727112241189) (lf 864791188510081078) (lf 675621313334919188) (lf 57727112241189)) (node (lf 46734412128261) (lf 7379562412976084877352) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510288977) (lf 131954281152576) (lf 6510288977) (lf 6510288977)) (node (lf 1121531563521933528) (lf 1071964473856475204) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1105927) (lf 3326247) (lf 738671705165299720) (lf 1105927)) (node (lf 7717953587) (lf 1144050657881211000) (lf 7969822192339821985828) (lf 7717953587)) (node (lf 1062970472097464516) (lf 11543363628) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66527500509225) (lf 10401972232) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2080563219) (lf 3391835) (lf 134148203872264) (lf 2080563219)) (node (lf 9076653869361651925158) (lf 136349911810076) (lf 8781541992974418231352) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9371954891426951331886) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 108862053597198) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1843393) (lf 10940022812) (lf 1071938082556772366) (lf 1843393)) (node (lf 4362575917) (lf 1116979577060179998) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 8265105215404137693238) (lf 1810643) (lf 1810643)) (node (lf 136905775538391) (lf 137999715794980) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 128105521160359) (lf 12885450816) (lf 8707691946493453205524) (lf 128105521160359)) (node (lf 1630279) (lf 109962437656616) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 116561655005256) (lf 1990885) (lf 1990885)) (node (lf 1148555360443547838) (lf 138003205521488) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2751537157) (lf 3522871) (lf 82468740972552) (lf 2751537157)) (node (lf 93089501971846011145191444) (lf 7822176177757792567324) (lf 1071946878650286116) (lf 93089501971846011145191444)) (node (lf 62127843434569) (lf 139649520484396) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905372803241) (lf 108862053597192) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 963870386419851398) (lf 3211625) (lf 108856348885004) (lf 963870386419851398)) (node (lf 4362543157) (lf 8855211861385427648542) (lf 972885277557784644) (lf 4362543157)) (node (lf 118211661586583) (lf 8265006135112823734324) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129722695761) (lf 1130494775867523092) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88255274414894044026257412) (lf 10603749406) (lf 828753594659684366) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 136350046027806) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 8855337980866691924032) (lf 6510321741) (lf 6510321741)) (node (lf 9150697582724241866934) (lf 1130531060959739942) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11068532865973856059404) (lf 1144024264971190339) (lf 6125057705276382412822) (lf 11068532865973856059404)) (node (lf 48933166964805) (lf 1144006672785195048) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 8855446073854818779212) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1130534362850115672) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1108016360619688046) (lf 1138821)) (node (lf 11745452199) (lf 139651063988302) (lf 7969885235038023893014) (lf 11745452199)) (node (lf 119310502125765) (lf 9150368781461153497132) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 16643981390) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961593105864873598982) (lf 3162439) (lf 1062940778772611080) (lf 9961593105864873598982)) (node (lf 1499191) (lf 7822284264148849655836) (lf 8560172046994641551398) (lf 1499191)) (node (lf 1744981) (lf 9150449847353957941294) (lf 1744981) (lf 1744981)) (node (lf 110016382146554406048989228) (lf 90170355646476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1286299) (lf 3211639) (lf 1062939679260966924) (lf 1286299)) (node (lf 1116998273120764072) (lf 819741998834958366) (lf 1062968266563715152) (lf 1116998273120764072)) (node (lf 5973385289) (lf 136351522422836) (lf 5973385289) (lf 5973385289)) (node (lf 13724918087124272185396) (lf 828744803063103510) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 88859811120685952352403462) (lf 95668451000366) (lf 127550328799246) (lf 88859811120685952352403462)) (node (lf 1581245) (lf 7379508369780556333096) (lf 1581245) (lf 1581245)) (node (lf 8523604047) (lf 116561118134336) (lf 8523604047) (lf 8523604047)) (node (lf 8120901689) (lf 1130534360702631992) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 91262015356936) (lf 2483101701)) (node (lf 1417385) (lf 15033172003) (lf 9076870023447705403414) (lf 1417385)) (node (lf 59928820162629) (lf 9150449846254446313516) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 131955757547606) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 3342673) (lf 1062957271447273480) (lf 99516339626131)) (node (lf 105015777091735) (lf 8855392004271011168284) (lf 9003074048749571244070) (lf 105015777091735)) (node (lf 134704738771141) (lf 11677581358) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826572574767) (lf 138004682096652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551960982613777399822) (lf 3309953) (lf 118753162035212) (lf 10551960982613777399822)) (node (lf 1564843) (lf 8265042151815214858270) (lf 9076870059731589120088) (lf 1564843)) (node (lf 1008925627905638600) (lf 8265060179407863906358) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69827109511223) (lf 1130534358420930582) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 31338833158153) (lf 12214362166) (lf 6789140490831622602772) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 8265006128515753967656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095064) (lf 139650862661696) (lf 123709958095064) (lf 123709958095064)) (node (lf 1121531562716496056) (lf 108862053679174) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 891794094777597960) (lf 4764803079)) (node (lf 12282388627) (lf 6198817663272125448220) (lf 882795692287361060) (lf 12282388627)) (node (lf 44535523106831) (lf 116559775957036) (lf 44535523106831) (lf 44535523106831)) (node (lf 108807751456828358694338600) (lf 85222083428360) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5838725143) (lf 3318163) (lf 1071975465952673800) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 7084306415907579953182) (lf 1062950674377605176) (lf 9076653868811560468630)) (node (lf 65426781003847) (lf 136351119769646) (lf 65426781003847) (lf 65426781003847)) (node (lf 1080995317913796782) (lf 138003205521422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 417827) (lf 774708756708950046) (lf 972859988789870606) (lf 417827)) (node (lf 4094009373) (lf 116558836432926) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 9371909859828724056118) (lf 1827027) (lf 1827027)) (node (lf 140204444672183) (lf 1071946881670430756) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15637881001) (lf 918844288233209928) (lf 882786896194338836) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 7896125290236420390952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 131954818023496) (lf 1990887) (lf 1990887)) (node (lf 8523817057) (lf 129750627352656) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1006739467) (lf 3473723) (lf 1071939182068416520) (lf 1006739467)) (node (lf 101716973740197) (lf 92369446043676) (lf 8707836070477622345764) (lf 101716973740197)) (node (lf 62128917192781) (lf 7379517380278345973806) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855486620552901755048) (lf 118757658394632) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5972877333) (lf 3342697) (lf 130849265795084) (lf 5972877333)) (node (lf 4362543145) (lf 7084333437505344225310) (lf 8781623064364780814404) (lf 4362543145)) (node (lf 8191327264458147414166) (lf 8265060178308352278580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194349) (lf 1130512368053829652) (lf 16175194349) (lf 16175194349))) (node (node (lf 125905424130181) (lf 900827139132686376) (lf 1044926379994693646) (lf 125905424130181)) (node (lf 8523341855) (lf 7527046293573482151976) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 7896125303430559924288) (lf 6241755165) (lf 6241755165)) (node (lf 8121147509) (lf 1130534359494672422) (lf 8121147509) (lf 8121147509))) (node (node (lf 15906218149) (lf 963882476215304259) (lf 8707601875600417259542) (lf 15906218149)) (node (lf 57729796874311) (lf 116559507521576) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 9372062994310682837068) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 1130533264412213352) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 81365202731016) (lf 1138823)) (node (lf 16040583343) (lf 1117009263874179139) (lf 972859988790345750) (lf 16040583343)) (node (lf 1044953874296258756) (lf 98967589650476) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449927751) (lf 8855401042256591503444) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 3342663) (lf 882806686598234120) (lf 10134659219)) (node (lf 30239992635415) (lf 9150449837458353291292) (lf 8781541983078813581350) (lf 30239992635415)) (node (lf 48933972254741) (lf 7822320302841473335342) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057627309) (lf 107762541953036) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1286173) (lf 3342711) (lf 891803990382395404) (lf 1286173)) (node (lf 516147) (lf 100066161770526) (lf 1062977062656868432) (lf 516147)) (node (lf 8120967257) (lf 864791189248278582) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320629) (lf 1130512368188047382) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6715398561535624495238) (lf 11677491246) (lf 1062968266563715086) (lf 6715398561535624495238)) (node (lf 614467) (lf 98967321215016) (lf 614467) (lf 614467)) (node (lf 17114603743) (lf 9150548936441364922432) (lf 17114603743) (lf 17114603743)) (node (lf 136905775554745) (lf 891820486613844036) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 5368823816) (lf 4630618117)) (node (lf 1974445) (lf 1117024662070427760) (lf 747687703466000420) (lf 1974445)) (node (lf 59928551661581) (lf 109962706092076) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 131956428636256) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 3539285) (lf 1062958370958917640) (lf 117110136283269)) (node (lf 135802102669463) (lf 8855401011470265925660) (lf 882806687403638840) (lf 135802102669463)) (node (lf 121510330671253) (lf 8855392014166615818286) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438094895) (lf 137998775795726) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 999903581552459926) (lf 900805692213452828) (lf 1062968266563715084) (lf 999903581552459926)) (node (lf 1466523) (lf 9371846796239801221150) (lf 9076870068527682142312) (lf 1466523)) (node (lf 778333) (lf 954863182198456374) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 1130538756467507222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10920940896786378440740) (lf 954868685058244672) (lf 8560027921910960783380) (lf 10920940896786378440740)) (node (lf 125908377215173) (lf 9371810772940340330536) (lf 125908377215173) (lf 125908377215173)) (node (lf 827427) (lf 9371864833728054919240) (lf 827427) (lf 827427)) (node (lf 2089211) (lf 1044943973456347206) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617434119) (lf 3440943) (lf 1062930883167813640) (lf 2617434119)) (node (lf 1482805) (lf 8855148809891132719132) (lf 891802891542118436) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 9371909854331165917228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789404873) (lf 90170355646472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 100615985488007) (lf 3514795) (lf 1099005860212703240) (lf 100615985488007)) (node (lf 3825655861) (lf 8264898036627138740254) (lf 8707908139066776682552) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 819754093462863924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 130852286480398) (lf 1974385) (lf 1974385))) (node (node (lf 1466531) (lf 864777994370547742) (lf 747687700647411726) (lf 1466531)) (node (lf 12684992669) (lf 117658348077086) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 131953610063926) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 1130511269750145062) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11611234443) (lf 963880277192015907) (lf 1044916484390387732) (lf 11611234443)) (node (lf 118210990497927) (lf 112161460944936) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 139651399532616) (lf 1925315) (lf 1925315)) (node (lf 8523620417) (lf 138005084799056) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 24740957888517) (lf 3408193) (lf 891802890870751240) (lf 24740957888517)) (node (lf 103916265447573) (lf 94568469331996) (lf 8781695104366632828964) (lf 103916265447573)) (node (lf 12396716465226540220488) (lf 7896026214343152943150) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1925227) (lf 129752774836232) (lf 1925227) (lf 1925227))) (node (node (lf 3825377289) (lf 3162479) (lf 891794094777597964) (lf 3825377289)) (node (lf 106115288719541) (lf 7895990176750040891422) (lf 972886377069412422) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1144013269854961716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1990771) (lf 972858891627593748) (lf 1990771) (lf 1990771))) (node (node (lf 8412526040113757855906) (lf 13087604776) (lf 1044936275599491086) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 9150359772062875484200) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 112163071557696) (lf 14832804045) (lf 14832804045)) (node (lf 8121147497) (lf 1130511270958104632) (lf 8121147497) (lf 8121147497))) (node (node (lf 25841409253391) (lf 13690830915) (lf 7969741119849947774998) (lf 25841409253391)) (node (lf 57729259986953) (lf 117659019165736) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 1117009263874179150) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 1108013062084804712) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3440925) (lf 101158827950088) (lf 1204363)) (node (lf 12953444525) (lf 1144030862041055299) (lf 1107967979624726550) (lf 12953444525)) (node (lf 127557845983428) (lf 100067101294636) (lf 127557845983428) (lf 127557845983428)) (node (lf 6912794663) (lf 123159530176596) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3359055) (lf 1044936275599491080) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 8855355975473992138780) (lf 1071947978161913894) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 9371846805035894243374) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8855504637150434525356) (lf 16844980236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10478164998020038606860) (lf 3416479) (lf 972878680487821324) (lf 10478164998020038606860)) (node (lf 1007667) (lf 7896071241543333707806) (lf 1071986461069115472) (lf 1007667)) (node (lf 136903762043093) (lf 8855301946572114755638) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641074869) (lf 972862741730230294) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8486322024707295297670) (lf 954862087988478004) (lf 1108013059601661966) (lf 8486322024707295297670)) (node (lf 1663171) (lf 8264961092519480180776) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 9150593972437638709312) (lf 17114587295) (lf 17114587295)) (node (lf 136905641238745) (lf 1130522266879852612) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 130849265795080) (lf 11074183301)) (node (lf 1080969475363537064) (lf 16644333688) (lf 8781397866791225835556) (lf 1080969475363537064)) (node (lf 1062970472097464516) (lf 963864884029276204) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 57731139051561) (lf 136355548954736) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 954862087049461892) (lf 3473751) (lf 118753162035208) (lf 954862087049461892)) (node (lf 105015642742935) (lf 123155772080156) (lf 8781532985775163473976) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 117659421818926) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 110621361574202983892762670) (lf 101165472088078) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1843359) (lf 954852741669879836) (lf 738671705165299726) (lf 1843359)) (node (lf 2056347) (lf 112160789856286) (lf 2056347) (lf 2056347)) (node (lf 1007711) (lf 1116992771199713334) (lf 1007711) (lf 1007711)) (node (lf 113038991888536552793096246) (lf 891802896575283236) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 101716168335525) (lf 1008911880586788928) (lf 7305739396888977145876) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 7896107275837910876200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 1117002666804363336) (lf 942147) (lf 942147)) (node (lf 8523800687) (lf 1071965573368102982) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 747680004065902600) (lf 13355901063)) (node (lf 31339638464533) (lf 6641584557038233780252) (lf 8781541981979301953572) (lf 31339638464533)) (node (lf 44535523156041) (lf 131952938975276) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789388489) (lf 101165472088072) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 819742003734659206) (lf 3228003) (lf 1099009158747635720) (lf 819742003734659206)) (node (lf 3825655849) (lf 9371702681051725103134) (lf 9076870042139403075640) (lf 3825655849)) (node (lf 135804250415315) (lf 9150404814656219037748) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584211049) (lf 138005219033102) (lf 7584211049) (lf 7584211049))) (node (node (lf 88253503491431971867082756) (lf 963857187447791646) (lf 972867685371379726) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 9371954882630858309662) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 139650191573046) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 137999850012710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 24741897609229) (lf 1117002666804314179) (lf 8781623037976501747732) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 1008898681950814248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 1144026463994495052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 7584096321) (lf 1130531064315183192) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 9887797121270128132100) (lf 3522881) (lf 1062939679260966920) (lf 9887797121270128132100)) (node (lf 103915996881045) (lf 8855220867485170778140) (lf 9076861023945032040484) (lf 103915996881045)) (node (lf 1728595) (lf 9371765740242601426990) (lf 1728595) (lf 1728595)) (node (lf 15906726059) (lf 134150821412872) (lf 15906726059) (lf 15906726059))) (node (node (lf 1261038683465875464) (lf 3482023) (lf 1062931982679457804) (lf 1261038683465875464)) (node (lf 136901614297257) (lf 9371729702649489375262) (lf 8560262136579375169606) (lf 136901614297257)) (node (lf 66526426882133) (lf 8265105214304626065460) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443662515) (lf 1062934734143586324) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368103) (lf 94568939372588) (lf 1044942872669356046) (lf 1368103)) (node (lf 17114325167) (lf 7527055300772736909352) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 1080969471202017344) (lf 1826911) (lf 1826911)) (node (lf 66528440295481) (lf 138001057972280) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 61027123585063) (lf 116561319460942) (lf 828744800177422358) (lf 61027123585063)) (node (lf 57730333745221) (lf 9371954888128416448552) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 14362001486) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 1099008061853302892) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 1130538762238869612) (lf 90119)) (node (lf 11142328842320922066958) (lf 639043) (lf 7969876227838769135638) (lf 11142328842320922066958)) (node (lf 57729796874249) (lf 139649252048936) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 1117024657037197390) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3260741) (lf 91264834125832) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 100066027552796) (lf 8707691956389057855526) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 7896071250339426730030) (lf 16309215443) (lf 16309215443)) (node (lf 62129722466349) (lf 16844439564) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 237595) (lf 3309941) (lf 891802890870751244) (lf 237595)) (node (lf 1116998273120780468) (lf 98966650126366) (lf 9003056051943247773766) (lf 1116998273120780468)) (node (lf 8120901719) (lf 9150593965840568942644) (lf 8120901719) (lf 8120901719)) (node (lf 66528305913909) (lf 738675561106538518) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88858040197222780681601030) (lf 864786796906020910) (lf 1071965570347876366) (lf 88858040197222780681601030)) (node (lf 12953575609) (lf 9150368779262130241576) (lf 12953575609) (lf 12953575609)) (node (lf 6376054863) (lf 8265096213702441074752) (lf 6376054863) (lf 6376054863)) (node (lf 66528306077753) (lf 1062950677531951160) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1089541) (lf 3408159) (lf 81365202747400) (lf 1089541)) (node (lf 1581231) (lf 14362001475) (lf 8781713111068560949270) (lf 1581231)) (node (lf 1053954476615417994) (lf 7896071249239915102252) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577847527) (lf 139652204838996) (lf 16577847527) (lf 16577847527))) (node (node (lf 5704491029) (lf 3211601) (lf 107757508788232) (lf 5704491029)) (node (lf 101717107957911) (lf 10469621788) (lf 8781695105466144456742) (lf 101717107957911)) (node (lf 134704470319301) (lf 963865983540903982) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856929871) (lf 129752774836236) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10551816850382935736334) (lf 3178881) (lf 972886377069330444) (lf 10551816850382935736334)) (node (lf 1548443) (lf 900806792127774750) (lf 8781713147352444665944) (lf 1548443)) (node (lf 136904298930389) (lf 9150485880549023481910) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023543) (lf 1062934734277804054) (lf 2023543) (lf 2023543))) (node (node (lf 31338833174537) (lf 963870386754863158) (lf 7969669061156398088212) (lf 31338833174537)) (node (lf 97926681115943860034904130) (lf 7527136365566029725736) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600517712) (lf 9372026958916594040896) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121531563521933496) (lf 1130534361507938372) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1006706695) (lf 3408169) (lf 747678904554258440) (lf 1006706695)) (node (lf 12282405043) (lf 17046986878) (lf 8560118002699601379364) (lf 12282405043)) (node (lf 129757137707204) (lf 1144008871808450604) (lf 129757137707204) (lf 129757137707204)) (node (lf 108807751488355205487820872) (lf 16844423176) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3691175955) (lf 3473755) (lf 135247849717768) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 139648446742556) (lf 9076689898154307928120) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 9150666020136072118318) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203773452463) (lf 138001997414414) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 123158188507292) (lf 10469531676) (lf 747680004065902606) (lf 123158188507292)) (node (lf 4362575901) (lf 10603839518) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 8855401025763917086774) (lf 1810635) (lf 1810635)) (node (lf 136905775538359) (lf 972867689868099620) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12416524453) (lf 13087801408) (lf 8781478922788425629716) (lf 12416524453)) (node (lf 47834058006599) (lf 9371846801737359360040) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 9150548940839411433544) (lf 1876163) (lf 1876163)) (node (lf 1148555359906676926) (lf 127553751547984) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4899282953) (lf 3359035) (lf 972859988789870600) (lf 4899282953)) (node (lf 93091568025198314593337380) (lf 7895963154052764991516) (lf 1098968476817162276) (lf 93091568025198314593337380)) (node (lf 62128917192783) (lf 8264952088618760306734) (lf 62128917192783) (lf 62128917192783)) (node (lf 136904835670185) (lf 138001997414408) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7896026205551422750854) (lf 3228009) (lf 5368823820) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 9150359766565317345310) (lf 1044942872669454404) (lf 3825639465)) (node (lf 122609976533143) (lf 9150449850652492824628) (lf 122609976533143) (lf 122609976533143)) (node (lf 7584194641) (lf 1130504671472320532) (lf 7584194641) (lf 7584194641))) (node (node (lf 99517413531813) (lf 13087522846) (lf 891803990382395406) (lf 99517413531813)) (node (lf 8523341879) (lf 9372062969021915398174) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 109964048269376) (lf 6510321693) (lf 6510321693)) (node (lf 9372063017957162926262) (lf 1062940781927301158) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11611234469) (lf 112155421147171) (lf 6789140491931134230550) (lf 11611234469)) (node (lf 57729259987013) (lf 7896161319033439420456) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 123158993305676) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 1130537661385048152) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1130538762373087342) (lf 1204357)) (node (lf 16040452267) (lf 963886874261880899) (lf 8560181045397803286550) (lf 16040452267)) (node (lf 128106595147973) (lf 95669054717996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 1144050653250650190) (lf 7047274567) (lf 7047274567))) (node (node (lf 1204243) (lf 3211591) (lf 1071947978161569800) (lf 1204243)) (node (lf 31339772796967) (lf 7896071240443822080028) (lf 891803991053746214) (lf 31339772796967)) (node (lf 48933972369477) (lf 105564793733166) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057873101) (lf 91269867290636) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1302683) (lf 3252619) (lf 1071946878649925644) (lf 1302683)) (node (lf 516157) (lf 7896026205547059920926) (lf 1071975465952673872) (lf 516157)) (node (lf 8120901717) (lf 139650057355316) (lf 8120901717) (lf 8120901717)) (node (lf 112434528969722038816768052) (lf 1130504671606538262) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 100617059377319) (lf 95662746656814) (lf 129749620490254) (lf 100617059377319)) (node (lf 1581241) (lf 7822230227550390878248) (lf 1581241) (lf 1581241)) (node (lf 6375989279) (lf 9371900858127027437632) (lf 6375989279) (lf 6375989279)) (node (lf 66527500640313) (lf 1130537659237564472) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 101158827966472) (lf 4630585349)) (node (lf 16174653609) (lf 15033720928) (lf 6789149506826970382372) (lf 16174653609)) (node (lf 44535388872717) (lf 105564659515436) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 9372026971011221946454) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283283) (lf 3375445) (lf 108857020432392) (lf 117110136283283)) (node (lf 135802505339063) (lf 116558702215196) (lf 9076861025044543668262) (lf 135802505339063)) (node (lf 119311307415701) (lf 1144009971320078382) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856700463) (lf 138005084798988) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 86441664369572064459407374) (lf 711654507528044572) (lf 127550328799244) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 8855337962174994251806) (lf 8781713156148537688168) (lf 1564827)) (node (lf 1117015867454570708) (lf 8855355989767643299894) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528440148023) (lf 1098963531296833558) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 57728185999397) (lf 105564055650368) (lf 7305649324896429572116) (lf 57728185999397)) (node (lf 117111747322053) (lf 8855301938875533361192) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 918844280381472840) (lf 843877) (lf 843877)) (node (lf 1121530463204868280) (lf 138001997496390) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1543626759) (lf 3506477) (lf 81369229328392) (lf 1543626759)) (node (lf 16308953267) (lf 7084261378811794538524) (lf 7969876235535350530084) (lf 16308953267)) (node (lf 61028331806735) (lf 8855401020266358947884) (lf 61028331806735) (lf 61028331806735)) (node (lf 108807751488355205487591464) (lf 137998641561608) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5838921751) (lf 3375457) (lf 1098997064119549960) (lf 5838921751)) (node (lf 1515577) (lf 7527028273677414498334) (lf 1098979471933440056) (lf 1515577)) (node (lf 65426780905495) (lf 9372062977818008420398) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788374702) (lf 127553751547918) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1351843) (lf 783715955963707422) (lf 1044917583901540366) (lf 1351843)) (node (lf 12953559221) (lf 8265105202209998159902) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 8855446061760190873654) (lf 1827019) (lf 1827019)) (node (lf 136905775440087) (lf 1107975678689460260) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1044936279962468516) (lf 109956397858883) (lf 8560172037099036901396) (lf 1044936279962468516)) (node (lf 98531217821732469624815622) (lf 8265060171711282511912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 9372026963314640552008) (lf 1892547) (lf 1892547)) (node (lf 8523817025) (lf 138004547862608) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 2885787659) (lf 3506491) (lf 747687700647411720) (lf 2885787659)) (node (lf 101716973740181) (lf 9371702679952213475356) (lf 8781623046772594769956) (lf 101716973740181)) (node (lf 62128917192777) (lf 7527091332868290822190) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150634525732254580904) (lf 138003205521416) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3825393673) (lf 3195245) (lf 675621309442588684) (lf 3825393673)) (node (lf 66524816023593) (lf 7379481342685233922078) (lf 9002983993249698086980) (lf 66524816023593)) (node (lf 9076798002144061571222) (lf 112162266251316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194345) (lf 85222083919892) (lf 16175194345) (lf 16175194345))) (node (node (lf 99517413499013) (lf 918841537642201128) (lf 1062940778772611086) (lf 99517413499013)) (node (lf 12953575607) (lf 774711500119310376) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 8265060184905422045248) (lf 15101305045) (lf 15101305045)) (node (lf 66528440393833) (lf 1130537658029604902) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15906349229) (lf 1080976073842098252) (lf 8781388851895389683734) (lf 15906349229)) (node (lf 44535120453641) (lf 8265105207707556298792) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 139651667968076) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 1071984265065775208) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 82464848576520) (lf 1204359)) (node (lf 131403384971431) (lf 14228414548) (lf 1044917583902015510) (lf 131403384971431)) (node (lf 118760746303684) (lf 7084369473998944649260) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449927719) (lf 9150548947436481200212) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 3457353) (lf 891813885987192840) (lf 14161191059)) (node (lf 65424633258023) (lf 105563585773596) (lf 972868784883367974) (lf 65424633258023)) (node (lf 64327403610133) (lf 8265042160611307880494) (lf 64327403610133) (lf 64327403610133)) (node (lf 130307497500845) (lf 138001863180300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478020865789331144716) (lf 3449251) (lf 91264834125836) (lf 10478020865789331144716)) (node (lf 516139) (lf 9371765731446508404766) (lf 1071984262045827152) (lf 516139)) (node (lf 8120901705) (lf 7822284278442500816950) (lf 8120901705) (lf 8120901705)) (node (lf 134706483601589) (lf 82468741013526) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8486322024707362447522) (lf 1144009971319988270) (lf 1071975465952673806) (lf 8486322024707362447522)) (node (lf 680003) (lf 7084369471799921393704) (lf 680003) (lf 680003)) (node (lf 15101321375) (lf 117660629778496) (lf 15101321375) (lf 15101321375)) (node (lf 136905775456473) (lf 1130512371275055172) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 118753161494536) (lf 2483200005)) (node (lf 1581225) (lf 16107462768) (lf 7969741127546529169444) (lf 1581225)) (node (lf 100344827939109294114947084) (lf 918828887218683948) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243881) (lf 9372026976508780085344) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 810733704834072708) (lf 3359063) (lf 1071965570347876360) (lf 810733704834072708)) (node (lf 100617327796375) (lf 9150548916650155622428) (lf 7969876246530466807864) (lf 100617327796375)) (node (lf 134704470204565) (lf 116559910174766) (lf 134704470204565) (lf 134704470204565)) (node (lf 110621361578709332567834702) (lf 90170355646478) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1302685) (lf 918820090991370268) (lf 1071975465952673804) (lf 1302685)) (node (lf 2056371) (lf 918821190637289502) (lf 9076870070726705397868) (lf 2056371)) (node (lf 761939) (lf 963870381587415094) (lf 761939) (lf 761939)) (node (lf 113039213253971786519593046) (lf 747687708499165220) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10920940896786378440712) (lf 954870336271843392) (lf 8781388850795878055956) (lf 10920940896786378440712)) (node (lf 125908377247941) (lf 7527172394363048755240) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 963880277192065096) (lf 942183) (lf 942183)) (node (lf 2056435) (lf 1130531063107223622) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 1071938082556772360) (lf 4764917767)) (node (lf 29140480991253) (lf 9150296715071022415900) (lf 7969885242734605287460) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 8855446056262632734764) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136904835915977) (lf 137999715434504) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 118208171532423) (lf 3539297) (lf 1071986461069115400) (lf 118208171532423)) (node (lf 35737953558569) (lf 8855193846986918133790) (lf 8781695115361749106744) (lf 35737953558569)) (node (lf 103367511432038939215052822) (lf 7896026217641687826484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946281) (lf 138004682096654) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351717) (lf 900806791725080606) (lf 828752495148040206) (lf 1351717)) (node (lf 864795044384964764) (lf 9371909846634584522782) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2056403) (lf 9372026953419035902006) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 891803993939427366) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15772000427) (lf 963880277192015939) (lf 1071938082557263892) (lf 15772000427)) (node (lf 1035945575462789314) (lf 9371864816135868874792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 1008918473160114252) (lf 1925283) (lf 1925283)) (node (lf 8121098337) (lf 135250333057104) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 42334217805837) (lf 3440961) (lf 90165322481672) (lf 42334217805837)) (node (lf 101716973625493) (lf 6715398554930970476572) (lf 9003056033251550101540) (lf 101716973625493)) (node (lf 12396716473473078771788) (lf 8264961095818015064110) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7449976939) (lf 138004547862536) (lf 7449976939) (lf 7449976939))) (node (node (lf 5972860937) (lf 3244399) (lf 1044916484389896204) (lf 5972860937)) (node (lf 101717107974313) (lf 8264925058224903012382) (lf 1044943972181082182) (lf 101717107974313)) (node (lf 1777753) (lf 7896161325630509187124) (lf 1777753) (lf 1777753)) (node (lf 7986913395) (lf 1130522263658627092) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412490009117514285188) (lf 783720904101576748) (lf 1062950674377408526) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 94569274638376) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 954868679756595264) (lf 14832803997) (lf 14832803997)) (node (lf 8121147481) (lf 891813891691561016) (lf 8121147481) (lf 8121147481))) (node (node (lf 61026049810471) (lf 13691805772) (lf 8560036930209727168534) (lf 61026049810471)) (node (lf 48933703852101) (lf 8855446054063609479208) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443580645) (lf 14227767374) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 1130538761970434152) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3473693) (lf 108856348868616) (lf 1597579)) (node (lf 1433773) (lf 1144030866671910996) (lf 8560262110191096102934) (lf 1433773)) (node (lf 1663051) (lf 7379562415175108132908) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 9150666041026793046100) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3408207) (lf 1062950674377408520) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 112160655638556) (lf 8560262118987189125158) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 918829986730311726) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080994218401956012) (lf 118757658394636) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 85837127663780156267462668) (lf 3359103) (lf 1062950674377408524) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 8265006123018195828766) (lf 1108015258624950352) (lf 94905178124558540946620442)) (node (lf 123709622509769) (lf 9150449851752004452406) (lf 123709622509769) (lf 123709622509769)) (node (lf 1117027414004498644) (lf 972859991139221526) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1384489) (lf 12080930868) (lf 1108015258624950286) (lf 1384489)) (node (lf 1728707) (lf 8855256902879259574312) (lf 1728707) (lf 1728707)) (node (lf 1144037465621446814) (lf 123158187999296) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 136905641238713) (lf 1130531062973005892) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 134148203331592) (lf 13221666949)) (node (lf 1466419) (lf 16643981379) (lf 9002758795676143108132) (lf 1466419)) (node (lf 120960038027460) (lf 1008900880974069804) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528037642313) (lf 9372063014101892137072) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822230220957683957892) (lf 3490135) (lf 127550328799240) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 9150666010240467468316) (lf 7969885253729721565240) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 9371909855430677545006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735787) (lf 138001057775630) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1581213) (lf 1080949679992627228) (lf 747678904554258446) (lf 1581213)) (node (lf 9224227824150015983770) (lf 963857187447881758) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 12214452278) (lf 680011) (lf 680011)) (node (lf 113039213253971785714155574) (lf 891802894427799588) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 128104447402149) (lf 1080971125838446656) (lf 828743700665794580) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 8265042157312772997160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 13422411848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 1130534361642156102) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 828744798566531080) (lf 13356032135)) (node (lf 64325255864357) (lf 7084306414808068325404) (lf 972867685371740196) (lf 64325255864357)) (node (lf 53331750412365) (lf 9372026947921477763116) (lf 53331750412365) (lf 53331750412365)) (node (lf 136904835899593) (lf 138001057775624) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 963857191810515078) (lf 3309923) (lf 81365202747404) (lf 963857191810515078)) (node (lf 66524279136297) (lf 7084324430306089467934) (lf 891820483728162884) (lf 66524279136297)) (node (lf 135804250415303) (lf 100067638165556) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856913489) (lf 698140415546802196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88255274414894044227608610) (lf 1080950779504255006) (lf 1044925280483049486) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 9150666011339979096094) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 7527172407557188288576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968363734) (lf 972868789379727398) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 59926403915789) (lf 13423108168) (lf 8781695095570539806740) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 1080956277062484008) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 7896161338824648720460) (lf 1876069) (lf 1876069)) (node (lf 1729451534196801632) (lf 1062968269717995608) (lf 1729451534196801632) (lf 1729451534196801632)))) (node (node (node (lf 9887797121271134789642) (lf 3547567) (lf 1071946878649925640) (lf 9887797121271134789642)) (node (lf 134702322458773) (lf 95667980976156) (lf 7305739406784581795878) (lf 134702322458773)) (node (lf 5839167571) (lf 7379562416274619760686) (lf 5839167571) (lf 5839167571)) (node (lf 16040943819) (lf 138005084798984) (lf 16040943819) (lf 16040943819))) (node (node (lf 1261056275651919880) (lf 3178869) (lf 1071939182068416524) (lf 1261056275651919880)) (node (lf 136902151184565) (lf 6715425577628246376478) (lf 8707836089169320017990) (lf 136902151184565)) (node (lf 5973401685) (lf 8855401024664405458996) (lf 5973401685) (lf 5973401685)) (node (lf 16577880275) (lf 1130533258775068692) (lf 16577880275) (lf 16577880275))) (node (node (lf 30239724216359) (lf 11544059948) (lf 1071964470836232206) (lf 30239724216359)) (node (lf 17114325151) (lf 783718699374067752) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 1116998268757852224) (lf 6510338135) (lf 6510338135)) (node (lf 8121131113) (lf 972878684984377400) (lf 8121131113) (lf 8121131113))) (node (node (lf 61026049777679) (lf 117653516173347) (lf 7969822184643240591382) (lf 61026049777679)) (node (lf 48933166948361) (lf 9150666016837537234984) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 1144031961552699470) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 1130537662727225452) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 1099009161364930670) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 1597518) (lf 8707745990788493377558) (lf 11142328850567594852366)) (node (lf 57730333745161) (lf 7895990184446622285868) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 16107044942) (lf 1892455) (lf 1892455))) (node (node (lf 9961593097067773902854) (lf 3293509) (lf 972868784883023880) (lf 9961593097067773902854)) (node (lf 9002857884217955877012) (lf 7379562406379015110684) (lf 9076626837863919976486) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 8265006131814288850990) (lf 14430134419) (lf 14430134419)) (node (lf 13429734148749317144652) (lf 85222083428364) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 253979) (lf 3342709) (lf 90165322481676) (lf 253979)) (node (lf 1116994424628740264) (lf 7084369466302363254814) (lf 9076861042636729712710) (lf 1116994424628740264)) (node (lf 53332287332425) (lf 123157382692916) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724918087124272316500) (lf 1130494776001740822) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88859811084653856798556166) (lf 864786790463569966) (lf 1107994367903711246) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 95668786282536) (lf 1581247) (lf 1581247)) (node (lf 8523604055) (lf 8855392024062220468288) (lf 8523604055) (lf 8523604055)) (node (lf 8121032793) (lf 1130533261190987832) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 872488965) (lf 3440927) (lf 82464848592904) (lf 872488965)) (node (lf 16174817455) (lf 14362894422) (lf 9076861016248450646038) (lf 16174817455)) (node (lf 1679437) (lf 8265006130714777223212) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 123159664394326) (lf 16040911047) (lf 16040911047))) (node (node (lf 5704687637) (lf 3244369) (lf 972885277557686280) (lf 5704687637)) (node (lf 135802102669491) (lf 1144000075715428380) (lf 9003056034351061729318) (lf 135802102669491)) (node (lf 117112149942421) (lf 1008901980485697582) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856929839) (lf 138004547862540) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10551960965571011592206) (lf 3211649) (lf 1044943972181000204) (lf 10551960965571011592206)) (node (lf 2056381) (lf 7822320294045380313118) (lf 9076861052532334362712) (lf 2056381)) (node (lf 136903762026697) (lf 109963377180726) (lf 136903762026697) (lf 136903762026697)) (node (lf 66528440377431) (lf 1130533258909286422) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 57728185999399) (lf 963877534855512118) (lf 8707538824106122330132) (lf 57728185999399)) (node (lf 97926090784102505085681668) (lf 864783492666884136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321433) (lf 136352327729216) (lf 15101321433) (lf 15101321433)) (node (lf 1121531563521802424) (lf 1130537660042870852) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1543577607) (lf 3457321) (lf 828743699054886920) (lf 1543577607)) (node (lf 12148170899) (lf 17046683715) (lf 8707691955289546227748) (lf 12148170899)) (node (lf 44535523139655) (lf 7896161321232462676012) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751488355205487820840) (lf 10401988616) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5838659603) (lf 3490139) (lf 1044953867785797640) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 6420223629252828135454) (lf 972878680488017976) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 131953073193006) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144046262788374758) (lf 10402529294) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 303139) (lf 13087506460) (lf 891795194289242126) (lf 303139)) (node (lf 4094074925) (lf 1144001175227056158) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 9150548930943806783542) (lf 2056413) (lf 2056413)) (node (lf 140204444672231) (lf 1044925283906158628) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15637749925) (lf 1144021520621748288) (lf 9002839851673342902292) (lf 15637749925)) (node (lf 56630687899719) (lf 918826688195428392) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876131) (lf 117661166649416) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 138004279394384) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205152082650513412) (lf 3391803) (lf 1044917583901540360) (lf 9740205152082650513412)) (node (lf 93091568025198314593337364) (lf 8855193845887406506012) (lf 1107975676206120996) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 98967723868206) (lf 53331750395977) (lf 53331750395977)) (node (lf 9150666052579048063176) (lf 10402529288) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1543675913) (lf 3260777) (lf 118753161494540) (lf 1543675913)) (node (lf 66524279119913) (lf 94568603549726) (lf 8560262135479863541828) (lf 66524279119913)) (node (lf 135804116066455) (lf 105565196386356) (lf 135804116066455) (lf 135804116066455)) (node (lf 7584161873) (lf 882790749048438804) (lf 7584161873) (lf 7584161873))) (node (node (lf 125905692598437) (lf 1144003926154002462) (lf 91264834125838) (lf 125905692598437)) (node (lf 4228243487) (lf 139648580960286) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 918839882334961728) (lf 6241820749) (lf 6241820749)) (node (lf 9372058511608756486326) (lf 1130533259983028262) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15906218155) (lf 112163272900684) (lf 738672807629848598) (lf 15906218155)) (node (lf 40136939708425) (lf 8855392010868080934952) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 131955086458956) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 1130538760896692312) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3424531) (lf 1130538762775740532) (lf 1335429)) (node (lf 12819226791) (lf 1080980466318344259) (lf 8707754997987748134934) (lf 12819226791)) (node (lf 128107668906183) (lf 7084360466799689891884) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 17046683726) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 3227975) (lf 1098969576328445960) (lf 1543675923)) (node (lf 31339772698647) (lf 8265006121918684200988) (lf 7969885243834116915238) (lf 31339772698647)) (node (lf 48933972369429) (lf 9371810776238875213870) (lf 48933972369429) (lf 48933972369429)) (node (lf 130307900154029) (lf 101165472088076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269907) (lf 3277175) (lf 828753594659684364) (lf 1269907)) (node (lf 499763) (lf 8264961087021922041886) (lf 1098997064119550032) (lf 499763)) (node (lf 66526963769417) (lf 7379562420672666271798) (lf 66526963769417) (lf 66526963769417)) (node (lf 13724918087123332661300) (lf 882790749182656534) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 127005875314855) (lf 963865983540813870) (lf 135247849717774) (lf 127005875314855)) (node (lf 565315) (lf 8264952085320225423400) (lf 565315) (lf 565315)) (node (lf 8523603999) (lf 8265105220901695832128) (lf 8523603999) (lf 8523603999)) (node (lf 136905775554793) (lf 1107986673805738040) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 107756703039496) (lf 1409392645)) (node (lf 1581229) (lf 15033172035) (lf 7231871364596804927524) (lf 1581229)) (node (lf 59929625501773) (lf 900814488709169196) (lf 59929625501773) (lf 59929625501773)) (node (lf 15503777959) (lf 136353804124246) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626117) (lf 3391829) (lf 972886377069330440) (lf 99516339626117)) (node (lf 101717107859607) (lf 9371900838335818137628) (lf 9076870032243798425638) (lf 101717107859607)) (node (lf 134704738771093) (lf 7896161322331974303790) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438324303) (lf 135250333057036) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12819095703) (lf 810737553593761820) (lf 130849266335756) (lf 12819095703)) (node (lf 2056383) (lf 9150485867354883948574) (lf 9003074085033454960744) (lf 2056383)) (node (lf 1117012018962530504) (lf 112162400469046) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 69826975260759) (lf 1130537656955863062) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57727112224777) (lf 105558351306816) (lf 738671708118220820) (lf 57727112224777)) (node (lf 125907840344261) (lf 9150449844055423057960) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 8855355999663247949896) (lf 942181) (lf 942181)) (node (lf 1040507) (lf 1130522267014070342) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 972858889278226440) (lf 2617368583)) (node (lf 16308920467) (lf 7895918118056491204636) (lf 8560172045895129923620) (lf 16308920467)) (node (lf 43435743043599) (lf 9150548925446248644652) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807751488355205353373736) (lf 85222217662472) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 47832447049751) (lf 3408225) (lf 1062977062656868360) (lf 47832447049751)) (node (lf 35737953558581) (lf 756691604051656734) (lf 8707836081472738623544) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 139649654702126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144046262788341934) (lf 138004279394318) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1368227) (lf 783713201077731358) (lf 1071939182068416526) (lf 1368227)) (node (lf 12685058221) (lf 8855401012569777553438) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 123157516910646) (lf 2056415) (lf 2056415)) (node (lf 136905775440055) (lf 828753601303609382) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3154485291) (lf 109964249645128) (lf 891794095449096212) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 8855355982071061905448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 136352864600136) (lf 1892515) (lf 1892515)) (node (lf 8523751521) (lf 130852286480464) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 111062084173963) (lf 3350935) (lf 828752495148040200) (lf 111062084173963)) (node (lf 99517816152213) (lf 7895981168451274506268) (lf 9076770951952484466724) (lf 99517816152213)) (node (lf 101553901350691461298487368) (lf 819750794927980590) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9150666052579047833768) (lf 127553751547912) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5972877321) (lf 3244397) (lf 738671705165299724) (lf 5972877321)) (node (lf 8120705081) (lf 7527055295275178770462) (lf 9003074065242245660740) (lf 8120705081)) (node (lf 9076770979996205891734) (lf 1008905279020580916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175177961) (lf 137998642053140) (lf 16175177961) (lf 16175177961))) (node (node (lf 125906229502117) (lf 954870334661230632) (lf 1071947978161569806) (lf 125906229502117)) (node (lf 12953575599) (lf 7895981175048344272936) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 8855355995265201438784) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393817) (lf 1130538757541249062) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1062952877763674276) (lf 1117004865827602499) (lf 6789149499130388987926) (lf 1062952877763674276)) (node (lf 57730333745223) (lf 8855401018067335692328) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 963886874261880910) (lf 7852564517) (lf 7852564517)) (node (lf 3449251) (lf 1130534363923857512) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 90162369495048) (lf 1335431)) (node (lf 1071961176664260774) (lf 14227767363) (lf 1062931982679932950) (lf 1071961176664260774)) (node (lf 127556839325892) (lf 7896026213243641315372) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986798663) (lf 117661971955796) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013723795) (lf 3457357) (lf 101160438923272) (lf 12013723795)) (node (lf 65424633159703) (lf 109961632350236) (lf 1044926379995037734) (lf 65424633159703)) (node (lf 64327135043605) (lf 8855337970971087274030) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080994218402152652) (lf 138001997414412) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10478164980977407000588) (lf 3187075) (lf 972868784883023884) (lf 10478164980977407000588)) (node (lf 1007679) (lf 7379562407478526738462) (lf 1099005860212703312) (lf 1007679)) (node (lf 123709622509781) (lf 7896071254737473241142) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641205973) (lf 82471627128854) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8486285992611741450374) (lf 819754099167117364) (lf 1108004263508508686) (lf 8486285992611741450374)) (node (lf 1614019) (lf 7527091329569755938856) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 9371909865326282195008) (lf 17114587351) (lf 17114587351)) (node (lf 136905775456441) (lf 107762542051396) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 127550328258568) (lf 4630683653)) (node (lf 1974441) (lf 16107044931) (lf 8560036937906308562980) (lf 1974441)) (node (lf 130305886871749) (lf 8265060173910305767468) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454227529) (lf 136354475212896) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 954848892909928580) (lf 3408215) (lf 1098987168514752520) (lf 954848892909928580)) (node (lf 135801968418983) (lf 117658213859356) (lf 8560172056890246201400) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 8855401021365870575662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 110621361578709332567834670) (lf 91269867290638) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 15100797085) (lf 85767142006812) (lf 1071984262045827084) (lf 15100797085)) (node (lf 1400987) (lf 8265060166213724373022) (lf 9076897092324469669996) (lf 1400987)) (node (lf 761931) (lf 1008906378532208694) (lf 761931) (lf 761931)) (node (lf 113039213253971786519593014) (lf 828752501791981604) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10920940896786378424328) (lf 963875884313002048) (lf 8560036929110215540756) (lf 10920940896786378424328)) (node (lf 117111747289221) (lf 900812289685913640) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 1008916274136858696) (lf 843843) (lf 843843)) (node (lf 2056427) (lf 1062958374113345606) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 1107966880112607240) (lf 4765048839)) (node (lf 64324987412517) (lf 86871887822876) (lf 8560181053094384680996) (lf 64324987412517)) (node (lf 100949364644900102929465358) (lf 123156845821996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835915945) (lf 91269867290632) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118209782210711) (lf 3162467) (lf 1099008059235991560) (lf 118209782210711)) (node (lf 4362543159) (lf 9150341752166807830558) (lf 8781713129760258621496) (lf 4362543159)) (node (lf 103367511432038389123694614) (lf 8264961099116549947444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584211053) (lf 138005084798990) (lf 7584211053) (lf 7584211053))) (node (node (lf 29140078370853) (lf 918821190502998046) (lf 891802890870751246) (lf 29140078370853)) (node (lf 1564735) (lf 8855446048566051340318) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 136351656640566) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 1130512369261789222) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8633859947400709554314) (lf 963880284506996808) (lf 1107966880113098772) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 954855485617061928) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 1080976068271784012) (lf 1990851) (lf 1990851)) (node (lf 8121098305) (lf 138005219033168) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 9887652997285959254020) (lf 3473729) (lf 972867685371379720) (lf 9887652997285959254020)) (node (lf 134702591025317) (lf 783712102304301084) (lf 8781713118765142343716) (lf 134702591025317)) (node (lf 12396716473473078771784) (lf 9150404811357684154414) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16040960235) (lf 130852286480392) (lf 16040960235) (lf 16040960235))) (node (node (lf 5973155861) (lf 3285391) (lf 738672804676943884) (lf 5973155861)) (node (lf 136901614297269) (lf 8855220868584682405918) (lf 1062958370958999622) (lf 136901614297269)) (node (lf 53332287348821) (lf 8265096207105371308084) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896691) (lf 1044920335634071572) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526037914533249156) (lf 864785697394393132) (lf 891820483057057806) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 6715398561528040243240) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 963875879145553984) (lf 14832738461) (lf 14832738461)) (node (lf 8121147449) (lf 1130512370469748792) (lf 8121147449) (lf 8121147449))) (node (node (lf 61026049810447) (lf 1144026468625399884) (lf 8707610882799672016918) (lf 61026049810447)) (node (lf 57729796874309) (lf 9150593959243499175976) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1080981565829988430) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 1071986464089030764) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335443) (lf 3490077) (lf 5368807432) (lf 1335443)) (node (lf 16174669997) (lf 1080981565829988419) (lf 8707836062781040951318) (lf 16174669997)) (node (lf 5302231115) (lf 7527136367765052981292) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 131955623329876) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946329107) (lf 3457359) (lf 1071957873766367240) (lf 1946329107)) (node (lf 93696104703966975552176150) (lf 963856087936253980) (lf 8707836071577133973542) (lf 93696104703966975552176150)) (node (lf 102762974726248130400518164) (lf 8265060175009817395246) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1067481769849749676) (lf 138003205521420) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12684861589) (lf 3383707) (lf 972885277557686284) (lf 12684861589)) (node (lf 1564861) (lf 9150449838557864919070) (lf 8707908156658962727000) (lf 1564861)) (node (lf 136904298930391) (lf 105565330604086) (lf 136904298930391) (lf 136904298930391)) (node (lf 1117027414004498612) (lf 1130522263792844822) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 31338833174565) (lf 12080144436) (lf 1108016358136594446) (lf 31338833174565)) (node (lf 1613893) (lf 9150404808059149271080) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 9371954901322555981888) (lf 1843297) (lf 1843297)) (node (lf 136905641107641) (lf 1062957274601717828) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 135247849177096) (lf 13221798021)) (node (lf 3691421747) (lf 16644595832) (lf 7305739405685070168100) (lf 3691421747)) (node (lf 129756131049668) (lf 1080958476085739564) (lf 129756131049668) (lf 129756131049668)) (node (lf 66528037642281) (lf 139654083887216) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 954862087519248516) (lf 3539287) (lf 129749620490248) (lf 954862087519248516)) (node (lf 135801968320663) (lf 131951865233436) (lf 8560181064089500958776) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 8855446057362144362542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203907735783) (lf 107762541953038) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1843357) (lf 1080971123422527516) (lf 81369229328398) (lf 1843357)) (node (lf 1548349) (lf 1008893184392675358) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 7896161326730020814902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213249465437307715638) (lf 1130512369127571492) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12416524455) (lf 1116999922857476160) (lf 7969822183543728963604) (lf 12416524455)) (node (lf 8412670170696942895236) (lf 8855337967672552390696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 1144024264971239496) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678942) (lf 1130537660177088582) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 108862792450183) (lf 3359031) (lf 882787994900283400) (lf 108862792450183)) (node (lf 64325255864341) (lf 7527028272577902870556) (lf 1044925280483409956) (lf 64325255864341)) (node (lf 62127843434573) (lf 136350985551916) (lf 62127843434573) (lf 62127843434573)) (node (lf 136904835899561) (lf 107762541953032) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 963870386419851410) (lf 3342691) (lf 90162369511436) (lf 963870386419851410)) (node (lf 8120639543) (lf 7895981169550786134046) (lf 7969885260326791331908) (lf 8120639543)) (node (lf 119311441649815) (lf 7379562419573154644020) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584211025) (lf 738675560972320788) (lf 7584211025) (lf 7584211025))) (node (node (lf 88255274378863047984037892) (lf 1116979577060089886) (lf 1062939679260966926) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 131951999451166) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 900825483825446976) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968363702) (lf 1130522264866586662) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11068316684945203691532) (lf 13422362691) (lf 9076861015148939018260) (lf 11068316684945203691532)) (node (lf 1646665) (lf 1116985074618318888) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 116561923440716) (lf 7315726437) (lf 7315726437)) (node (lf 1729451534196801600) (lf 1130533263338471512) (lf 1729451534196801600) (lf 1729451534196801600)))) (node (node (node (lf 9887797121271134789636) (lf 3178821) (lf 1098968476816801800) (lf 9887797121271134789636)) (node (lf 6936804533563976614036) (lf 6715425576528734748700) (lf 828753596270444582) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 7527136368864564609070) (lf 14430150867) (lf 14430150867)) (node (lf 16040943787) (lf 135250333057032) (lf 16040943787) (lf 16040943787))) (node (node (lf 1261056277933637652) (lf 3195253) (lf 747687700647411724) (lf 1261056277933637652)) (node (lf 136901614280873) (lf 7084360459103108497438) (lf 8781623065464292442182) (lf 136901614280873)) (node (lf 53332287348809) (lf 117659824472116) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880243) (lf 1071941933398343700) (lf 16577880243) (lf 16577880243))) (node (node (lf 25841275035655) (lf 11543273516) (lf 108857020432398) (lf 25841275035655)) (node (lf 9371810785588483047582) (lf 7895990182247599030312) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338127) (lf 12885540928) (lf 6510338127) (lf 6510338127)) (node (lf 8121131097) (lf 1130522266074546232) (lf 8121131097) (lf 8121131097))) (node (node (lf 61027123585039) (lf 117653516173379) (lf 8707691947592964833302) (lf 61027123585039)) (node (lf 57729259970569) (lf 131952670539816) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1080987063388209230) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 1108015258624950299) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 1106053) (lf 3326221) (lf 1130537662861443182) (lf 1106053)) (node (lf 11142328850567594819598) (lf 139646433083459) (lf 891795194960723990) (lf 11142328850567594819598)) (node (lf 99135754527523827993837576) (lf 8264925065921484406828) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449944167) (lf 1144046255204073550) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593105863866925062) (lf 3342661) (lf 1044926379994693640) (lf 9961593105863866925062)) (node (lf 9002857885867424645268) (lf 864776895597117468) (lf 7969876236634862157862) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 8855301942174068244526) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13429734148749317144620) (lf 137998641561612) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 221203) (lf 3162487) (lf 1044925280483049484) (lf 221203)) (node (lf 1116998273120780456) (lf 7527091324072197799966) (lf 1044953867785797712) (lf 1116998273120780456)) (node (lf 6510288981) (lf 131953475846196) (lf 6510288981) (lf 6510288981)) (node (lf 13724918087124272316468) (lf 828747553654112278) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88859811120682653817520134) (lf 900815587818102830) (lf 118753162035214) (lf 88859811120682653817520134)) (node (lf 12953559225) (lf 7084360464600666636328) (lf 12953559225) (lf 12953559225)) (node (lf 6376054815) (lf 9150539929242110165056) (lf 6376054815) (lf 6376054815)) (node (lf 8121032761) (lf 1071957876786708536) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 90162369511432) (lf 1409359877)) (node (lf 1974447) (lf 1144031961552699459) (lf 9003083047152732979222) (lf 1974447)) (node (lf 44535388921925) (lf 8855301941074556616748) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 9150666042126304673878) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 3293521) (lf 1044942872669356040) (lf 46732801187861)) (node (lf 105015777091751) (lf 7896161312436369653788) (lf 8781713119864653971494) (lf 105015777091751)) (node (lf 121510599237781) (lf 1080959575597367342) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826572574799) (lf 130852286480396) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551960982613777399830) (lf 3244417) (lf 1071965570347876364) (lf 10551960982613777399830)) (node (lf 1564851) (lf 7896107270340352737310) (lf 9003083083436616695896) (lf 1564851)) (node (lf 136904298930377) (lf 7896125297933001785398) (lf 136904298930377) (lf 136904298930377)) (node (lf 69827109511255) (lf 1071941933532561430) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 57727112241161) (lf 12215148598) (lf 6125057704176870785044) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 7896071247040891846696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305049) (lf 9372062987713613070400) (lf 15101305049) (lf 15101305049)) (node (lf 9187586568371679461560) (lf 1130538759554515012) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 882786895388639240) (lf 2617319431)) (node (lf 16308936883) (lf 17047249022) (lf 7305793448880598712356) (lf 16308936883)) (node (lf 61028331806791) (lf 8855392013067104190508) (lf 61028331806791) (lf 61028331806791)) (node (lf 108807456308923179341512744) (lf 16844439560) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3691241495) (lf 3539291) (lf 1062968266563715080) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 6715371534432717832222) (lf 1044936275599687736) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 9372026949020989390894) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372026984762366017710) (lf 16844980238) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 319523) (lf 1144021518205829148) (lf 82468740972558) (lf 319523)) (node (lf 4094074909) (lf 8855392005370522796062) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 117659958689846) (lf 1810587) (lf 1810587)) (node (lf 140204444672215) (lf 1062939682415673380) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 128105521160357) (lf 918844280247222339) (lf 7305793440084505690132) (lf 128105521160357)) (node (lf 98530627489893313900199942) (lf 7822338313941447966760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 123158724870216) (lf 1925351) (lf 1925351)) (node (lf 8523817073) (lf 129752774836304) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1138699) (lf 3440955) (lf 1062931982679457800) (lf 1138699)) (node (lf 93091568025198314593222676) (lf 9150341751067296202780) (lf 8560262117887677497380) (lf 93091568025198314593222676)) (node (lf 62127843418185) (lf 7084369475098456277038) (lf 62127843418185) (lf 62127843418185)) (node (lf 9150666052579048063144) (lf 16844980232) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3825393685) (lf 3309929) (lf 127550328258572) (lf 3825393685)) (node (lf 8120639541) (lf 6715398556030482104350) (lf 8707836088069808390212) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 109963242962996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107241) (lf 891797948303196180) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125906229469349) (lf 1144001175226966046) (lf 972868784883023886) (lf 125906229469349)) (node (lf 8523341871) (lf 7084324435803647606824) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 7822338327135587500096) (lf 6241820701) (lf 6241820701)) (node (lf 2039929) (lf 1071947981182058534) (lf 2039929) (lf 2039929))) (node (node (lf 12684992677) (lf 954875276826345539) (lf 8560027923010472411158) (lf 12684992677)) (node (lf 48933703852103) (lf 9150539916047970631720) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 136353133035596) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 1062977065811017832) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 939622408) (lf 1597573)) (node (lf 16040452263) (lf 1080980471888609364) (lf 8781541974282720559126) (lf 16040452263)) (node (lf 128107668906181) (lf 8264952087519248678956) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 8265105231896812109908) (lf 7986864231) (lf 7986864231))) (node (node (lf 82814444134824463330082835) (lf 3293511) (lf 1107976775717404680) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 8855301932278463594524) (lf 8560181054193896308774) (lf 65424767508519)) (node (lf 64327403610181) (lf 900815588220796974) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057823949) (lf 138001057775628) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 3309943) (lf 882796790993436684) (lf 1269899)) (node (lf 499755) (lf 9150404802561591132190) (lf 1108004263508508752) (lf 499755)) (node (lf 6510288969) (lf 7527136373262611120182) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320661) (lf 1130511268676403222) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100617059360903) (lf 11678277678) (lf 1044953867785797646) (lf 100617059360903)) (node (lf 581699) (lf 9150395800859894513704) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 8855401031261475225664) (lf 15101321431) (lf 15101321431)) (node (lf 136905775554777) (lf 1130538758749208632) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 108856348885000) (lf 2483134469)) (node (lf 16174817453) (lf 15033983072) (lf 7305658340891777351716) (lf 16174817453)) (node (lf 59928820162573) (lf 8265042159511796252716) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 139652339056726) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136348821) (lf 3424597) (lf 1044943972181000200) (lf 117110136348821)) (node (lf 135802102669479) (lf 8265105201110486532124) (lf 7305793459875714990136) (lf 135802102669479)) (node (lf 134705007206597) (lf 8265096203806836424750) (lf 134705007206597) (lf 134705007206597)) (node (lf 61030076637231) (lf 85222083428366) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14966579351) (lf 878307490923020316) (lf 1044953867785797644) (lf 14966579351)) (node (lf 1466539) (lf 109961766567966) (lf 9076861061328427384936) (lf 1466539)) (node (lf 1117015867454570696) (lf 9371864823832450269238) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 65428660084791) (lf 1107970730551590934) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 57728185999369) (lf 107215269249088) (lf 7969732111551181389844) (lf 57728185999369)) (node (lf 112713432342661) (lf 105564391079976) (lf 112713432342661) (lf 112713432342661)) (node (lf 827459) (lf 112163608428616) (lf 827459) (lf 827459)) (node (lf 1007723) (lf 1044943975603830854) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4764852231) (lf 3408175) (lf 1044916484389896200) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 8264852999531353325596) (lf 8707745998485074772004) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 117659287601196) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905372803303) (lf 137998775795720) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 118208171532435) (lf 3490145) (lf 1071984262045827080) (lf 118208171532435)) (node (lf 31339772813353) (lf 7895963155152276619294) (lf 8781623057767711047736) (lf 31339772813353)) (node (lf 103366625961301253300994070) (lf 7084369478396991160372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144045712696983726) (lf 129752774836238) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1400995) (lf 864780749256523806) (lf 1107967979624251406) (lf 1400995)) (node (lf 12685058205) (lf 9150548917749667250206) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 9150666024534118629430) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 1130504672680280102) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745468587) (lf 954873077803057219) (lf 972858889278717972) (lf 11745468587)) (node (lf 127008023060679) (lf 9150503887250951602216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 9372062992111659581512) (lf 1990891) (lf 1990891)) (node (lf 8523751489) (lf 138004682096720) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 24740957888523) (lf 3375425) (lf 882795691481792520) (lf 24740957888523)) (node (lf 103916265447589) (lf 8855211860285916020764) (lf 8707908128071660404772) (lf 103916265447589)) (node (lf 12396644407632502292552) (lf 7822239238048180518958) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9150666052578913616040) (lf 138004279394312) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5973155863) (lf 3309933) (lf 747678904554258444) (lf 5973155863)) (node (lf 8120639529) (lf 783713201815928862) (lf 9076861041537218084932) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 12080234548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507124990184) (lf 972862741596012564) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6641602578041397330052) (lf 11275624488) (lf 1107976775717404686) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 8264916056523206393896) (lf 17114341567) (lf 17114341567)) (node (lf 15101304989) (lf 9150503900445091135552) (lf 15101304989) (lf 15101304989)) (node (lf 66528440393785) (lf 882806692436803640) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1433647) (lf 13691543628) (lf 7305658333195195957270) (lf 1433647)) (node (lf 48933166964745) (lf 9150548923247225389096) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 1080980466318344270) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 1130537662458789992) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 91262015340552) (lf 1597575)) (node (lf 11745468585) (lf 14228676692) (lf 1071939182068891670) (lf 11745468585)) (node (lf 127557845983430) (lf 9150404810258172526636) (lf 127557845983430) (lf 127557845983430)) (node (lf 7986798631) (lf 9371909876321398472788) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 3539277) (lf 972878680487821320) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 918820091125661724) (lf 1062940778772955174) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 109962840309806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080994218402152620) (lf 10402529292) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10478164998020038606868) (lf 3219847) (lf 1044926379994693644) (lf 10478164998020038606868)) (node (lf 417835) (lf 864777995108745246) (lf 1108013059601662032) (lf 417835)) (node (lf 119311441764553) (lf 8265006136212335362102) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905641205941) (lf 137998776270870) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8486322021408760414342) (lf 864790095440904244) (lf 1071984262045827086) (lf 8486322021408760414342)) (node (lf 1630403) (lf 7896026211044618059816) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 8855446067257749012544) (lf 14967038111) (lf 14967038111)) (node (lf 136905775325369) (lf 138001863278660) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 129749619949576) (lf 4630814725)) (node (lf 1974465) (lf 16107724912) (lf 8707610890496253411364) (lf 1974465)) (node (lf 130306960629957) (lf 112161729380396) (lf 130306960629957) (lf 130306960629957)) (node (lf 66527500738633) (lf 139653010145376) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 954862087519248530) (lf 3424599) (lf 1107994367903711240) (lf 954862087519248530)) (node (lf 135801968418967) (lf 8855446047466539712540) (lf 8707746009480191049784) (lf 135801968418967)) (node (lf 8117540287063797563540) (lf 9150548926545760272430) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 110620845065368920025317422) (lf 137999849668622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1581215) (lf 107212853329948) (lf 1108015258624950284) (lf 1581215)) (node (lf 2056363) (lf 8855355976573503766558) (lf 2056363) (lf 2056363)) (node (lf 1007709) (lf 1080963973643878454) (lf 1007709) (lf 1007709)) (node (lf 113039213253971786519461942) (lf 828752499644497956) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 11342766245) (lf 963875879145463872) (lf 7231952420594004721684) (lf 11342766245)) (node (lf 8412670172896167502018) (lf 7822320299542938452008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876611) (lf 1080973869248528456) (lf 876611) (lf 876611)) (node (lf 2089087) (lf 1130533262130511942) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3522863) (lf 738672804676943880) (lf 11208417415)) (node (lf 33538930286629) (lf 6420223628153316507676) (lf 8707755005684329529380) (lf 33538930286629)) (node (lf 100949364644899552838074382) (lf 9150666019036560490540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803301) (lf 137999849668616) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 118209782145159) (lf 3195235) (lf 1108015258624950280) (lf 118209782145159)) (node (lf 66524816023607) (lf 92369580261406) (lf 9076861034940148318264) (lf 66524816023607)) (node (lf 119311441748167) (lf 8855256909476329340980) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856946257) (lf 135250333057038) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 24741763391493) (lf 86866653634590) (lf 90165322481678) (lf 24741763391493)) (node (lf 4362592311) (lf 123155906297886) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 9372062982216054931510) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 91269867634726) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1417261) (lf 1080973869248479299) (lf 8707836061681529323540) (lf 1417261)) (node (lf 1035937878814244998) (lf 963862685006020648) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 13690847308) (lf 1990819) (lf 1990819)) (node (lf 8120967233) (lf 1044953871208480856) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 9887797112474035109892) (lf 3506497) (lf 1044925280483049480) (lf 9887797112474035109892)) (node (lf 134702591025301) (lf 7895990175650529263644) (lf 9003074047650059616292) (lf 134702591025301)) (node (lf 12396716473473078755400) (lf 100067235512366) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906726091) (lf 138004682096648) (lf 15906726091) (lf 15906726091))) (node (node (lf 5973155849) (lf 3309935) (lf 972859988789870604) (lf 5973155849)) (node (lf 136902151184567) (lf 95668115193886) (lf 1107994367903793222) (lf 136902151184567)) (node (lf 48934106603593) (lf 116560312827956) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662547) (lf 1130531059751780372) (lf 16443662547) (lf 16443662547))) (node (node (lf 8412526040113556504708) (lf 918841537910636588) (lf 107757508788238) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 7084333443002902364200) (lf 12819226783) (lf 12819226783)) (node (lf 1008927826794610844) (lf 1008911876090347584) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 66528440295513) (lf 101165472284728) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34637770711055) (lf 116553870327875) (lf 7305739397988488773654) (lf 34637770711055)) (node (lf 44535120437257) (lf 123156577386536) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1117010363385823310) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 1130534364192292972) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597587) (lf 3522845) (lf 118753161478152) (lf 1597587)) (node (lf 1433769) (lf 1117010363385823299) (lf 8781623039076013375510) (lf 1433769)) (node (lf 15772262603) (lf 864785691690139692) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 9372026969911710318676) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190509587) (lf 3539279) (lf 1098979471933243400) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 1080949679992717340) (lf 8781623047872106397734) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 112161863598126) (lf 119311307530437) (lf 119311307530437)) (node (lf 1080994217999302828) (lf 127553751547916) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 990895282651873428) (lf 3473791) (lf 1044942872669356044) (lf 990895282651873428)) (node (lf 1548467) (lf 105563719991326) (lf 8781695132953935151192) (lf 1548467)) (node (lf 136903762043081) (lf 9371810780636921724982) (lf 136903762043081) (lf 136903762043081)) (node (lf 9150688575524852891828) (lf 1044920335768289302) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 22542605918217) (lf 864791194952532022) (lf 6789077440436839301140) (lf 22542605918217)) (node (lf 46734412161093) (lf 100066832859176) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321745) (lf 9150666030031676768320) (lf 6510321745) (lf 6510321745)) (node (lf 136904835801273) (lf 1130533261996294212) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 107763146588293) (lf 3309863) (lf 675621309442588680) (lf 107763146588293)) (node (lf 3557187603) (lf 1144050655733727352) (lf 828752496758816804) (lf 3557187603)) (node (lf 129757137707210) (lf 1116987273641574444) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129453998121) (lf 139654620758136) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1237015) (lf 3359067) (lf 130849266335752) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9372026939125384740892) (lf 8707755016679445807160) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 123156980039726) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735727) (lf 138001863180302) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15101075613) (lf 1116978477548462108) (lf 1044916484389896206) (lf 15101075613)) (node (lf 4362575925) (lf 1080950779504345118) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 116560447045686) (lf 1827037) (lf 1827037)) (node (lf 140204444672243) (lf 90170356006948) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15637749927) (lf 12886237248) (lf 8560117993903508357140) (lf 15637749927)) (node (lf 8412670172895966150788) (lf 9150485872852442087464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 7896161336625625464904) (lf 1925349) (lf 1925349)) (node (lf 1148555360443678910) (lf 1130538759688732742) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2751537159) (lf 3424567) (lf 891795194289242120) (lf 2751537159)) (node (lf 64324987297813) (lf 756690504540028956) (lf 1062939679261327396) (lf 64324987297813)) (node (lf 53331750412361) (lf 9372062976718496792620) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905372803273) (lf 138001863180296) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 963870385950048390) (lf 3178857) (lf 91262015356940) (lf 963870385950048390)) (node (lf 35737953542185) (lf 8264916051025648255006) (lf 8560181070686570725444) (lf 35737953542185)) (node (lf 135804250415255) (lf 864790089736650804) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584194665) (lf 747682760227078164) (lf 7584194665) (lf 7584194665))) (node (node (lf 88255274414891845003001860) (lf 10940039198) (lf 1071946878649925646) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 9372026940224896368670) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 8265042170506912530496) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968232630) (lf 1044926383417786406) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11068532865973856059428) (lf 13423370312) (lf 9076870022348193775636) (lf 11068532865973856059428)) (node (lf 44535120453701) (lf 11274928168) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 117661435084876) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1071975468972752984) (lf 3162371) (lf 3162371)))) (node (node (node (lf 25840603750411) (lf 3195205) (lf 828753594659684360) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 7896017197248293535772) (lf 7969822193439333613606) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 864786791201767470) (lf 16309199059) (lf 16309199059)) (node (lf 9224444023324234301610) (lf 138005219033096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1261056277933637640) (lf 3228021) (lf 828752495148040204) (lf 1261056277933637640)) (node (lf 864792845495992488) (lf 7896017198347805163550) (lf 8707908146763358076998) (lf 864792845495992488)) (node (lf 6510288983) (lf 9371909858729212428340) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 1130534358286712852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 56628003282983) (lf 13087637548) (lf 972886377069330446) (lf 56628003282983)) (node (lf 1581121) (lf 8264925063722461151272) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 1144019866924728384) (lf 8523620447) (lf 8523620447)) (node (lf 8121131065) (lf 1044936279022436408) (lf 8121131065) (lf 8121131065))) (node (node (lf 11142112669538808283150) (lf 131954482479182) (lf 8781478923887937257494) (lf 11142112669538808283150)) (node (lf 57730333810761) (lf 136350717116456) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 15033172046) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 1108015261108060268) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p37147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c691f84df01e2037c04891aca95b52c4a5654b38c42527aa58d25b295652743c4923f0ece0ac40e49478a947187430c8147071e1fdc3fe87fb2946245c43688c90dd6235c448883f24c252bc33986f10b7552be1c781470c32061c1e5828909821d82a56d25b29365274a5587950c3a0ac4a5654a38c32051c1c787f70ffa1fec48b886d1192235c448883f0796061426081ef29461d82a56c1c9177e104c2fa8667046e0c1aa55d25124b60124932949529532224a53c9150fea51c2a52c88f28ee0612a51c5cf0de21b242dd94a18ce64982a4fd3bb293b03b48f2549ba4b6526607b923ea92f06fc0cb5495871e185426183caa9271844a469260a92300aca47c3a708624412a46c20f2765522e1078194a9131bcc39c54878f0a1922a2dd45b1081521625483bca90751eca40c77b24c551fe311877b28fb1e44931547b800e004c2568277017151e61c58306a8ef232441f54758a9610e2a39c77124c951c6a2b8064a8df1774324546d8c461d94a35c5cf0d9d1ab69f488de8d471a8c35686af198d51a61c685eb091e0ea2a33c86d11225034277c44f22ad13b6276854909dd4df602d937ca8cb11f427554638dea17fc2ec546189220ea2a2fc04322ad23561ca88d4a8bb0a54a1f545b90da23a4322545987ba102432485e12491515e01480252209515630a84cb0795514e0979424858f23243fd42c5858a0c9c16354518be61e64335544f8be61e6c335544d809601a400253dd828a4f72a1fc147287d512e0a3828f034a061c9ff864aa89320eca23c90b1015511626e83d8a887002c00380d8a883001c06d543f8c1a01440c347918dea1e443b0543d872e0f4a143c7470e920372141c287063e0a0a9b5c05b26d550ee26d83d2921316ec39988d7122e2422a1ccce5286f0cfc1a08c10a86b2fdc3e88c0281c3151429f83750f810376070801301b950ce3a493b4a86318242ef86f30c86237c48a89070e691a7e17782e919c51a6e34f85bf0d3550be2b68442909323e4424542d8e063622a15c60b0c9150a60e68204a84f180c0bb42ab8cea1b1a152c2ab054a0ceaa12c09101b5508e43688e8a84317ec337415d828a00bc0ed815c8ec7024405c475f8ebe17243b1541f8c560662a0ec3950ad615b41df485f9226217aa0dc47f0dfd506648b88fca82f053c0e88020a82b39e43b68e68a7f701249fd5413851e061aa08c0150bb1503e30c940d871e0f22a05c38f00aa0f2a419c833120323d44805409807602d2a03c14d0c4e1762a02c6cd0fe9500e032882f905e500648b87f6a7ff1b3446f48a79192229a9fed3e911414fee1c783c927f3019444489150fe94fde20183e91cc522be48988aea7eb17643d986fb0ab54fce1c78147106e22240c3872b07954fc60a2802f0bc605829f7c40f0cc94fb630d8666a7d70e341d353e9922a22229f3c5470ab210ea9f2c14502b91bde3d986f6a7c70e342f083f5074d4f864018830a7bf079419d46f78dee156a9eec2590bc600cc0af53db8bc20fe432453d9812202d23e1c59906f61f0a9ebc571075610ea9eac7b10b2a1d643e053d3820a0d840638126a7a304141b2808302514f3e3d893cd86de1f0a9e5c4d127931fb441253c79b3638c43e78e36816f02dc00580bca78b00ec1dc47e5800a1f943f153c180b24f029e1c7b10e7e1f042a486fe9023244c40853c1872e139431483daa77f0de43e253bd8bea0eda9ddc14d055a07040cb53b98bc605729dbc14d037a0ab40cb53b586ea1efa35ac7b90d69128e25184af0ab54ece0a68621037e06529d8c6070db2192a9d7c7390b5a19229d6c571087d4eae38c87a6a753090c16053a780764e9625980b8a747024406f47c58f621f129d0c395029600f4010539f88fa156a9cec5fb086e0efa478c91511e11fa63f489029da33b4c768855aa7374e5447053998c0600f41dd5397919222129cac917105d4e4e1288302a723187c9c2406d821e01b2106c20d04120cea9c7c4230ab50f561cb83d4a70b0e5c1eb537d872e4e12410d37d1041114e229938d8fde209a9c5c7b10f854e2633a86c4a70f1ec40cc86270c561f129c2c62d07ad4e0e3158196a70305340cc537f812203629bec91d11954dee1cb83daa6f30e5c31683daa6ef053431681989007242c4014899923a22629bac3a726d21a12476c90b11d94dce2b78a9aa6e315b421d536f9216249a9b6c91710fd4dae3168196a6d323b448588809177232c459c91d1165227640b88cc8fdf1fbc44e48479232211a45bc8d111751fb63f688b6a6cf22144648834a6cb198c20c481d8b76207443e47bf8f621efa9b1c87f122e2382337c6750d2d19b633685bd0cdd4d862de85bf0d894d7e311875ca6bb02c41da84bea6b70c3414d5359829e054419d534586ae4d129abc871102f246440b5355868230c242cc91910b14d4e1cc839b0ab54d4623d84d082d705ac0f6534f872e18949a6c05907ad4d2e1219346a6930d0c54a5347839e0d3419d4c6986b20d5c6345345847a0a6a46ac5ff077921e641686cd922a20da365c6cb0b8e1b323f9c7f310f1215e3f988568fc31f8446a85baa687081448f885391f2214a426c91d10994d0623e84b8a67f21bc99ec91d10414cee490882991a220a248dc91d1235207648a88d48fe31fc440e53398206158c1a18116a66f04142c0835b024d) (ReplayFast.packedGroup 6 0x132c447873d2997232448754c18be2066ca5344ef8be2066c30e94a6825f05340cb40c5818a0e5c30f812f0ece13bc93294cb2462068c91f879f0f36496c93186f3298200ac24794690e0a1fa63f48884920f245448354dd81d64792277c61f072e066c3ca923f034648c40a681970e9e0f6a097c0c50c3e497c0cd812f293e492401584ef299648c402394dd034648fc0cd9478a9bb499430b8147071a496c14494dd0cce16fc2f992630eda1bcca3488851192236c41f890f0b76062439a867303de1edc3639260a9bb499492d86eb276a49843b987b9044e528466554cb818a04bca6544ef8336496c2779231034648fc07691e5056251e2277c61f033605342778196a93f187c20585f50cd513be92d82af293104bea5680c5a4be49441c780c50ece04bc30286210c361874918926124ca051c0d18673247e1e7c3cd925b24c6130c3dc86f3121104be3b38049033604bc92d80f7247e1e543cd949f24ca498c9188615292a130c379888b111e245c46488fd121e1c1438387390912123c2498251052a49248d691e500761d8a097c049071e066c3c9879f24ca48fc30a81a3246205340ca948d03de52f493083c90ce604ba062d2510092497c0cd86af247e527c91880c528f2186c9308619028e0a24277888f119220fca6dc189294307ec8ab548f8de6498c9bac4a90e3513be30d926109de503a520c4b304ee1c7a062c19b24be527c9188619018a496ca3c8a3f80920a2407680f323ca46b4158838b24ca0c24a4a84c304ee223c93188c90eda1bcc4878738818b51e492f94b1293e48c430c814700920e3c14480c524ca28fc2df85f50be6492493186f326ea221446488db107e16ec0c4867314814dd61c7948f24bd290693081ef0dd61b2251fd25f293e48c406292650c32051c024838f0cce19ac375840f276a498492487b90ce64dd4442887d1192245446d8889294216ec1e591050e4a10c45208a3f1bd2176420f843ca6eb497c335840f249252c41c7948e818b52c430c814700920e3c15891e5220a4dd42fa924908620e9c43e89150fbe22241e580c5289a455a9bac6670cd61b44375840f24c24924339843126e952862e086f10cce16ec37594a0a93f01241c7814d0c424eec0cb91e5055e4994a2a888b122e21fca4f94c581da496aa4fc38f296203948d694b7291e49242fa94a28d5f4944024838f0336068c918814d0c420654a4694bd03de49843398611079204be44788c911ee1b5435b4081a4ba3d0404086af0c3e52b492d94db298a48fc3ca9265293e48c40a380470c2e51c43fd88c9107e061c0c280ed01e60a240f791e5235a4dfc096812f0f82455c0fd82aba4c21bb4155549f8c3e527aa6dd4c529b348fca6bc6ed0c3e17c40e48666a9ab051c02394138c2e504aa69c40b0cc9533e15781968eff0e3401583a88d5f020492e92510efe48c4357872f24b652ac3ca949891af19d4364472f809252c43c9879f00ca499491f87fb051e232441f94ba8d5f4944a2b8619028e01241c7806527f61fdc3fe87fb122e21b446488d7112220fc1e594bb030a07bca6792650e5e16ec33886af24c25346373861b0d91533e30c8147030a07bc1c794d08eff020492e8621299e1dfc91f879f2776527492d477fa98618840a6877f24a20124a5887930f32019493292630ffa1854379949790da24449c494970e694e263db87b924c21b9c9c454cfa4ba020431085f12999529e3768666a9470e54a5347898dea528a3bfd2510efe48fc3c4923128ae18640a38049299e06140f78767071e01949fd87f70ffa1fd448b886d122a235c44893f324ca534630e94af0b9e1bc42dd86af24c21b9c36454cf80920e3c420883710da245444887f50796019428194b5a962496a3c4c049071e053431093bb038247940cb82af24ca51543b9888924b624543fa94b48eff1d9c024878924b652c403287fd0ff61fd443688c9122a224441f94cf246218649f992650c3a1dfca5754978512525aa67c5f10ece1884a66c6ed037e199aa48c761057a4792040d25d24be0204a669231008e51c43fb891710fe4e442059490a99b52b4a65d25b0c3e5314a4f923ea993205c41154c78c3e0e5c1ec876108161bd492494bf24c55316a5694c381ee496aa60d2492803102c1eb473ba80221fa39bc73b0b661cdaa5fc02b28d15246924838d292152b630f9493872e10341eb4081a4be497492894ad24ba0124a5880650ff6232441f8081051252ec918949300924974a5880650ff6232441f8081051252ec91893fb297b52342779260a94f00eca5354a38e3e122425494a2a977051c30c8186a97318849dd477f8dea1dfc93154b7891212aca51c3a92491020604092310c420534a4b4081809252c403287fb119220fc3fe886d11220e3c0a3861901024994a2a818723ca0a24a5154b1804600ac01394b0a947499430c8147071e3d043fb87fd0ff6245c43688c911ae224441f83cb030e0614260872f03de03742dd86710ce6498430d86cf06f616643e040818c32051c024879301024794a5a87fb29462324144883f030d52d603280e5004600aca58d1ad249212ac1ca85f5294f103c1de40818c32051c024838f09be529c15880df011602448d6802700ca4fec3fb87fb122e23243f1883f000a06140409156a94f18640a3804929620a240c394a7106d)) (q (ReplayFast.packedGroup 6 0x4994930861d0dd628faa56c0cb0795524e37a875a8e5f084c02e40c58bea17cc0629248842741cc02b91e5042653121b6c44f295a5332109d15700ae479409a81c10c42494402080150f3e03948d6947b0e5e084c931838f05120abc932861528aa1bcca5742139e823cfc1828307032609ac138836d03de0cec1099261089e5334446890b10162c26043806922091cbe0e086211e82130406584cb0192499415787610ebe064c2e086670d7e49843e1844f161104d691f925120e6530c91f8041000e535c02b923103461cbc07891ad0c32068c0a394b1071e0194a4987f70ff6499448b88c909be21fc41f94d329764f642958289026a0372a6bd4dd247d534ea3b94b6a99b1844227940ca997173c3644081810241caa63c14d26d55306a248086897f1d3c16244bb8976150425f53df80aa4f7aa5ec7e90e1552d63a784eca9670e541de54af911e232448787690e7152b60439447111952ae2df86c8a94f1874333549b8aa2152c27345b18b6216aca4bc28d030d51e644794cb0e7151de25584ad292e4922a33c2710611504e26f82b101b950061588306a7e709c4135833aa7bf525427793baa79b3d043e1875ea777051ca0947378f721cda9c4c6730d112076339881c947f199c33685f50825240e30f8397081a51123b9c5cb0b9a0082357c2a306751a8e1c7829528aa52ec277d477111d0aae2fa94d2818b12549314081a4ba02042d585ad0bb60314155876709de4994351925f297a48fc3cf879b2966496c93192310bd6011c92487730c3e186c9289261292a130c3dc86ae8ee71bb4023819b0cd2102c9c492508d471a8c15544efa7be0aae062819b0bb60aac30f949f0cce492437685e724bd0aae27780c5055648c40d1923f033649443b994c10c3649840cd81a3247e011ca3c85b10b560a24a50818928ce21023b9d265008e176c2d685ab24be17942f392632492240c2e4937524b65254261888f1192243c3b9828928f11dce92d87730e71240e333866b0dd6103c930925b0f721dcca4a84c30d5f223ca65873289df03141559231034648fc0cd85db0b563d0430e84ef0cce19ac92f86eb0bca179c93192490dea103c205925b24a228fc3c8875d0b2a4f3418342ab818a066c2ed86210cce19ac155923f2776479435792490bce530492f46af881e5312155c0f724b61bb420686af24bd03162d885ad0b5603143b3890324be4fcc93294012462011ca49923f0f3e1e6ca559263072e187ca3885eb0ffa1fec924886d1192102c488883f07b2061426081ef0e661edc3dc82aaa927011c1478187106e24543fa806501ee52d2a00c0c5280252cc91f54018c42500492894932985525e2f59262a92310d42ad5401a9860124310814d27e64994481925f018a1d9c2d685ab29620194a4b87fca7e74f7c06253ef8e7e1762481c0c50d47179493187990f36526a15dc049292903162d885ab018a240c3519265057648c402394710ff6232441f8187051e5362351c5ab018a240ca56925b0b620aec918804728e21fdc3fd8917119221fc41f81870512535ca63923f09ca537215dc9030c3e1a8a15ac2b505760cea481c0c50b6216ac92880491206188430d861d2462498493294ab29624fec03287fb0fea232448a883f27e652ec0c2828f0d5648fc0e486ed17f5240e92889032956499402480c50bb652c403287fb119220fc351923129760a3c9f746a38d460312481d251018a176c48193efa47e0724a534903a986012406285db296201943fe87fb10da2324448883f0d4648c4a5786f524c617ac92486ed27dd1a8e2ed94cc818b497c2f39249072a031430f9400818b497c2f392490bca498c2ed9251018a172430e937529550316024925f0bce49242f292630b5e16ac062925b28e21ff44368891292a499437a85af0b561ff43fd886d1192224441f83cb295e130426294912461031602494b1081e12a403287fd10da22441e584c10a59020692e8081033603142f886a30ece4f7c93294bd247e1e7c3cd925b24c61bcca599231028e185c37689032492536c928861f29c3102c33454db818a1a8c9ef9265297a48fca5992310c2e011c3cd92630de61e7c92d8767292a130ca6d888f0c362324930890f0f721cca481cf411e7e0e340159469091e03b444291e51192236c48185bb0e1619c4128869703d607941c582ff05460aa419d54db818a1a8c9ef94bd247e52cc91892650c2e011c3cd92630de61e7c92d876727135254261888f1192243c9c48732a9671e7ca59925aa97b4f7c93285f10336068c918814d0c42065c37682890cd2455c02194c3291a49843078767081a1e649289263071e52f41e487b90de6223ca658734a7bf1e4c3ca949a8d4703142f8819b0d46187ca5346a3818a13bc932819b24a2012430a94c10b8e188430d923124c2068c91f86a324b6525444788c9107e51e40a3828929b51a8e0cd81a3247e51e4376866d081e4924a58814724ca1854024838f0be23d0479f82890d4607bc1b881891072210448b886d10fe22441d39455084a479434c82a303d64f7a351d26124ca4ed43dc8289028e1854024838f0d465384442887d1192245441f88890312503c1e586ab0e4a38eaa70c3a7084a1a52a6fc0e523c91a8e0a38615071e1a5421283a7110a21f4464891511b622242dd86a3281d1cf630a838f28aa) (q (ReplayFast.packedGroup 6 0x2244474883f079252043258187030a498c368828903de1aac3ce93cd01ba49842c986cb06f61f02488d4ad24a2066449391e5111249948398049037a015c48854ad91125296a6b9264a79b14bc29584a908294e4e0de82ad060d249e444926524a206648398049071e02043519455099648c444781bd1192239ca4092630f3a1dc45f74889a4a2066483980490102182c3cb888905621d7c3db93cd0c4651fc3b087910b9e1bc493185df2856238446f88e3122e245448588fd106e249ca119231028e06140f786c90da21f74383837f2725508e107941ea79b0664a09879705624f3246ec147299a07eca524889a4a206643cb907300920204305838f0c624794a6e9231284603948d688dd082a290493185df2856237c48a8837111252b4a1f5423a4a206648f2879720e6020431880e5235a2374a118414a8ff51fc04054dd8f2e3d0479f814d037a0abc315876103261bf4106934d870e0c1a0ccd0730092020491f8199246253748f2934d09be13049328779051e53a29a6c199246248fc839804929de1fec9a688c924ca20fc9dd54efa0e60124a38534d828e0204305838f0ffa1fec43688c9112223a441f83c9030e061414481ef269a51bc325925f0da253ae35592610c46235a9a6d4eb0c464984355934c833341cc02480810c160e3ca548199247e41cc024808129ea479402b94f124ca1de4488d4f3029a0204305838f112223a448883c929da50ac3258195032216b4313828929de1cd2a7ad23f29bb03ac83954a9898252a41e54199810218c40e5923f20e60124a6e819929e721b43fe9470a9e3020431582bd283e53ac10794ed24c2223c46488e72761066602b814d0102182c1c7889111d224441e494ed283e49943bc942b28de192c2d6925f29e2066431386d924c153c63688289031a1cd446b94ef8d4e4982a0fc057029a0af4a0f54dda47e537483954ed841e455ca669260a9d702043b387830ec21bd493154e98c1a051c0c3884110da4ebe4748911275d5276a61949ca9cf1e1404054e58bbe1e04a1553a7a7b6192492485df24c609dc9d354c3829a530a1edc629072e0f6aa71c56b0b51536e02c83d8a9b312ac29654cf808e533c0a6923087b7016c1ed54d78ee20202a67c047008a48c48f294c3855a4daaa58c7870101497692e91aca91f177c3bd942aa903177c3b5942aa8475204520c6f50bfe29029bcc62b299d4d3604087870c95497601380649a47239c46487fb00c9242602d937891d70204304840924920e341ee84ad29a6498c442876b1192239ca2c48dd81020fc41c7852d091212aca3b84ad2492498c3bd802b0752218e9b1942a85571ff4a1186468427508c3fe4081842602041ee925d0c3e0e5c9a6907311d64974155907310c6051c475925d0426187c1cb808107ba23740cd944f293e19b433592632492176c2f886eb071a0fec92f926124b6184c339943b24ca1bcc3dc8769291e242246ed25d0426187c1cb808107ba4d3446e886311d649741098081052a4994691925b07f649240e4949e91bb218c02388eb24ba084c30f808107ba52c4a27949f0cda19ac93192490bb617c41c683fb24be496c431814724ba084c30f839701020f7437592612876184c3399265030e1bcc42085bb10da2372481c059120552c692e81c911d51286250855a87af0e5c1eb534da69a4792a51c39700b213941ec548f89820f4a691d25d0426187c1cb8d230101218e92e82130c3e0e5c04083dd10c648c29bac5710971373e25983bc87af0f741eb48eba47e41cc10988eb00b25372691c3dd287523ae109808107ba4e4492e486380b60f5a359c91711d5084e928808124ba1acc431879f042528fe3dc8cf091b317ac24a870a8d674944040886304260204359924907ca41ca359d25d01020f740e4866d0dd64984376925f0ce61844368838f0bea19ac2e486210c3a4dd4918926524c6051c3dc948f0bca1da448485bb0786236435988f3921623ca431d2510102218c109c21324b5218e8399251010249741f292490422218a482c4a90a5908462fa821090c748fc399c0f12359199633582350cc91cbe420870b10da2412109c3ef20e5084625594a2818b2474431831a8103497404080c500b24794839821104260aae3cf94c484270844839805923ca016c9188017298a187c20681c90cda5144375926324c250ec93282950ed21ee469193b51b9d0846839805929ad04d630f82aa818b4974040813524a23d0479f9073042648c430c80c50ece1e7c3ca879b24b6499493182bb09861bcc44788c9121e1ce439982890f6e1ee4930861b03921bac07991ad07160bfc13582710e5e0844105833a8e5f1b1c11c867d0cea07b2062d25d0102494410992310c3241cc09a80410e5e455c0e480c524b628fc079888f235a23241c5890f06120c1ca0082770512499493184c30de61db439c40d78b8e199a062d25d20e652c40408135042648c492886190e5e07248ab8147071e01040038f411e7e0e2c184830704860a2415480d7018a09c419d94c3031220e448b887f29a614ac09e93d8a98749740f781fb24c2186c37594af8cfa1b22062c619028e0e3c8d694af031220e4420891710da21fc44894cd24c2186c37586670bb617d492480c5075152be0f781fb24c2186c3758667047217cc1a68284947f496c9289495299a) (ReplayFast.packedGroup 6 0x2f6040907324a20fc403381a7246205340d7923f033602f41568057032e064431394ed24c2455c446844f1216202c040907300ce069c918819b00ae05340d7923f055a06448ab81ef01ba048404440bda0e64794a62808120e6019c0d3923107a6455c003801323ca0ef48d6925107e2182c1c781af247e066c7a08f3f28f6498c2ef806107161f8c93294550ed6222c4478917119221fc40088e729a6190c05c80b5017a1b441358111041a08e488281d700d201d23f1c2af0f2e0c1a352c14d055e18ac0c943d3a3ca41cca62808120e6019c0d392311e7e3d040cd81af247e0ef48d69251071e0fc41d4926528aa222c48b887f00c2534c31884cb0fc60f4c20a803b017a13843139261111a242c405910522ae113c03489fb000a164e060808489c305340cb81950542083205ec271023a02f21e9c9d10a5204e48ab9105164e0304a2643bd81ca41ca1d4c14d26f1019e839808100ce0f741fe83f1080a4924928925b072a0ea40208047008a48c48f2862d28890ea6839808100ce0ff49248395080a496c1f8925107ba0ea427084ab00760ef42ed85c50b7a17ec2ff925f24c60f4c26084db09ba49948f286090d4a1dac3798739121a23d441e88e5287e191491886d3037a016ca45926089c30ea4839808100ce0ff49248395080a496c1f8925107ba138426e8059120a0f6491886050c52189493292610b26210443688e9074e498c2ef876b0e671b643224593872a01641ec862524c2051c30294a10309138683994df23590f6e314943a875341cc040806707fa49241ca840524b60fc492883dd075212ac01d83bd0b7a53d48f284dd29b50f2602d9384875348fc3999072833324644564067a0e60f24918804701020f24918860d07520e5c0cc806724b641cca7388eb235a164c8f284e109c6249c92487fb07b5249e04093db0ff7239c46487fb28e10f261d483c900ce496c83981bd293920de1c685e128c10ea61e481990982019c92d9073010218c49288417071e182c02483cb1116223c48b88c910fe239ca7280f324c646b41d4942b27b6176c92483950076373a1d4c0f3235a02043b3877724ca290492485e10056142c1d443db807602047a08f3f0c9251bc2ed85df24be498c25983bf273a52420ccc06724b641cc04083c907b620dc0cc92650c12249c04889d500b224149d192310512051c0238187108221b447493a693ab249c040819924ca182441b83db0792019c92d90730c62494420b8049292a130c44789d51b862ee446482f911ce4e8c9ed864929ca001c92485db1b9e498a493d07300ce496c07991ac920b06f4a614199906e0f6c1e49073056223ac8d693a30082016402b925124620664a3848eb80ce496c0799072906f164c8f24791a6ae0e022c9c06724b603b483943db80ce539c92d43c980ce496ca4c90728333051c040860b071e1ff43fd886d11922244474883f079251bc325818524be1b440f794ea80cf41cc040819900ce130426d84dd24ca479402280eb247e164c35294f307b51a961448295246206f4a6345938102019c0cc84db28e50f6e30493ae80cf066483983db00ce011ca6781bd2461019e1ed819920e6020403391e50d4a20dc2c992650c121e4492e4885828e07ec0c2479180b202049d18289055a48c40a38187108221b4474864928b2177ca3b92630f3a14b22c9c8370332019c8f2805907b641cc040862905621e449db93a324c648c48d685df0c1a009c32493630b2520de04094730ece019c8f283db1e82504c158875f28fe1f0a352c19900ce479402c83db072e41cc04087f70ffa1fec493891710da2324918887f11d220fc0a3860d030e0a249d180df235a002c013859324ca535c32494590bb6177c2f09263290a49222c9c059274646b4040862929461e4420492632492177c24a80c3871a0ea2033c3db0332020447592310c1a019c932945d108221b447480c30c9251642ef85e124c649241d3c79d1209030ea52806791d648c483983db03321e5c07291ad0b26019c924840929b1019e07291ad0c5202043068147072e3d0479f838d0bc200ac32488e111be245c48a887f0fc620dc1d394b7287e109429582890186169c2d28761000a173c37d8067271d164e31480810c1a4dac2049249071a178401585930c8e237c48a8837287e1dec144947c8b271e5c040860d028e164c44288c911b620fc0c2943f05121d84a3f86f124c21a942dd45938f2e02043bd926304ee164a9b5c3970102520c1ec48eba0e60f6c0cc83971e823cfc0a6805b0c5a06f41ec936b032a102407282af0542083492491ad24ca00ac08e88eb04e202da493c7fd10da23a41ed8199072e02040a6805b0c5a06f41ec936b032a1024157820f2492499493085e10c12244636c864687b741cca2f923f07b651c483943dba0e6517c0cc839701021ff43fd886d119223a441f83db00b2244493286090ef24eeca2c92310c5a0f62488c0810c52528ca5894590c0e18349309423246122260a3818687b71fec464883f0ffa21b44748199072e02048f294b10f1248c402d862d07b60f64932860928b11e260a3860d292d0f6e1ed81988b2702043c485f90dbe497a0ccd073010249441c7860b009252a492894ef122248c40a394ad24a2066449391e51112499483980490102182c1c786311e821ff43fd886d1192)))) (q (q (ReplayFast.packedGroup 6 0x4aac96b92792962004c02d8057260a48948cd80e500d23d048ee888b04e620040b780b303ae044403a54b1a95213842de817502e609a40f1820d06760a9c0c854ad80b618b427094a983ce09bc0b754a588564c6aa51c40b077552863168194a93b05d40b9826f2933078c19d549788562eca040c081281951f6a3e88e0a92714fc27554918b7a4e12a45c5f702e5522624880c2a90b18842fb812f032a05d43f18172a907180c0ba54818c0605caa3fc15f24f151f69ca815ea8f70f7420492ef26361b6c92644438c1a069c0c2443d887a150c22148638bc2218c918525da4ba48c2253c3730585128625384a0a8ef1bcca3487391182220a930c031085611c445188a126da4fa49305473848609f2a38c62b0329518e1258b26a8c31c6438b83bea8bf4ff4a06545989660efaa2ac5c70d2951364528470a8971c6425a5445824250ee2ce8142a863186c2f886e70ccd509e21493e2a8374f8c9ae8470a8272c249fe846ea81f1bac9f653dd8ada16a29eac37506754f462ee86e10c854f36312937a8e6f014439b53c584ee12d2403c80711514efe372924ca4a3494432653bda7fa11c204cc0ab01314ee62ef87830c9148c60189230a76f1e1c32653af8bd6030a9d3c4ab29654e763728646a7330c74164538f8bea0eea9c3c44917694e0e2a485a8a6f318743c69492a6ef15c49b9c4b726d7154421d535d914a2202326c64d0b56192a9a5c4b311a923763bc88dca68b166409852658b2216a2036c42100d93cf679c8f3d0ab5498e21593eaa4c34fac2d5940ca4bf1e6425e525da6c649328d6d1ad24aa0fd4923525ba49a178401a88e126da030a929c60b2819494645388e6a49b178432352498c4a0f6291fd3fd08e913be2778f3ea46310ac9f151e58f561bd43d451ad87d20f7c926491d8bf60eea48cc449088e457a48bc0872892061248ac6db03f6112c653490b9216494c1f492669227083c3138194921b01a40fd94c10311242e1ff83e724a923e631683d891eb187c1ec44e1837a138246ec60d2895065e306819691b7184446e473d80a61cf2468c76b2861233e0a693868b6301442d848c9872a518a351c0550d45231e1c79454918b05149dc48c38ae24d7208bc103022d048e082812282530414094415b828a056a0b0c14502c105660a2815882bf05140af41198206046208dc1030235044e0818112822b040c08a43a3871a0e8a1d2c38d074921ee1669344825704140954127820a049a092c105024906260a381888307051c0c143cb871e0f2a0c2c14703091eee3d687ba878f0e3c1e343cd871e0f32430c87b10c120ae43d882a903f21ec40f486991a221a2436c8d1119d204e46888128fd721b43f5480790da201a3fec86d0ff9223e464888e900b2324402489591f22252449c8f91125211647c8844811f244c047485b9226216a433c91910cd1f9e48c87e690d72474435485d923a2172460c8f51219229648588a49003245c40047df922a1f7a2ddc8db0b7514f6463853c917f230c29e486b917e14f2434c8c50a79219e460853c863721ac18d486590ce0c6a406c86906351f9e432831a811f203404740058fce00123efc7df00091fae3f58004a2af173c34b51058c320154224940ca0e71894a1e4f41809e533279fc05529750aee1f782ba9b9f052ca134b278f66506a0aec5e902b92c2602a940e9483162c9e849d583564f724e8c3952789249e1ca939c921f0e549de48fd80ae4eda37fc56d26e50266086809883ab1ecc37f414f829e07523dec7b10f791f063d887c0832b05340ca4193829a064a211c3990845047e084811e82ef052c0bb4175829605d20b8c14b02e105ce0a58172832305340c843b9872a0ee21dfc395077d19fe3da867e87b30e5c1ec424f82a2093a243c39b090d05be0a5816e8263042c09843bb872a0eea1dbc395076d022602b808891d718a4a5148e980ae52e2472c37527a91f0e3d887c2915b016c9bb487f872a4e62420c32f06520b021dec47d09cd061e1fc83bc817b18340a380bd030d20de369864290171daca4447fb8c4a4e123f1c37126951e2643688408e6f06943c4470785420cea1e9c595277d0ef601a93db26c620da0cbc1a50ef24eec05ed3ff0c9102260a682bd27050206356864680cf02048398067033606bc91f80890092533c9284089810241cc03381a7246206bc91f819b0112530c8f294c520e6020403381af247e3cfc7a0819b034e48c4044805b0c5a13841c394c323ca0e5c07291ad023a09c405b83090a3214941ec4089810241cc03381a7246205340d7923f033649441c7860b07e202f426083cb111a242c40583bd235a065c92d80ed23ca0ab402b93b726fe0644313812103de49848ab844f0111065e839808100ce06bc91f83bd235a4944305838f07e202f426083cb1116245c47e887f034e48c40cd806129a60e2c3f1926529ae065c009800728f602e493182510bbe1bcc3834197a0e6020403381a724624944305838f07e202f426083cb111a242c405888f1192243c8ab83d303de083c0cb926087a741cc0408067035e48fc0cd81a724620e2c3f1926529ae05340ca81910c4e0a2439b9260877b41cc04092510c160e3c1f880bd09820f2c446890b1016019c0d39231029a06bc91f819b077a47941568057276e064431381ef24c2455c0cbc44f1611) (ReplayFast.packedGroup 6 0x52b4061549d80ae0ab4097547b8072180413d8174a76f22d426653a788124e9a999c4e326f5400e301803d077d244630583f100520f262f182aa837301d431390d720063ffc10781b9033606540c98011000e0f24375932f035e06b496b9279054e0a84a54833b03c60f5e33e814e879301d41078627295601d410786270336065402b80070326435c8018fff07924cbc0d781ad25ae49e415382a129390f260cd90d700ea400c7ff93ed07924b5c0d4927902e605d40f381e304860cec1ba86ca879348941eb90d6837301d4107862721ae06e4997948d037e1bac02b9225070e4fb41e492d707af1e7c07693248793489407590d6870f01d437594aa837301d4313919b21ae06e41c383dd07e20f249824387a1ae138489b41b980ea083c31390d72336010c3fa93e9037249e40db819500b64c141f8860b281a112498d41b98fee4e5403a820f0c4e435c01485e302be09440dc92d71076275499a91dd070e4c1402d83d703724b5c16388e712221b449db491180ea083c86b86270bc600a43fb939502be09440dc92d710764cd44ea91dd070e4c14456805b00ea4dec47286ca870f0b1c473807521ae0fc4305942b0c8e1d9c3c586d1264a1b2425685cf0b7e1c7a0dcc7f7272a435c01488c503ae178c16388e700ea083c31390031ffe06f40ca819300b60a9c150930507e2182c32386d10d9208e433e8387067501d60dc94e7226e01d486b88e7058e13848cd464b858e164e012806483734ccc03a94e70b264cbc0dc92790bc6181c48844e1804a010c03241b9a666164c99786d903724c94a6682c711ce539c89b93330b264cbc303807521ae493432392ef0bb6177c98d803d266a1384254930528f652ca0dcd0d7266601d40dc92ab008e539c89b94b9233506e62c9932f266606e436d931a8373533416388e729ce4ccc2c9932f0c0e01d492686470c964bbc2ed85df0f1600f499a92d704ea06e40ba54cda1ae5334a7390d7226e009403a8064a9db070c13a8174a9d700f4a5954e9804a181c36d82ab85560192a73c593265e539686b94dd88064c6aa69c1fb0885020630386db088e0202a67c03b269522fe2198895117d525e0e385f7171309cc0ba483b84b62e222c9c0752666435ca6791370b2607240df92d72556184ca4b83dd233601a40fd81851076511c043844f01d64c1491294bb80b24e42a5cc613004a52eaa4bd3330b2606fc95590d7226e009403a94c52335164e89b80752666435c98d8593264a1004a7290d7226e0094a67931b00ea164c992840100ca1fe445294d3292e17d4999861f0cd21b442d084750896466a2c9c07529a6525c86b821123ba164ca4f945181e24b5a5c4c5ed02bd164e03a94d3292e08448ee931b0bea44dc86b859324f20094a5c93050c3e19aca2892d7050609645c45497a63644dc86b92ef087a0fdca4b54d38b2649e498d83dd21ae44dc01294cf00ea4ccc03287f726da5304a7392eea98317bc93145938b264c6a5e6c6ab0309164e2c992ef29a644dc03a9333085610f411886dd1799164e2c994d30bee44dc03a933321ae530498d94dd29cf102ca72d30529bf184427054dd846219a2a60c593299e01d4999861f0c424c1495588db2335138601284e08b27534c0f181e70bee052c86b83dd293e530499294b725de0e5401e821110fe05d4a5984a90502091c33f85d90c3e164a33fc41f0cfd536e30f8668a9b3090c16154d38bee05cc01c91dd007a4bbc0b890d7226e0094a67807529a64b5ca4f8275266a17ac24a80c329af221c3fe8064a9a7477407890d6a96f52dc86b54cfa1ae5336021919aa89f187c205944ea98b184c02394bb83f60194a028184a97301d499990d7290b1844270c44727f501d69998075290a4cbca5c84e1226d52e6003800b0012435ca5c819b21ae4e84a4f927903524b5aa56c3fb26491386a42932f0046001c0cd90d709c24aac0cf81a324f24b5c01e803925de4774a3393052636111c2158b0901e6222c992936d07161e7c1d28309092a09d499a466b8c3e1e7c206866aa8cf435c07280f3244a240c99244e1a1ae4ecc8cd81ef008601a41b693050c42435c8018fff295a489407580e501da4b5c8ee932509c20e2c3cf9466a95b435c474890325ae03dc9925485800e066c86b81a7035e06b495592d724f200f401c92ef23ba44dc1fe9485260a0124a569225055a06440f7919b00d20db2a56c0e521ad521686b81af25ae069c955819b29860394912407583364ccc86b90031ffe44dc03a94bb24f2521499781a7035e0fc495592d7295a4c12a42d4bb24f2066c86b90031ffe531496b81a32556521402d8592a98b066ca4fd0d729824c943cf949f0b27164c98254c1a1ae100498d54bba1ae0f740d6819f265e4aaca58930500b64e42a4fd0d7293e52e697794b787ee4c6aa58d0d70b270fac98d4075a1ae00940cd90031ffe017c03a932f055249e40a2819f03524aac96b862111d2466c912806901ca03b48ee932504220e2c3cf92ef06120e3413884e100b64c142278f41111622343f294470b250aa60cd90d720063ffc2fb817502e60d34a58922507064aac0d192d703c60aa21c1c05729090aa6a58922521ae400c7ff827304d2477419d80f307060aa4992879f060d52c686b80eb01ca4b5c13991dc80eb435c012819b20063ffc0d381af035a)) (q (ReplayFast.packedGroup 6 0x10c47ca412581920492149c7bb05260802a89c27502e154460398118aa1f1a2c34785d8aa07116c2b0807302322254a81550d90be21caa85c7b50cf6156aa84c5632335033e06780d30041541e13d8176aa0b0e541cc8438aa07158421955018af615fc6ca471f8b9216f438f54ff8832104c30f937aa9fb4b8c85d83e525e5126623d84fb093153ee83c926f034e48daa7cc5cf0e4105de3008176884f14ec2138496a9ef0de4a7ac74729e716543e054f18d7e53aaa77c59129d70de49c554e781061ac410253438d624d0c3dd54e58c56064aa70c54109d504ae2c683690e6204aaa6ec1cd02f60802a66c1cd01060812a65c595279d4cee1a48a9490af17f40b944558106081442b8454825703343dd933b025552dea528204a96317f40b854a98e921f02a52c82910a9527e0bd81fea92f212c3f8811aa90f07340f04433883a10ca27cc47b09f21342a3fc0bf09a151461e084e6a75f1d3c27553a58a9610fa9a5c5fb29654cd642f8824a65f189c0c95325855e13aa98dc58b010604aa982c16304fd0a660bd8298a5df107422a52ed80b24dfa96bd38d08a9203611e817b101a214c10052ab8c461d6a93cc629287947be2c580cd0786114c095519b8142045a89bc47d0969435e30d8668913f18840c9485790ae227a44ac895103522de45b8920a00318040b8480f902e203a7fec03902dd30f6570807314a12e062fb81708b6330f46ea8073153d12c60b8816f0b7a001c0ca44a581062e02245c6411c050f5e02c83d4870f0e1c1eb805500a641621ebc3872102014482f4387808a011c02491ee855317d4a7042578be617d497641f78c3206120e3c3d70675060e1bd85990f8104b62c887c0811f12549d74075a1ae06e495581c700ea067c252803924f101d604784b121ae466c02182a925de00ac03282c711ce1fd436681b9255601d44448289025a4cbc2f086490ece060c1c583028307023c25890d72336010c15492ef005601943fb9395038e0944139947e825b06e495590d72336010c25882a925de00ac03287f50d9a01d44448289011e1fdc9ca936d038e52e409681c924f20c142f7825102bd01d604784b121ae466c02182a925de00ac03287f7272a4db40e381b9255616ac306932f297249e40af825100ea04b40e48304825b435c015879f0f364c94a34933480eb16ac86b82a925de00ac258919b008601943fb9395011e071c0dc92ab0c1a4cbca5c927927ca075c30287f50d9a01d4144818303de1bac0e48239070e0bdc333408f8962435c8cd804305524bbc01580650fea1b343fb939526da0e340e3809b03724aac0a38ffd20024b5c09685b105120b14160824911123cfc0c180bf0476090c2d5860d260a07c40fb80c3265e122448180b9264a00e4245913724f201a40af8257011d16c62d893a5038e024425890d72336010c15492ef005601943fb936d28a24c1402c80df09ba4c94a34933526964c6ca548133016d514625890d72336010c15492ef005601943fa81b925564fa4a7352258c1a1e2c9ed45b1a5ae12c486b919b00860aa4977802b00ca1fd436687f726da06e4a4392aa825b4b5c25890d72336010c15492ef005601943fa86cd0fee4db40dc92ab025a0a2444485ab28a104b62d89225025a4e922d8c4b121ae466c02182a925de00ac03287f50d9a1fdc9b681b90b624aaaa43d2250b6316c4a28d3eb294a44da9d2c1c7012212c486b919b00860aa4977802b00ca1fd49f481b92556036406e805909824c1430c83caa6374d2c25890d72336010c15492ef005601943fb9395038e094498d534b85524bbc0e385ef0bc249e499781c528f5023e432808f0fc94c6e0af827b24f112c615494b725dd0aa61549136894b071c0dc92ab21ae067c0d181a724f24b5ca4b932e8553071c01d81b92556466c86b82a9265e069c30684a526964cd42ef84b1264a10143c084e104261922258c2a9265e071c01d84a526964cd42ef81b92556435c0d3919b00d2009402184ab29660ee4301842524f212c43fb94dd00c912c686b802510024e5403b815f0222094405b44a583724aac86b82a9265e069c8cd83dd09c21fd49f484a5264a1024a7744a583724aac86b82a9265e18348cd81a707ba13843fa86cd0086222416388e70962129496b51dd8b92532a258c1b92556183486b81a7038e00ec146878b244a192404885e30bbe49e499a827b274912960dc92ab21ae466c154932f0c1a069c27082c711ce527ca4342a9a336435c01281c7007606e49558211264a1294982861907de4c6c22493fb033e0aa493c44a58bea071c10880750c3600ec20594b3094a12c42a59391287a016427544b1838e17d401d840b296612c421f94a2838f435c8ee81c728a14efe01383fb29114e7612c8158838f47740e3932f03724aac30690d7034e009c8cd804329ca019416388e726364efc977939d293f176c2f185df24f24cd401e94eca8cf180ca7541c7a1ae519c98281b92556071c93c819f004e466c02181c929620194a4f80750dd61fd49f487f726da06e4955919b299a53be98294e7a20a4c6aa66d4cd264a1e7c206866ca99b435c01394e70bb617d4a6654e780ea186c9f686690f36102c99a946925dd071e03a90d70bee071c37593ed0f3e03cc99254cda9124bbaa5cc039292d52b60038174a953435c0158489095a) (q (ReplayFast.packedGroup 6 0x20040dc8335035e3f9c1e48f9d071a10ac1fb89e327d601dc03c85eb013e075c7fc93f91df10f26086810f10fe4e8420780571fb603b479143358ab2151c21f810d021e2f142158f9d10fe4e841ee805b29be3ed20dcc335064604240f68f4703522f1452f807316d503060db81bf1e8e3a047f340bb810a3e0c04e8025021a04241e480c1033606dc0df84e11e8e3f9c3fb85e326da4e540af94c1107627541288f9d1ff23be401d84b301750306489805701d63c8a042c09d004a01a40de880901823d1c042820f0fd607f41c78fb4810b0274012804300d23fd47408fe703723ed41c78084837323a4310854f0aaa016c1d4938526f6103427540c180d20274404936d037a00942ac8547087e153c2aa89030fd63fd4042890514ea016c3168f9d07524e149bd923109d610347f340858896010c7da83eb06da3d040f7888d0d4a511c0dc808501823c8c3f2c057055a0642060c54f0aaa02fc26580c109e227ec3f247eb837a010c2a7855502160f24313820f11fa07f43528f2309e23ed40dc8449118e132c4488b3b13f603043f54809837a010c44582571fea0f24313820f11fa07f43528f231f6a231c0dc425791162024021844b010e07bc0fe8fb507d63d0204ec025008601a42ac8547087e3d8c0a3809d1e46095c0cd81a316f6067c7c18f47297217dc77c8ead011a240c3f288091d16021c2258ff492070e3c1c68fb514ea3e7212bcf63008601a448b8ff507921384a028256879315642a3843f07ba0fac20183f708023ed47f38f9d1fb617d4a51890f000e492437585190269095e03480431ec6245c7fa809d1e46051c01285590a8e10fc195833109c21fdc3fa936d272a4fa48828fb50c4a0f24444943f0b6a185c7f387e500ea1bac04689031df23e0c15f82571e8e07141548b9508563e7212bc5590a8e10fca60883b1f3a095c01d94a2879300942ac8547087e0a3414a8f8300ea240c7f392311f3a29d47a386e5079129d62a38555038621fc01e8603200610244c5d4ed02ea09cc25c49038c4a1bac0e487950552199c7ce85db24c502767b180250086027448184e10fee1fd49b693e9220a3ed453a86cd11120a244c54a758b56183430b8fe71ffe23ac20592631f39240e1f5840308023ed47f389031fb5262e3fa93e9021a042c8828fb500b2036248bc1fb0c26112c48b409d9ec6051c012804300d20cd4084832b0336068c5bd819f1f063d1ca5c85f71df23a5c756808710123a2c10a8a75131602743f24e8b8dd64fb43cf8e8a9d5b066c2a7832b0a8e07ec7fa86eb27da1e543cf85a90f823f6c2d08ea787164f1a74bc4491f6a240c745c0f31fb5310e084810b07ee4fac44088a5287611da1e4c19f080618341e44c2d8b1a04a25bdcf63034e3f9a56cd35d27d52a962ee81a70c8d2a5e3219363246122a62a788a186564e2a221d53b089611247dc41f58dd20cac2a7938b0dda156434086d10212151c2aa8231044e2dec0fa8e451d8a3b4476584030c0e110c75a86a503fa3b5ca9d8ec10f7230b4024940d154a2234039944c8887181c2018047034e3a04a74925d1d66176c54b8ebc83eb1ba4195854f27161bb4368810b03ea228422584491cea3fac7dc8043080607f47b381a709c21fd416386cd11ce110c326808315b21f2c56448a19cca3f347e1844f1f5207f47ab81a703f62e120fec05b294107d6374832b0a9e4e2c3768681059632a44508e651f9a3f0c0fd81fd03ea3d5c3528fd30f722f846218d7f035a0d0474548a18dd21bb436881090216228473a8feb080622a4a1d84749153100c45188a926da1ff491884e11f4206b42fd8f49152f00f40b948a18dd21bb4195854f271632a40fd88a11ebe1a9454b8ff091430b2c374832b0a9e4e2c65481f503fa07ec4508e550d4a39f454bc7b91c19228603486810da21564084854f0a8e15540858043004a100c7408c2d1d2e11c454b88a311421a3c9f3880127d201dc7a0834903be050c42385a910e20e046ae83af081205cc79e4e9780e63a5c1a08a86985b153c2a38c1f188630b43e587d1187e30ec74fc5270b513a5e03981df2a862a1a619c87107012a5e6198a971aca0d24745c3812a82077a740c4030bc606b4a744b7b8656153c9c582cb021239047408e971d4e3a7c22595450f723ab43528e8b034e07ec5bd5545988632ac6bf8aa50692521c0fe9543870255064248874aa7f153c2aa805b0c5a24149bd938508120ea4275553d9e9206b47f5553b8ab2153c2a385551d8a3b442238ec0aa7304240858142aa6f0faca6f5527802a005c30d9526aa6b39841f48e64aa67189446b41c18cea189c19583310be20704a1894070e860b0aa98c5f10cd1534633a94d0aa5f200403c552d9f4254ac7c3808f2a264012a95cf491f0e52e477e4f2791d23c9a04fd36d0fca027c1d241c1829a0704a9355299e6a03dc7a155278be20cc42aa8675286217643cd879503a9541e3cd81c10ccd4f869f08078a7f300e4a8342bb80924fe415d55258f82548e30d86c49f2b548c1fe84031f29548e73283f51cb9173e2e7869c92230124488552180920f2a9e2c10d0212151c2aa80b5278a02ca3b9c10d021e1dcaa8fc4470dba4982a8ec7b91b61546e2e3869caa3310c41fe93eaa9af535c9f555179cba00f47285515855a510a748d515085e10a474855159d2e) (ReplayFast.packedGroup 6 0x39240a981f5008a39441d482851cf212e4249825f19ed0ea60cd85f111fa39f430b8e690a9e0cac2aa879b289e19b4a188e6109ce0f7473a87c500aa130c7329495088e37ec4488df71bea1aa43c48729031107d601e833482a7392401f8e690dda151c2aa84b71cba12440a981f501ea39620face690be2066c2a7832b0aaa23f43cd8e7d0cce50c430f8e750f8a398427384c30f72385a0a9c0e3007e39a47248035071a39540a386ed0be2066c73c85eb28d221f44418901021e23f473e8617282a1bcc46c87e104be19c453a8e50821f066c1918331008a0a040f48b8081c700fc734819b07ba0f8443c8e6081af01dc01f819b021a042c06b810f02a617f419a81e90072544c003802302e2094407181f52a2e39b47348e491cf217841fc94890f02220c48080e911b239343798e7d056203620fac1f5075203cc77a43a9834e03cc76f41f59fae069c7ad40e380ee043c2fe819b03d205c412880d72a2600fc19a803d0072001c07183a903ea16c478f8f0d1db63c647978f2b0eee17849df84910de652f22d8c0ed01ca3bba0face691c9203a4726410f81ae00fc0cd854f0aaa27ec071810f1c9a39b47348e450b620ea44898e7d09d639d4263838b03ea399436d844b1be916c606b89fb021e39b40cd803f1cd2038c726854f0aaa016c730953509d213147308e451cca105c2248db2881b1ba4745410f833600fc06b89fb01c639c408780ed1fad038e086854f0aaa042c02b8089055a530c27380e2821f00fc0d68f4313f6035c2d8810f01e63b72087c3951e860534086810f0076008402b840c8b6306b47a189fb01e63b747a1810b278a5454206c0ed1e05035e06b840d13462daa206ce59134a39b206bc19b02a60cd40f48039007a27540cd80071226008c2d8403f833615641918547066200fc20685fd066a07a401c803d02e210ec14080d716f6275206bc6ed0d321e6406b49d593aa39b472a81a51cb12dee2ac8547081a066c19a803d0876008c003803903d2054c01f8913167616c65bd8b950b623ddc0d78fc2972b3e1c0d78fea8b632e5422585b0972b3b2c0d78eb88b6316c47bf80f11de916c62ac8547087604240d786db1d1a3dbc2d8842b0bc208dc6214b7b80463994a8b8e451c8239d4215844b1cda1b6c7ca941a967707a4376869a881b00fc0cd83230a9e0cac1988045167639947288e451cb2269473685f10dda2414310840d0cce39843c9879908923a2c3e28e7d04fe39e473a87b904b633c259dc19b007e01142a7832b16762dac75c8f770be21bb44828621081a199c7b987931d1611247c687c50cd63e1a59dc19b007e01142ac854f0656151c2aa81a91346019c2f886ed120a188420686671e7a1e4c74589190f8a3d2c7a4866b8f721b74703404596f6394472a819d1cb100fe0cd8045033600fc00383350082153c1958b3b045a2e542f8866b2a4e1e7c47e87c50cda199c1ee840f0c423a5c7328e751cc23904a8f8e5c9d2f0e9c3b986dd088635e470387cb1c052e5659d822d0436066c01f8007066a042408589fb00b6015c3528e8b02863ad42ce953d1d2e2e542278ecf07d63d0444688a50dba11d259dc19b007e001c19a869b084a2cec4fd805b1d163af4a9e8e97172a3b14767c067035a3f0a762c44f07d63b067a0888d114a1b742384ebd9cca39147368e751cc254d42218f410db64ef259dc69b033615642a3879f0cda103c21d47739ece067c7a443a780ce067c7ab403f83360434087803f03d24e849f3869b008b08dc0fa403f9676066c01f86ed0f3e19b4333840f0b8e4f9c34a403f833627ec48983a9008a06540c8877313f60ab4144819b03fa0424085838b028607d411c81d7074e0c24128803f07ba105401d8eb52a7a39c474b8b951e8203944458e851dea3b749ca93f09d6b153c2aa84f106561f147328e6d1cea39f47268e610db6132c3dc8e2a807f153c2aa84f10a5a02c401f43a793f60ab414481090a4e0bd429180b7007f0e9c01f40459676086c11380451d5b171c34b404593f6066c0978289293a089c10d81ef12260ea40a6810d021e3ab41ca953f004200ec1d383dd075e3ad4a9e8e71172a3a5c022836d00d203947424eb5821239947208e6d1cea1b6c22185b0874f153c2aa84f1074e3ad47328e6d1cf239d473e8e6107d21b6c3dc88d09d6b54f47388b951d2e113c75a80e51de93ad60d683f100ce1b6c6db4ead844e086c9f3869a9677066c2de85fb0be217f49f389fb032a089c10d869a93f72cec4fd8e6c9d471d6416447e98fd2236274bcecb035a3aca745c627041e235a738cf1f035a3c0a5cacfaf035a3ce253ac1e90d2d27564ea8a7496f72dec0d481a31e652dee7a6819f1e692dae7bf81ad1e69268e0d789a296772cec7af819f1e892cee0d381ad1e6529d67bf81a71e9927ee72a81a11ca127560d781a31ebd26960d581af1ca1268e73681a91e89241637686212a61240e086810f1346269401048fd8f2a529a34cc6ed0be21a6243cc6ed0be2536a404c0b505091fae7ab81a11f850f2631186c8866b07a442b407780ee3f1a12bc2f501b106e630094ec8183200c3fc40bb90f24f9203bc0771d45027e086810f029a016c010409da8064f9203bc0771d9d02160cf806480ef39c404e8025008601a42ac8547087e02147c180bb1fea112c060825726da))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec21b4f738cf2053a148c2910a7204a27b7c72328fd3d9e71a87d51c613d8e19481ec9ebf0e04437933d148237fa7adcbf702f632fa7abc53f27493d363da81d306753d2e1a6816d0e2e09fa148c105267a213414880c4815b02b408f4f499092206a7a3c05703293d1638d82809e874da43444f3d815202b4010412f86ea090c32f8f0d28661d2478388e50d761af40c182c1058604bca03801f01b53cd638d82829e67162c9e94f2f8cc6522a795c5bd2955233e467805702613c9e1d684189a8335040648b0c9e47091c0ea47e98fd200d278fc27f050200e40b94813902621da786c2470e224f0a1e9c74707a53c1e38b87a29e0715c41d58e799cf212d277cca4106ca52da148c1ff0522048a77ac575023d3a6e3ab8e9a9ddf001c9bd84169dbf107c210814e9dbb0d6c1ab8b0c9db70d641ab8c729daf091c19d48f7914e23da768c5c10b7a1d82767c573023d3b2e19d935903a61762762d33f070109a61a6826929313af600c80de8df71bec2ec4eb983060f243e14eb584d20cea759c59906f61f12753c6c30bb13a7613481ec9d371d4c2ec4e9783a619fa738c5251ce13a3643783809d1720ac2b24e7d819a161c0934e798aa210e273ac0af023d39c61d584ba9cd30cbc0f64e6184da07b23a6c7430e9a176272ec09b04760a02253c243094d39667008a4116b139561b091ee9ca30f7c93046b987d21ae248bc04d122d2a963068aa4884f14d421348638692540a15dc3ef05750db6027836c81030fa4040438387d2218a0ddc1bb070539361fa925c91b715ec46d47898c0e1e223b6c5df0ed904962c381249c930d1c8cd4e45834a4892720c34d2609381e019939c922306b44884dcf808e534a6a4c34916d51a663008698920b06fc48241f780aa07da699c6012a250aa630f82a8811f0feca5f4035806a023a678c6252665310e01d93a687b70e5c1ed48c780a6231a417c5ff105d2e5601e948091f3016c47c4b7b807a373a5b5c5692a212cee2b487912a2129d62c883750f8127560639336934b1afc3e149a39d3a3a6c2ad4903a796049a479c5870192049a474d35b0701236e27a93508acb10742b2853c91b3130c8a4489186f21afc3df48838b161f043de83550d424b5c09448378e8a4fba21bc37b0b321f0c3e086bd27dd10d61bd934485170c5c1ab8381051607fa14fc435086e156a14ec29f06220a72417c03b28b11e262ee88368eef1ba4a9947738c4a1b123b6c6090ed6192239ec51f0f511ae602a80808d33070ca89466b83860a022d8c3ab08311556362874724f1124e14680bc874f07ec198c6dd194d043e2f78037021d0c8e02a88da838300dc2f793e482a7113c7d4412f802e5042087d3eb26ce4f92071c44927f5035e41788c4813f4e6c462404585ea037201fc07701ae00fc071809f02a60114195854f021e04bc35087c50dda0e9c0e0854f0a8e16842d48ea683833d6c0cf8f4282a7066c0a9410f813e1bb42f8819b0c3a23f433380450f1a0cd401c810e825f1bb42a7832b025e19d4a92412f813e038c2f8803f03363d9c3b98fdf2012067c0d1833503d207d47c3952b004605c47d0951304a20fec802952d0de61db43f4409f813e066c0e0803f1fbe038c0978f49035203b47938f8683831884489820f002e015c0e08192825f17c437686210cce0cd40f4800702e2523409782f51fbe03dc7c3409f8336027c0a9c1f527ce2cea04fc5f103361bb4071809f011223f401f8153035254a204fc6a103361bb448283dd01c600fc2ac854f0656151c2aa87c506463d0c7598f4b0086027c2738f3d1d12130c22780691bea37ec354836c813f153c310855502160e5c02d937b013e13aca8a952886470cac2a786a10f8a1bb431080e3007e155408581a906460e5c02d937b013e13aca8a8f8d1d723ddc225866a864700fc086854f0aaa042c273832300ae036a191c03f01c606a42a781090a8e042c0a9838b0b52050a0a9cf0701da3dea071c6ed0be2066c198855501c6053448286211c8a0f740a988fd11d2541c73e8e4d03aa012c1918289298e04bc0c98e61002e549c0f78615118e176473a888d0ce21ee422788f30d710c8e0cd86ed0be2054c47e8e7d01c61884a838e790de60cac2a787c111d2393401f855509d624141ee8e690646016ca938e611cea1ee439e41538336038c4828e45007e39a42ac854f0656151c2aa81531c9a015c044948d1cfa1f1473a832309ce102c72e8e650896390421d842b0f723762191ce450c424dec73084c3291a39d4730844f0f7237ea0a9c03f1cb203bc73440e3807e39a40a98e4d01c603a472440e382a6393472a803f1cd21bb42f8819b0a9e0cac19885550752011447e84eb059239f430b8295098e350c07189032a4e39d43e28d490d4e34ca071c19b0dda17c447e8e7d007e39a4011803b1cba038c2498d45282a09dc18241539caa066c0a98323008a0ea601c8334864700fc73486ed0be2066c086854f0aaa042c47e94b91cfa394430b832305120ea472e93c501c600dc00380db0982139c30f866709271d9c3cd94771cf10ea6144819b0be223f473e861729723944734810d021200ec1d480b5016639e4a0a848904a217b4379870b11f6241c17a8739026a130c73043238a9e1554085937f01ba016427341539caa00fc73486ed03360c8c2a383310aaa) (ReplayFast.packedGroup 6 0x563e1be833aab1b01641ec558b8c5a176294ac1ad033e4a52ac4d09107c6424a95ad2b507ca4af2abed57b214a55f486255878b7a0f62ac2c5510a8612e2ac1c327063a09faa3ed47d0c89024e04980b4ab03149420b4e75882a0e541d685d889030d3c73a409989020262abfc3fd25c155eeabd92e507ca4be2abec3e3215955ee1f883fd25b955e62fe869c93a321fc1db89d10bfe0a0aabbc5f30bee09faabac0bf09d155ce2fa94b2aae3157c6c4556f8a0e13fc6c0556d8a0e13fc70a4b3b86922ceaab5c28f0ef22e722e7c5c10b9d55a61218375057d02661228098aa3716f4a8d55678ac6158454d4dc38a2213fc2878dc2aacb011c7404ecb869a3b2aab1c5630abe2aaaaa8cd1d1cfa364a9eac36518f93a46978930707e242e2563ce9100ed0b6e2fd83b685af0b6caa88ad505ae2b1a91ac343068229c275ac821024d09be1378eb4a4571ec412193d4a0ff48d4940922b034206b483f5281a46a06bc0d2907ea45741b40d3922aa46b48d4940819d035241fa940d281033e426291ad243246a068c83b5267a4ce558c0d081ad2109558e83a81a72465499e93390c5033e4a6aab0c60d1c99557e2b08b38aabb0d044bd555b8ac235c2aacd33d27a5555e2e485bd0e3555560bd927caaa70d941b08c66aaa30bac1698b0eaa9f14442838d8685b72b2458e82db160955361ab8c7485330d7c14c554b8ac2157c6ee540585021bd47a2d4051e8913362bd84cc9d7b13fc2888d908e1f004475e41f186ca04140f8470d8e1e1c325acc35d06b62d62aa4c31d0f812dae039868316d5071e08581c70261551e0e68200aa8b2e54a58843caa870b8c5f955418a060324a1888f283e34cf442e80c5024607c414b553f847a5492a9ec00726f535062f885f90f452d2e5a58d40aa4f0d84a9354df8c021c72124d4df1a09071e04a833a8033006412481c6a947528c5cc8b8d059a2ea27bbc2fd1eed4da61bd8fd329ea037a15bc2b10605025615b80949a074da46818ce0a9830d5c43d4d99a5921b7c96346fba6a61bec2ad42e585be0b946cc4ff59fea06bca605171a2a645c40d68ff499f3093c19d4095812a54f267accf509f633e2a9ec6fd049d54d61a88ef4aa67068485d544f86c6513aa96c59728c954ae5f9815518a503e61b1858d018e03e40934d0386fe4da41768d02a7eb18a49fa5529814a1262700c7bb0e463802a93c82510be3ed2a92c1cd068a1f9a7dac23d05a23ed2a8fc0a51c3151ae2e4946aaa2f14e49e9551585a2099212ac8470fce09540ef55139bc631543418e30aa230b34762550d85f20b0243dc2cd10f5541e2fe8694a9d31d1ca7447c58e921f12a81d50b079153b6168829aa9bf1c0c70c54db81420d1c08194a904c214dca6f54a9868e0284a548e4884c708f4131424d8f66093419d45b18a4a16c2a27c585289d3fc63a787a89c030c5c11d94da994b32947008cc0994b3fc465e86a719493fc63548ff0a9d31464a325487819203f29b4c2e105ce36627c6c3751f1938ce30f85d89c0338047194f4986e64da25b5d4871e922daaa6fc85b10c9094e12981dca837506c40c54db858205e410054d38a4a1eaa593c35b070105d62fb81748413092c3878b26840f08244204203840e0c4c10154c18352456aa5fc7010f4921eea5e887a8e2b1c543878ea6a97b54341c054b78e2a1eaa053c3470ace029c08b4e7d86c239f2a55c7450cd1520e01e9482a953206442d8260a94f1ee46ce54a3a946335416f8d16a9470b3c1698ce08e1b1c542ec47098e1a16b438454a18682077a335c66b05093a9e3608ea6a93b001c05a5499850200e413f548d8b1a0da40934c2d86d230b2a44c81f11793e767ce8d1705b22ea2a40c3cf082d51fe1ab83809697032c0638b4aa8ef17e434b5335a66a0a5aa34c27d280a05caa2cc5fd0d2d513e39887baa89b11f428b8571075612d29cec57127393b5e3d98ed69ecf3d9c6cd539f8ae24e7aa23c0bf086902b62ba834f01593dfe71b8f7f1b354d460bd9350a87f3c243f35431904a506e40880fca82b1c0404d84989f730dcc7dc53cb8e3215cc9e5541186ea52a2a02c27d0c020a02a01c05901bd4fbe0e69366a3df161c27d91eea79702bc9ce53c584fe17f478f53438b124d0a07cc825102203e29dfc9210f753b7e76f833aa77b3d240f053a78bfa19ba9d0c1cd03b94e7628c9340a7371d2416153698b2e035409853678d563be29adc36506ce2d629a8d4a503fd41fe83f906b0356421a9a2c6bd0f7d19fe35d867ea66f154c2a284b69fff186c7ff533388f6240e2c38902901f203c08052638ace498a982c5670686498e0518116a4c3028c24c525d8b96174436252258c4e1b1a802d0051049120e24187410e223c8a8f7c47b1205466e0448eb2a0130f8c8555005902203fa7ffc61d0f893fe647686889feb409c81581ab20693fc63588dfc9c031aac700426d84da0cea7f5c85d10293f9e37587c29fbf090c3a482c09fb71a849c54fd7a65e53943df4fd38e92060a7e3c4fb26a13ee63a780d505853ed6063829a9ceb15cc73a4fa98b1a4f4a7d0d4e5115a064402b84ec9f3b0ba416a8b989f2b083c16048cf8b320dec4674f5b9eb635327c6c7590f891a2e18783808cff1a2c33f4f878d421bba7c1c6b11bfd3dfe3e58e349ef71a84a194f778e2e059c14144378f86)) (q (ReplayFast.packedGroup 6 0x7e40f986d11a6e03ac73783e91ccd34de0cd864d268507e63b38e4f1e423ca41f893b083e731dc0f980eb1ced07ce3d881fb03e607e469b8d530db24d0e0758e6e9a6f1aa49a18d36a77f0a3c3ba8d54a6d73d3c7858f750d463e3a9a3d3471cd63eb41f28f98a68f4d1c72f83ef1f254d1e1f083fb1cc54bae03489169887180c62152b98f0e1dc47c752b189ba0f5a943c62909ca1d92925cf5900aa3eaa923c7b50f66052c1ca86030bb10e8e2f2848f08520e8a86cc60b0c1a3d5286ac787212142d67d98f9b07ca39ba56cc4290bce2b6423b50918bc20f8ca1543cd8c1a1922029c05309960f323f4c25d0fd13d2e36b867303b61a2267bc57126d612f20f8c35b067e08f41c081f110dd20ee2c6836714821ac441493be9067028ca0d92628dab020c9f7455586de1f0212dc0c727a60b44a1840c38056179c06141c18bda05820afc34d268e3d3436440f985123cfa043c06903f6021a042c029010902be30c940a806f03e405781c10bea17c432b85f70cb616fc3ca878d0c3a1e4c01b815f04b6429492592e725d61b5401492e91076155441692dd0d9a1b240f7820f03ee4a1a12dc7930c3a1e542df865b0cae17c42fa81c1015e00dc0af825b0dc642e41f292f111d61c26075921084b7431c1f292fb11d603ac90e415fa59a4acc84b86d507ca4b3c2aa92ba806f03e405781c10bea17c432b85f70cb616fc2ed87950f1a18743b3815f0e1220cc1f0825b19ee00dcae38555212133deae086d50aaa41ea12dd0b50daa155486c4037806e123c12d95b5107520ce30e878d0f2a176c2df865b0bee195c2fa81c1015e03e42f8876702be1c2437190a28e130fbc1fd80f70daa4abc2aa92b882bf057c1fd80f7256d057e84d90d520f242a4247825b006e1c24419815e81f302bc0e080f90bea17c42fb87950f2633dc7a592472561493e1e18d7c9e9733dc05781c101f219742fa85f10bee196c3ca8793248e3d2cae1524788d6119c6cd94751ae13d2e03381a9033a428cadf908307c21d3ca6390aa9cf31f3c6304cf79cf202bc0e0865d0bea17c42fb87950f1a1e4c92787d919ee491c95884671e9610f46f14f4ba8ea56ec6ee821b1e9607f4adb52b1ab864ac41fd90949e971b8cae595c299ef0b7c16995c928ea56ec67b87cf2b721d243a38d2d1a8e119c27b95c299ef33dc7a58d3eab9334147a58d4cab730b7c1698d0b1e963562923d5b9248e4acc1f29096a48f491c84855b9a5764abc1fd9092a4d300dc0b0524fa49e31243ec8c5528ea30dc233839f00c6428a927d5bb0fb2315273cc1c1015e17d42f885f70f2a1e343c9924f2b721a0c93487d91cf156e6adc846b08ce39e4934d4752b76377273cce191cf2378a927c1c1015e17d42f885f70f1a1e4cae4924f2b9a573c934524fa49e573e3718066ab9b0fec247907cab931e4c3c687950be217d40e080af05d25724ae586e307e64adaae5d2cb091e4ac2ae4d2cd03b6446243dc7cf1a1502be07c865b1ac6196c0e080af0f9e34943a48dd0815f1e4c3c687950cb617dc32e81c1015e21ec3e78dd090f70d5c19f87230e8e3714065887a815f1f3c3ec8dd10e9234946738bc105a61d1c1418dc71b8a02bc6e080cb09f649048fd808924fe067c84b40af85a60d5c0579349070221bc99e95932a5704e45974f4b84863d2a89bd52b1a01070607c865d0bea195c32d87950f1a1e4c6d08dc917fa018c17490970a1e14042848e311c5244dc70e40f98bea17c432b85f70cb61e543c6879301f20702ae3d09b0daa4272adfd0a321060f8447c90aaa67706748415091a1220f8484940f9845a03e46e48c310446325c09d843d26762a545b58dae81f356fc07c8141087a570c23595c588ce378aae1c067217206a496240f9828204dc031850f0a0214247128e1916ae1d3c3a384bb1a9a38dc04d82d901f1570683783e120e156fe0a08e310a1e050471895bf1c3a39e46f2846500c642e2adfc1411c62141403190a5073e10f46f2524787f60fbc95781a9248d56f6111814e8a8715442a184b4ab7715ac9c184b4ab73019c96481a92179550eaa18d00ab6f56dc83c909b033a4222adbd5b70352068c91b55b7a48a067c94155b38ae212d2a4ec013293907063c685f10cba17d432b85f70cb61e543c995b30282070289bc56b226d07065fe8bc117ee070427e8bf10e8e1f3460141c197a22f045fe876708ce019c984930d25c24b14341825b073e0704adac8330e1156ce32e865b0f1a17c432b85f50bee1e543c995b52b662fa473cc5711cf156ce5e08bf72b662ff4235813b14d22f7c2be855f0b46233440b80a717220a0c04d822d022e0d245b955b58be217d43c994758ada51d42d455b389fa14145f88be90ae244da35ac60f0d694d062b5851526813a761a6832f1d3956c6a648126ab5f3924a6488f2ab5b0de43df55ab82aa019aad4c61f2879569e3298410a95b020c96b536781064d9a8b8c72709a53fd67fa91708323064c0c885bd29593f7e17a8fde825f0bd4097559d86865672a84c3472a1133c602c8cf0901b0d7c406436386c6319a126c10d0499569627f850f0a0e36fa63cc35d06b20d5c63c55a3a14a0fd486255a184fe533c13e559f86920462acec3491855566e3148764ab3315fc2c0857b16a5565e2ff83beab2b12a4140559386b623caac8c0572849) (q (ReplayFast.packedGroup 6 0x4fd473f87b10f72355c3d187a909521024a3341f9870e066c0fc883d1eaa011c7d58e9508061e1c0128d230c9920f641e838703f2180c1ca87b50aae0ce42a6854502964fd46218d531b9f08d42494d539eca01d47ee8047080a2372621c3250666310c2049467095219ac5bd81e90d4520f60cd838703f201446a98059107a491c2a6860302960e542a287b50aae0ce49fa85dd0c0a373c3b98e4f81ee3d726e7c0f71fc9354e2ee819b070e18c40fc92470c0a01447aa80470ee63efc6a988e111be1acc36688890512373c07b8fac9b9f491c3118fbb0ce61ec426f875f0d0a109443f95812005354e92386050bba1dcc7df86231f762a946a983dd080a1e0ca338fad09523ef23b9c77928b653520fcd247073a1b4424987351eaa3edc02385dd0da63eec3118fbf032e0f74202946703f212ac0788ee88e6b491c30183950f6a155c19c854d0a8a052c9fa86250e6a402c36980748e6b491c312839d0e6a3fdc7b485dd008e065c20281f9188603c477f47358da61b6c7e546a381e23bea1c3c19b1cb63d3c1c38f71248e1a8c7ba861f0c4a3e047c48735248e18947c4861f1f021dcc46f86cd1b9e3aea41ec4dd08120f523b9d2470c3e3e043b984031ef11a8e35181c51f011a8e1c38f711cb63d3c0cd83f10d463de43b988df27d2441475d4773a48e1814323864d0bbe1d9c7c5955709521e147be43879e9e0e1c7ba81c51f02178472d83e50c3200ac023819b05561a8e36884930dbe3e1232ecc990d4e32521c3c7b50f66052c1cb83871f0217dc71943879e9e052c0288e5b008e0e1c7c78617072e066c1fe865d0c4a3e24351924d0e6b1b4436984931f091a8e1fe802b008e348a32ec6171cb600ac0cd87b50f66052c2ec85fd02ce3e1439a88e126da509c7bc4387872e066c3da85570f660ce42a685450f6223ac272862927ea0f743b2875b0bb619741448767017a3e02028c19b0f660cb43d88333057e07140288e5b1e9e3e04785860d070e3e3c3b9883d1ee21a8c7278f750c5203b43b284db1ef91a8e2f087b30f62493432486d10ece124c9af86a31f09393e30680471c9d20f672d81c51f021dcc306804703361ed42ab83390a9a15140a583950c064fd47ba883d1c9f237c36693e91e7e032c1e5483da48e188c7c4854d02960e542a287b50aae0ce430193f51eea396c0e28f810ee618340cd87b31c9e3e2c41e816303d2537c7c2876728dd393e2ef86b91ef120f65bd832506664fe40768f7d0f1e12a4a02477387fa0fc47b88f750c52491a1c3c0511cb63d3c78581c51f02066c192833328ba1b3446f83870ee60f7420283fd07e23df47b88f7518862decaca94668ee71db47c593f901ca3b8a39ac7b30bc20ff4324876d0ece537c7c54387838a01447c08f4f03363c2ca2e86cd11be20e49b6860d1cb608ac0f48f851d1e16b47b8873507ba10141f894671efa3dd425483871f163e243b58d528e6b17747a78f0b28ba1b3446f87230c1a4dac32383870d471b4c7c445ad804a1774a8c41f388624faa028c1c503e6014479081f300a21a8c9a185ad09261de430480510336535436688df1aa61cda2d6c7790c1201440cd86d10ee6193432284030b5a3d6414794d5107a23043dc87348ee7237c36694d526851a8e0f9805103364d0c351804711ba100c0758f168e6f03ac79246a38ef2182436884930d463d947828f690bba1dcc32488df27d2231c39b477387e21cde1c38f548d471b4424987790c12011c9dd86cd11be03ac7948f2528de0fc41c38f1089271ed424943878f6a1ec43b941f99f5a3e647f08625248d01460e2819b1cde395c7278779070e01443568e770c4a398c35181f907da39aa028c19b28ba1b3446f883d1182014414787790c1a237432283dd0b5a17842ef87391cbe39ec2639467095239aa356c7b50da21b4c739849383d251621c3c19b28ba1b3446f860d0f6a1ecc3d8814b248e397c2f090910c8a398c36883970bb217f473986d30d8a39da0f9c1c506660cb415f819b0f661ec40f983871cde395c7278e7f0c1a1cdc31486cd248e1d943ae88df1cbe136c3b393db1cd50e1e9a183870c523ac21c3c047072e1ed43d987b10296491c2ec85db0c020e1c79084930eca136c35644939e6240343c184928d5b183402387b30a9a1ec42a984eb0eba1d9c24986491e1e3cb478e86ad11c13c860758f208d5b4db404743878f661ec41c38ff31f361d941fd84db1fb10e1e3d987b1080a0ff47d38f99051b136c3b241f3838a0ccc19682bf033607cc923828d216a4d1c1c383f107fa3e4a1c3c1f91cc50a361c387b30f621ab49d88e6f1cae39fc72f828d0eba17843b380bca76303ac356c7b30f623c847988f111e1e43643b2875d09821d9c1e586ad212107ce0f98e57268703ac78241f383e6188c73f8eb181d63cc20f9c387038a0ccc19682bf033618bc0f9828d1c9e3c847888f2907e20c8c75841f38c0a07140cd854d0aa6222441f888f03e6130427493431e2203ac731534387960f740fc83f11e4242d407394671a6f12ac77b41f987ba39bc72783e301ce397c72584ab28cd07ce0cd860511121b3446f85bd038a1ed43d8875f0ece34dc0fc81f3042e088434b80eb1cde39dc7398d538bba1b4c3224d378ece066c7d98fbb27624fdc7d541f38f621d7c3b3819b0c0a222436688df038a) (ReplayFast.packedGroup 6 0x51c1ee94670912491c3028051290609441ff8e6b095239ec3b586f30e1623ec3f08673096707d4739449389260fd41fe8e668927023c2498e6e811f052c2fb808e89270fdc7e2428d8f661ec4314828c879700aca1343878f6a1ecc1cb958a80a306dc028427b89be09ea15ec4ab2b29065e9b1819684f71ecc3d8862b057a1d92115c7b30f6218ac3ad40518386014210bc7b30f621e5c0fc40558f6601520fcc62909b61d6a0cbc5e107fa1dfa0b2c5df1fa1030e3d982750f3a537a05ed3630799015613a94de80a30cb41998051070e015405e81c51ec2065c06182c104f63ecc0b281f928ce1ea425487a283f310242594165872e030c7f9828f0f6a155c3d985450f62052c7cd81f9045605940f482170bb23fa42208ea10c4a10c46358fed1a5e1aa469541f983f202449fc87a709ba500a13dc19b070e01540e28f61017a01440cb80c31fe6535441f82c7008e0f041e58f9b005609ea1e5c1c500aa02f402883871ec2065c06183c10f62491c31784930796085c365449384560f2e3d193f903f303c477b41698dd2124a061c19b0f6a155c19c854d0a8a052c06181691f360e5492393f5079505a60b4878f096505a61ce81f902d2373c7f441f987ba23ac85a41699fde17ac015819b1d4210c49f588870ffa138476640c3808e066c3d987b10b7a17f430081690c06059c7f48fef1f3607e47d990b50c32030c44482890eca137c259c0f71fb107e67cd8fef0ece011c0cd87b30f6223ac27283dd0eca0a2406188890b661fa477b80910832149405c40c390724db401a80c31dee12243b14197838a01541c380510f6a1ecc3d8814b0966065c1cb85d90c023fbc0fc84e50eb507e67b0832d06660b047f9828f0ede35520cbc1c500aa12cc9238f6103363ecc85a81f90f661ec43ad875d09820a240cb44b3817a01540e2819b03f218a41e5c6231f663fb475095371f8909ee7d9819b00ca0f7485a83ef01e2519c69b8fd8810f011c227808683f301540e28f61070e0cb419982c1277e3fca0cbc4ef015d02f602a81c51cdd023e3da87b3072e38ca02ac38700a207e40478e571cbe01540268e4680ab0154731860d03361ecc3d880bd11be1b349dd88891cfe0a2494340bd80aa398c02c85e10c1a066c7228e6b09ba02f473f8779032e19141ee86ad249239da05ec7b30f6218a4475875b07ba1d9c3244055833643542f083e300aa065c73f860d0f62237c36693e9030a22241e581ef05121304a36883c811f07e41c3819b0966023c02483f1017a00ac12ecd23212102f61f880490c163d4405e8fa704f60974326427b87e2012430587b111be1b349f4818511120f2c0f78289098251b47d183231d7d02f6a6a93ff04f5023e25981f9070e01440cd814b011e3d4402380bd29aa1b3446f827b08063e5a13dc60d11ba0976a3786d109263e7a05ecf930f661ec47d3825d09ca18a447585db0eca0f7414480bc811f12cc1c38051033617841fe827b011e16b49b688e10c920f3486c93c11ed916b60cd8051070e12cc13d808f07fa16b4351866b1ed600d4770466b87fa17843d987b1008e02f414480f10e5e3ba426f959a8b5b178401583fd27d610943bf8489033601441c384b304f6023c3da814b00720244335804701ee02f414480b902ce058c34e878b1f6e16b474a478b8f6a155c19c854d0a8a0e5ca0193f509ba3f92335c09100721ed42ab83390a9a15140a58f551eda0e5c9fa81670171023e1fe85e1065a0ccc39186090582192447088df26da1b34a6a8f551ed6016404780351eba3b8426e93a284f70ff42f0819b0f66180413d86090c92238446f936d0d9a1dfca6a84891aad09ee30083fd0bc21ed42ab87b3067215342a2814b0cd60e5c2ec93f50c0a1924470936d0efe1a8c244827b0e4119ae1fe85e10f663d547df83cd11c24db43bf80f70912310c7d644b38f0e0e1a12ec7b50aae0ce42a685451f4e3e4c1cb93f483f30e1c0fc825d0cd612cc725878b0f063f8a725c38703f2097433584b30336393c75b8e4b0bbe03dc7f14e4b87e20f3447380f7058e138476444b38e5e12cc7254eb7870e097433585570a9a15142a980f713453ac62ef8eaa9c970f04318841728cd1cbe07b80f11de519ae0fc825d07e20124301838703361ecc335872f1ed612a46abc72104f603c4770472fa48e18149dc88df27d250347ac84491d6d19ae12e81f9248e180c1c387b30cd6188c39784a918871e3c38d472f83360fc492386050e5e3f3c1918ec68e5f0fc439788df2772401ca9b8eaa8e5f4fa458491050d73111c769466b83f209741f880490782491c3028631070e066c3d8862f0cd61ae480693b911be1b340c281ef046a1b2a35cc6030f6612a4390827b0d4703c4780466b87e201243d8819711ba17742ef86d109261b2c7fd821727f21a8a12ec1f90c060e1c3d98e5700aa310c12e84a928ce1c6c1ee878f1cce39fc37288dc84bb0154923819b064a0ccc73d85df0f061ae4a3384890956392c335825d16f608ac6ab8e7f27761bcc3974d578c4639dc3568d068d7301541ee81971cce39fc35c86231ced310e923819b1cd60fb49ef8e7f0c4620f673b83231c8d07e630183950c620e1c3da85570672153419685450666052c0fc8e571cc64fd41608e7f0ef20a3c92386251cee1534301814b072a15143da85570672)))) (q (q (ReplayFast.packedGroup 6 0x3fda157c3a90da20e0c12e80390c3205943da87b30296179c2148e7700564fac43e936d27d2238415785f7078e112476942af9cee0f043d88fed082a182c0d781a727a236c4a908f891ed21d9c39382af20150ea61c1825d0c3212447fb84291da611246eb43a5882a36b21c1c61904ba0f041c18447074a05941d484911fd21b6c20a8db689231ed4a8343a58c3203e430c825d0dde0e0e22387b50f66052c2fb8383140a17621c1c5f7088e05943da87b30c420e0c34a83a91eca2c24445936d1d4a00c421583a51b564fac32984890bd61c6c7fd43a988521b5c6ea438382ca19446dd425d8c3205943da87b30f62052c7cb825d1f3617dc1d48f9f0d2a1b9c7d18447140a176430e865107063e9a1d4c25d1f363e5c3da87b107521b4436b95231f450f1e6ea8dab13ca19442ec43a984ba3e6c2fb8f9702ca3afc22483c7111a22941d443c7809e1ed43d987b1161250341e38f411ea2181430a84c11f46501c7d386c5139a197c3ad425d9f2e18640b2825d1d7e065c44688a501f23e7c37083a99d260e86217847081f31ed407c43838f7236f212ecf9708923afa0cbc04f0892494a01cc0390c321ed40cb80f91f3d08ae9f486cd1e7e02bc3988c02832f014401c8f970c322f440c3c42f1d2500e630c805100721ccc01c861900a209720b4c1f31d3100e630c87b500723f2c07cc5fd045500e601c809b0c320f040b280510f6a1ecc0a580f9266e05a430086350ece061c0cb8491176e25b439741978f6a1ecc7ee8fd90d2a193c32f89690bb1061e2ab854d0a8a154c30581870706268a0b4c039013603e499b86190782059402883a91d5612542098bb681f300e430c816500a203e40cb816907523aac24a8bb712da1d741d08fe88ebb1ed43d9814b0bfa3a842ec86510d290ea604d8051064a1514215811f178e028c52e41698c3203e40cb803900a2182c1d4842b1c9a2f1c36d8495200e05a47fd43a98072186407c81970c620f040b280511d56125420a8bb6832f1ecc300871b0ece1e640cb83831d4a1ed411541978f6a08ac7f440f98072026c30c816500a215142a984bd01f20ea40cb875d176614945e7475d80a205941d481970eca116c3ae47658ebe2efc2918bba8ebf14942908bf48ebb2f742928bb48753145c28a8bb31776116c5da419782ca01443d8819707521d745dc852117d6116c5eb475d8f621c9c5e1852117f2116c5f043a997a61c9c5e441978c021ed40cb822b83d21a720cbc7b11fd24de403a40f98912182c372925a807318640b280510a8a1ec42a9875d28f600e424484b50752065c018842b176625ac5e983a50a4a145c290887d179e2f245e586cd0e4e1d9411580f90c1639342318bc484571ed43d9814b0bee176430e86510d2a01d207cc7b11fe608ac3af80f91ec1065e1d4875d00721864028947b1d561dc424481651c86065c750477187421d960288732875301443ae861907523f2c12ec7711d31065e0cb948e80731d7430c825d1d32014401c87651f961dc62188bd08ecb014419a41f3806207ca1d4c051075109763ae86190eca10a4215825d074317dc0b287b51c863a9401586950dce5214754425d885610a4028947b02ca1dc43bc8bb707423a3c7558ea11c861e0c024825c8ef30f0420a477180a219242fe8ea48ecb014430c8bd08ebb1864776875d00a22f423aec42b1d0d1cce2148bd08e5f569c2ec46358c0218d2356c275266e1c82351d435175d1a4645d85a28d131b7c32142af8f661ec431582af0eb90a3e7b08723065a0ccc7c082c103460a3c5cd466b8f6a1ec410792248c9300e45c446399f0a06bc73946378346535231ac0510f6651ec99b871a896712cc35586b11b9512ce6de86a91b6d05961ee84b310fe059431a83eb07ca3e5a31ace6707be397a0b2c3dd096621fc0b28e631f260fdc7d544b387ba12cca3386198aae151421d44b38aae151421d86190966059410886351cc63eac2008fac8c6b18d473383e71cd518d61f583ef1f811866259805107ba18d433680510aae151430c8b95087518d6259816500a215142a986352906497c9a34635864a151419985530e3212e43cf82808c33155c2a28691087d12ce25981650b7339bc7d983eb1f8912ce0b28493a7ee399c1f88faa82cb12cc249808f07ba05947cd85b390fe13be02885570a8a07d421f416589260f74201840502ca16cc27781a70b724df47a845b98296180c1c38f588b6707e4a3387710a9a0e5c0a585450f6a155c19c860327ea3f94254877b201907e63b387b30f623e642d981f91f4d16ce3b387790ed63dc402a8fa489df3e5c92386251f9e491c302873310fe10940288b9503ae238435984ef0b5b19cc369868889df01440fa8fca82cb124c1cb83dd0f6a155c19c854d0a8a052c2ed86390c6e0e1c9fa8f591f2e014419683332906519c0b282750e3212a41608f7d1fca0a3c5ce44b38926023c1ee80511cde397c5ca948310fe519c25986390bba177c31a86371ce639ec348871917f512ce2498e5f248e189473b854d072e052c2a287b50aae0ce430193f51cfe0f74a33848910fe1094028948304a22e540eb808f1cde13bc2db85b91cce0ffc36d8e6b095239ec3b5870b11fe23b434484b289df052c2498e5f0c060e1c72b92470c4a39dc2a683970a8a1ed42ab833927ea39fc0478e6f1cce) (q (ReplayFast.packedGroup 6 0x2f402a81fd0c5a531c02d83870512176c300891326fa4dec20c84c109b6147c27980af0dc203e47d18ebf03f2112c1138e0281f31b8421483cb10fa22049b68907114a238423880f9200e112c76a40f981f2112c8058609101503e67698ed90ed61e22057cf9b1fde3fb47668ff3071a00ac21493eb0ce6183c22586f3272e278c2dd4055817a00e404780350c32052c02a8f9b085202bc1cb87b50f661ec431285d90d9e089c9b040af9d9a3d8419b832d1fda08540fd844b1935015605e80c3006a059437080551ea218340d38047154a237c3668889030e0a2401c808f0c32059402887b117662f4c20c84f3051a07e47d38bcf0e62147c5e44055806a02f43708039018618640b2842907964db44708aa501f206bc7a780551ed602bc9e881470ed63d7410b8f6c815f18247b68217015d03e60b280c3017a00d437083cb26da23845528039011e0e0c32640bd806a02f42f58f9f08563a9205ec619017a03e47cf40bd8072023c30c80bd01f23fa205ec0c3005600e40478035017a106430c80510f6217849f1887d26da1b34470825d17a617ac2f0825d0072030c0b2827b1eca183402383cd11120a24394828d00e909ee2f0825d0072030c0b2814b070e18047fd876d00ea085c13d87371f09097601c80c3006a18640b28051035e069c07c8f851eca015410b805b12263fec03a8ff70c121dac36d8642817b00e404780c30c3205940288bb301f23fa40d3937d1ec900e630c8039017a03e47db40bd80723e4c05e8035082a18640b284291b5d02f606180391f2600ac01a861902ca052c2fb825d1f6e179c21493eb110223b405e81d707460abc7dd43a38dae4e2205ec0391f2600d412e8fb70852030c01581650bce4fac43e86cd0bee0e3402887b50f66052c5c0948b001e176430e8621017a3efc7aa8fbd0c6e09d47ba40c38072030c0478e62855f1ed43d9861b13e6176212ec039011e3e4c2fb80350c3205943da87b30f62052c24883a51d2a3eec21589f30bb21874328951d1f7d030e01c80c31cc505a62258ec28187186406180f91ce5051e1d1878126da23849e840af9ed615142a984b5015e3d72061c0c3072e00d40b280510f6a1ecc0a58e6f1cee397c31285d90c0239ec0a38e430dc21774918936d11c2190c3068e5700b6244a0a3c76b0f021e0c73f8e6b042e396a061c03502ca39bc72f8e43246222044528e470dae112c1d040bd8c0a186c30e86211f763efc7aa86730de6051c3f0405580a21ecc300947b018500d630c803501f23f2a01acf9700723eac0478fc50bc205942478fd100aa00d47e781690f1100d601a8f7900723eac0478fc5091e3f4402a8f970bc205943da87b10c4a0abc12e86d10d8e083c74c8f59017a07ca12ec0391f56023c7e280351ef20abc2478fd100aa3e5c2f0816502d2193201ac0391f56023c7e2848f1fa2015412e81d71f2e059402880351eb2016c2d689131f9d16b62f085fc806b00e47d5808f1f8a123c7e8805504ba075c7cb85e102ca00d42de85ad1f9e17f633986d30f12238435986868b5b023c7e285e102ca16b40b4c8e126da05a22d6c60d0f6a1ec432186d104361b1a01ac08f1f8a18340a385e1071a0e5c0b280510f6a155c3d983390a9a15140a593f50c9217647ea8eed0c4a1bcc01a881d1f9d123e01c8fab011e3f141cb8f9700a21ed42ab87b3067215342a2814b0c0251ec1c393f50bb218143128fcf0da6123c061c0c30d59123e7ea8f590bc23de40d287731ccd09767cb80391f56023c7e2861902ca014474c848f1f9610c412e8fd10c162f4212ecf97086209747bc82af17a1123e3da957884bb01547cb85e1086207cc9b688e104ba085c7ea86090d1109763808f970a8a154c7e084b5015f123c6ee40558ed61e0c3c08fd51ef2085c7e0403980aa3a6430c803904ba01540578fc50b5a3f4407c86351f9617840b280510f6a1ec40f9936d11c219ac7fe82731ef206943c18f590f1217f47e7466b88623f442a285531dda12f424ac4951bb918d60eb825d00aa02bc7e285e102ca3f2c31a8fcf0ce61b4c74c84311e8607ca31ac055015e3f1401c87b50f6218d22d6c5e102ca1ed43d880f91f963a6421881f3110223b430581d70b5a3f3c31ac5fd1eb2069c733460b80a234cc7bc82af835e399a057c61901f217dc02a825d0c320f040b287b50f66052c7e582af1f9e1844339860b0bb218743108fd51eb2492c74c81470bce0e3c3d8843103e621f49f487e1015e525437987250e5a3f047e887991bd1182e02a8fcb055e3f3c339825d0bce18640b280510f62003ca4581d71d3210c40f989f513ca22043538ff8855f1bac3da861b0f621b1202ac7b50f620abc02a861b0dd61b121d2c7b50dce1a5202ac25d00aa10a4215861901f23a9202ac2af04ba186402a83a509223fa43358f610bce0594766910511163a849b681f2874b015430c83c102ca1b941d2405580aa1b4412e861902ca3a8474185e10c161ec422481971bb2223444788a511ce11b43e4864280ab1b4412e804f1d9a1ec43da82af0bfa0974027816524620ea443e93e900a917f610786270d9d01563b381650f661ec41c180af0982015495592b880ab1d9c02a877b1da917ae30c80f88753182c2f08a9687071d9c7b0877b0f0e3dac02a8f4e809f013c2248e50855f18641c182af01f2) (ReplayFast.packedGroup 6 0x3c48d1401b80360deca7a801b1fa6006c1bd8599003e005c06f813084bb158c31a424f868620ca00dc01b042b0c942478a368037088c3d8836f064a007c00b94f501b617f409d85cb2702174436487bf271614fc10a85d5049e153c2e8801b071208b4ade833a842b0c942e1801f001e0e541cd82fb046608b4255817304ba085414180b528961e4c292907f07c625a210ac397072a1e3c3c68215082641fc4b4462b829e33e22fec5d10b961d24a1982f7058a083c364448f8fb2270a1f1c397072a123ca7e83e30bd70fc4851454d8f26060a247c397072a4b6c15792f2864b123c192854d091e17ac2ce8397072a17f429445bba4c6028c407454d891e190c2dd837f0b3a0c94315878f0a990c961cb8395042a0c92315c5bb091e281429289df128a158c279848f0bd6190c2be845f0b46232c4668899102e4ce404d862b0c7228944f989630786107432887c28b77123c2f585bb0c7204cc4b146398b02281431c89f308b6190c512867389fe18b4ac94325864a277a247c48f0c8519ae28385a3113a498a328c6a108a1191e1bd94f48c8708dc4e144118a4a104231cc56113e518de052825a8c6b168c44e95088c5b20842d1462b872a0e6c2b884bc8c330d94ad7460f85b2055411e94a88c17028407e460994821074041845b25ad18061ac83808bfb197c20a45f78a12018c08045eba9ea0dec2f544db89b64ad484c45eb872e007c00b839b11ca16543a380d909e1179eac980c92861177e0e685dd81063be22ddc399072a15d421d443388ba10ca2d9c0b9023d16b631e92d28aa70dbca7a454d8306050a277c58b020a11ec745959285030d2c14044e984860dd49cd44dbab120fc41fe92ae8503090c1788280857f090c178836b057d12ae1cc8395087512461ba8fde891f1f5c51e43a5872e0e5420983a488e3291c3e58a3c88131024227844722c9102694c844922d90f1e49e87cf128d0e9610a89de87471c843d543878b1e13a21c1c58f0b51014e30a8052867355ec1f7840507f64b7a19bc3e107da429a196ca2f148e1f3451b4215842a0cb2199c9ff14121f3c4d7432d872e0e5419690a5215a0f7c85c432d872e0e5419683eb07ee4b72196c397072a4b841f292f0864b197c208428f8ada541210ac215072e0e5414742af87fa4022147c28d21420f9c851428d87e60f84855421587f6085213dc63f219909d640c88af092d097612e89e508d227fa12ec45b08c627aa115c5a7042f1ec42c89352842b0e5c1ca840107de4b6a0fcc59127b907d631186e911ad07ce20185e100564fac39d814683730a9c3834187814a028453041659716028c52c41478086100c03240f980920276014809c8187178c323408fa3ae03c496640518bce07ca01cc03915a618ec56a40398c7e19045ad4035807200d47bc808f1f8203dc7334035811e014401a94830c0615142a982750c9212e406140af8e96139a047c039015e023c7e840af806a12a4061408f811e00d40289483064a0ccc38082810956030a047c03900a200d4a4182751fa202bc923808f0c563f543b585df0de61ed41ca87b30c06501c7e7860504a2059436c864311c250643858489018713bc80140af806a491c0478621015d023e0478051006a520c13a80c3015e014401a8039290609440b287b11fa23d642d984ef1faa177c379840920061dac7338fab0912069c385822b11f5030e01a840f0b6502be01c8fc4811f00d401c92470c3a3f1401a92470c46014401a81f500722e547ac8fcf1f961b4c73381a704622ff2040c2f5275500e60288035010200e404781f51f6d023e04780350b6613bc20480af2005023e0408039006a180c1ca80510f6a155c19c854d0a8a052c2d981f51f6e39cc7c2808f070e4fd42048fe90e6a354a040c039006a491c02883c10b6613bc0fa90031ce63a940408f8501863fdca9b863903463fa43108f6481873e14739832d0666186c31386231fd256047b282c100ea06bcab54081807200d402881f51d4a009427790030b66491c3028b95007a05940dc80af1ff6103c2928fe901023fdc31386231eca08c403a81a70ed61d7c9fd846317f50206028803503ea00e42d984ef200602bc2078fe90a4a180c3248efb007a06e404081a701ca3d94792838b2725020602495371d62020202ac4490d7100e601c8035248e180c0b287b50f66052c2778055011e186c7318e431cee10bc36b8447078d016e29085a880ab030c01a84ef0072390c737842f0dc2379201cc03500a22e541188039006a491c2d984ef200602bc02a86d701f2105c312805a81f3186c7f080f71f11015601c803509de400c05780510b6603e49238603072a15342a2814b028e194c2d48054828f1ed42ab83390a9a151420b838727ea0a3c7f940f9807215342a281470b5203e20a3c5b3006903e62a68035072a052c30185450f6a155c19c86310072105c9fa86e10d020144a41843f200602bc9d58054815f00d4301803d00a215142a9898a807300d492380510072103c20480af0c4e030c27790032b021b8c5fe80f9034e0e0c71c40f98dc63a842178de4818700d402880bd84622e52057c03500721024207868109de400cac0852100b61bbc02a405b8dc21b5c7f640558f6238e471e87c91c6100e634080350aae151421f887e806b0594028814b006a18640618039011e))) (q (ReplayFast.packedGroup 6 0x1ac4041812a8ee705ec8f647039472266c3818a128ee3028449c476b8ed6290a392c5d30b9a1f0439287bc8edb0d6c1ae89648ed71f3c519472586f21b2225bc4b7027a2504050899a896f04f44a0813d028204e4392801d001a02cc4cd89bf0272257c1ad8139002a007450985230eca288406d80c92b5e468c2b4850113de12dc4ed47658ad60e0a3afc5910ebb15ac3adc5230b511c964a0899b068e029c40b88710e4a26fc593895e8eab028c052892c8e9b1d343aa91cd07ee471a3aac3e507d647223a6d049208e0f7c8254737820a162c39b473b8a1216ea39bc41d117d1cd63f38c328e671654a74472f85a20b544cb472d801a00740a8814b04fe09f438c80b48e531644a78472593360b844df4715937e1c363eb8a388e1708f4a764707878e4ed237ec7550d891bde22e92ee86730cfc16f83808317062c9d44337866e41848fc80f123410cde19b904b01d646ea19bc0e701ca4252146c3392afa0a3419b90a0896f15ac1d593710a42154425b46f39046205c98246898d122052373cec51481195632a81ca8db31d1436195ac8da71d543a880c28d8f0b8435646518932194447946c58b2a1ef235cc31511e51ab61ad8699a862049a344d33d14811a1ea568a408cbb03248f74651915e209205dc029033e011c05d88888c87300c3e78bae8c73187437e80c28c6b164436545fd91fa1e54768446d87d211b49fe9252805700ac1fb804729ad17665fb8baf0fb22ff22eac74914e9174637b84a30e4116e621e8b7b00cd13be29384e18cbe1e8225dc47b0af6133a1dec58f077902be2c7847d015d12ce2c08eb50b45125646384cb28f1124e3b0922b0eb5003e0078eca8883003c79e4437801e1c32218c00f1d4d10a600787148797003c21b43c7801e3a6a1d4c00f106d0e96007874c819f003c0674397801e543a1cac00f282d057600794068187003c2ec4021801e0082028c235044e08c4368930b00a24c8c376931f01860e5c9358b9525d2432489983f5034e06bc94f92cf03fa1a9434c92fd26524c9c3b583a88187432498f930b232644cc20184e10fee1fd4163936d27d2239c918819725d24bf45ca81fd24d64a7c30680c280a34c2c11a823123260e54864805124d600a4899842f00d205721d0c5950e8e1ef2028cb9525d244cc1fb80510e7613820aec1db27c205721cac681261608d4113823107424c7c864839503fa4a7c0cf81a324d64b3c5ca869929724ba400d843d264e476425d849487434c2c1cb926b172a4ba486483f5034e0f2c94f887d03fa4fa40cb92fc872f06b48644395a5fa01241f586ed26461b44199919322660e840128e51085e01a445192e910022e5403c81db24d50db61f4923f032d0cce199919308924bf2199c447089645fa042c04701090cb6a928870864b124c2dc4217842e0c9465a86a719750c9635886ab1c55085e6fd8ca30d5237d210ac4b30cba323a08ac0a30229061e336861d006e19a20b2c06906d9055e8d6806682a7424c84c83e92129015602a82e705c22eb202acb8705da2e3a027c18702c9005eab78016803f002ca20401b8036007c89484292239007e217843125c1006e984913108564b9a00bcd8309f63632007c00f002e28bc1d285a70b4a085a00bc01b0429003e007801b002e006c0ab4017888228ba007c00f145e0c94196400f874a169c2d2800f26a6281400b8054801f007c007813d016a0cb43688397072a054c49b89f901463abc7738ee51dd6013c7424217802e085a196c017065a0ccc1d285a70b4a085e450821686670cb400d8215145d0cb600f800f065a0e9409e85a70b4a02d42778333078e174405187cf141d0cce00d83970baa17f49a98ee706663baa2fec01b072e3bb47748333888e0cca2eac0170ba913be00f800f016a006c00b89b3125e13bc05185d59dfa3bfc9a945d18146286a2e1c5910f7913be00d89bb138a1a9c4d7447186ea4e2a147c36b051d110e17893a887c7026c08b43998692498a147c2f129b108ae1b488f282e70dbc3df401b846e0504517801b065905a61f48403214101560b480551f9e113c7634169802e0e5c7dd81691f55054e00b8397088654ec0a98fcc82af0e9429184711385005e1cc801707c628bc374828e802f005c1f18634802f270c1f18a2f074a005c0ab84710a3a148c52387ad12c627cc50b8a2509de28120abc3e3027228ba00bc5d10732170c00b800f072a1ba437582350462244c0b9822b12e2055c2178429223e443c0d0910082af003c1cc82310b8608d40b9801712261bac1cb839512ee055c8d684151391055e1f183990da20e5c1ca815703b617f40d0910f0baa44422fec3e307321b441cb8395223e44942eac3df15b108ae1f18a2f074a01dc11545d187320f8c51783a50b86005c00786e90dd608d411889130ba225ac0b980670fd608aa2e8c3a5072a2b1c115442788f6028c213886a864b0c9411b84408b973b14ac943e387320c945238399046e0f8a220ca4707c71f444e143998baa49741d283990b960f8c92e43998f6216442d385d10b861a5c1cc839526a6110403b8a3712fe1a0c4f9401b803617f231ac141145d172e2e885cb04461b222fec5fd146d0f8e517801b07c517f63e98a3c8bab17442e5821b0d9112ae1a48b6a891f1a0c43143e387c626ec3e989bc87c71f643eb8a308737) (q (ReplayFast.packedGroup 6 0x1f246d4473586ba1eb40e683410e6920e628e83828e1739247f5870a903b0e441c988669017197c20c478b85a20b546714249849238d23c0c4c7098647da38ac7151ba11de6a41871928cd1cb63969097033e4902396c19d034641d2392d233035249fa38ac7cd1b8d190e3218bfc860b0ac418247078bf219dc061400d801a1cb237dc00d0e0d1b4e00686d28bbb003473a45d3801a1bea220c00d088110de0068436886300342184429801a10a21e5c00d07950f1e00683c6875300341d443a5801a0e92067c00d019d0e5e0068396870b003446440c3801a030a010c00d00410ace1bc83750325053635885de8297178c410401587d600a4a42400d870a08d44b78385046200544bc800d029a052c2e985dd0f0245ac375844b254d052e1c28231044e00544b98979029a1bb4374871502961c6c358898105661f0c041894885670e14118801512f21ba438a814b0dda053415981ad22d11c6e84581ad2545052e0a6814b00ce454422592388e2b0e1437486ed0462089c00a897302961c5439281fb00ce1c6c938471585660e140a585d3034e067c376915a856700341c2814d029640dc81390290dda1ba439240158e2a0e1400a86e90f8608dc09c82b2802b1c540068385046e05340a58139026656dc00a82b28e2b1de44af8385001a08dc0a6814b2b6e0b2c2ee86eb0f02174c953916b08961c544d545d3801a0e142ee86eb0f021e2c0cf90370ba6434a3c5c14d029648dc8ae85d324e91e060a6814b252e019c0cf90bc8ef30e14376814b029a1d544af82370e2a26fa392c1a10e491c561c28227103a0d0438a4725833e433c85d85d320691c6e0a581a7204e174c83d45dd829a052c2e2d4fb05730ae4950819f21990ae60d681a1211100561c28237046a04e40c184350b8a5002006c385046e08c4113801505721c6c09c813d001a16444d5898312ea253c3bc81cd06ea3f6c2ee4015802a1c923bcc385046e08c411389ab130625d44cf81cd01060d949a88a408ee34f742b693a48e4b0e1411b87250b8a0aca392c385046e20e22e6d4b30879007611b8142802b1a041c28237044e053400a801d027a04cc159895f0b9a15d421f854b2822036439289ab1306267c041817b018e450a392c38512be08c4aae835b05d21c561c0886f267a0e1411387808b9b1a041c2822714561c54500898f13de07342ee845b0d42173238dc78b137d1c561c2823112f5174e1c28227089607ec4c445cd829a052c03385cd03b6438c89681fb2225173698c929703f6462a1c2c3850e36050438a45c5802a00744058142896f0cfc2e243858f62174c2e684b704461b249e7854f070912de3bc87710b2204e4a088725134e1c8c3a38591027a003425b89b5129e16a41b0856b0cba26c21c2c38507124d6241cc13d001a26fa41bc6e52ac11c5638a8a2a8ef31de4515482180d21c0a40ec35906b6252a407c58f0a3a4f72405d36908691de64df87d914651dc63b889be85670acc515471594861f34519405b8ad6016a386c34d24550ae638a870d13710ace3bc89be83774cbca7287bc811b0ae4159833a8097023402587de8183030403c403d807a06ea071c3eb01c5202638c87a484971d0c12582c28fd7152c9eb41f7806e52da06fc00b000e037a043c1fb010e51240fb4639a37a039484b44f58b0a45c225bc7eb096d12ee27a84ba815f148c05741158ace0452157c3f5055d06ee01a81ba82a3054431c43bd8a2a0ef2221c36b088513a617a84e8832f0fa40cb47838bde49a23b6c68d1d2d0a2e01a8e5284ab0d1412a410d861a0a2a00cc10d00311dae19f94c084d300d4134426f806a09ba3aac2cb25011cbe1b08fb48e5b165436987c083ab092c0ea471d869e3bd238dc76b137d1c0e01793e127c9175e2f7802a8b8b0d6ca888e7c87c745b40cf915e850b0d0c2b48116801b0dfc3b683e30a3a003438e872f06061c0a006c76d07c6147428a828500190f8e3b683e30e361d54396800d8b8a003400e85d7029602d479a47558e360f8c3b6837f0e061cbc38ec8e50f151c0e2e2800d003a175c38e80b326821c0c3aa472d8f121e2a38dc3e30eda163c4a084b70e5a0c741a6878312f64f744f7871b134e1ff616a8b3a8e3705340a8874f05810f8e1f1871a8f070d6c1ae835712be290c3c189a687c70b2c4a08343096e0bd44d3835707c60e023f0d4e10b510f8e25b876d098225041a1886f10e24cf440b87fd0e320f8c3f047fda60a284a38dc76d050b0dfc3c588e506061db43c588e50ee2003400e815102961c6c3b280b5050a08d49a6471b8b8a175c3b2871a86db11241b645cb86b6172a3aac75523891fae2c887fd2a921faa3fec00d003a052c29180b50fd11fae396800d003a05440a585230f3a20223f4c7970f1e0a0a0c5c2f303151db63b68a2112820d0c3f58a390ee20bb4394898f06b21fa23f5c76d144225042ea89a705aa0d5c1a187e9870221bc99e95930fc304e44af476d8eda290c174896f0f9e08d4519476d92820d0c51081390eda172c4af478b94861f2c51c47898ad6145493247878b024f4a3c1c373029a054406a8ea28ecb14543b24781931e290450043e3934e250451093d3268214c41f1477f8a06179a3bdc50b10651de63e88a428ee328e43ea8a328e1b1c3451547558eaa1dc44cc472f8e5e2654170899e8257) (ReplayFast.packedGroup 6 0xe4c09f85630f5a15fc4349509133a0d2c17d8719044a26441b3822f12fa0d240e681171cba0c6a1c6c49d027e158c0818393072213343d6857f10d622ac283838c899b0a6c522438f893a04fc2b1810307260e443d6857f0a790e36051892e825304a44e0429b82520a6c1c6855329ea13541aa8379099a261437989ac871b04a44968129053604fc27f813f071a118c501438d8b6a0e3424e813f0ac60e3c2d18723119605cc44c86a111ce280a2dac887071a127409f8563136e254426685b510c6168c4d088cb2866226448345b5936e13fc09f44cd911e04fa1c7c49d027e158c1c9838f0d2213321c6c38d027d13562a9864712a10a6e094813f05360e362bd85810afa24c44a8855312b10a6e14d812912550a6e3b381290f6e0a6c51a8289071a1f7449188f11406288c4b0813f0b6e218c73e84d50b42209c37387ef0d6a23fa2d7c45f0b450e363db87670c8e060c4d283cb119e00dc46e838d0b5e04dc4db45af893a040c09f8563103a226c3e186a103061c8c40785a111fe22fa1c6c38d0b6a16bc1c787dd26de238c7c88fb10c0619147a981a11e7523769e0843489ab04fc2bd8393071e135218cc4370f46195c10480c2853726a41c783910e9250447e994330af21a844b08a35140622444c88a41010624da094c13f02520d6c1ab88dd12c23f4c4d44129827e1f643e8813f0252291414d8a2305aa13fc4d48fd311d50a6e24e813f0ac6040c1c9838f144613fc2bd88eb03063f4c39189a9099a203c06588bd0632218414d4129948a04a451a47418e961d04061493d876a02ca49dc6ab06ca533249cc351023d127624e813e926f4e3422b44d5819a39f49e484d4817b02f483f449d893a250a45fc4ff13f92276369800d0d8a0de431286c8893b127445f889d148a13fc511892d02521f6451a4935875624ce2a1843a913b1f4444e493186f653d44fe487f859652fa24ec9430276127443f813e925f0e341c9855f092d04fe09f8a2c893b04fc516849d117f28ec3eb88be819f16541bd80cf0261241e35088e71359127624e8a45120e24b6511892b8aa62702483ca23025224ac51a41298e8e165409f8a2d071e0e44a7883a10306280c4c889070d4225842be808308ae4e34094492b827e1f6451648ff871e0e442be845091f7026c77a48ed8d7a0e82473c38f0722118c22848dd8fa22912464c10d0535127624e89430266258224ec49d117f250c44ec13b1381223e23189ac910f04dc4e0487f8fa2270214ec17b0539203e1c9838f11fd1e2641588f28dcf0d94379413f827e05044e046898ada0e0a10ec41f018504fe09f89dd02722584344821d027a24d4289849d111e27f43b289f68d1324bc344851304391a2610e888f0d121b9c3ea88fa8dcf223c344821d0eca1f5450646898686087434488870e52203c37387891429203e43f821c8dcf0d6c4c682ed0dcd1a263e5821d843a13cc407813f13b204e409e895d117e1d9444e421d843a203c09f89d90272257445f858f0d1122fe50f892d0939221e24e8a190eca289a407c13d043a04e4443880f12aa24cc24e888f13d21d944f3480f910e04e440788ea910f0874443813f0ad615b44e3850913cd221e2798383027e288c28089dc8d134f744f6421d827a08721ead43d07aa16f400383ba843b221c464821d027e275c506850911b9087609c813d043a1644a7888e70eca22fc09f89cf12a6272c4c389310d124c12473c13f110e04e447588e7139e13ec4e948e78a12140450548b5a87a49e44764887843a164445a94e2843b232451a8139027e08744f08967140e0d6c22c86f3044e264a10ec88711ce205449b813d043a040c082892a910f1634443421d8f5a0e4c1c8886710462584616894314063524041897d043a2642473c7ad126e0e4c1c888e712c124de2b4892f827a250a496c5010a26287a483c35906b6253245dc359118d22d645a84f31446127445d48ff903a4eda47dca1d027212744ad48ed8d7a170a475ca23093a258245ac5151169227644e893e91bb237449d48e7820a163443548e187720edc0039586916b13cc45a48dd911e283245ac13d116912762c3849d2792564a464c8bb0f9e29143ea835b027e16444ee8a3b08ce17544d48a03071e0e442c586f313220de4a7594f50d42288c228938d1cf9231e1a182e10f223922379c0830de522fe50a8509116922ee09c8960916b250c4478a14827f04e409f89609143072420c489d9422223e1c6839304eb159c0518275260922361218fb8910f16244ab46f3871e0e442c58453025104fe09f810507261bcc511858f0b521d942b6856f142a27c44a180a3028227041428815103e4cf4501858b0aca4f4c3d689a911ca2912379c887148a164409f81410b52270409e856b2b26250c3798a14910f161c09f81050f5a0da44798823104a20743f6855d093a13ec50a85a9027a250c2b487eb13e121fe2c395930a0620943f6849c90fb1c8c38084ee90c70e4c1c780cd099e22f44158e7c907f1cac1b080cd12051ae645e882b045504fe28d8521107e288c2798587093a22f441595930d7228542b389c1027e250a35cc587093a22f441581050d72207241fc51b107e162c2c389fc907f22d42798a23093b0e4c1c780c9099d126e24d8533093902ee14a80ba907b3dfc41e87d70fa238fa41ecf7f1b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc4b3495386b6254a0c5c371031517462ff85d083e30b340f846738b0e19ca4dec5e91e9526ee1ac835718d526e61ac835b15d926be1ac835d06b62be2232c35906b62bd2102c465040a26bc6d7845f1bad119610289af08ca116c6dd49af937226bc3e887d70fb237946f389bb1bd526e64d7820508b611a44dc87d11c0a38344ddc65f0a3e16543a387bd0f421ea447288ed0d76261c4ca49b9935e081422d89b2936f1f5c6f349b586862a6a4d9c7d71c1126c64d88d6508be356a4d8c46508b635724d3c9a7074126be1028d711347116c6be49a18f421d3c17f498f9a92307a441c8831ada116c6bc488388c611a46b24205931e081444187d10fae1f644b58af719923334662835b0742239447686bb18ee252c06389a31965220e6458205931e26843e882051bd62d9470685810ac2167441e83590fa22904411933d102e21bc46585a30a0e388c4418ac3279626a4685488392ba1f446a4823118c108161ac87d90fae165447289af040a1d1c1d089b111da1aec4a5954b1366031c25985071bba220c6f949b39a5a220c69d49b18e8e16546f288831c09081647285950fae355449f8e09010608124d7c8e52abe2d845ae8b11074223b416a86a10d762d0c4a5857d1692141c2d188cb11a621343f988eb135b08d456b49ab930e0bf43d148eb86b205ec475838093530b8419f83809343263c4d08b1f1afa35c41c88da8934326844c785950e8e2c7c6be88831ae1269e47686bb12952686aad898f0b3a2c7c41e8d7106ca23944d08d1d018e12cc288954f1af616042ce883d11ca34749e9882510be165444187230e5e120467249a38a0e12ca4d0c98f2875267e9e98d0e933715f42c08b16932b08d417f498f931e1f443eb8995199a191c6644995931e1f442ce8359133620f46f58561132e31844ce8b3b118e0b544ca499d82662b0a4cdc98f06b21f643eb88e50c8e24fc71c8de70462317459d899982662b024cacd0b111a35624c8c5a312d325a4469498f826635f44c7955b191626646b8857d0b2e191c4c8847d0a3210745498da91856352440a891b113226524c8c57d1b12141c2d188cd102e26445494999931e191c4cbc23112b926561b386b10f7611443919450931f35f46b8898f132a14446d249958afa556c2d188cd102e264e5498d4918552646ace8d4924c630824c7c23112bd26360e9800c93171aa46bc498986ae0d6463b498789061c5c0614617a46a259ca1c44d58a0e1352276c1fd0d4a0ab427643cf879e194c30b474b8bc603e230bc74b0c5d02ee30b80ba930b1f4c3e48e3c9303380c66186b11c7513c64c08cc8890b12142784983a7a631d24c0c7d3198925fe71087d31c3925f636583c929e525ee5ff87d317f925e62ca8f8c92e7105c20985f527d913ae4bc84ea8e2b167438a8dc88e5b019c3969095033e49f2396c1a926751c964b9872d0e4925c64b88e1c92f352ec27349778b7a51524bac74f125d0e8e8f283a292e71cb484249718f9a388a4b7d1cf21720394908496d8a8224bc97684e692d7158464f49698fe60e024b3c3471525259611e80a12a290fe620283f92145252e21b894a91071074041888292bf257c4b1c7d70fb238e24aec95d12c31f643e88e3c92bf36843e98da492bb36a43e68da092b71654a78416b869a05aa4acc7170cae1eaa4abd44327b1255623e84e700b251924a5c5190e8e1e8432f894a92a70d741ab8b1292a30d5c1ac8c6c892b185424a494f8b2a50424a6c5631525252e28c847d0b2a1d1c39989498d8a4d3c27349478ac6157c54449458a3254b447fc5190e9623fa4a0c7210f411e2ea33934b03d90b9e4a0878b05ce346a4a1c3c9271525063c582ed05c2336249fc2d51aa90b9e1738cce926f3694a168ce492630b745c9488d85ea2232497c54129251e2e16e878a925b0cbc730468d8d261a340614395872a00822f5c7a104ee1ea2136c03504d916cea7e82af0bd64b6a1b1c35d06ce0d8a242c541090a16ca495c6530cb6030a491c7210c9e1e82483d50b0ed923fe23e84370e820eccad94395872a01b2478cdcd073e388214bc17b052d23ae187820091cf2d843e98b5c91932d9445fc7cd16b902e600980070171226e3e78c50911f1a842ef480ba67a0cfc1708e8c840b0d64063880b0246209c99e872310a621bc10287bc820f041c11f873484a7211c19f8359039a094ca9248878daa35d239fc73f086121a605280fc83ef07dc1d4420382f6080a431c5c122ad20765208d74901f078c0f3833a8e770d0c39d42058d420812405c35b05aa031c0918827104a4cf4429885f10de23222dbc35d06b62d4a1c6c35b0b6d04a61c694b2809704a40254005825200123efc1290fbd1f761ad835915e11bde05080a319e51bce1bb81308dcf15b435ac52724c91a2e1d585251015081634582048d230eac297958489273b5c249464585b255522bfc57f1c5116de1ab8b0a8b6b364c3e88e2e8aff1f4c71644d5818e12ca266c7cd1c511276147959108850e4e2c586ab010629049c686f6872315fc22d841d1482020c35892d6871f549c9e9438d8016121a14dc52327b908be1d794fe844b15c41da9372827f1c64a264129827e089409487d3146904a60948a3a844b08dc094813f13821f5c51d41298536291409f838d142a04a43e68a35071e207c24e81030722) (ReplayFast.packedGroup 6 0x2d92234c7d10ac2278c3394119803a1f5c2b082050232284c0c189a50e4611a42bd84ff091e3f4c1e58231246a133453d8aa315060d6422d82d51321133627f857b0ac213342d1845b188225443fe8d3a899b232c466885d102e0a146a489fd013630646058f7701960a745b9448f89fe15ec3eb837f0ac22b044b2845b0b46233440b8d4904623172234c9a51c5a2ad465c8fd306b2351c16a82311676313a08cc7d106fe15847178ac30af613fc11889850232352218cc2e10c15046640b88cd13ed007600e81330231007618c801d0ac208146c9857b09fe2a4c2348c2b1a92205c466848e88d3046418c801d0b3a26fc0c18723040a364c27f857b13823f4c2b084cd08d2168c68e88cb0196217410d8c8b053a138611485d8899b0c6400e8da0884f22cc7e343b1902a109c40c4319826e04661d88119003a1584102859d027627046c98b1f0af613fc06484cd08d2168c25988cb06ca0d8444c88b3191634743a494331afa1a8436086c3083a21ac22888db078636246b183190852518c49544cd803a0ec409d8da0891f220c2d143b1803a0464a1d822d0d3608141d884ff0af61584266848f139e205c46689d90b45123e1d8848f09c115dea198491139a13a22adc45b1c09138606484ff0af615842d184b3119a0d941b0881709c235241118c0a89c329c454189ef0e9250cc03a8aa30d4221aa266c8e7091e032427f856109660d9411184f0891f116c2348e04876308b46fc8e29156a123c6274119803a046210cc0a1283504662ce89bf0276081408c95991192032427f859d137e158410c841108b6168c25988cd06d2205c5618d490762316a208ce050f9a383210cc8c9019213fc2ce89bf0ac2075c1d88e0508b612cc1b283690432331a1d8c7cd140d04662668e2e803b00740998119003a1f0c35d820509c23f4c0c188dd026e10d43878423017e0ea4391859902161ec42b0859d0462364c2bd84ff1412195c46588cd1166205c26984d108f2156c2bb86610786263c1d88410931f306c6a48a848cc3263c54344e1803a04dc10285611d7a25942be845b0b46233440b81330462264a00ec227040a046400e84e11446167450d812f0276198458f84ff027628642b084ff134528662b08c671432344250dca230276286a511c13b1b2513861028119003a04ec6c984e1044e04ec33084ff0af615845118b1715fa2c14574845b047a168c465885d052e08d45644a2389fe15846be845b2aa612ca270c13b1b26089c50d874928661a8435d86bd163e13fc2bd8561019235f420e845b0c1221ac2d188cb113222cc2288fc70786320463d84370a4a138218cc437063121ae082857b0ac2107422d85a30966232c18a889910d5286e27f85611916259450d8b1e8cc3032c0648b04863314943d0412f84860dd43a49433025e0bd444886bb0d7a0c6429486608723032c3988fc682330464099839093470d844d14a1f814a0d943284391840a046409d8391140636a406484ff0ac2287a1c8cd951632089c1c8477385b21dca08cc231040a007409b8118884f22bc2134119aa0215844c28a931b2601cc1a484ff0232205c4668a08884f040c21349cf939e2b9200ec59d003928862ce81371079287e1b489a3934612ca503c4ff0ac22d9470680c908b6281a50ec8291242513a50dc0c914330d9422d84b2942f1c64a694a15827620f2503c4b306ca0da45034a1386fe50ea508c3c90d92189c22146f78dee29fc0528aa6852f0d7c14b416384860bcc0b1827d282a3902404c2f51011283e19f815529420c5c130429785b20a5a506c70124c1282e27f9486940f333410c8c6090d721ac228439199060e446ba486b899221aa330c7a905860b04330864f1e8d28064df86471381261663087d1185521a616888688f931f244c24205840a16745008a0729ee256c4e04a099346168a503ca010b3a26fc113820493b3116c4ec4a0586823182501cb1f0fa22d9234fc05505c61a7a500c223040927fe56187cd157927b605189ec93bf16044ef49fd9c92352460849f99aa21f4c6aa49f793c6168a4ecc469167d21564368854917f0d7ca6e4455839a0d9420e86ab08a91f263e487cd1c71081610289d9117e154c4fac23709e1276645f89d913e733343e68cc493e31a1c6eb49ef8d062af24f6c0c70d31274e06382dd0d3122fe45f820513a627646f5855313d3379c3e98de493a708144e9855313b222fc11689e893d7352403993bc93d338f463084ab02762b0a4e9c20513b2274c4f3c13711cd277662c87d318b9274e10288bf13b22614472858113ca274c3e98d5127a6208c40b8d4913b9274e09d89d293cb27943e9822d18b127961168c5c930b261471f46098b0218224f1c45b1c1927861a485ba93bf141c31b48bf917e1f344ec8de4917f276445f820493bb04ec55e48bf8f9a277409b88be93bb0e44702429d85b20a724edc3670f5a54fa24dc42b0935276611b820493af2cdc2318b3293a738e42558ac0939f352452a40f98bc60fc407c49cd8c4e3d1a4e5c68315c9272628785071921271e54f8a790d622afa4e2caef0d4e2be24e1c7d91bc925964d98d7c926b15c449a45d7833e175a276c4ed1f41252e476894a868f137421a4279868e2592136c27904d924b61a6892c860b1e5c18249bd885e26f24e0c95f1ecd26fe4ae93c692cf)) (q (ReplayFast.packedGroup 6 0x4c37749e9a9f610bc87e9107034e40524bbcb6f15a22dfc2ef8bd891b735ac6cb84671abd004e00988a913d208c4184821b12ee236c17f49e99152004c34d86e9061250cc17f490b9216019a454c229046a1a6a009c013043608c411481e912ee27042ec899f115217c434a867528660e840c98b4b01ba47b48f1819f20b525866b589611b2d278e0fd81649153004c10d8231045225dc4e088a911b6064a454c013046208a445485d8933f0b8c1748ce0915307a483f40138d36546c11a86e9044e004ca1983a11f3a064c06e8b4b1eb647b2009c2350dd2089c37694b10da22fdc681801320fe3d1c0fe83371fea02cc15a815519da318c0418b00856b2b7c4cf8c068167490c1b6923c80272fdc45494b10f6241fc159819503261efc0088013000e02cc08e8f73056917e62fc94f90d3926364c689e301ea03dc82949e3a3b203c4864498da59e470c079909c81230244a0448b7a0d2487c07b91fe87230e4445b944e857f0d0c982935710150a06194898c816b0bc4121828129324f6405a82bf051e004ca3849d798e6275c58649d985aa0b8466a49d79a9634a41c98d34939f130c26580fc872316141c849cd86d21c9c32e49c396f610f24ddc1cd136f0d244f549b590e218021c2cf57087a0e143e049b1963605346bb49a385c22e324cfc083187522565bf808317b1046e54688950ad2046a4c9c36729cd16b617785ac932353fc02c8412931f21140da477b818e0b743bd42d185a2345a29bc533099d07661ab83410702076443842938b121ac43d6891b109a0a4c06241d98206028411e81d888b7116c527426586ea2134459820102f255a47b793a884ab10f421f83b508420082129c1cd195d044e40b959f022614dc12941d990b2205c08b811304c2099429b81db03b209523bfc2ed0efd25ae05285f692b321bc29c955888b70d6c540845b155d13366298cbd099a04146a8951712b1219604d811e901b213445f4299847a1eb440688650f72217c14c496980ce10bc9224963899a29024b0c45d1aed256665e8c531a021dcc6a549519636365c64283931aed207e40f811a8f8b0dd43e248eb981e318c22a8cec85234cf414848db91ae50ca44acc2500e62a32448c31f059113669c587c123ba188c1e4876109b2542a22ac45d0b161152435c56b0971214650e8e7c90170d6416983808ffb116472a477386b20b3411e832d0c011cbe2b4868300e6352444a8432879b4b8c98383fb2175027e2f183cd005e027a387c067217e06b4989459f8832187c20945738e8e170a2adc01d088a156c2114445863204cc00e857319d60c6422284812a95111600e855b0ae633ac2cf82051bbe15ec59c8951267a232c43788250fda209c42988231016037469684ff063204642d18361020a15ec46d84811bba11ec32e84bb0e4622446b88dd7193e0b54223844511d6219c5e882fd1e1115ce00e855b1672167c69682051bbe15ec4a8933d10de209442f8811101613fc18c811910d21cbc12d82d10e46026c448870f1bba15cc49c470f9ae2327c3008c368b3f081400e855b1bbe15ec46d81190b3a3f4ca08812f28662ce42a4853f19d61a8435f86bd0d761c3c29a859f13e225aa387c7fd267a232c4378825102213fc2bd85a30e1e282c04d80a51bba236c21b84b90a4a26c41ad89a88e1f0b846b8455b82760c6600e87730632108e4e18d708633007454d89610232060c39189a50ee6007446d8fd3288e08d418c89b5137634b464f84a117a10c6600e87730ac608146ef84ff0232258446d8fd30306511c18c8ceb0e4626946878c7d086a108c2ad885089430b54a5e829c884700743b98563040a377c27f811912c2236c7e98183288e0c6467583cb0e461f0c35d89a50b320dec08587b11a1e08c463e84350e1e053c211885127e612844ac485187963ddc4358ba310a2217c14e43199c92206440888d30632343a4b0c77328752546ac9899e91b726dc6b84773826e1dca441c2e304311dce08c836f003a08146ef888311b60bec11982230aee3f5c06e880b1a5a2f443b98c9e91b7007411b89e891a70b4410c4883840a00746ef9567046e2a6c67584ff0af609744eb86190446327a10cc2191c9121ae3e189a5079608c43508c7d1eee307445f8ba29017032c0648b068df716f437d420785e21d24a1982070cfa28423fed59327aa23ca37dc6bd0df5182e3a48eb30922189c121810b06ea1ec40af4119803a04646f54561a9920e6208cc01d02321f346f24119823200743e88dea884f109c40a455b81be4f6208cc01d046e35c200ec60b0266007408c82050fb238a42b08b5d0ab619ca305c01d0232258430587fd12c63f4c27f857b0fb2158455e8d511016156c2d1480b86860b541ab89688ffb081400e81190cc31f64714460b94260072247c35b08b7202cac94119823204cc22d446985aa180222dc469003a1f5c102848f08b62d0c102801d0fae11a4247845b046237e42ce9593267a21bc4d9860b044e32a2305cc410c020b8416a8cef025e34ea266d33f0c01123e2b0859d0462123c2bd84ff0ce6168c5b08ae511a60d043f984cd0c022bdc35f943328fe2c42300c3410c01133617082d5160604bc588448f9c5a313c1138b51197237e41a0835b1482177c99e86a110de50cc1c082d51a8d11a600e820502321f4471784690266) (q (ReplayFast.packedGroup 6 0x41e20a9c38b00210476070913713e233a44758b0081cb01dc3d88fd7057253ec0b8816f0b8216fc004800b0c5503865b78bcb15a22dfc5f9845517b1004e00983f90799004e1f983ff0802429a008c0110026270205cc1c90611004e05c801100260384114821f039206fc331951301ca1d241628dc72976054c9da86a1023a27f4170895082a7426c96483eb257d0396a8981c31c62378c6e384672591038605c801100260b4407080e503de086ca898b812236426c8b9815317ee56dc0318621041e063c1e992d526f605920a9d4f70529039607080b90022004c11c80e5276618847a3800703260acc0ba874905860c7c73440e5802208e407080b9002603941ba874910820b04162831f03da05d4472801e81cb0044070801305a2275c2ec80e502a61b8c3228cbe82a732f45aa8dfd02f6020c8b040e59eb64a0a070c0110172004c17f87952866038407282ff01721e6c3ca94110a920754a1980e111ca1e7c00986c1086224ac2fa8dc7096a076c00d8de281cb186c11c86c903a6050c1a88939297207b205cc011138202e400880e50452086c009814306a2064424281fd05a2176415a806302a512163a482d110820b140f69483056a5044a198cf109b50646072814306a208a410d8013090a06440f683291fad121600880b901ca08a416880130bb206e471886e31b3106e6968909b034e4a0a05cc01101ca08a417f821b01720a840dc43eda1763a441f690aa837350442a784848173004407282290372086c00980b88777568c85c41db8a12140470740b982860bfc3a4837529ea5044a1980e11272076c0a1835103da0cbc0e982c90d92514c00f8cf10b7a02e4ac08dc7077616cc37182ab1bc106e600980e50452004417f821b00ee06e4150848482bb105c0ae448586ea50cc31386c91e9a0d440a141b981ca08a4008821b0bb2004c17f8485037112b6863931d034e4a720aec15d1b8d12163a4943301c2050c49c81db9e5619220dcc74906ea050c1a881ed065e074c164874906ea53d4a08943301c2007c3648cf1127216f43b195811b8e0eec03185b3219a0fa485840e58022270400895130026076c072821f05a2446c0f781b922e609ec10783d325aa24240b2c165257d09eea8982d121364b2488d92d104f64a0c5bd81a7256e10ac5e542d1933e268c5d44295a9462d2c06e91fc84f741fc5fb41db8022039400981db07ba087c17f874906f2544c0ae879d29ea1efc3e080e10a52083c2a4827b16f63ff425e427baa262fdca7d806304f644da12cc15513d1076e072821f00220bfc3a48379002653d43df820f0d86371c12c95130bb2076c682425996f605bca9e841483b753ec4fb81da81cb004407289c0838727641688ce083734b449648403213505de484841482af016406d40e5852a0f7407280110472004c0dc874911ca1ea43d18529095212b40ab81b702ee007c1624157839624240ab84db0b661d34155825919d106e61ee951303720e84a7a87470b2a0c743d487a30a3212140e5817727f2510c19b81c311b60b546a64485915a189c9c0800700ae12140a1429581ca004411c951300260a5415ac74928661ea43d191dd1b8e14947958720852b066c6e3829516f606dc9b2851f169603748fa90f9240a485441b9220852b072c45684170a3e2d2c06e91e9241a485491090670dca2442072c01101ca27020e1cdc711b657142668b5482bb05741558dd308c237820aed0bd2622101498440e5802208e417c81c3037a544c00980e50d4247740ae8dc703721d1c03a89d713fa0aac94b90bd26220a541f88405242a4bd426e9308855711642338dfc83732d2c06e92152442100c833415d837a070c17c80e5033601dc1ee815d1696037490a91f5244243e48f490670bc61b94306802f008e0aaa0aec7b10e8e165428f88a10f42105c2ff862501861c8433d84a281cb0e845a580dd242a47d491090f923d2488cab290668023004c1188235002203945c0815d17ee06e468241db82aa30d20dccc550372378a0aec0e50dd608c411a8b810022089c009865f0c9e50cc1d094a31b8e064ca1e815d17962b445ec8b9917d6225420e87fc82bb1cb4adb815d056a076c886819f20310ad661a84591875057683683eb247903960088227046a08c4009815d16f605c4800816f1ffa16f400382b517ee341417280e5082a136c37786a1140e3152072d37b270a106426e85170492427c8e280e524010ad63d187470e924deca5182ad882a092e26d8dc682bb0044009815d046a089c1188bf71fea0ad47c3811d13fa06e6172815512d243fa0aec011044e08d411886d100261bbc35d86bd0d4225dc08e8ff520fe0ad40fe81931e8e0acc0aa87490496019c3d1815d016617fc16f8157082a357a008c995046a00443759433061100464ca8227046a08c400989eb0d421aec35e8309023a27f447283750da21d24a08814301c2153c008816f1ffa001c00f811f032a224208ecc0f19da318c2ef8b008023050c3a4897705121ec43db89f703fa0ab40ca8011029e06e408e88d1141230bc61d82b500c611648184a0982aa019c5038063204e41dc1b69070940f2ca464985df1b6923461ee84170f3a27c403388d1085e43d487680e52029234603a926f11a249da4fecc351ba62cd42ef8c9c93ef27a44f8c15518a927a64f4806693d7) (ReplayFast.packedGroup 6 0x270c0338227197e0d6462a94370da210947ad8d4d01c21f6c3b383011e6e1dca070c23d020a073449289290d66229c239808303fe213c42c952504c61ebc2f2868481ab038483e9273034e48ea068cf57282100ae0048235046200ac16594a305ca50cc37586e913860592015c2270462366c62a8cbf286e00aa03acf57271500ae0aa81cd0023077c42389b4801300ac004823317ed00260088009137d00ae0088009137e08b4111869b2a261b2c652802b24ea27c4682402b83362e04258932b21a6069c9534011846208d40048237044e1a8c0088b810dd61bb441e8d0518aa197c168815500ce371c0688155068a378c41e86310f2a018c0da8843108e035493a802b294e01d206ac42f274232fa059c353038d00460048d05046200441138235016652c40b885bd0b7e1b3c37740b3816608c411b8c55044e08d40aa86d100ce03546cd815500ce378c2168e37197e0d9c46381331571035693785c503fa495c1b6915c816708c411b8c55068a05541138681005635ac64281cd03be212c3f88133151a028408d402b80560d741ac8cc080570d1465f81cd03be211c43889a8802308d411b80090d4608c411a8011170200ac11b8009107a341462a865f02aa02cc6e380d180c641b2008c235046e00243518d05002202ce16f8d9a802300241188237046a089c008883d005602cc5bd94b1200205bc25880d50dde1e8c003874f01a102ce11b8009046208d4113802b1a0a1a8c62a81550da241fc03381fd01663fd2068d24904950046a518010805708d411b8231001200ac31882cb107a1a8c32f8d9b1a0a2d64a1b8c551b8e05541c08063131e21d2015c231046a089c01584b103fa0b2c0048237046a1a8c1188d9b1a0a20f40c784170a3e0342072c01307750256033840102b900ae1658095046e00241188235044e004406a8d050d4600ac5bd8171200205bc7fe85bd1b36341441e82cb16b250dc6e380e50e9e1e8428c838110e63864408896a81cb001c00f83d9051a1d343cb852901420394767845a81ab002411b8d05107a08c40158b7b0832147c6cd80d196b250dc1c0886f267a38dc5ab822b1c4900ae11b82350d4608c462a82591bc5004668286a30056254ca1b8c551c6e2d5c65f80111a9900ae6128345005502561138235046e08c4004809503fa52c434082cb0d4634140c7883d2b02035204ac0950462173c11a94b12a3608dc004883d0d463414068811f18aa371c0aa806300ce41dc1ff83f524ce41bc28c82da823f1d3c340803f0a3e105c20c87a10bf61c1c4178721086e12bc3da85d109c6039408f814281a3002411b8231046a52c468286a301a2546c62a8dc7031e055403183d900ce41dc00383f5123a41ba0c7cc551b8e0554031806720ee0fa4838415d87fe41da068c009046e08c411a8227059620f4351868101a2149406a40e5863e4e6206ac0d516b250dc62a838110e2211c42c8d052a3e283a068c237001208c411a8227059652c4351868124ce034467a8017067e2d6462a838102aa21c44238859141e077c052825281a308c420c85fb0d3a19e433b87b5046e02540048235044e1a04351803f107a0b2c2cd84a30f421c8c152833d01a203566128c8513623672068cb59070221bc99e80d116ae32fc41d8dfe81a339646604095846e2652015cc25190a36746708b1b1a2e4d6c008c1cd020a0a62004c0110012039404a8233045222a401589c12a263f4c0e1909b259227040e1854d0cc64b342008dc6805700440048095046608a4454821f01ca10d4015941f030500aea89819b0b32072c5bd802b0386340c06a80d10f8a4f3420a8dc70b660aac4b082e119d100ae84d92d122364b2494192b70bc210ac0154095802204dc0088009012a054e7e989c0812b0044004815d086a054c0c7821b0b320dec7ff8f470bb2060c10d80110012039421a80bf06f6042c3d88723012a203cadb872d0dc604cc6f08d971a022adc6a5842d1db61c2a0c7c37b02161ec40f581e50be20cec34a80950cea3aca0aec0110012054c10d85d901ca10d40ae80d1031e507c4898eb2831f004421a800901ca054c2ec815d01a20354168837b02161ec483f9483101e025475993cd0559057610d843506f6042c3d888cf20fe203c04a818282a7004400480e5086a1a6ca89823902a609ec5c095b717ed054e107919a81cb0044072822d04520c247e982fe829f067c8da40e581ca00440048435026e053c0e481832a260adc3cb93c102b9053e0088009086a0dec08587b10f8608e4105813305fe0d4c35740e58022002421a837b02161ec4454869b03d60794116833b05460bfa004c0111fce060c1138235046e08c421a80e517ee0254044837b02161ec483f817102de16fc004814f067604cc1a9411d8dd21f0a072c011086a060c11a823705620bfa070c0e1034206b484640e1a54a067c8684011802208b41118233046e0384008822d046603945c08153046e1a6ca8982232b6e18847a38b812a261a6c08e924520f203ac8f44175837205d40d281af211105d695081a3219905960b28175035206ac8664175a13606b496840e582a6004411b822d2a261a6c119822301c204740b28b7b02e240040b78ffd0b7a16fc00386c9032a05cc9e781b90a9214fc25e80e50e92092499681a5255103961b7838901c90596922926f035e)))) (q (q (ReplayFast.packedGroup 6 0x4cc18c80cf069a08c40af816b0531057e067823102660c641bd815f0f86060c786874511ae01d20afc59d026e033c11882290c1604cc1bd87b102162a4c2ec87c303061d146d088d702be35f468e8d891d3a24b423182d9014646ea0b7c317052d033e09b859d0402033c4e08133063205bc0998319026e3d2475e859d128e14ac549959d12ca1f0c0c1857d0d760f1c0f68817119a168c22f8d630cb23c9a0f6d2631b11033e10081370b3a2704467820102660c6409b85990f62042c2ce8a931a3a1f0c0c185632b3a1aec35e8723054615c40678ebd1da21d842e986f503da026c08b8435102a206405f885d10220a7407e82dd04a90a8e09b954f026604dc5498da505ba3624a23883284ab08d45d641ed8aa20a8a067c5710b320dec3d8810b273e07b4210841f068e033c005800701620ed412a8cf70d1e1c4c38386d31ffe1af431742019fa604dc099831906f616741008a011526364c3e181831e1a567408f87230e8a01d42bd8a931a3a3624065842724c50806099820106310a9655e87d315810a8e2b8869109790a661bd810b0f86060c1e4862303a6124a14ac931175909ee22684ba84cf1ac44c5403d801a00f409b81331525034e3558d7e807b0034133857d144204dc4ae85630b3a046411889852b3a0a541b386b1007a117c6b1865f0b6236240519263102a206448d884d115e1eec39180d31b26223428f8d1d0f5222fc17e86a281a70e4424c8d1d0e0209ea01ec563007a034c6c9403d8ac6042c27f85a31196233448d88170f76513c1cc81170e4634746c4809b06e60bd49d4871919ee1e8c253803d05050a5609b8da884f70bd43d140d381a619ac6c440d38b2e042c06987b5083e4e7a133c1371af9098e2ab8ede801b1f5c0068263003a33aa131c26306f600341bf859d0fb2342468394f506f61f0c1e58fd304ca1af435d85c10cae1a3c0c18435046a4f0417f85dd070a14a43d5426587961a3c1d9843c84c706c4006c7d70019092e0518cb2801b05c4006824b04a71f64662424b83be0804664422589fe141c65640ab813202ac04b937483bf1f44666400d8fae00320b5c1830f86188c2cc837b0f62042c12587510d1a25f411485bf03a610d40b584e509be25cc2e6400d83be0894006837f0b3a2704099825304b31f6455e42538c160d641bf859d0686094c3ec81831aa238a439180cb09421382129c37f0b3a2802112c00d0449092e9cf841f12f909261bf89c0844b05c42cc835906fe042c2ce8133246a1f6450081530f86060c6a88e29157a1c8c16a80cb0af613fc0c8883308f238742b8950284134e7c09f851912aa1feca4d400d846200342ad417182660c62006c20118ba26640068e2d09fe07344d9857d03061c8c3e186a106b20dfc2ce8563041205c4710930508f6205440b826510e20b2c300420989fe15f41ac8d55127e032c300886f10ee2134459886d2852134c22485a2801b1f0c35e86bb03060dec0998f49001a1d44560893f0d1e18044388817260a01d471042018f861af435d818306f616747e983cb0c8e3c3446786570d1e08d446e843d00ea1774301956d0a52499c5e08bdf08be3a420f6c5990f62042c9cf8421019e02c411241df86fe265c0ef41d183a201b2069c5970e3214644a2847d027e23fc3d080d32722139a0efc37f0fa2261450287d1133a1f441bf895d0b3a0d6470681db1c464c1440b887103920e020edc57d0ac61f442ce837f107a156c0bf895d0e320724300887110ee205c43693390b46026c22f8e711ba107261bf82e9038f08d4351417f8a1e13fc2838dd102fe38ba0e1c7d71a1106e63eb8ac0836b1d0c10441b18fa2342a0d2c8550b45064e38c939c82c7157c0b1419185aa032c268818f917a1fcc43088e882ff04fc711417d9a8219ba0a9c153137d05c641e816f830605963ab875302bb0e5c03a411386ca4c6a008c58d06d21da43dd4009802204dc004410780ce52c42dc4009802208b40048113020d047e46b85bd0cdd044e62a8dff0daa2d5a083c011044632fa004c011046e088c5aa8cbd1bfa020c00440e1834e4542004c011045a08cc11b913700120e2caa2954322a502ce11e817b1cfa033499a40118022366a015c52507564f5c20f843d28ee24d2008cd05002227044df80b30056087c11480111c6231545ab8cbf0daa37fa015c011138226fc01580b3886a060c7e980bf0e461dac6a6402b805600442ec82df067e31545ab821b06b63d7c65f402b802226fc3d881d704720de401585990f86060c099820b016500ae00889bf1382075c11c94f70bb22d5c712835b2b264cfc19c40119a0a366c1188c55046250dc070802b044e08d4351883d05be05543b38cbf145238dc008813315723e0c0e6835902aa0b7c08188c729b602842b38381020e09044378871109a2164089954704ce01c4037817d0bca1c144808004802308c40e694370021046e0bf82010c0e06c2070c02b0462089c62a8e37197e2d5c0a68dfe81a3214c43a8600805700ac6824075887a4eb41d9821c805708d45fb8009046a00ac34080752946034417240759b36002411a823100561a044e18c5502aa01d421a81831fce02249e0907f060a105c4858dc680eb08c462a815500561a043db8b5701c22d5c1138cbf06ea37fc004823118aa223c03a40e1820a002411a82310d02) (q (ReplayFast.packedGroup 6 0x1d434093c5007e51dc33c922a806b0bc4121836b06961f041478443093a153c00f803482bf0344112800d01f6057c0b1c2370f91057e11b84c101ba076c1b288f31046032427f815f02760dbc3d8855b06ca04141a5859d054a058c78c8f1b045a158c2b8881713ba07341a481170fce026c11d937704c60cec1d9843f0cf21a5a0b1c52f075615c49eb93e70a9613620afc97f0276057a097c2d902f60e2c8f6408d86961ec4097808c806b09f401a880f036e51a207dc18d01a20894006859d01f60a642ce814306b2093c479882303321f443eb844509fe0d3c38e809b0bce0ba416a8291127e38845ff816304f50a462ce82910abe07b2148ce23025e34fa0f6c8f3104a204441181990cba1c8c0f6427b86b223cc41287ed01921f5c62e8e210abe12ec4d98673088e177a127c44509fe167450182b7169204bc58880cb05aa09ec1278a5484f71c74118809b15ca03f4101c8130c0103ee155859d02862c7c07d844483db13042ce8a0b09320b2c38087a30f4a197c29440fb8aea0d3cab8836511e620943f688111046066406484ff1b1211ec32e84bb0e4607b477a809b1416125c24c80fb05960f9438087a30cbe358a0f6c65d069e36943ba88652a8106360688225001a50ec4ae813f06ca16742ad8481031a07b43ec82ad1aa106364e0834f021215dc248922b28660634a5741ed819213fc1b29571096636842318d7c827f2d743ec8b1e81a304fc11b80d0827f0344116800d044a04fc5a88e29189e1b546fc413f81a207b411b813e82ff1604520845f0c59057e15289f90f0e031c4118825102e2044116815e827f0894102813b04061b2c13d850f02fe1f2409f871482ff05fc3e682a284f7160413d84110f92290409f933d0e2a232c22f85a30ac627fa13dc5810f920bec241841113fe558c5208823267a205c46585a308c6117c71e8e1d1b9220ec1cc851f0e4631643d4876d1255080e102813b06de154c47294cb12fa107c33a827b1046205c1528203275a25fa13dc58114824f4c69d4203873227920bfc51102fe38fa0ffc6d51c11064e0c986b10d562d7a0c9c193168907b6068800d03da08dc2a988c883db034400681db846e239a0c9c6a9167d0346068801d01a2377c10280d1840608942ce80d10326076c6c987d11c5e37e4520933d10de08c40978c4f08d2351a0edc19303b61f5c71641db9b26064e0688203044a09ec0c987d1052207b41188e0d158631840ed81fe83db0ad411885190585064e13d894d052235f41188a93148256744118817022e026c0c981ec852308c415c87d7246a06e462e8965039a1f5c2ce883d11ca35542ca83650106177c14886a1102a21bc9c587bd0dfa4ce43008327063a1d441cb809b059601d47a242b992ca0d940418a41104e214c2ce883d11ca347461582b905a106960d285af1ac50b4611a8bae85730734a4f427b84f64f2c11882b903ff1f4424183650b020b0c4c28e0d1c4607340418a410abe177c413933d0d42214c46581ff02f20b7c2d1850505a10b7e22f82d19ba2197c1e783970ddd0b0e2418365129e1d1c47682b50742147c35086bb0186195c78389ab05960b0c6208c311892306422f855f09a90b0e30085df10de34ec4068bde85734f2c6c4850727960ae46be8a41267a232cab8834f0b02168c22f82c31de90b1617a8ff0858736a46b1883b0a3e197c39185ea857355c42418365129e1d1c47682b50742147c35086bb0186195c4d582b9183e308460d8c1308be135215cc5df174a34443c394a5117d09ee2ce883d04622394240896514824cf4437827b0fae317449f860084f73474aa7834f06ca160477a809b13a636920d2cda50a1a358a068c203044a00345a882b714062394241874711da0e8415a827b0d421aec279851f053a261c06186570f4626ac1658231034a2b9456b8b1101a222fa0d2c99b162e2c1458a8ac915b6117c0d288be856f2c7c3eb8b60856b120c3a388ed07421aec4c380c30cae1e82159c56314a90aae2ce829884070894006895f055638a4101820484131824702420392ba1ec43a3859511ca53d41d0832b06aa08245ae82031aa20ab455e8e1d0b020a8c16a89ec855b160415182d5018e275434c933d013621bca9a860118b1080e4ae8b5d07421a84472859d1a3235e40418a41104e214c2ef8203184d0aae3ec8d930fb216744ae88e507422c7c68e86a11afa290404186d5104e30ac42982038452080c2ec42a38a0e387214ec55f16910a66240814284f716543a38733027e11f428c819312aa139c9bf93910101095636a8d7a840f54bc445408d89d2504424882070a9e0232129c6bb130d049623d80c90a0e157c2c0810508c6168c25988cb119a0c5499e88b310ce09ec092422598ca08940068255046e2bdc2c089f30aa60bec6628cb909fe032409d8a7b046615dc5c280dd18ee0b641b0869923f647e4125846b0a4a325a112c255001a08940ef8c8a844b094c2ce814315ee322c2ce812f18ee0b540638581088a0d3c240822511f61ab2129c25319150896279822513921d1c47683a10cbe1aec4c387a0825f2394097425593ea00f664587d71991003609b803d001a322a100c7d31a1100f609b803d001a33920b5c3c325e104a646e93cd1d65033e094829e807b00f400680ce82bf141c051839901fa317416e8c18819f) (ReplayFast.packedGroup 6 0x34741738303047a50fa0aecce5126e55c4a948d88825304cc09d8107056e0494260859d005614bc6e180c90556098c4b2943d02d6358c3eb8dcc820f111409981250af613040158231020e04a4345956d02ba50cca08874904c61a842a48f57072e0754380817f2b26032499e886f02e6089467785df182105fe0158af716922c0c572829d2a520b8445887f30c010576260956d005615ec0ae835b11e6032499e886f02e6336c1128469182105ce17086ad014a32cc3008c4882bb1304ab6802b15ee2d245888b0315ca032c43482d5040504a622281330aea0494260859d0252041c2228125005608c4099817302ba3bd404d829902fe13f42f382d505c2336a14cc4c101ba00ac57b8b4316222c0c5978ae501960b541ac845f047a18047898f15065905ce01584c10b3a14a415c817302fe05ac69d8df313be33ba0bfcd25096e339a0b9cb4302d62cba083c445024a00ac099813b020e1a2cab8817328221d2413185491eae0e5c0ea8701163e322c6728a1f1b1105ce22281070d16049409d8133163e00ac2bd84c10b3a55c400b817319ca18dc6c441738056344c6338ccf014a0d940f64107888a04cc2ba8125098216740838129a86650443a482630252152c7ab8529087653441cb934b0f521e8437c8007003e0be40ca8172820f04940158445026604ec2bd84c10586057477a809b020e0a646888cdf04b62c5a083c02b0af6041c15684fd08be0b440bf80830a6a395468e42d1844a096c63342ad8af6343466e84ff04b5057618f831d06420ab433f843727860572083c231046a041a161c125005604cc09d82c31a22337c6b989df162d0b0e26081250056167429482b9027605ac6b142b9a87a49e42e485bd12450ab63a29344820f2bf458a8b1715922b6c22f810685570374173830323f504961558133027615ec09287d9044e04fc4af8e050db200d427f80c92b26156c683882505c21fb42f380a51c3a0acc1568dc90ce60f0c29b4125855604cc09d8227163e257c36c8d7d09fe00740648423036e0acc6c481251b410ace9eb83ab0a4a107c21b8542836f35f44af8b1f036e15ec2608d6307860acc29a8533099e22e445e87ef105611447bd9550856715ec25985a306c2232c68e8899116650cc26786a10a761142155c13b044e2572122c7cb16c104a6a1994110e92098c35d8f57086e518c1cb40198ae21ec41ba94332822098c35d80190a9210dc094893d0971064e0c9824515e906de0db82ab1af10ab622f84631b910aae22f8d6081a7099c06942a386c632341af8d1e8533357427e8d7485230f04aba416b89fa05aa0dcc1b915250a3e2c5868684f7159c930401389e6004a137c2312a89076e1ad81da84c7171c37d402b84a200aa068c25101a10076212801c817b14fc4b6407d833602f203dc07d000201ea044c3ab0111093e31e8b2c848b064c4e2420b86b22bda0edc36906ca32320b5c45f02d506de23584631ab9062e40e8c8282e70dd4164410782aa041a0b8d219261e131497b40cd9b26033468e40fb86ae2c4206fc563158102c60588d8480db05cc6c44035806a0944113802a806b156c036803504a200ac07d817101be2574240871d29ee026c128802b0b3a55b40c68da11c5238741ad85e701924ccc17482d50e4617640c58d50831b1f646c98d89024a35f20b8c13b027d058e20f892a81f709440158035044650ea06fc251044600aa044c59f0832199c2f985f11e0500d601a8251043600aa01ac2510056089c01a40379ac61f446e8403584a200ac04c8137006a1c641bb810b0b3a25742ad87b10f86060c7868431006e0ecc10f820b041e10f42ec8cf7274e4fcc83f403582e209440158099044e04cc09b8377021616740a9895d140210d401a87c30d821b0c0c18f0d01f610c406f803727b23ddc2ec80890416058c2ee87ab2b4a09bc933418195861f4454941738fa2388a0afcd7d0fa23832094c5712b66150c21c847f072d03ee38b84310f85038e1f592f8816b1e6414140b19ae61a9c6c5409984a200ac03689a51441023690884cb25e101b6128802b0446257a01ac059025100ae07d834b01a20894006859d006a0bec2ad802b0486023411b813b046608b4464836511e6208c0cc806d0e3209fc9e28b95087901b64ff8563069625c450680b48057034407d8035001a089411b802b09820374464813b13fe1044064836509fe158c25988f3104a1fb4041817f0e2a01b44b88525229101b623180c90976111c6a888511c7900ae11b84c101ba156c17d84ff00da0d94064822d02e61c8c32e89030a6612cc17d855b06de08b40b9874504663f5c09d8f0d069600ac2ad859d0302038c69f406d86de3c3426080dd0ab60bec1a5813b046608b47eb81730e8a057c015c719005601d49e2832f00da02642b89279023e01749e780210a9202c41da84bc82bf3f5c58884c101ba057a0b9c1730aaa05f47ab415f8566032c2ad84ff0af613042ce87230e8a057c2d180e30303058c8fd817b8736418a0b1c5290f261fa45ca8415087a4dec003885681c752749bd816323f6452483190f723e2482416c80250302038a0b1c5290f261e3c20a83ad2812091478f415f8af6232c4598fc7169100d606880fb044a00340ed836502be058c2ad84c1006a1c8c3ab87530cba08dc4bf834b05e2090c119822d12f6))) (q (ReplayFast.packedGroup 6 0x256c01e85950f62042409982b70b02277c1c78d890e464e7c36287c112ca106c350831d051e3bd42d0809b04b5005e0068016805700646c9801d92b60342002c005001a16744df801d29ee00ac0688d070fb23392015c0050b3a003400e8a01027e16044df94f5063a23940ae87470b2a00ac3ec805f27a6277c41180371c39017e2ce8005137e003400e94f700561f646628a01027e0e843508209084500ae002859d001a0074500813f0b0226fca7a831d11ca05743a3859500564f4c4ef88231b1200de40b87330a322554a84937f1dea0492015c0050b3a26fc006801d29ee322c500813f07421a8421186091af900763308d92802f081400e4005844e005c00287d1199a005c00680d101be00dc002801706b200ac0c04037800a0d6400b800d01a206c44d4886f267a04cc0838a02800b322c09480c5001a034400b80df0302259c11a8017001a034406f95091032216c408881b1092211440a884d016608141188985039a02843a782890ece167413786a301320b8c0aa85a104c207740808311029208fc120807100de017c031811b000a00dc460851f0e7249b2094c017046226140998a031b5205340af40c599160034068801701be04a400b82a3046234744c2818112ce08f40e681032a12205406287ad1b5104a600b800d01a208c406f8d1d130a04cc50181050f0e05cc41141079482057a059c00d002e16d2015c563118d005e1138016803b00746b44017801a03440158225025233f42c0894f074208c4350801719b6304416a8152802f0e843508016805700ac323894f074208c435086bb129602cc083858105c205ac0a98c7713be32ca0b5cc4913be30620a9c6010bbe21bcaac8d3a820f08c45728af716220b84300886f109a22fc4d640b3963e02cc08385df18ce277c64041079826277c61040b39a22277c6b9402b801a364c1708cb90462313c6fc860110de21c499e8817148254245a881331569005e1b28cdf01062904413823110a650a4606400d801a088c015801712b900ae006822301661f64015803519c902ce0158017006a341a015c00d044600ac00b895e80570034111802b01661f642bd81771af902ce015800d002e1674a8480a102d620644088d511fa6087c09f85d905c6282a015c00d002e041c1118124801b00340158017016604be68387cd1a1502ce00b8107001a27fc2b189f302a6186409b88c8801b00340a9802b002e041c15284f100da158c30c89e6801b00340a98017020e08b417b943328221d2429f854b02fa10fc18c406d8402341a006c02b002e041c0368225001a02cc66b8afb14fa13fc1b280c90ac612cc2318cd0816701b4260800d01ba00ac0a980cb046608941b78fd7025e2e42036c153020e05fc03680b315ce29cc27f80c90ac6220c1198b74816705ac53d406d82fe054c0838233016601b40b5c56302d502ce54180b3162105fe09b815280db29a452a806d150505de27f846304b905ae27f816a82cb1b546884153802e041c2ce81250ac600ac27f81650fb23314683816b0c32054c6a8416589fe158c2ce8c8b19ca05ac30c8d1d02a7054c09f406d859e01b20aecd510fb23472092c2591525005e11b80168167158c30c406d86ca02ca00bc017006a01b406fc1b119c901b60368017020e0c642ce883d0d1615ec00b8107030213fc12e80df006d01b600b859d020e060401a8231130a185c0369263102e21c40ae81c90c0204920aec017020e060403680a309fe158c23d80350b3a20f418c82310c2e498c40c88af092e0e744088815267a02dc4c284c119ca05ac68e8da9046a08ac351826f14060b8c0aa85f706e620cca5491af235200dc05f823b0f2e1e7c0bb82c8824b089c0ef40df88be057a04cc6a304de56aa00cc1c319c9005e00b81072889005e00b87d7020e00640dc82b701be269400688bb0079006600b8107044e00ac09480190132158c0bf826511762bda04cca5504ca0c6200cc227005604a400b81070982558cab6801904620b847248219102e02fc438843515ee18045724019898255b42bd8a5514f62aac0c18fd306b211ec39181911505005e08381250ac6005c27f82b7063226940c1800d013239240b588191a3a22bc0b2815c802f13fc0838125044e00ac00b81290ac615ec0bf823106a6099458b825d02d6117c5828b150a4a00620bfc1070631005e260859d002e041c0928563005604a40b58d1d1fa62c7a0b5c0cb11a504a60068b02824b292c18c89a5005606e411883cb1fa6195c46782352a8a0bfc83f8a5a823323740c14107824a1674083802b0ab604ec4df895f09fe0464099813f019205ac3ec812882d736842478d06825306dc15983ab0a4a167a08cc107027613fc092802b0af61304099813f0192063470e8d07014a36843638d06820f16740838a15020e0494015813b046204640d8943705c2172c0998a028233041c08c813b024a00ac672816b0d1604a20b5c107024a04ec27f80370266280c0ed80c911e620943f6816b02bd05ce6d48c8b13b634720b5c57b08be0f0c29b84b2825301b4ab880a50266280c0ed81ec82330464083c125027611140998107007a0adc1b28129005608c4479933d10de05ac3eb89a91a1105ae15b836511e6208c0cc80c90982339461581cd068a05749eb854b02d60dd40b287c082d7339415b810501ba) (q (ReplayFast.packedGroup 6 0x364c0088d631afa04040c641158022358c27985010166364a053c6ab014e322a082c2ef0bed02ce0028d9b0022358c09e8a93016604146c48509022a35c41cf911d00e630ac0088d631b1235c41cf8509214a018c1148bae822b00143448d9a820b001408240b3800a02cc6c481058eca366a059c0050022358c6cd858f0a1205542d440a7800a366c35086a729de36a2008c0051b3604f40028d9b014e1d940028d9b014e146c2c793dd002102068d080ed209500466be80051b362a4c6b88139163e36242b380a70a3600446d080810726086c64540a7800a366c0828d9302e62c7c2c380c9016614846c4847b0a4e3694279813d107e2a4c68e8567014629d40538723061613e4a449262820b00146cd80b30a4e3694008806e816700146cd8153000a366c6c980b30b220414a718d88820b00146cd813d1b2602cc2c880110b5200146c984fb152603246d08d9b0ada35c4082921108ba35f2082c0a30ace13ec24485870242037400f8a7527b21c8c8e78ef10cba0ec41858116816735f40028da9002236843538173163e0da406481050b0a1eb46cd806f1b4a04f44798a931046209c4128829105606643f7881112421eec39180b31b1204542b58d710fd616a208ac56908ba107422884c90a7902ce27d827b014621fc07e40819ae2368422e8c2b2b3a02cc34d80731f9210cc9848737112e123440f4011800a366c0a980111b26020408a8da8802300140088d9b107205da040c00506d235f42c58d9b02ee149c32f813d027e23cc5498d891046209c41288170fde20441138c8b01061ac441d812b0e4634743d480810596339472480a10a6a273c22b4177800a366c09f8d8902ee1d946c94177800a36946cd813f1b12148408a8da906d235f42c58503019223cc393882510521fb449084f50f76111c2279186827f00146cd813f02d704f4549413f800a04546d480111b3604fc6c9858f0a3616a209fc0050146159c1b48d9b09f603244e693330ca221f46d24115800a00446cd8591027a1ad43948a931b4a16a402d8c8b0a3636241b28d930ace028c053c65d0ca21dbcaa04011800a35f46cd856d0ade15ac6b88a931b1205cc58f80111b2604fc6d487291916028c1b2816a802300146be8173163e366c0088da90e52322c5208823102e05fa008c0051b3615bc5498173163e15ac6c480a30a3635f42c5856d1ae210742a385450a7e15041b481811b4a142c0c8881511560454053926319ca56744e98d1d0fc6322c3588177051e004424d419182e62c7c6be933d148206361138c8a830300146cd8173163e146c29f854102fe205499e8fa9291a347405f93ae82ff00146cd856f152615ac6c49263046256720bbc9211052247c3f7858b01061ac4089829108ad05ce00281391b3505ae0028d9b0ad636242ae8587019213ec32e86510d321c8c380876f09de36920afc005027a366a0aec0c909e905560028d9b0ada15ac801856f152635c41ee83b70772243c2de800702aa30ac039912f203e100c8944155843608a40ca9267175d04fe0028d9b027e054e09c8b1e827f11ec2c287ad020a0da43c4856482531ecc3da80c2821b04e409e85d50cb604a43738527028249942b5810d15ee322c63b8ca9193e29ec1258989018e162cad88284821b1b9c32d865f0baa04a429392650ad6050409f8153021a05545208393267a21bc6a88da1157a0d0c40541559afa2a8c69d82bf1be504366eb856b1482208c40b810d26ce0c3c37f92631bb90436520933d10de209442f882710a6020c6958d6d018e043414b4153963e2c4452a8b4913120b4c0a4c3430f224c1209fc6e70cc6197c0a48ad7027e2f420a4c66317bd04fe1c98bfc82772b5c1c98bde825304a4097c379025904a639f94ee824b160c23d84f70786133a08dc00524a211da084c35b1699041e3e58e2e8013001400441018b0e290420e83c308b2020c22940fb9cf23162072c00518a9037e06f80e521a20ffc86040e5880a100498a40dfa1964c84201930c8027039400980df079a0fdc97240df880655fa068c0051ad6357c009801a818b1d0c0ea40b39b4230ac3418d70813338e471f87cf1b4901c660187cb175d01be03787c70f963682037cda90faa38f2036cbfd0faa2eba02fc267190e1a9c63f403d949a29dc54e896314d900d61ad80fa80570d6c105401d86b25532006c2cd001900668c69147099645f200bc6c1085207dc3d2400d867e51fa002c019006a005c03680050466005c00c800512f600344fc813b054a158c30789e4801b00643e488e5003200342bf4019800a007400b8019001a088c068812e803b005c00c8005027627fca848815267a005c00c8005026e232411189f31482104200cc0050aa6003401a8cfd0032088c65c4019801a00142a9813b156a542440a933d026e2d445208df8802f08dc002c59d000a20f4002859d1382001400680170fae00ac00c801d1c5900ae00b87d7000a0034716895b11ca00f46aa82cd0462317401582b712c626ca015c017000a00343eb8e2d11ca3554166823118ba04cc0ec81b8802f00140068017005500de113818a802f0944002800d1b26256c472803d1a3a08f41af8017006e25344b381b90206542440c88170fe208c442d88cd185609e40e68701126e0c6ca268539034a259201bc017000a00346c988e51a3a) (ReplayFast.packedGroup 6 0x4140b68b231b6e323c451863300c201fc4008079220d05b6021844928be041207ec231045202a4044866d045a050c07e4155a0d641c4168902682a740d484382d1215d037e033929501bd050e4fd907f027f02640e782c281bf54cc841404ba4ce044404a8145002610940eb840107fe408481a908700d200bc02680790ffe201436687df106a022c0b083950b5617a42f680590312171406f906503f61ddca67804b23b5044617c80e307fe0f9c85740e38806100407140898a42022207ec22d046208a4056c06d17fd02a605486a105e200241a682310452086c11687c304f2050c77a8481013604444e0876d0f8615dc1d08209031a082c056869307521ef42bc8127104a204407e819109f60652088c13f03ee1aac0c040ad8eda3d5c3de938b075205b414840a985e208b4a9c8009069a08c4114821b03ae27042ec8577041204448ee932f015204cc0c1837b086a3ae439181f50c4602fc7a68e9d015a01d40a9820303da070c1a184a10331054e0aa817302a606940bb845d0c8902b60bf8203038605240ca40a984360bc41148009045a08c44e0857703ae0d342ec8111265e477479587b12a7209e40a181d105ee02b477a84810aea02a4220805d050e03742ca94f50502070421e8291087e1e2c134841f12561cf20e0d1dd1e56534417d94b302d20492088c577041209443e183a104f2050c06e820b084a044477a906923fe43ec03d827300c209dc40291eb244e20d40e042f987da0be474842fb882e560420a851f090e0a7a17cc40507de4bca134c009045208b4134864906f61c740a142f78eee1894364867b087e15d408c814285e308c411689be820b0fac0824279825609e40ee42e789e6149c28e8215042e018c064900511e5033606680a705cb11941a1838110de21c499e8817260a2d1c6588a411bdd0b8e08694ab0b850b7e79582d9a81e043486b42d188920802167d50b1139034e0d0907a80bf034c02f8da2852b0aac14a42cda082068482142c3860e1c3418441af858641c40d79254858706ac0d490ae857f1e0496142af8986085a148c31d1ec505a614885b3055e05a215cd04720960fd482742b780da2eb2156c2e905de0b6468d42ab85da0ba416a8b9c854b0d6c562429d833e190a14cd02107d64492148c5b305220fdc1ef90ae8523429c1f592de851b1f545ae420587b641cc2e1418d840a054c1b2818c81a7017c0698c8c84f305740e4839303d9074e54782791575073e2c88329039e074c4a1812c850b50f493c86250b8509ee26c83c7025909e63b3826084df1f2c70f426781461dfa132c2ed0b950986124813d014d029668380a51551096e38c9340831f096c11f86d103061c8c12e815d033204dc500817f03220b541ab80cb078614042c1818f09a509767e981371381096e09b82598da226fa125c2fd0f51090685692bb03464a3211fc139024908f63ea8dcc83e31f3c3ea8cca81f71edc07d400d818e00344ac81f083c30d24a4b81e0847716f4756417b847605ec07b80f5207d08ee82d91fb01e6467a112cc611c7a1a0c6f541b193962ce20afca6f13de2a62098c6dd066d04762238200820b11240ef40d183061f0c09b864701a208d418340d18d761b4c35f88cf06f6165c09884df27821c8c05f80d10bea180c03e81cb02d5034635f8133026e08c411a811d1fce0894209828d01a2057c0d88105040648d42504233a67a29040ae422b92c60572112c6e908790886308804928190016002846c843300141b6420b800a2d2a104c0051f3908160028edc8407001476d4201800a504a0fbc00515e507b60028cbe83bf001423741dd800a38c20eac0051c6907260028de28387001455c41b9800a11da0dbc00508e906c60028d20834b001468b4199800a35320cac0051c3106460028e24831b001458d4181800a2d520bfc0051b3505de0028d6a82e700146cb416b800a2fda0afc005177505760028dfe82ab00146bb4153800a321209fc005167904ae0028b56824b00146e34115800a38da082c005192504067088e170f9e3602059cdcd0f963742053cac10faa2af204cc06f013100460028d9b0166029c6c9851d1b4a0044066806e802300146cd8153000a35f46cd80b3014e364c28a8d8902be2a4c0088399020100460028d9b0166029c6c985151b1200446b1815f1526028c28e8da5102a206499e8811148204146458221175d04061188c2a819b00146cd8139163e02cc0538d930a3a369428a8d8909e623946be8d1d0b160d844e980a302d5029e0028d9b02a6029c68e8361098203342c380b30022358c47988250fda493c08040a78022358c92780051b36161c05980a70baa36a406486b90201029e6be80050192029c6d085870166366c08a8da90e52040464588bd1056044a08acda5016613cc35c815c814f029c6be4101800a13cc6cd84d3099e1c8c23d8d890a463694393872b1b5229d468e40a7819213040088d630786118408083d7287a18940539216820300446b18461215645f40318083175e087c64540b38022358c0598d931afa0f0c0b98b1f02023684230811501924bc41eb9210820300140b98b1f1b3604046b881f91b520da40598d931afa160c0088d63078604f454988f3022a032441287ed024a133c27a84d31b1214cc6d287230e6256bc68e880919c904060b98b1f0166))))) (q (q (q (ReplayFast.packedGroup 6 0x14c0b9802d00660f7421281d700fe00e4044c0df011100e62b6803907ba10940eb808b007e02760fd844b0661022e0eb91170286012a01fd13524e2067c025400f845a086c1148231015204f409c805302e600b4019842503ae022c007803f00fe42ec810908700d2208448b85e9219e1ddc866403f81260f74212803f02a6503c07c82d100da112c859403fa10642ec855940f064642fa007c0a9045a086c1148231027a04e40298173005a024c1ee800f01be420c80e807f281e42ac4f190be801f08b410d8229046202a409e813900a605cc01680330116024c1ee842503ae00fc0a98e6f2042421c736907f00d200bc0268309060e01e4144800f0ffe433c3668613040500fe116821b045208c4054813d0272014c0b9802d0066022c04983dd084a01fc333940f013a1a040f2803f01f2067416890b3212607ec22582c3194e07c463f40f9a102422c2248ec081834ff40ef409d8c3a0f742b68425285e3d5c21f8291081e3ffca4d809d210a420484582af211d027616890b3216207ec22586d7194d024e349814a80ff08c4114807e811708b410d8229046202a409e813900a605cc01683dd084a019c83b815500ff187c15486670d2610f2019c3dd0ada10940eb8631000200cc83f89fb01be0c24183825102c241ac1458155122a41ec795800f84861b2c8ee862506ea003a019c4250066019c835901502aa01a448b907b00733cac8ee87770c4a087421f40338bc6208480e803927ca056c0198251016e404201cc831004f229437281b880030f7421281d7008600e400085e3013900061ee842503ae019c0f9804b220243f41d683af0c1a00040b691028003075c212804b1d1215b403f8001004e245c876910b012618d48ee8625120e030a03fc147298a1fe488588a50eee06e437091088097010c03480250182164a01cc63101be06b40d390fd00d2009403c87ff10024fa4451819703be06e40d7844b0dc2051491c402d884a075c336807f007207d402580f920fe499c184830704a20a24070808b005a06b40d390fd00d2009403c880311024f8c07980ed245a469c04891e0805b0584835901500d2062403c8023006200b4837904129665274a4841898c1a01343ff88010d9a228c0c481df0372020c12741618342405c034802f27c24fc2045c08b204241dc034802f00f2200440288a3106a077c0b0844b0bd2433c0a2c7770b89022e045910700d2009403c88011146077c079844b236249c4a4e87fa8117010c0a2819f0052445c03480790ffe20143ef883501161e0c0799289281246d2070c0e1206a45a40cf915a81c3038481481a1204d03860d680e0809707d4336804b012a40cc201918e812b10041ff9034809707d4336842503ae07dc83f926706120c1c20083ff012a09441449021210e012c034802f009a001c03c93850ff61ffc30290cf0d9a080e0fd818883ef070403641f58cda10940eb806701be03e400981cf03ea178c410901d080a44a20fac42503ae44ac41085db0bda52cc98a80072aae4e120e7d031231210148c3403980fe19b42b681d70b4a14b41ed92b109ae050c07c806d17fa11840338039017640c201cc461084a075c01c8fc32256241c41080990bb6227201cc0390c76020c5c140bba2ca46248a3918d0bc602ea036c06d17b907062308105894a2b4a03fc66d084a075c0a180f900fe04fc0bb8403020a460203fc07f07e20fac8c4810580da2b545c1808317b901860e080610052067c8b49117020a01a4a9788a280c301848ad41c1835a069c0309150835f06bc947819f24a906be0d681a7245d05ce054856d046208a410d822d034a02642c88172834b103431386c90cf610fa0c0c11107d243120b9c4710375052e1d6942e81fb2f7452f8ba5159a2f541338bd68113515c895918900ca01a4060407f831a052c85d844917ba297c5ea8ba505da1cea029c425015204e41188229043608b40eb80890cda03f40fe817300a603e40b4807f02ee06040c6d03107d240d20c0c14b2176408483b83e7104243142f684a921a1052e1f48067029640720bbd0af203640bc0a5907080ff05a403f813f01c6100c14c84a924aa460441085ed260504fe03392f322fa052c890407f80fe0fac1f8918881f32ef45d087d5177d01fe03f83eb270d01fe03380f922564c4c410844f0bde17b45da92e3262a12a417c405382e61db40fe866d084a075c03f870f00ce04fc01481ad035244ac96392f3231201a435287e5089e01e498b92130ffe4fa4029413f83fa19b42b68e65215640c485d844f035604fc84a816905f2190431f8307054e0ecc2d2827b130101fe0b981fd0cda01fc0bb8ff50d4a1f941de8181207240d4817844707d204fa0c0c1ad2332465c8a591810996111c1f58db282ef05cc0fe866d084a075c0bb8029035a06a40c091251f664af47d7930100d20c2418382a1054e01e41a6833b100a079447789bd25fd060633683eb089205b46dc8db70c2218542d686a5266105de0bb8449027e0c940b483e707d2431473685a5093e0a7c04c8291271505de85790b308961b6c245813e82e74774206862700e904fe6dc8d5d0faa36da03fc1fd0cda01fc838902720ee11241f482190c7a36e203fc1fd0cda10940eb807f027e0fac030413f9e7206bc09f923c80ff3fd43528307054e04b404c40618892) (ReplayFast.packedGroup 6 0x17c0ed8063006500863349531004100ce01990ab2106430c22781fb0f7232aa019c44b05d20b9c01983e70a021424840821703f602bc650403388960e9c842402d805a019c83d83eb24b100b601690b3211642fc1f3819d21921e7c84e402d833e4a441f59298803300645e0402985be1b2a00cc5c3042a0062013c621120a19a4010c5f50879006600c8021033e4a4494c80272559008602390b2803341ec0249258802b003c32982b3015204f410d8231021a1b2c3b6892b045a08a42b685270126006401c80b7000610940eb803300421e342d4854b0b1e4dc4154802d00aa014c0258f47002a46cc8ec91df005206a415d4015802a085c8d091d5098e473a02ac6cb00a9012e365805300920a740d4804b21dd0156829904d055e4152029d1bb002a470a016d1ab209246e401690f080730d34123871104fd00ce1168229046202a42b6800f0a4e024c10d810d0d961db449580190de2194c159812900061d9c2128139027a075c010878d0df216a42a5854f0b1e3d5c9b881e503d60aa419d837d05121c440198f470072014c840907121260674321405380a648bc91e81a30c85014e14e80f124f500e6365803900920a74078927f0dee130c942404980ce0b4400a923880731b2c02382170092130c01c90748093423c16890c2808f422c16890be80733d0410b888b09864e5484b87251c0d00ce01980470d9642b485b90b30072417a023c09b0d960cdc4c6804f0262112402f82e905ca2a7a019c09b0d9600cc0788047002a0cda023d2d9092a47fa019c0f10d964aec96082bf042d00861168229046202a42b6800f0a4e024c10d810d0d961db449580190ca604a409c8020805b06a402540278c2a05b2010c56d0b521e942a78f5702a20e940f281eb2b1d00663cd88fd0b52152479180c505fd0056308816c800702a4007856d027a08c4114821b045a000c00a82a9000a4dc4293854b0b510056116821b045208c4054813d001e000c2b68019087a4dc4349854b005a00543c985a8802b10f4a6880210a4e241400a9031205e40e481683df0429005621280148043152c9ee4015802a011a00cc22d043608a411880a9027a003c0018767084a17d401686cb0eda0084818902f2072111c01382150402149c329892b20521bc444f93b31e8e0a241d28041296a0062013c447204e0f741f38187206640f4108879f0f32408c141903b04be28fa010c21b046208a4054800f045a04f409c80030bea00b4365876d03a215b421280270066149c32983af12561bc402487430e82227c1be80dd0b5201747ab802103ca07ac12640498d961d9c023889f27663d1c1448041296a00648c2918322fe451401cc4c7042d00663658019233a12548a640198c22085c00c84470071011e3658049053a011c0334049a2ca45bc8b184090c2a012401cd45f03bd00ce3658bc10cd2085431083e2805b0b6417140278bea0f74013818705b2170a013c3dd0bea19a4310802722aa0a748b1402787ba17d4334862107d6019c14e9164802b0f74212843d120a00541f583e522ed00568aa916322fa175c8ba4005855221e421e4003884a075c00280672062438c8c48029035a178c38193e5000620d4163806507ba073c1f8851d027e0f5c93c81fd017500162b6842503ae00540fe81a5004e001481a902f2072111c36d8db70a4e105a002c033000a465c2238068800b012401681ad22be246436d8004805b1d2c0164033a302455487081ad0071009e013840307d64602013c18d205d005621281d701c200541ee809500660634819802702ed00ce1ee840307d6463c8c080278a3a0814321401581c210940eb802d002a40a48b4803921bd0056070876703ae009c00a402d8ece456c372811a804f10940eb8029021e02143fb9395118a00cc8bc83ab17810056813900f013e40d2007c425015204e409e82310452086c11681d700a605cc01683dd0126003c00a90312052409c807802f004e038481a85e3118a1834381882d1062000c03586cd114a22240c281df03720a249b3830705ae40aa013d031084a08a403f940f205e047481c4015801e08b410d8229046202a409e813900a605cc01683dd084a075c00a806728ae4594871819f010a1fdc400939500f6056446282510142462405c80b700aa46ea00ac00f015208b410d8229046204f409c805302e600b404983dd084a075c013807f0cce503c302861d002a011c0cf916322da1024034c0c10441011e8a891551232080200ac015008e4554a9b915e808f00941ee842503ae043c023917b2306467420782bb2325011ea9b9163008e02143fa806d17fa1b345e64015a1ba438400a90e8804f0384019802721be4374042802901ad009e01c9151008e164c01387f8807300942f188c50e0620d4001864a806745a4873915b010a00943fb8801272a01ec0ac80a104a202dc89f400f815208b410d8229046204f409c805302e600b404983dd084a075c019800f0072022403484170a36050c02580fd08924492034c667281e18140b68079005201a40259111298a449a03cd259013a48ba034c029033e44449488069089601e440381de8113010c03394570112199ca07808b033e4a2c889929900d2081c7a0408b80ca1fdc9ca93e502b217b412880b900aa1c7c9654039801e010c116821b045208c4054813d0272)) (q (ReplayFast.packedGroup 6 0xa52031c063007d01b620b806d007d027620a8169007d01ee1cf803f80f600fc6b1408589d61ea203dc141024900fe03d803f047e027464b8b2f010a36ba03dc125015e164401f823f013a15b40548a95269208f42d4802b0baa1d7428e80b31a4900fe01f8dd1014204943af80a1015e027409285d518d2349409e8a95269201ec059c12505aa05246df85cb02722c9203dc59100f5028605080b326aa373409281390eca2cbc1328dc481770bb40a440b384623722050cdc11b9a0bb4092813d152a05241ac809d024a0d6c09c8aea813b0494057859101420d6c04e8341027a2a540598dcd29ee17543ae8d2505aa172c0a48dbe81671f5405781250e523722057c03f1ba102a609e8124814b2cec18989b6813b0004618403f8f9e0494a95858d024a02742c7835d0f6e0dfc01f87650a3a37042d4813d152a4d249318815267a049c9e980bf12ea349204ecdc90142027411a8bc0814354ac092409f8a3a250204ec00105d230c41a085cb1b8902562a093828127163c3f0408b8572022c8e484032395022e1fe83f723a102265e28bd316f22da40a68aca810b0e4c6dd407fa8ce568203dc8390a3a1d1c2a08949125d01e60a6815c80d708ac0954069833201ac0bf80690256077403c8191019604cc0e1834300f604543988357046a089c0b584a103d901ee1a181990322032c1ab8183134a1c8c0f684a1046a05aa03cc069025604cc034812b00d607740e180d100f2089c05f815d022a05fc1a1810303320d5c0f6823502d6202c437885d02de0a4a03cc59703321bcc08a817f03da20f40e3815d0d6216241a182d506ae202c0a4886f032a246c28c87bb0e4654b2035c069026e04aa034c1dd046e0774008819900f208d416a835702d601a40c888f3104a4cf442f886f018e0b541ab806b070207b4186829680d3256c03440798332004416a8357022a3ea499e886f07020d0411880e480d307b4119886f0c0201a2036c2f90222038c0c090ac80d7256c0c885cb0682086c072406182fe0ba40ee815d00c204ac4df824900d607b49b38a41061e4cf44378b2680d753dc0c885cb068201a600080e480c3000c0ee405f800208e2018c03108560fdc9f5935d0371017602e80f301d2404a02ed0eb01da4042029c6131109012668380a1014900fe0598d6280730d5c0a440338066482495d80eb215900ce01991f701da424a019c0ef01ee417a001c1370da2270409b817f006606641ab8003022a10d41bd800101ca002436881830f863c343a2803902d608e416981330d82070c0c793c112562cec2ee81c8807300e4331818e8073002417e8003022a1f0c21a818328461d1409b86d1140206441bd8f0d02fe042c0e581670186063c9e0867d142e105420b826d032a0e7480184f30e3a11ec13a81c28067000c08a86d104b9000e09b87b704b100060008002800b1f1c59040018002086c11480a9027200fc024805305d20d0c015838110de4cf40028b39193e29046eb40058002086c1148231015204f409c803f0092014c174800515ee0a340198b60800b014c1748343005605242e5802b0f9e1f54002839300aa00e46f940559c5a1d94710405397a204ec5c2404b86b20a92024c03f000202a409c813d04362a6c52a8a7b07262a8a01fc231007d011e1748148807f02a409c813d0452086c116801108ca2ff45ae8abd05d20d0c0a485cb1c3a1d9471440398ad6148c9328e0c80670d6452a8149169215ac2919265004f1f3c5b2400585d200141c0834314f50016437933d15ee29ec479814919721d946594003845a0042000c0a9027204f41188229043608b42b6800103d2078c0f38f57087a10fca4186030ab2107c00285a900060264386827b058606ec19382bd004e00cc05681750dbe1b8c9634033855a0aac15b402797fa033400ac2e905de367a001c52700050016054856d000207a421e82291eae08c4002866d081e16a2007d1f9212a03b496240059d3e1d6ca334003a8ce156430194830ef2148cac2926504e609b43d383a506f90006054856d027204f41188229043608b40eb800f0006001400083dd002a009c3d885910baa49940dd851d0a4608140b4802d20fe27ec3cb85c3025a3cac8ee80cf052100b60828bda804f190c365802d0066009c10c8403216641ec0fe81a10e3500ce2258e04805b1b2c03380df0e1e07f40c982f903b600cc0d582e6802b0054321863f005a00ce03190ba805b18fc36586dd004f49c4867819f07d61c6c0fe9300802b0f742b684250b22175493281bb09e61474291820502d20e7400a8019038204fc22783c3089a2df41478ace8033297c5ea8bd7174a11ec13a40158ada4994291851d0b221ec483f80df13f61e5c37185c30b8a3cac8ee80ce8003001400180a9001e15b42128139027a08c4114821b045a075c0008bc1002a00642c885d524ca06ec28e80df040a1b940a98061035d006600c8d5d0f9e36f200cc01901062c543e78b30803331ec3e78c98802b36dc64a8083165500062b6842503ae1ad429386cb082e10640fe83ab0c861d5400c8029004e000400a402980be0b944e3401981be1b2c21281d700321b74013d0cf007e4a8a00cc0010db60056069908a800b000c054800f046208a410d822d000a0f7400a40058052109409c8187000a009c2e180190042190c2e1802d0326) (q (ReplayFast.packedGroup 6 0x519c83f8019015e481c905810520bd047e08f808480ff419c90a807f020a0474470890f2415047e00080ad02ba1a6c08184c10256000c2ea80dd02b6009c064923502ce172c165906701ee4874293811e82cf564c4118817246a02642e5930505aa34fa08fc9d100ff481490a812920cd014e02980cf00be0bf40ad80030ada1b9c0ac843d087e519c20f807f034a1954364407f8b22170c9c5878f2b05014e067805f05fa056c001859100021a6c2b686e724ca014c08f85c327161e4c193831d00fe02720aec027015a033c000815d000505862608123243a431c98483d7023a4bea0afc5cb05d2190a0aec011286e172c16a82e119b6341c2ea887a804f009c0958003027a2952013c0ad02ba0004067959d02be0d5c16a838110e2205c013415f8256057c001402782564c145a48b5d02b6009a0afcb5d16221f3c2ea8b6482bb04ac0678b1e82b71d7c00140ad82562d8406780ad0021031610f8146815b098471c80cf00020d0c2e582e9015a317410f81ff1991001606287d5000905663b88002826f479c832819f23e5049e09381372179054e47c81ca82832cec62e413f8002054a096c12d259104e6094812525cd04b684d8129256d01ce62380bb18ad00262b48c291912361c039800882170ba403c4009839a0022069c7d51bcd030616a82ed182d02660af8a710d062a6a042c0cf002101ee079813f021604948e4890f23a101c629f85410a3a4eba02ac0030282004402a813902b6000c47285a70ada15ac0388e231bd601ec97092b301820ba471e8235180501c602a813902b6000c47285a7028215b42b587cb010a026406988f125660ba411a8070810b000c2d3808480ab000c2d384c1025a026c04280548273000c0a085a711ca056c17a82f30ad615b4260807102ba05640ae8063214a04e403d805482bb018c09690a5027200443e5807b1c45056e00188e50b4e05042b6856b0a7e1504260890f076e180c4e8806d05ea0bcc038815b29864c920add267025a056604d8054810b0bd43a7808482ab0bd412181c5037e560ca86415395562cec624413981a60042042c53f0a820212099c5f1013904ae09c8002811b05c404684c70986481a08cc1190256131c265917e825723648a24119a30a4654262914e822b01b404e8523296502563b280950b1e0a7c16d4113812a0e1a081c13d00050346068893a81cb0bbc33680f900c64262066cde5168e29440668c3d0011033e0a08002814b38bc6c987cf1c51028e0e68113294a264a03ecbdd16e22e0c0a68c0080f3026c03185ba80d71a0c052406991aa0a0a004c0a303c1000e03580cf044e08d411b8003001200040b5801103da01a4072834106b20bd41218577022a01e47dc83730322161417481330386040c1c0873510de246c426815d0d62380203cc12b001201ac0678235044e000c0348577022a07b4000807901c901ae0678227046a08dc0018001107a05ac0ea801103da01a407282eb00d6098c11382351fce10d40c181191e8e0ac403e809c82a31ba4a10414ba422055c978414784aa3222032c3dd00c905161ee81b682870f74326403f880e00fa09fc3fb007d04ee31f803e826f0ff401f413188c200fa096c513007d04a61fb803e824f0fd401f4125880200fa091c501007d04861f8803e823b0fac01f411b87d200fa088c3e7007d043e1f0803e821b0f1401f410b880a00fa082c403007d03f61ff803e81f3190401f40eb87d605b2056c6d10159014e0168284809b013402940e798f20a8a071c007045d035e16a81d881a7379c3e58dea8127034c0498ccd0f963322069ce0d0f963822049c0930f961ac45b085df18b9024e630896316c901864b18dec801b2d340168ab11a8600346c7402d80c214742ca85a9012601842b9851d0b2a1d1c2a0856d125e139c02c802d0ff5024e03094f5065653dc2b985950e8e269c2b583bd08fa3cac167402d80c21d1c28e810d0f421cf432385d5005a154c049944305fe565c9b240bd87e600fa030c009005b00b405e82f500c21b4403440d1a94a044a030c02d019d003e030800e817b53d418e8327074200b42418747017a1e8c06788ed04a502f630d957701861aec067402d8b2a1d1c2ea851d0c8e00b405e85a8805b1d1c2a9851d29ee0ad4a7a8327063a005e02f82fd0496071413e400d83ba164400681ef0eba0342006c343002e00b498281dd0b2200343ae8cb0805b031c1b08121102a205c99e887127a6048c2c5802d1016329a00bc1dd0b22005c3ae80d2802f0774097872329de53dc1a182d5018e0d842e581490ed633ec70882fd0a46005a069c2d502420b92068c2d506c203440a48cb081a30d0c16a836129ee172c0a48e108137142401f400d86860b541b0800d164e172c0a48d0710de21c499e881727a629042988117013637bc0ee825b1be9033e00181dc819b06c45ae40b3819a02cc0bd40cd82f618e407480ed2089018603080f70e1102064b7808101d203cc83040cba192414c0749068810302048e740138026106401f40c5963a1f3c5b140c188ce00fa054c015015102ce07380ef01d64132054cbab05da2fea045c03f011623d43a64061a17203bc83040038da202cc03085d9043e000c0958001015102ce001812b0002088c054c0a901c902be1e1803e8153057436a81ec80e301c45ff40a1855a) (ReplayFast.packedGroup 6 0x7a00cc03f00060064002812b027a1d9401c8057008900e60958b0f14a600e45a4405786820014593858b12c621bc99e93d3173a087c63a404596822a846f8804186b6052201fc019001e04ac0008bef169e31346a2821f018e32dc0688df680330014007812b000200645f78b4f189a087c013ccb712c637da00cc2890da2003c095800100321f3c472804116c6317c0e69367007d007e5208c3e8033087c0224005801e033c00c801f004e001410f80a901422fbc022c7cf11ca3002002c019003e009c16a800f0256033c0228b4f16b62c3c4728004808b006400f802705aa003c000803f008a1f3c02086d5189a03044728c5e808b353c7138c57198623940a68e3a808332dc63a88e50f9e332a01fcdf71c0634e447287cf1c1500ce09e8ab2804f007c00c812b019e00045d68d9f163a0314614401f803e087c1768019001e04ac0678001004e00be58c8c231b1e221c6414027803e087c00c802705ba0bb40678c670002304c68c812b02ca2c12013c019019e2394037401f85da0064165800f019e017c050869f174e0dc4121801f0eb23e544bc401f819e006417680a90f8e2ec200cc00f019e08d40508019174e23945d88235019e00045b3822716ee04ac564814d1749006606782350142089c007812b00020bb456a8bef11ca01f2007c003027a009c00c80850256007c013801902562d84042802f05d2003c0018591000248d40138227098204ac281802b15ca29545a1838102922cec43a8b491672224c02d80f9015e018c45a803f215e0e74376843c805f009c0078235005d009e00c8085001e08d40008103246a172c17682e917fd0066042800f046a000c00c802705d204f453440278032000c042812b000204f491a85cb14a90066001800f010a089c09580010686009c2e58ae515ee00ac5a18b3b02922ce45a4829b0a46056c2a58b650d620062013c085001e089c11a812b00020ba40139305005e03245ef8be916e62e140ad80a3180500be0958ad6804f0ba440a933d2b262b5a010d30517d1007e1228b64802f0bbc00b4019801e05649eb86e902460142007c0cf00220064007812b05190066081800f0002021417692350b95005e03180fe801f000c007813d005d003e0568003002e149c291800102ba003c34d802701921304095810300fe037400f804527b20ee40968019013a016404580f12152049c86640198f261e6403381552915005e01984fb000600840078019015a0574013812b019e000400b8085044a00bc24087cf1c39005e34d80c9098201dc00b90671e4a03dc07991fd234a0bf4139827104d6017c8f4820d053a47d200bc01f008a005c02c8157284a025c020801328c20a0c43590028083102ca7f4017808a007c34d801700da17d43318f2f077e1c64141942500ae56dc32140338006008400080ad02ba003c00c80270192130409580cf0066007c0228041002e01b42fa86631e5e0efc38c8283284a015c392864280831304056812b02ba009c0648019001e000c09e8033008a000434d8059284a00bc04790c6805f003c00c80270002021411280992b2603ec41188171a9200ba019c0010d3643dc908921d085e0214112802f8f9e3792010c00f0982009c0648123004201b4095802f003e4e3c000869b0036379401380c90032003c09180010d3600cc37181608067000434d9309010a1f3c112402187aa004c30f958d240648440949062801f02b40ae80270192130409580010006003c2918719015600841d5812300660f040ab95a90296418c082921a80670eac09183b30a461c6405588c30982045401780dd008a036c02b8289036a0104019806921724c2c94992f1230e44a4031808680d30ccc034810d023a40cc84290c9121a407a034d12322fe4a3412092eb25f900ce0a8861b00e900be9049211023a418a010c0030ada24ca00bc5270825003e001815d027a00640568027019204ac06780010042149c00b802f016201b4331815900da03242608151001e0bd42fe808d023200cc22580688067483c90f84c32451003e0078033116e1b742238e048163000c00080cf025602b401380c902ba006409e8021005e102c00b85270982038c0ac84c11212032411d937b293a020405982fd066a190c09b92670dca13ec70e402f8a4e10f49b8801310c6058a00bc0ad00060004067812b004e03240ae8019027a008429384c113220574001813d098204ac00f93d9015a011406e82430002033c01380c90032008429380b1172a071410f806d005e4f0400b40b182ba000c09e84c10256007c9ec80ad008a03741218001019e009c06480190042149ca398283067a00bc036866326f205640be898d016a13ec0af80b0816b02d4ae18642816b0ccc034c6dd1c0900be18e80dd278224241604021884a130401794670042007c02293d900d100be21e93710476218c20f943d0266030a010c1230982519c0109573000e00ec47a802f00ce48248319149021a03aa033c79f016900be908879f066d0086010806720c2484c0d68121240e00bc321402184a200848328063023a190c905802f85fa054a010c11b020a415c809905f005e178c47c90590dca0684306947c803302b40ae80270192130409580cf000617540ad80dd0206047c2b686e700a64994091821f29de04bc36c82050042083c3cb809d073a)))) (q (q (ReplayFast.packedGroup 6 0x2e0018015027a089c09580cf0016004400e802b027e052403e401d802a089c001813d019e04ac00580111372006e54d81491bb9002e06780350021001e0048681002e005411382350da204ac0678001003a001c375890f003e002c028801b004600b447286fd0cca0c1c05085db22324acc9628031212d008e0448063217240cc2258dd6803f000c00b801f003a04f409580b7293a01549c889570225002e487807b0016020485194bb021e42aa005c111017a428482394bb01d24172003c01500121a04377801d002e004c1dc80070ff601b2004c0170006163c2d480170006005411382350da215142a3856b00121ba4376801300da0254801892707a207f40058023007600a4020803f01e6010c01281ad034e469a012c785008a0092021c075029e46c201fc001002a005c37680130bf61a743388235044e01b40fe86e90da200fc85d9087219e184c22581fb028a23dc35b403f802a08d41138003002e1bb403681fd07a2004c2fd90030002173c374813d0256010c06f907f0f0a0b34074804d0342422c01f9058809b000c00b806d027a04ac83d9057007f112c06c84e5007e012617a809e8087005400b86ed002617ec37482350da2033c00087850032050c47188a50092010c05f80810196112c0a24049874617e44d04043802a08d4113801700da07f41e886d1025600640a182c511be03643669059009a41a2020c015046a089c001801700da07f409e812b01c201048119035009e03a407a8785204a40ac12b8018808303cc89e80752276436c8a09565227100a600a8235044e005c03681fd00a200a48c390e52066463c8b3956522b100a69338029008600943fa86cd009a445494d92931d0248ca014d0b9203e4bac842402580860192004c0030ad6005c00a8227046a1b440678009261246448639131004a010c01480110082197c036931d03fa1d9c2568065008b084c0a14041802e00d402292cc8053041409c890f26390026001856b002e005409e8227046a04ac06780010052012404d850b008235bc0048a9080932a246b38c2113763202020c02d0cbe004c036900303fa17145648ba517622d9c0a68b768053000c2b58017002a04f40958041005203bc07a80f720ce41444ab80b700aa197c1624029802a089c0958041005a26bc0008017000604f491a856b0aba08d41c0886f10e24cf440b804909da016404d8b49005242f405e80fd2152243c86640598cbe004c80185c500ce008452b8a4114910126964909b01e603b409291c123fa197c04880128083000c2b58015027a089c0958001006a011484d80f301da47048fe804112ad011601a8015044e08d409580cf00020c1c020c8e5012500fe09580cf1af600d4022403985de001201ac2e9000900a6438881710de4cf407980ed022e5234556401f802e0e0c0014015802a005c001858f027a16a42b6801f0006163c00b85a90ada04f400a812b019e000401688e500221f5406980a7006a24fc0a0401f819e000400887cf15863184706872f1bd500560428003027a2af400a812b16ba0074067801706b600b470e8e3d260a052440a82cb05d20b8416a933d0c86341c6a8948d058a02fc0df84be802b000c09e8015003b1d940014015810a007409580150002007c52880591551007e6f28569003e0c4c1ad80cd15c1007e59d8072803b000c00b8688802b033c00a4017807e000c28e80cf003a005c00ac0150009005e00e803f0006147428a851b0256033c0008029027a01a401c805f003e0c1c020923504860dc402480170216294402cc35b00b1005e001851b01f2018c01f851509e604ac5a48b2710ea21cc42288110366005c0bc80bf05921d641374069803a00fc001813d0a36147428a80690073087c01c40698256033c000801f008248d407280499576042c70d4039807e000c09e8515003a04ac0344029800604f400e803f0006147428a851b0256033c05b80490072066c10f806f060602e40de88e50d9601d403b802923a501de0829043204624548294075a3a246d489f90f325d6476a037d1bb208a04a408e8105236e46e409a91be8073033c3368309237e46ec0829044803b000c28e806f044e08d428a851b0256033c000813d00ea0c1c03b806300fe004491a8045003a00e42c5838110de40ac99e8083130501fe001851d00de089c28a851b09e604ac0008085246a01f40858b49164e21bc439933d1022005c0638c6f148234c203ec12b000229c45518a5512c629ea03bc0cf002204ac11a8019000248d45cf8be915ae1dec5344075844e000c28e88e50256033c0008093002101be11382350256033c000800501420ba417788e518522c746448d7b029a369a034c08508ca387402cc149157900fe001851d019e1b4401f805f0336016201fc0030a3a00fa033cbd5260a297a01fc6d10006146c10f866d007e016600c80578faa021201fc0030a36033c28a84f3027a04ac0008063007e04c402b8c1f1af62a1c6b982ef13c1015e17487d5008901065f28a6500822b4a01fc063027642ea00fcc271756361454780a9069201e200cc12b019e000400c8bad163a30a411a821f028e367a00cc019003e04ac56a823516b5007e1ad8019000a003c0018e39046a2fbc3b2813d17ce05245334019800a04ac000801915c62dc410f8c09020648d4593886f267a) (q (ReplayFast.packedGroup 5 0x2140958007001e1f74006803500120062006c12b000e003c00980cf0006006c05285d50019006e042812b000e003c3ee80150026033c00080031c2a313c0a480a509560b542ea80531a59005600780071569004e042800f000e004a008c10b17e10016003800f0256033c0008003000a040c0088b19184636045458399102a4cf400a85d51a2a3ccc6ba4015801e004400380cf0002040c6118d8115160e6440a933d014a003c00380cf025600dc58c4011801e001c0818011002708d400982e917e1004e11a8227002a04ac003800f0002004a00ac12b000e003c0008c4516922f8c65682e900c10046095800f000e033c08180050002000c00585910baa4f740068011156a001c095800f071a00040a482e905aa2e5c60a8d27043e12ac6384011988a2a9c69e8ddb05aa01aa005c007001e033c0524005800e003c0678001000600140058d910032313470982e900c60d0404d85bb0065002e001813d0016001401c8007001e04ac06780010022308c545834900f22e9c11a821f005d00460058005000e003c0958001246a0044526810b002e08d45674011801600e41ad8009000e003c0958001044e004a005c039000e003c09580cf0002000c6228d8116920d6c0818aa71676376c0fc8106800b000c003800f0256033c002800b1b222fbc5a78e1305d20d6c0a480328017002c003800f0256033c0008039002a31146c08b4906b6040c5538b3b1bb600443768158802b000c09e812b001e001c01c8015044e021400b87d51561005e05d87d502110056003800f0256033c0008003027a004c58c8c23151615840c540138fba052401e4005833608d410f80050032001c007812b019e0004009802e802336043ea8e108017000c003800f0256033c000813d0016066c11a821f000a0064008802e8027000c09e8007001e04ac008c7dd00131f54004400b800604f40368013000e003c09580cf00022e54484800b24ce00645318acf174e2f8c1ad80ba8017001c007800b0032142c5f1400b800e01b4484800100262e54067875520fe0c1c001813d00da004c003800f0256033c005859114ea4f7400886291ddd0046acb80d50efa38b2005c00b0a1636043e58e16801736447098ab30b6e0522004c007001e033c708814903a5001e001858f002e4f74001858f000e016c00380090d02005c0018015027a089c11a812b019e0004005802d1072197c009806d0dde52045ca81fd28d61b3c2df941d0076007c165802100e20204073801d24ce0174217801b0021007600e80108043510c2728048803f1cf427280b2803b48d4025838110e2205c010806714e2292452b814d14d5) (ReplayFast.packedGroup 3 0x89c7144003800604f4002400981f63142002c007001e033c0008003010a004c00a800500120d6c0068c451c2233cc06b8d3d02021754008400d800e003c00185670292231c01a82d51a0e334c3e785d519fd0026002801500260214003800f025600040018b4915ba2bfc2b380d7118e005c58585b70baa2d3a002c015002600040429235000a001c007812b0006002410f800d16922b3c0858527002e2d3a006c009043e00540098085000e003c1ad800d17da011c708400d810a0d6c004821f002a000491a800f000e0014001800d006a0524008c7d51c25003629380111c29002600780071972033c009805f0336))) (q (ReplayFast.packedGroup 2 0xc003800f0016056c7168057001900060078007010a000c0008011006a0ba40ad8b6d046a0022008c0850002001c007812b15ba040c91a8b2710de4cf40088227180a290461c401180020214003800f0006312c008800f0002001c625889b010900460ad87d518990036003800f1c510016003800f1972) (q (ReplayFast.packedGroup 1 0x45a8800512c637e2001c009000604ac00780070016056c368800116a20014717814d1bf1002e042812b000e003c0048227000200d40138b4e8013) (ReplayFast.packedGroup 0 0x256003c00380850012000c3b380390da2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37147 : (runProg 6 (evenMask 217) (s37147,get4 s37147 0) p37147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h62 h64 h72 h80 h88 h103 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37147 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,Z6683,(R u1 Z4 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z4642 u62 62) u103 103) u126 126),Z7350,(R Z1170 u24 24)⟩,⟨Z1836,Z5416,Z1836,Z1836⟩,⟨(R u113 Z2557 113),(R Z5831 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z316,Z3635,(R Z6809 u68 68),Z316⟩,⟨Z1356,Z5122,Z7582,Z1356⟩,⟨(R u109 Z2116 109),Z5535,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2734,(R (R Z6030 u70 70) u71 71),Z2734,Z2734⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3847,(R Z6949 u70 70),(R (R u12 Z591 12) u16 16)⟩,⟨Z1461,Z5242,Z7783,Z1461⟩,⟨(R u12 Z2251 12),Z5643,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,Z6228,Z2946,Z2946⟩⟩,⟨⟨Z954,Z4366,(R Z7139 u71 71),Z954⟩,⟨(R (R Z1627 u16 16) u24 24),Z5336,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2386 45),Z5732,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3066,Z6512,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R (R Z6725 u68 68) u70 70),(R u65 Z34 65)⟩,⟨(R u88 Z1234 88),(R (R Z4686 u62 62) u126 126),Z7383,(R u88 Z1234 88)⟩,⟨(R u109 Z1906 109),Z5457,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),(R (R Z5850 u62 62) u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3689,(R Z6839 u68 68),(R u12 Z471 12)⟩,⟨Z1388,(R Z5169 u103 103),Z7618,Z1388⟩,⟨Z2166,(R Z5559 u103 103),Z2166,Z2166⟩,⟨Z2787,(R Z6080 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z724,Z3885,(R (R Z7001 u70 70) u104 104),Z724⟩,⟨(R u93 Z1486 93),Z5267,Z7820,(R u93 Z1486 93)⟩,⟨Z2279,Z5667,Z2279,Z2279⟩,⟨(R Z2997 u126 126),Z6272,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z993,Z4471,(R Z7180 u104 104),Z993⟩,⟨Z1730,Z5363,Z1730,Z1730⟩,⟨(R u64 Z2452 64),(R (R Z5748 u62 62) u126 126),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3099 u128 128),Z6554,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z6750 u68 68),Z88⟩,⟨(R u29 Z1261 29),Z4728,Z7515,(R u29 Z1261 29)⟩,⟨(R Z1975 u70 70),(R (R (R Z5486 u62 62) u103 103) u126 126),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2648,(R (R Z5954 u68 68) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u12 Z513 12),Z3735,(R (R Z6860 u68 68) u104 104),(R u12 Z513 12)⟩,⟨Z1408,(R (R Z5190 u62 62) u126 126),Z7701,Z1408⟩,⟨Z2189,Z5580,Z2189,Z2189⟩,⟨Z2828,(R Z6134 u71 71),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4182 u62 62) u126 126),(R Z7049 u71 71),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1502 29),(R Z5289 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z5693,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3028,(R Z6372 u104 104),Z3028,Z3028⟩⟩,⟨⟨Z1024,(R (R Z4547 u62 62) u126 126),Z7243,Z1024⟩,⟨Z1765,(R (R Z5380 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R (R Z5772 u62 62) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3260 u128 128),(R Z6604 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3579,(R (R Z6771 u68 68) u104 104),(R u12 Z155 12)⟩,⟨Z1328,Z5081,(R Z7542 u104 104),Z1328⟩,⟨Z2036,(R (R Z5508 u62 62) u126 126),Z2036,Z2036⟩,⟨Z2672,(R Z5994 u68 68),Z2672,Z2672⟩⟩,⟨⟨(R Z563 u76 76),Z3794,(R (R Z6892 u70 70) u71 71),(R Z563 u76 76)⟩,⟨(R u12 Z1425 12),Z5218,(R Z7741 u104 104),(R u12 Z1425 12)⟩,⟨Z2230,Z5603,Z2230,Z2230⟩,⟨Z2852,Z6184,Z2852,Z2852⟩⟩,⟨⟨Z908,(R (R Z4247 u62 62) u126 126),(R Z7096 u71 71),Z908⟩,⟨(R u29 Z1565 29),(R (R Z5310 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z5713,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3049,Z6428,Z3049,Z3049⟩⟩,⟨⟨(R Z1119 u24 24),Z4587,Z7307,(R Z1119 u24 24)⟩,⟨Z1820,(R Z5396 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z5807,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3318,Z6640,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,Z6694,(R u65 Z20 65)⟩,⟨(R u88 Z1175 88),(R Z4648 u103 103),Z7363,(R u88 Z1175 88)⟩,⟨Z1846,Z5428,Z1846,Z1846⟩,⟨(R u49 Z2577 49),(R (R (R Z5835 u62 62) u103 103) u126 126),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3642,(R Z6813 u68 68),(R Z325 u8 8)⟩,⟨Z1360,Z5141,Z7591,Z1360⟩,⟨Z2136,Z5539,Z2136,Z2136⟩,⟨Z2757,(R Z6046 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3852,(R Z6954 u70 70),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1465 u76 76),(R Z5250 u103 103),(R Z7798 u104 104),(R Z1465 u76 76)⟩,⟨(R u12 Z2257 12),(R (R Z5650 u62 62) u126 126),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2969 u62 62),Z6251,(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨Z962,(R Z4390 u103 103),(R (R Z7146 u71 71) u104 104),Z962⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5342,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2396 45),(R (R Z5736 u62 62) u126 126),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3071 64),Z6520,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R (R Z6735 u68 68) u71 71),(R u1 Z38 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z4701 u62 62) u126 126),Z7393,(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1936,Z5461,Z1936,Z1936⟩,⟨(R u113 Z2615 113),(R (R Z5858 u62 62) u126 126),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,Z3696,(R Z6843 u68 68),Z491⟩,⟨Z1392,Z5174,Z7624,Z1392⟩,⟨Z2176,(R (R (R Z5564 u62 62) u103 103) u126 126),Z2176,Z2176⟩,⟨Z2796,(R Z6088 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R Z748 u16 16),Z3891,(R (R Z7009 u70 70) u104 104),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),Z5272,Z7828,(R u93 Z1490 93)⟩,⟨(R Z2290 u76 76),Z5675,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3006,Z6280,Z3006,Z3006⟩⟩,⟨⟨Z1003,(R (R Z4507 u62 62) u126 126),Z7204,Z1003⟩,⟨Z1736,Z5368,Z1736,Z1736⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z5752 u62 62) u126 126),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3103 u128 128),(R Z6570 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R Z6755 u68 68),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),Z5057,(R Z7523 u104 104),(R u93 Z1292 93)⟩,⟨Z1984,(R (R Z5492 u62 62) u126 126),Z1984,Z1984⟩,⟨Z2652,(R Z5962 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u12 Z519 12),Z3756,(R Z6865 u68 68),(R u12 Z519 12)⟩,⟨Z1412,Z5197,(R Z7707 u104 104),Z1412⟩,⟨Z2203,(R (R Z5584 u62 62) u126 126),Z2203,Z2203⟩,⟨(R Z2836 u103 103),(R Z6144 u71 71),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4194,(R Z7061 u71 71),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z5697,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3032,Z6386,Z3032,Z3032⟩⟩,⟨⟨(R u88 Z1033 88),Z4556,(R Z7249 u104 104),(R u88 Z1033 88)⟩,⟨Z1788,Z5384,Z1788,Z1788⟩,⟨(R u113 Z2512 113),(R (R Z5784 u62 62) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3270 64),(R Z6611 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3594,(R Z6775 u68 68),(R u1 Z195 1)⟩,⟨Z1335,(R (R Z5086 u62 62) u126 126),Z7547,Z1335⟩,⟨Z2044,Z5522,Z2044,Z2044⟩,⟨Z2677,(R Z6002 u68 68),Z2677,Z2677⟩⟩,⟨⟨(R u12 Z569 12),Z3800,(R (R Z6897 u70 70) u71 71),(R u12 Z569 12)⟩,⟨(R u12 Z1430 12),Z5224,Z7750,(R u12 Z1430 12)⟩,⟨Z2237,Z5620,Z2237,Z2237⟩,⟨(R u88 Z2870 88),Z6200,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z925,Z4276,(R Z7101 u71 71),Z925⟩,⟨(R u29 Z1569 29),Z5318,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2338 45),Z5719,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3053 64),Z6436,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u88 Z1134 88),Z4599,Z7315,(R u88 Z1134 88)⟩,⟨Z1824,(R (R Z5401 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u49 Z2529 49),Z5815,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3326,Z6656,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R (R Z6714 u68 68) u70 70),(R u65 Z24 65)⟩,⟨(R u88 Z1183 88),Z4663,(R Z7370 u104 104),(R u88 Z1183 88)⟩,⟨(R Z1865 u104 104),(R (R Z5441 u62 62) u126 126),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2587 49),Z5839,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3651,(R Z6829 u68 68),(R u65 Z434 65)⟩,⟨Z1374,Z5145,Z7601,Z1374⟩,⟨Z2151,Z5544,Z2151,Z2151⟩,⟨Z2776,(R Z6062 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z671,Z3857,(R Z6962 u70 70),Z671⟩,⟨(R u29 Z1473 29),(R (R Z5256 u62 62) u126 126),(R Z7803 u104 104),(R u29 Z1473 29)⟩,⟨(R u12 Z2261 12),(R Z5655 u103 103),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2976,Z6260,Z2976,Z2976⟩⟩,⟨⟨Z983,(R (R Z4415 u62 62) u126 126),(R Z7153 u71 71),Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5350 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2411 109),Z5740,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3082,Z6535,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R (R (R Z6740 u68 68) u71 71) u104 104),(R u1 Z42 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4712,(R Z7493 u104 104),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1943,(R (R Z5471 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2628,(R (R Z5864 u62 62) u126 126),Z2628,Z2628⟩⟩,⟨⟨Z505,Z3715,(R Z6851 u68 68),Z505⟩,⟨Z1396,Z5179,(R Z7689 u104 104),Z1396⟩,⟨Z2180,Z5568,Z2180,Z2180⟩,⟨Z2807,(R Z6108 u71 71),Z2807,Z2807⟩⟩,⟨⟨(R Z776 u71 71),Z4151,(R Z7017 u70 70),(R Z776 u71 71)⟩,⟨(R u93 Z1494 93),Z5276,Z7838,(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),(R Z5680 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,Z6288,Z3018,Z3018⟩⟩,⟨⟨(R Z1011 u24 24),Z4526,Z7209,(R Z1011 u24 24)⟩,⟨Z1752,Z5372,Z1752,Z1752⟩,⟨(R u49 Z2494 49),Z5760,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6579,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3539,(R Z6759 u68 68),(R u1 Z102 1)⟩,⟨Z1307,Z5069,(R Z7531 u104 104),Z1307⟩,⟨Z1998,Z5498,Z1998,Z1998⟩,⟨Z2660,(R Z5974 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z555,Z3763,(R Z6871 u68 68),Z555⟩,⟨(R u12 Z1416 12),Z5203,Z7718,(R u12 Z1416 12)⟩,⟨Z2212,(R Z5590 u103 103),Z2212,Z2212⟩,⟨Z2840,(R Z6154 u71 71),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4211,(R Z7082 u71 71),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),(R (R Z5703 u62 62) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6412,Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1076 93),Z4565,(R Z7266 u104 104),(R u93 Z1076 93)⟩,⟨Z1800,(R (R Z5388 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2516 113),(R (R Z5788 u62 62) u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3274 64),(R Z6620 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z264,Z3615,(R Z6797 u68 68),Z264⟩,⟨Z1345,(R (R Z5100 u62 62) u126 126),Z7553,Z1345⟩,⟨(R Z2053 u8 8),Z5526,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2681,(R Z6010 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z579 12),Z3818,(R Z6908 u70 70),(R u12 Z579 12)⟩,⟨Z1440,Z5229,(R Z7769 u104 104),Z1440⟩,⟨Z2241,(R Z5631 u103 103),Z2241,Z2241⟩,⟨Z2893,Z6207,Z2893,Z2893⟩⟩,⟨⟨Z931,(R (R Z4308 u62 62) u126 126),(R Z7122 u71 71),Z931⟩,⟨(R u93 Z1590 93),Z5324,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),(R (R Z5723 u62 62) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3057 64),Z6496,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1160,(R (R Z4615 u62 62) u126 126),Z7325,Z1160⟩,⟨Z1828,(R (R Z5406 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R Z5820 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,Z6666,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3454,(R (R Z6720 u68 68) u70 70),(R u65 Z28 65)⟩,⟨(R u88 Z1229 88),Z4671,(R Z7375 u104 104),(R u88 Z1229 88)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5452 u62 62) u126 126),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2591 49),(R (R Z5845 u62 62) u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3680,(R Z6833 u68 68),Z455⟩,⟨Z1382,Z5161,(R Z7608 u104 104),Z1382⟩,⟨Z2159,Z5550,Z2159,Z2159⟩,⟨Z2783,(R (R Z6072 u70 70) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z695 u16 16),Z3875,(R Z6985 u70 70),(R Z695 u16 16)⟩,⟨(R u29 Z1479 29),Z5262,(R Z7808 u104 104),(R u29 Z1479 29)⟩,⟨Z2271,Z5659,Z2271,Z2271⟩,⟨Z2988,Z6266,Z2988,Z2988⟩⟩,⟨⟨Z988,Z4442,(R Z7161 u71 71),Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5358,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2424 109),Z5744,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3092,Z6544,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R (R Z6744 u68 68) u71 71),(R u65 Z69 65)⟩,⟨(R u88 Z1249 88),(R (R Z4722 u62 62) u126 126),Z7497,(R u88 Z1249 88)⟩,⟨(R Z1971 u104 104),(R Z5482 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2644,(R (R Z5869 u62 62) u126 126),Z2644,Z2644⟩⟩,⟨⟨(R Z509 u76 76),Z3721,(R (R Z6856 u68 68) u104 104),(R Z509 u76 76)⟩,⟨Z1403,(R (R Z5185 u62 62) u126 126),Z7693,Z1403⟩,⟨Z2185,(R (R Z5575 u62 62) u126 126),Z2185,Z2185⟩,⟨Z2813,(R Z6126 u71 71),Z2813,Z2813⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4162,(R Z7039 u71 71),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1498 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2304 45),(R Z5684 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3023,Z6366,Z3023,Z3023⟩⟩,⟨⟨Z1017,Z4534,Z7239,Z1017⟩,⟨Z1760,Z5376,Z1760,Z1760⟩,⟨(R u49 Z2502 49),(R Z5765 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3216 64),Z6586,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R Z6766 u68 68),(R u65 Z129 65)⟩,⟨Z1321,Z5075,Z7535,Z1321⟩,⟨Z2031,(R (R Z5504 u62 62) u126 126),Z2031,Z2031⟩,⟨Z2666,(R Z5986 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R Z559 u76 76),Z3769,(R Z6878 u68 68),(R Z559 u76 76)⟩,⟨(R u12 Z1421 12),Z5207,Z7728,(R u12 Z1421 12)⟩,⟨Z2218,Z5595,Z2218,Z2218⟩,⟨(R u64 Z2845 64),(R Z6164 u71 71),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z904,Z4231,(R Z7088 u71 71),Z904⟩,⟨(R u29 Z1555 29),Z5306,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),(R (R Z5707 u62 62) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,(R Z6420 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z1101,Z4579,Z7274,Z1101⟩,⟨Z1815,(R Z5392 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2521 113),(R Z5795 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 Z3284 64),Z6632,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3619,(R Z6801 u68 68),(R Z270 u8 8)⟩,⟨Z1350,Z5111,Z7559,Z1350⟩,⟨Z2083,Z5531,Z2083,Z2083⟩,⟨(R u113 Z2714 113),(R Z6018 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3830,(R Z6927 u70 70),(R (R u12 Z586 12) u16 16)⟩,⟨Z1448,Z5234,Z7776,Z1448⟩,⟨Z2245,Z5638,Z2245,Z2245⟩,⟨(R u113 Z2928 113),Z6214,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z936,(R Z4338 u103 103),(R Z7131 u71 71),Z936⟩,⟨(R u93 Z1594 93),Z5331,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,(R Z5728 u103 103),Z2382,Z2382⟩,⟨Z3061,(R Z6504 u104 104),Z3061,Z3061⟩⟩,⟨⟨Z1166,(R Z4624 u103 103),(R Z7345 u104 104),Z1166⟩,⟨Z1832,Z5411,Z1832,Z1832⟩,⟨(R u113 Z2553 113),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,Z6678,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z6684,(R u1 Z8 1)⟩,⟨(R Z1171 u24 24),(R (R (R Z4643 u62 62) u103 103) u126 126),Z7355,(R Z1171 u24 24)⟩,⟨Z1837,(R (R Z5417 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z5832 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3637,(R (R Z6810 u68 68) u104 104),Z320⟩,⟨Z1357,(R (R Z5136 u62 62) u126 126),Z7583,Z1357⟩,⟨(R u109 Z2121 109),Z5536,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2750,(R (R Z6032 u70 70) u71 71),Z2750,Z2750⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3848,(R Z6950 u70 70),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1462 u76 76),(R (R Z5245 u62 62) u126 126),Z7784,(R Z1462 u76 76)⟩,⟨(R u12 Z2252 12),Z5644,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2962,Z6238,Z2962,Z2962⟩⟩,⟨⟨Z957,Z4378,(R Z7141 u71 71),Z957⟩,⟨(R u88 Z1637 88),Z5337,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2393 45),Z5733,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3067,Z6514,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R (R Z6731 u68 68) u71 71),Z35⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z4687 u62 62) u126 126),Z7388,(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z1920 u103 103),Z5458,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z5852 u62 62) u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3690,(R (R Z6840 u68 68) u104 104),(R u12 Z472 12)⟩,⟨Z1389,(R (R (R Z5170 u62 62) u103 103) u126 126),Z7619,Z1389⟩,⟨Z2170,(R Z5560 u103 103),Z2170,Z2170⟩,⟨Z2790,(R Z6082 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R Z745 u16 16),Z3887,(R Z7002 u70 70),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5269 u103 103),Z7823,(R u93 Z1487 93)⟩,⟨Z2280,Z5669,Z2280,Z2280⟩,⟨Z2999,Z6274,Z2999,Z2999⟩⟩,⟨⟨Z997,Z4490,Z7181,Z997⟩,⟨Z1733,Z5364,Z1733,Z1733⟩,⟨(R Z2457 u16 16),Z5749,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3100 u128 128),Z6556,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R Z6751 u68 68),(R u1 Z89 1)⟩,⟨(R u93 Z1281 93),(R (R Z4730 u62 62) u126 126),Z7516,(R u93 Z1281 93)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5487 u103 103),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2649,(R (R Z5956 u68 68) u70 70),Z2649,Z2649⟩⟩,⟨⟨(R u12 Z515 12),Z3738,(R (R Z6861 u68 68) u104 104),(R u12 Z515 12)⟩,⟨Z1409,(R (R Z5192 u62 62) u126 126),Z7703,Z1409⟩,⟨Z2197,Z5581,Z2197,Z2197⟩,⟨Z2831,(R Z6136 u71 71),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4183 u62 62) u126 126),(R Z7055 u71 71),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5290 u62 62) u103 103) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z5694,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3029,Z6374,Z3029,Z3029⟩⟩,⟨⟨(R u88 Z1026 88),(R (R Z4548 u62 62) u126 126),Z7244,(R u88 Z1026 88)⟩,⟨Z1770,Z5381,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z5776,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3261 u128 128),(R Z6606 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3589,(R Z6772 u68 68),(R u12 Z161 12)⟩,⟨Z1329,Z5082,(R Z7543 u104 104),Z1329⟩,⟨Z2038,Z5516,Z2038,Z2038⟩,⟨Z2674,(R Z5996 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z564,Z3795,(R (R (R Z6893 u70 70) u71 71) u104 104),Z564⟩,⟨(R u12 Z1427 12),Z5219,(R Z7742 u104 104),(R u12 Z1427 12)⟩,⟨Z2233,Z5605,Z2233,Z2233⟩,⟨(R u64 Z2854 64),Z6192,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z920,(R (R Z4248 u62 62) u126 126),(R Z7098 u71 71),Z920⟩,⟨(R u29 Z1566 29),Z5311,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),(R (R Z5715 u62 62) u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3050,Z6430,Z3050,Z3050⟩⟩,⟨⟨(R u88 Z1122 88),(R Z4589 u103 103),Z7309,(R u88 Z1122 88)⟩,⟨Z1821,Z5397,Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R (R Z5809 u62 62) u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3319,Z6644,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,Z6696,(R u65 Z21 65)⟩,⟨(R u88 Z1178 88),Z4651,Z7364,(R u88 Z1178 88)⟩,⟨Z1847,(R (R Z5429 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R Z5836 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z406,Z3644,(R Z6814 u68 68),Z406⟩,⟨Z1362,Z5142,(R Z7597 u104 104),Z1362⟩,⟨Z2138,(R (R Z5540 u62 62) u126 126),Z2138,Z2138⟩,⟨Z2763,(R Z6050 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3854,(R Z6955 u70 70),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),Z5252,(R Z7799 u104 104),(R u29 Z1468 29)⟩,⟨(R u12 Z2258 12),(R (R Z5652 u62 62) u126 126),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2970,Z6252,Z2970,Z2970⟩⟩,⟨⟨Z967,(R Z4391 u103 103),(R (R Z7147 u71 71) u104 104),Z967⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5345,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2397 45),Z5737,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3072,Z6524,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R (R Z6737 u68 68) u71 71),(R u1 Z39 1)⟩,⟨(R u88 Z1240 88),(R (R Z4702 u62 62) u126 126),Z7490,(R u88 Z1240 88)⟩,⟨Z1937,(R (R Z5462 u62 62) u126 126),Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z5859,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z495,Z3707,(R (R Z6848 u68 68) u104 104),Z495⟩,⟨Z1393,(R (R Z5176 u62 62) u126 126),Z7625,Z1393⟩,⟨Z2177,(R Z5565 u103 103),Z2177,Z2177⟩,⟨Z2797,(R Z6092 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z750,Z4123,(R (R Z7010 u70 70) u104 104),Z750⟩,⟨(R u93 Z1491 93),Z5273,Z7833,(R u93 Z1491 93)⟩,⟨(R Z2291 u76 76),Z5676,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3009,Z6282,Z3009,Z3009⟩⟩,⟨⟨Z1004,(R Z4522 u103 103),Z7206,Z1004⟩,⟨Z1749,Z5369,Z1749,Z1749⟩,⟨(R u49 Z2490 49),(R Z5753 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3104 u128 128),(R Z6572 u104 104),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3533,(R (R Z6756 u68 68) u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),Z5062,Z7524,(R u93 Z1293 93)⟩,⟨Z1987,Z5495,Z1987,Z1987⟩,⟨Z2653,(R Z5964 u68 68),Z2653,Z2653⟩⟩,⟨⟨(R u12 Z522 12),Z3758,(R Z6866 u68 68),(R u12 Z522 12)⟩,⟨Z1413,Z5199,(R Z7709 u104 104),Z1413⟩,⟨Z2209,Z5585,Z2209,Z2209⟩,⟨(R Z2837 u103 103),(R Z6146 u71 71),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4198,(R Z7062 u71 71),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z5298,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z5698,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3033,Z6394,Z3033,Z3033⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4559 u103 103),Z7251,(R Z1039 u68 68)⟩,⟨Z1789,Z5385,Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z5785,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3271 64),(R Z6612 u104 104),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3595,(R Z6793 u68 68),(R u1 Z200 1)⟩,⟨Z1336,Z5087,Z7548,Z1336⟩,⟨Z2047,Z5523,Z2047,Z2047⟩,⟨Z2678,(R Z6004 u68 68),Z2678,Z2678⟩⟩,⟨⟨(R u12 Z573 12),Z3811,(R Z6901 u70 70),(R u12 Z573 12)⟩,⟨Z1431,Z5225,Z7751,Z1431⟩,⟨Z2238,(R (R Z5623 u62 62) u126 126),Z2238,Z2238⟩,⟨(R u88 Z2873 88),(R Z6202 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z926,Z4280,(R Z7102 u71 71),Z926⟩,⟨(R u93 Z1580 93),(R Z5319 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),Z5720,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3054,Z6440,Z3054,Z3054⟩⟩,⟨⟨(R u88 Z1136 88),Z4608,Z7316,(R u88 Z1136 88)⟩,⟨Z1825,Z5403,Z1825,Z1825⟩,⟨(R u49 Z2530 49),(R (R Z5816 u62 62) u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3327,Z6658,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R (R Z6715 u68 68) u70 70),(R u65 Z25 65)⟩,⟨Z1187,(R (R Z4666 u62 62) u126 126),(R Z7371 u104 104),Z1187⟩,⟨(R (R Z1866 u68 68) u104 104),Z5443,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2588 49),Z5840,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3656,(R Z6830 u68 68),(R u65 Z441 65)⟩,⟨Z1375,(R (R Z5146 u62 62) u126 126),(R Z7605 u104 104),Z1375⟩,⟨Z2152,Z5546,Z2152,Z2152⟩,⟨Z2779,(R Z6064 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z692 u16 16),Z3861,(R (R Z6963 u70 70) u104 104),(R Z692 u16 16)⟩,⟨(R u29 Z1474 29),Z5257,(R Z7804 u104 104),(R u29 Z1474 29)⟩,⟨(R u12 Z2262 12),Z5656,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2982,(R Z6261 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z984,Z4419,(R Z7154 u71 71),Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5352,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2412 109),(R (R Z5741 u62 62) u126 126),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3086,Z6536,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R (R Z6741 u68 68) u71 71),(R u1 Z43 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z4714 u62 62) u126 126),Z7494,(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1948,(R Z5473 u103 103),Z1948,Z1948⟩,⟨Z2635,Z5865,Z2635,Z2635⟩⟩,⟨⟨(R Z506 u76 76),Z3716,(R Z6852 u68 68),(R Z506 u76 76)⟩,⟨Z1400,Z5180,Z7690,Z1400⟩,⟨Z2182,(R (R Z5570 u62 62) u126 126),Z2182,Z2182⟩,⟨Z2808,(R Z6114 u71 71),Z2808,Z2808⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4155,(R Z7018 u70 70),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1495 93),(R Z5277 u103 103),Z7844,(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),(R Z5681 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3020,Z6350,Z3020,Z3020⟩⟩,⟨⟨(R Z1014 u24 24),Z4528,Z7211,(R Z1014 u24 24)⟩,⟨Z1755,Z5373,Z1755,Z1755⟩,⟨(R u49 Z2496 49),(R Z5762 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6580,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,(R Z6760 u68 68),(R u1 Z103 1)⟩,⟨Z1315,Z5070,Z7532,Z1315⟩,⟨Z1999,Z5499,Z1999,Z1999⟩,⟨Z2662,(R Z5976 u68 68),Z2662,Z2662⟩⟩,⟨⟨Z556,Z3764,(R Z6874 u68 68),Z556⟩,⟨Z1418,Z5204,Z7719,Z1418⟩,⟨Z2214,Z5592,Z2214,Z2214⟩,⟨Z2841,(R Z6156 u71 71),Z2841,Z2841⟩⟩,⟨⟨Z883,Z4215,(R Z7084 u71 71),Z883⟩,⟨(R Z1552 u126 126),Z5302,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2323 109),Z5704,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6415,Z3038,Z3038⟩⟩,⟨⟨(R u93 Z1077 93),Z4567,(R Z7268 u104 104),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z5389,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),(R Z5791 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3281 64),(R Z6622 u104 104),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨Z267,Z3616,(R (R Z6798 u68 68) u104 104),Z267⟩,⟨Z1347,Z5103,Z7554,Z1347⟩,⟨(R Z2054 u8 8),Z5527,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u49 Z2682 49),(R Z6012 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z580 12),Z3821,(R Z6911 u70 70),(R u12 Z580 12)⟩,⟨Z1441,Z5230,(R Z7770 u104 104),Z1441⟩,⟨Z2242,Z5632,Z2242,Z2242⟩,⟨(R u49 Z2895 49),Z6208,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z932,Z4314,(R Z7123 u71 71),Z932⟩,⟨(R u93 Z1591 93),(R (R Z5325 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),(R Z5725 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3058 64),Z6498,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1161,(R (R Z4616 u62 62) u126 126),Z7326,Z1161⟩,⟨Z1829,Z5408,Z1829,Z1829⟩,⟨(R u113 Z2550 113),(R (R (R Z5821 u62 62) u103 103) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,Z6668,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3455,(R (R Z6722 u68 68) u70 70),(R u65 Z30 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4672,Z7377,(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1871,Z5454,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z5847,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3682,(R Z6834 u68 68),Z459⟩,⟨Z1383,(R (R Z5163 u62 62) u126 126),Z7612,Z1383⟩,⟨Z2160,(R Z5551 u103 103),Z2160,Z2160⟩,⟨(R Z2784 u126 126),(R Z6074 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z696,Z3880,(R Z6987 u70 70),Z696⟩,⟨(R u29 Z1483 29),Z5263,(R Z7810 u104 104),(R u29 Z1483 29)⟩,⟨Z2273,Z5660,Z2273,Z2273⟩,⟨(R Z2993 u126 126),Z6267,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z989,(R (R Z4462 u62 62) u126 126),(R Z7165 u71 71),Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5359,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2433 u103 103),(R (R Z5745 u62 62) u126 126),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3093,Z6548,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R (R Z6745 u68 68) u71 71),(R u65 Z70 65)⟩,⟨Z1254,(R (R Z4723 u62 62) u126 126),Z7498,Z1254⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5483 u103 103),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2645,Z5870,Z2645,Z2645⟩⟩,⟨⟨Z510,Z3722,(R (R Z6857 u68 68) u104 104),Z510⟩,⟨Z1404,Z5187,Z7698,Z1404⟩,⟨Z2186,Z5576,Z2186,Z2186⟩,⟨Z2815,(R Z6128 u71 71),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4175,(R Z7040 u71 71),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1499 93),(R Z5286 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3024,Z6367,Z3024,Z3024⟩⟩,⟨⟨Z1019,Z4540,(R Z7240 u104 104),Z1019⟩,⟨Z1761,Z5377,Z1761,Z1761⟩,⟨(R u49 Z2505 49),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,Z6588,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R Z6768 u68 68),(R u65 Z130 65)⟩,⟨Z1322,Z5077,(R Z7539 u104 104),Z1322⟩,⟨Z2032,Z5505,Z2032,Z2032⟩,⟨Z2668,(R Z5988 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R Z560 u76 76),Z3773,(R (R Z6884 u70 70) u71 71),(R Z560 u76 76)⟩,⟨Z1422,Z5211,(R Z7733 u104 104),Z1422⟩,⟨Z2223,(R (R Z5596 u62 62) u126 126),Z2223,Z2223⟩,⟨Z2846,Z6170,Z2846,Z2846⟩⟩,⟨⟨Z905,Z4239,(R Z7089 u71 71),Z905⟩,⟨(R u29 Z1556 29),Z5307,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2328 109),Z5708,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3046,Z6422,Z3046,Z3046⟩⟩,⟨⟨Z1114,(R (R Z4582 u62 62) u126 126),Z7279,Z1114⟩,⟨(R Z1817 u103 103),(R Z5393 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,Z5796,Z2522,Z2522⟩,⟨(R u64 (R Z3285 u62 62) 64),Z6634,(R u64 (R Z3285 u62 62) 64),(R u64 (R Z3285 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),Z3620,(R Z6802 u68 68),(R Z271 u8 8)⟩,⟨Z1353,(R (R Z5113 u62 62) u126 126),Z7579,Z1353⟩,⟨(R u45 Z2084 45),Z5532,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2719 113),(R Z6020 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3842,(R Z6928 u70 70),(R (R u12 Z587 12) u16 16)⟩,⟨Z1452,Z5235,Z7777,Z1452⟩,⟨(R u12 Z2246 12),Z5639,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2933 113),Z6216,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z941,(R (R Z4362 u62 62) u126 126),(R Z7133 u71 71),Z941⟩,⟨(R u93 Z1595 93),(R Z5332 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),(R Z5729 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3063 64),Z6506,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1167,(R Z4625 u103 103),Z7346,Z1167⟩,⟨Z1833,Z5412,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z5827 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,Z6680,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z6690,(R u1 Z18 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z4644 u62 62) u103 103) u126 126),Z7357,(R Z1172 u24 24)⟩,⟨Z1838,Z5425,Z1838,Z1838⟩,⟨Z2575,(R (R (R Z5833 u62 62) u103 103) u126 126),Z2575,Z2575⟩⟩,⟨⟨(R Z322 u8 8),Z3639,(R Z6811 u68 68),(R Z322 u8 8)⟩,⟨Z1358,Z5138,Z7586,Z1358⟩,⟨(R u109 Z2122 109),Z5537,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2755 u62 62),(R Z6034 u70 70),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3849,(R (R Z6951 u70 70) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1463 u76 76),Z5247,Z7789,(R Z1463 u76 76)⟩,⟨Z2253,(R (R Z5645 u62 62) u126 126),Z2253,Z2253⟩,⟨(R Z2967 u62 62),Z6244,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z959,Z4379,(R Z7143 u71 71),Z959⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5338 u62 62) u126 126),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2394 45),Z5734,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3069 64),Z6516,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R Z6732 u68 68) u71 71),(R u1 Z36 1)⟩,⟨(R u88 Z1236 88),(R (R Z4688 u62 62) u126 126),Z7390,(R u88 Z1236 88)⟩,⟨Z1924,Z5459,Z1924,Z1924⟩,⟨(R u113 Z2613 113),(R (R Z5855 u62 62) u126 126),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3691,(R Z6841 u68 68),(R u12 Z475 12)⟩,⟨Z1390,(R Z5171 u103 103),Z7620,Z1390⟩,⟨Z2171,(R Z5561 u103 103),Z2171,Z2171⟩,⟨Z2791,(R Z6084 u70 70),Z2791,Z2791⟩⟩,⟨⟨(R Z746 u16 16),Z3888,(R Z7003 u70 70),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),Z5270,Z7825,(R u93 Z1488 93)⟩,⟨Z2282,(R (R Z5670 u62 62) u126 126),Z2282,Z2282⟩,⟨Z3002,Z6276,Z3002,Z3002⟩⟩,⟨⟨Z998,Z4492,Z7183,Z998⟩,⟨Z1734,(R Z5365 u103 103),Z1734,Z1734⟩,⟨(R u80 Z2468 80),(R (R Z5750 u62 62) u126 126),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3101 u128 128),Z6560,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3512,(R Z6753 u68 68),(R u1 Z90 1)⟩,⟨(R u93 Z1286 93),(R (R Z4731 u62 62) u126 126),Z7517,(R u93 Z1286 93)⟩,⟨Z1978,Z5488,Z1978,Z1978⟩,⟨Z2650,(R (R Z5958 u68 68) u71 71),Z2650,Z2650⟩⟩,⟨⟨(R u12 Z516 12),Z3739,(R Z6863 u68 68),(R u12 Z516 12)⟩,⟨Z1410,Z5194,(R Z7705 u104 104),Z1410⟩,⟨Z2198,(R (R Z5582 u62 62) u126 126),Z2198,Z2198⟩,⟨(R Z2834 u103 103),(R (R Z6138 u71 71) u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4184 u62 62) u126 126),(R Z7059 u71 71),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5291 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z5695,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3030,Z6378,Z3030,Z3030⟩⟩,⟨⟨(R u88 Z1028 88),Z4552,Z7245,(R u88 Z1028 88)⟩,⟨Z1773,(R Z5382 u103 103),Z1773,Z1773⟩,⟨(R u113 Z2510 113),(R (R Z5777 u62 62) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,(R Z6608 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3591,(R Z6773 u68 68),(R Z164 u8 8)⟩,⟨Z1330,Z5084,(R Z7544 u104 104),Z1330⟩,⟨Z2041,(R (R Z5519 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2675,(R (R Z5998 u68 68) u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u12 Z567 12),Z3797,(R (R Z6894 u70 70) u71 71),(R u12 Z567 12)⟩,⟨Z1428,(R (R Z5220 u62 62) u126 126),Z7748,Z1428⟩,⟨Z2235,(R (R Z5606 u62 62) u126 126),Z2235,Z2235⟩,⟨(R u64 Z2857 64),Z6194,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z922,Z4250,(R (R Z7099 u71 71) u104 104),Z922⟩,⟨(R u29 Z1567 29),(R (R Z5312 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),(R Z5717 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3051,Z6432,Z3051,Z3051⟩⟩,⟨⟨(R u88 Z1125 88),(R Z4592 u103 103),(R Z7312 u104 104),(R u88 Z1125 88)⟩,⟨Z1822,Z5399,Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R (R Z5812 u62 62) u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3320,Z6648,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3405,Z6704,(R u65 Z22 65)⟩,⟨(R u88 Z1179 88),Z4659,Z7365,(R u88 Z1179 88)⟩,⟨Z1852,Z5432,Z1852,Z1852⟩,⟨(R u49 Z2579 49),(R (R (R Z5837 u62 62) u103 103) u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3645,(R Z6815 u68 68),(R u1 Z408 1)⟩,⟨Z1368,Z5143,Z7598,Z1368⟩,⟨Z2140,Z5541,Z2140,Z2140⟩,⟨Z2770,(R Z6058 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3855,(R Z6960 u70 70),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z5253,(R Z7800 u104 104),(R u29 Z1469 29)⟩,⟨Z2259,Z5653,Z2259,Z2259⟩,⟨(R Z2972 u62 62),Z6254,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z971,Z4399,(R (R Z7150 u71 71) u104 104),Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5347,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2398 45),Z5738,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3080,Z6526,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R (R Z6738 u68 68) u71 71),(R u1 Z40 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z4703 u62 62) u126 126),Z7491,(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1938,(R Z5465 u103 103),Z1938,Z1938⟩,⟨(R u113 Z2617 113),(R (R Z5860 u62 62) u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z502,Z3708,(R Z6849 u68 68),Z502⟩,⟨Z1394,Z5177,Z7628,Z1394⟩,⟨Z2178,Z5566,Z2178,Z2178⟩,⟨Z2801,(R Z6094 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u80 Z756 80),Z4138,(R (R Z7012 u70 70) u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1492 93),Z5274,Z7834,(R u93 Z1492 93)⟩,⟨(R Z2292 u76 76),(R (R Z5678 u62 62) u126 126),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3011,Z6284,Z3011,Z3011⟩⟩,⟨⟨Z1005,(R Z4523 u103 103),(R Z7207 u104 104),Z1005⟩,⟨Z1750,Z5370,Z1750,Z1750⟩,⟨(R u49 Z2492 49),Z5757,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6576,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R Z6757 u68 68),(R u1 Z100 1)⟩,⟨(R u93 Z1299 93),Z5067,Z7525,(R u93 Z1299 93)⟩,⟨Z1990,Z5496,Z1990,Z1990⟩,⟨Z2654,(R Z5966 u68 68),Z2654,Z2654⟩⟩,⟨⟨Z531,Z3759,(R Z6869 u68 68),Z531⟩,⟨Z1414,(R Z5200 u103 103),Z7713,Z1414⟩,⟨Z2210,(R (R Z5586 u62 62) u126 126),Z2210,Z2210⟩,⟨(R Z2838 u103 103),(R Z6148 u71 71),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4199,(R Z7064 u71 71),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5299,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),(R (R Z5700 u62 62) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3034,Z6406,Z3034,Z3034⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4560 u103 103),(R Z7257 u104 104),(R u29 Z1044 29)⟩,⟨Z1791,Z5386,Z1791,Z1791⟩,⟨(R u113 Z2514 113),(R (R Z5786 u62 62) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3272 64),(R Z6614 u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3613,(R Z6795 u68 68),(R (R Z244 u70 70) u71 71)⟩,⟨Z1341,Z5096,Z7550,Z1341⟩,⟨Z2051,(R Z5524 u103 103),Z2051,Z2051⟩,⟨Z2679,(R Z6006 u68 68),Z2679,Z2679⟩⟩,⟨⟨(R u12 Z574 12),Z3813,(R Z6903 u70 70),(R u12 Z574 12)⟩,⟨(R u12 Z1432 12),Z5226,Z7760,(R u12 Z1432 12)⟩,⟨Z2239,(R Z5627 u103 103),Z2239,Z2239⟩,⟨(R u88 Z2879 88),(R Z6204 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z927,Z4288,(R Z7103 u71 71),Z927⟩,⟨(R u93 Z1581 93),Z5321,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),Z5721,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3055,Z6444,Z3055,Z3055⟩⟩,⟨⟨(R Z1146 u70 70),Z4611,Z7321,(R Z1146 u70 70)⟩,⟨Z1826,Z5404,Z1826,Z1826⟩,⟨(R u49 Z2531 49),(R Z5817 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3333,Z6660,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,(R (R Z6717 u68 68) u70 70),(R u65 Z26 65)⟩,⟨(R Z1200 u71 71),(R (R Z4667 u62 62) u126 126),(R Z7372 u104 104),(R Z1200 u71 71)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5448,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2589 49),(R (R Z5841 u62 62) u126 126),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3675,(R (R Z6831 u68 68) u104 104),(R u65 Z446 65)⟩,⟨Z1380,(R (R Z5155 u62 62) u126 126),(R Z7606 u104 104),Z1380⟩,⟨Z2156,Z5547,Z2156,Z2156⟩,⟨(R Z2781 u126 126),(R Z6068 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z693 u16 16),Z3866,(R Z6964 u70 70),(R Z693 u16 16)⟩,⟨(R u29 Z1476 29),Z5258,(R Z7805 u104 104),(R u29 Z1476 29)⟩,⟨Z2269,Z5657,Z2269,Z2269⟩,⟨Z2986,(R Z6263 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z985,Z4422,(R Z7156 u71 71),Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5354,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2420 109),Z5742,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3087,(R Z6538 u104 104),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R (R Z6742 u68 68) u71 71),(R u1 Z44 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R (R Z4715 u62 62) u126 126),Z7495,(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1956,Z5476,Z1956,Z1956⟩,⟨Z2640,(R (R Z5866 u62 62) u126 126),Z2640,Z2640⟩⟩,⟨⟨(R Z507 u76 76),Z3718,(R Z6853 u68 68),(R Z507 u76 76)⟩,⟨Z1401,(R (R Z5181 u62 62) u126 126),Z7691,Z1401⟩,⟨Z2183,Z5573,Z2183,Z2183⟩,⟨Z2809,(R Z6118 u71 71),Z2809,Z2809⟩⟩,⟨⟨(R u80 Z807 80),(R Z4159 u103 103),(R Z7023 u70 70),(R u80 Z807 80)⟩,⟨(R u93 Z1496 93),Z5280,Z7846,(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),(R Z5682 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3021,Z6358,Z3021,Z3021⟩⟩,⟨⟨(R Z1015 u24 24),Z4530,Z7221,(R Z1015 u24 24)⟩,⟨Z1756,(R Z5374 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2497 49),(R Z5763 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6582,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R Z6762 u68 68),(R u1 Z104 1)⟩,⟨Z1316,(R (R Z5071 u62 62) u126 126),Z7533,Z1316⟩,⟨Z2001,(R (R Z5501 u62 62) u126 126),Z2001,Z2001⟩,⟨Z2663,(R Z5978 u68 68),Z2663,Z2663⟩⟩,⟨⟨Z557,Z3765,(R Z6875 u68 68),Z557⟩,⟨(R u12 Z1419 12),Z5205,Z7723,(R u12 Z1419 12)⟩,⟨Z2215,Z5593,Z2215,Z2215⟩,⟨(R u64 Z2842 64),(R Z6160 u71 71),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z894,Z4219,(R Z7086 u71 71),Z894⟩,⟨Z1553,Z5303,Z1553,Z1553⟩,⟨(R u109 Z2324 109),(R (R Z5705 u62 62) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,Z6416,Z3042,Z3042⟩⟩,⟨⟨Z1091,Z4568,(R Z7270 u104 104),Z1091⟩,⟨(R Z1813 u103 103),(R Z5390 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),(R Z5792 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3282 64),(R Z6624 u104 104),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3617,(R Z6799 u68 68),(R Z268 u8 8)⟩,⟨Z1348,(R Z5107 u103 103),Z7557,Z1348⟩,⟨(R Z2055 u8 8),Z5529,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u113 Z2708 113),(R Z6014 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z581 12),Z3823,(R Z6918 u70 70),(R u12 Z581 12)⟩,⟨Z1443,Z5231,(R Z7771 u104 104),Z1443⟩,⟨Z2243,Z5633,Z2243,Z2243⟩,⟨(R u113 Z2921 113),Z6210,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z933,Z4326,(R Z7128 u71 71),Z933⟩,⟨(R u93 Z1592 93),Z5328,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),(R Z5726 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3059 64),Z6500,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1164,Z4620,Z7327,Z1164⟩,⟨Z1830,Z5409,Z1830,Z1830⟩,⟨(R u113 Z2551 113),(R Z5824 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,Z6674,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3456,(R (R (R Z6723 u68 68) u70 70) u104 104),(R u65 Z31 65)⟩,⟨(R u88 Z1231 88),Z4679,Z7378,(R u88 Z1231 88)⟩,⟨(R u45 Z1873 45),Z5455,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),(R (R Z5848 u62 62) u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3684,(R Z6835 u68 68),(R u12 Z460 12)⟩,⟨Z1384,(R Z5166 u103 103),Z7613,Z1384⟩,⟨Z2162,Z5554,Z2162,Z2162⟩,⟨(R Z2785 u126 126),(R Z6076 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 Z709 80),Z3881,(R Z6994 u70 70),(R u80 Z709 80)⟩,⟨(R u93 Z1484 93),Z5265,Z7818,(R u93 Z1484 93)⟩,⟨Z2274,(R (R Z5661 u62 62) u126 126),Z2274,Z2274⟩,⟨(R Z2994 u126 126),Z6268,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z991,(R (R Z4463 u62 62) u126 126),(R Z7168 u71 71),Z991⟩,⟨Z1712,Z5360,Z1712,Z1712⟩,⟨Z2435,Z5746,Z2435,Z2435⟩,⟨Z3094,Z6550,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R (R Z6746 u68 68) u71 71),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),(R (R Z4724 u62 62) u126 126),Z7513,(R u29 Z1255 29)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5484 u103 103),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2646,(R (R Z5871 u62 62) u126 126),Z2646,Z2646⟩⟩,⟨⟨(R Z511 u76 76),Z3724,(R (R Z6858 u68 68) u104 104),(R Z511 u76 76)⟩,⟨Z1406,(R (R Z5188 u62 62) u126 126),Z7699,Z1406⟩,⟨Z2187,Z5577,Z2187,Z2187⟩,⟨Z2818,(R Z6130 u71 71),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4176,(R (R Z7045 u71 71) u104 104),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1500,(R Z5287 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z5687,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3025,Z6368,Z3025,Z3025⟩⟩,⟨⟨(R u88 Z1020 88),Z4544,Z7241,(R u88 Z1020 88)⟩,⟨Z1762,Z5378,Z1762,Z1762⟩,⟨(R u113 Z2506 113),(R Z5767 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u128 128),Z6592,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3572,(R Z6769 u68 68),(R (R Z139 u68 68) u71 71)⟩,⟨Z1323,Z5079,(R Z7540 u104 104),Z1323⟩,⟨Z2033,(R (R Z5506 u62 62) u126 126),Z2033,Z2033⟩,⟨Z2669,(R Z5990 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R Z561 u76 76),Z3774,(R (R Z6887 u70 70) u71 71),(R Z561 u76 76)⟩,⟨(R u12 Z1423 12),Z5216,Z7734,(R u12 Z1423 12)⟩,⟨Z2224,Z5598,Z2224,Z2224⟩,⟨(R u64 Z2848 64),Z6178,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z906,Z4243,(R Z7090 u71 71),Z906⟩,⟨(R u29 Z1557 29),(R (R Z5308 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,(R Z5709 u103 103),Z2329,Z2329⟩,⟨Z3047,Z6424,Z3047,Z3047⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4583 u62 62) u126 126),Z7285,(R Z1116 u24 24)⟩,⟨Z1818,(R Z5394 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R (R Z5800 u62 62) u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 (R Z3286 u62 62) 64),Z6636,(R u64 (R Z3286 u62 62) 64),(R u64 (R Z3286 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R Z273 u8 8),Z3632,(R Z6803 u68 68),(R Z273 u8 8)⟩,⟨Z1354,Z5115,(R Z7580 u104 104),Z1354⟩,⟨(R u109 Z2110 109),Z5533,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2720 113),(R Z6022 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3843,(R Z6946 u70 70),(R (R u12 Z588 12) u16 16)⟩,⟨Z1454,Z5236,Z7778,Z1454⟩,⟨Z2247,(R (R Z5641 u62 62) u126 126),Z2247,Z2247⟩,⟨(R u113 Z2934 113),Z6218,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z942,(R (R Z4363 u62 62) u126 126),(R (R Z7137 u71 71) u104 104),Z942⟩,⟨Z1604,Z5334,Z1604,Z1604⟩,⟨(R u45 Z2384 45),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3064 64),Z6508,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z1168,(R Z4627 u103 103),Z7348,Z1168⟩,⟨Z1834,(R (R Z5413 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u113 Z2555 113),(R Z5828 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,Z6681,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z6692,(R u65 Z19 65)⟩,⟨(R Z1173 u24 24),(R Z4647 u103 103),(R Z7362 u104 104),(R Z1173 u24 24)⟩,⟨Z1842,Z5426,Z1842,Z1842⟩,⟨(R u49 Z2576 49),(R Z5834 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3641,(R Z6812 u68 68),(R Z323 u8 8)⟩,⟨Z1359,(R Z5140 u103 103),Z7590,Z1359⟩,⟨Z2133,Z5538,Z2133,Z2133⟩,⟨(R Z2756 u62 62),(R Z6036 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3850,(R Z6953 u70 70),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1464 u76 76),Z5249,(R Z7797 u104 104),(R Z1464 u76 76)⟩,⟨(R u12 Z2255 12),(R (R Z5648 u62 62) u126 126),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2968 u62 62),Z6250,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z960,Z4383,(R (R Z7145 u71 71) u104 104),Z960⟩,⟨(R u88 Z1643 88),Z5341,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2395 45),Z5735,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3070 64),Z6518,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z6734 u68 68) u71 71),(R u1 Z37 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4691,Z7392,(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1925,Z5460,Z1925,Z1925⟩,⟨(R u113 Z2614 113),Z5857,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z3694,(R Z6842 u68 68),Z478⟩,⟨Z1391,Z5172,Z7623,Z1391⟩,⟨Z2175,(R Z5562 u103 103),Z2175,Z2175⟩,⟨Z2795,(R Z6086 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R Z747 u16 16),Z3889,(R Z7005 u70 70),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),Z5271,Z7827,(R u93 Z1489 93)⟩,⟨Z2285,Z5674,Z2285,Z2285⟩,⟨Z3005,Z6278,Z3005,Z3005⟩⟩,⟨⟨Z999,(R (R Z4506 u62 62) u126 126),Z7202,Z999⟩,⟨Z1735,Z5367,Z1735,Z1735⟩,⟨(R u80 Z2474 80),Z5751,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3102,Z6564,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,(R Z6754 u68 68),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),(R (R Z4732 u62 62) u126 126),Z7522,(R u93 Z1287 93)⟩,⟨Z1983,Z5490,Z1983,Z1983⟩,⟨Z2651,(R (R Z5960 u68 68) u71 71),Z2651,Z2651⟩⟩,⟨⟨(R u12 Z518 12),Z3741,(R Z6864 u68 68),(R u12 Z518 12)⟩,⟨Z1411,Z5196,(R Z7706 u104 104),Z1411⟩,⟨Z2199,Z5583,Z2199,Z2199⟩,⟨Z2835,(R (R Z6140 u71 71) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4188,(R (R Z7060 u71 71) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5294,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R (R Z5696 u62 62) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3031,Z6382,Z3031,Z3031⟩⟩,⟨⟨Z1030,Z4555,Z7248,Z1030⟩,⟨Z1787,Z5383,Z1787,Z1787⟩,⟨(R u113 Z2511 113),(R (R Z5781 u62 62) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3269 64),(R Z6610 u104 104),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨Z194,Z3593,(R Z6774 u68 68),Z194⟩,⟨Z1333,Z5085,Z7546,Z1333⟩,⟨Z2042,Z5521,Z2042,Z2042⟩,⟨Z2676,(R (R Z6000 u68 68) u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u12 Z568 12),Z3799,(R (R Z6895 u70 70) u71 71),(R u12 Z568 12)⟩,⟨(R u12 Z1429 12),Z5223,Z7749,(R u12 Z1429 12)⟩,⟨Z2236,(R (R Z5615 u62 62) u126 126),Z2236,Z2236⟩,⟨Z2867,Z6198,Z2867,Z2867⟩⟩,⟨⟨Z924,Z4251,(R Z7100 u71 71),Z924⟩,⟨(R u29 Z1568 29),Z5316,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2336 45),Z5718,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3052,Z6434,Z3052,Z3052⟩⟩,⟨⟨(R u88 Z1132 88),Z4595,Z7314,(R u88 Z1132 88)⟩,⟨Z1823,Z5400,Z1823,Z1823⟩,⟨(R u49 Z2528 49),(R (R Z5814 u62 62) u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3323,Z6654,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R (R (R Z6713 u68 68) u70 70) u71 71),(R u65 Z23 65)⟩,⟨(R u88 Z1181 88),Z4660,Z7366,(R u88 Z1181 88)⟩,⟨Z1858,Z5438,Z1858,Z1858⟩,⟨(R u49 Z2586 49),Z5838,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z429,Z3649,(R Z6816 u68 68),Z429⟩,⟨Z1369,Z5144,Z7599,Z1369⟩,⟨Z2150,(R Z5543 u103 103),Z2150,Z2150⟩,⟨Z2772,(R Z6060 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3856,(R Z6961 u70 70),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z5255,(R Z7801 u104 104),(R u29 Z1470 29)⟩,⟨(R u12 Z2260 12),Z5654,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2975,Z6256,Z2975,Z2975⟩⟩,⟨⟨Z979,(R (R Z4414 u62 62) u126 126),(R Z7152 u71 71),Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5349,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),Z5739,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3081,Z6528,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R (R Z6739 u68 68) u71 71),(R u1 Z41 1)⟩,⟨(R u88 Z1242 88),(R (R Z4704 u62 62) u126 126),Z7492,(R u88 Z1242 88)⟩,⟨Z1940,Z5468,Z1940,Z1940⟩,⟨Z2626,(R (R Z5862 u62 62) u126 126),Z2626,Z2626⟩⟩,⟨⟨Z504,Z3710,(R Z6850 u68 68),Z504⟩,⟨Z1395,Z5178,Z7688,Z1395⟩,⟨Z2179,Z5567,Z2179,Z2179⟩,⟨Z2803,(R Z6102 u71 71),Z2803,Z2803⟩⟩,⟨⟨(R u80 Z757 80),Z4148,(R Z7016 u70 70),(R u80 Z757 80)⟩,⟨(R u93 Z1493 93),(R (R Z5275 u62 62) u126 126),Z7835,(R u93 Z1493 93)⟩,⟨(R Z2293 u76 76),Z5679,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3015,Z6286,Z3015,Z3015⟩⟩,⟨⟨Z1009,(R Z4524 u103 103),Z7208,Z1009⟩,⟨Z1751,(R (R Z5371 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u49 Z2493 49),(R (R Z5759 u62 62) u126 126),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6578,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3538,(R Z6758 u68 68),(R u1 Z101 1)⟩,⟨Z1304,Z5068,Z7526,Z1304⟩,⟨Z1996,(R (R Z5497 u62 62) u126 126),Z1996,Z1996⟩,⟨Z2659,(R Z5968 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z551,Z3762,(R Z6870 u68 68),Z551⟩,⟨Z1415,Z5202,Z7714,Z1415⟩,⟨Z2211,Z5587,Z2211,Z2211⟩,⟨(R Z2839 u103 103),(R Z6150 u71 71),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4210,(R Z7066 u71 71),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5300,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),Z5702,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,Z6408,Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1070 93),Z4563,(R Z7265 u104 104),(R u93 Z1070 93)⟩,⟨Z1799,Z5387,Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z5787,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3273 64),(R Z6616 u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨Z255,Z3614,(R Z6796 u68 68),Z255⟩,⟨Z1344,Z5098,Z7552,Z1344⟩,⟨(R Z2052 u8 8),Z5525,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2680,(R Z6008 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u12 Z575 12),Z3816,(R Z6904 u70 70),(R u12 Z575 12)⟩,⟨(R u12 Z1433 12),(R Z5227 u103 103),Z7761,(R u12 Z1433 12)⟩,⟨Z2240,(R (R (R Z5630 u62 62) u103 103) u126 126),Z2240,Z2240⟩,⟨(R (R Z2887 u104 104) u128 128),Z6206,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z930,(R (R Z4306 u62 62) u126 126),(R Z7105 u71 71),Z930⟩,⟨(R u93 Z1583 93),Z5322,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2359 109),Z5722,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3056,Z6494,Z3056,Z3056⟩⟩,⟨⟨Z1148,(R (R Z4614 u62 62) u126 126),Z7323,Z1148⟩,⟨Z1827,Z5405,Z1827,Z1827⟩,⟨(R u49 Z2532 49),(R Z5819 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3335,Z6664,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,(R (R Z6718 u68 68) u70 70),(R u65 Z27 65)⟩,⟨(R u88 Z1228 88),(R (R Z4668 u62 62) u126 126),(R Z7373 u104 104),(R u88 Z1228 88)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5451,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2590 49),Z5842,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3679,(R Z6832 u68 68),(R u65 Z447 65)⟩,⟨Z1381,(R Z5157 u103 103),(R Z7607 u104 104),Z1381⟩,⟨Z2158,(R (R Z5549 u62 62) u126 126),Z2158,Z2158⟩,⟨(R Z2782 u126 126),(R (R Z6070 u70 70) u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z694 u16 16),Z3868,(R Z6965 u70 70),(R Z694 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5260 u103 103),(R Z7806 u104 104),(R u29 Z1477 29)⟩,⟨Z2270,Z5658,Z2270,Z2270⟩,⟨Z2987,(R Z6264 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z986,Z4426,(R Z7159 u71 71),Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5357,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2421 109),Z5743,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3088,(R Z6540 u104 104),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R (R Z6743 u68 68) u71 71),(R u1 Z45 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z4716 u62 62) u126 126),Z7496,(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1967,(R (R Z5479 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2642,(R (R Z5868 u62 62) u126 126),Z2642,Z2642⟩⟩,⟨⟨(R Z508 u76 76),Z3719,(R Z6854 u68 68),(R Z508 u76 76)⟩,⟨Z1402,Z5183,Z7692,Z1402⟩,⟨Z2184,Z5574,Z2184,Z2184⟩,⟨Z2810,(R Z6120 u71 71),Z2810,Z2810⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4160 u103 103),(R Z7029 u70 70),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1497 93),Z5281,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),(R Z5683 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3022,Z6359,Z3022,Z3022⟩⟩,⟨⟨(R u88 Z1016 88),Z4531,Z7238,(R u88 Z1016 88)⟩,⟨Z1759,Z5375,Z1759,Z1759⟩,⟨(R u49 Z2500 49),(R Z5764 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3211,Z6584,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,(R Z6765 u68 68),(R u65 Z128 65)⟩,⟨Z1318,Z5074,Z7534,Z1318⟩,⟨Z2003,Z5503,Z2003,Z2003⟩,⟨Z2665,(R Z5980 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z558,Z3767,(R Z6876 u68 68),Z558⟩,⟨Z1420,(R (R Z5206 u62 62) u126 126),Z7725,Z1420⟩,⟨Z2217,Z5594,Z2217,Z2217⟩,⟨Z2843,(R Z6162 u71 71),Z2843,Z2843⟩⟩,⟨⟨Z895,(R Z4223 u103 103),(R (R Z7087 u71 71) u104 104),Z895⟩,⟨(R u29 Z1554 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z5706,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,(R Z6418 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z1095,Z4575,Z7273,Z1095⟩,⟨(R Z1814 u103 103),(R Z5391 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3283 64),Z6630,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3618,(R Z6800 u68 68),(R Z269 u8 8)⟩,⟨Z1349,Z5109,Z7558,Z1349⟩,⟨(R Z2056 u8 8),(R (R Z5530 u62 62) u126 126),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2713 113),(R Z6016 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z585 12),Z3824,(R Z6925 u70 70),(R u12 Z585 12)⟩,⟨Z1446,(R (R Z5233 u62 62) u126 126),(R Z7774 u104 104),Z1446⟩,⟨Z2244,(R (R Z5636 u62 62) u126 126),Z2244,Z2244⟩,⟨(R u113 Z2927 113),Z6212,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z934,Z4336,(R (R Z7129 u71 71) u104 104),Z934⟩,⟨(R u93 Z1593 93),Z5329,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2381 u126 126),(R Z5727 u103 103),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3060,(R Z6502 u104 104),Z3060,Z3060⟩⟩,⟨⟨Z1165,(R Z4623 u103 103),Z7344,Z1165⟩,⟨Z1831,(R (R Z5410 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u113 Z2552 113),(R Z5825 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,Z6676,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z6724 u68 68) u70 70),(R u65 Z32 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4683,Z7379,(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u109 Z1905 109),(R Z5456 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z5849,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z466,Z3688,(R Z6836 u68 68),Z466⟩,⟨Z1385,(R Z5168 u103 103),Z7614,Z1385⟩,⟨Z2164,(R (R Z5557 u62 62) u126 126),Z2164,Z2164⟩,⟨(R Z2786 u126 126),(R Z6078 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z722 u70 70),Z3884,(R Z6995 u70 70),(R Z722 u70 70)⟩,⟨(R u93 Z1485 93),(R (R Z5266 u62 62) u126 126),Z7819,(R u93 Z1485 93)⟩,⟨Z2276,Z5662,Z2276,Z2276⟩,⟨Z2996,Z6270,Z2996,Z2996⟩⟩,⟨⟨Z992,Z4470,Z7177,Z992⟩,⟨Z1723,(R (R Z5361 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u64 Z2449 64),Z5747,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3098,Z6552,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3505,(R Z6748 u68 68),(R (R Z87 u68 68) u70 70)⟩,⟨(R u29 Z1260 29),Z4726,(R Z7514 u104 104),(R u29 Z1260 29)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5485 u103 103),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2647,(R (R Z5872 u62 62) u126 126),Z2647,Z2647⟩⟩,⟨⟨Z512,Z3733,(R (R Z6859 u68 68) u104 104),Z512⟩,⟨Z1407,Z5189,Z7700,Z1407⟩,⟨Z2188,(R (R Z5579 u62 62) u126 126),Z2188,Z2188⟩,⟨Z2822,(R Z6132 u71 71),Z2822,Z2822⟩⟩,⟨⟨(R u80 Z819 80),Z4179,(R Z7047 u71 71),(R u80 Z819 80)⟩,⟨(R u29 Z1501 29),(R Z5288 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R (R Z5691 u62 62) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3026,(R Z6370 u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u88 Z1022 88),(R (R Z4546 u62 62) u126 126),Z7242,(R u88 Z1022 88)⟩,⟨Z1763,Z5379,Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z5768,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3259 u128 128),Z6596,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3575,(R Z6770 u68 68),(R u12 Z149 12)⟩,⟨Z1327,(R Z5080 u103 103),(R Z7541 u104 104),Z1327⟩,⟨Z2035,Z5507,Z2035,Z2035⟩,⟨Z2671,(R Z5992 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R Z562 u76 76),Z3793,(R (R Z6888 u70 70) u71 71),(R Z562 u76 76)⟩,⟨Z1424,Z5217,Z7735,Z1424⟩,⟨Z2225,(R Z5600 u103 103),Z2225,Z2225⟩,⟨(R u64 Z2851 64),Z6182,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z907,(R (R Z4246 u62 62) u126 126),(R Z7091 u71 71),Z907⟩,⟨(R u29 Z1564 29),Z5309,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z5712,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3048,Z6426,Z3048,Z3048⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4584 u62 62) u126 126),Z7288,(R Z1117 u24 24)⟩,⟨Z1819,(R (R (R Z5395 u62 62) u103 103) u126 126),Z1819,Z1819⟩,⟨(R u49 Z2524 49),(R (R Z5805 u62 62) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z6638,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z314,Z3633,(R Z6807 u68 68),Z314⟩,⟨Z1355,Z5121,Z7581,Z1355⟩,⟨(R u109 Z2115 109),(R Z5534 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2731,(R Z6024 u68 68),Z2731,Z2731⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3845,(R Z6948 u70 70),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1460 u76 76),Z5241,Z7782,(R Z1460 u76 76)⟩,⟨(R u12 Z2249 12),Z5642,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,Z6220,Z2942,Z2942⟩⟩,⟨⟨Z943,(R (R Z4364 u62 62) u126 126),(R Z7138 u71 71),Z943⟩,⟨Z1606,Z5335,Z1606,Z1606⟩,⟨(R u45 Z2385 45),(R Z5731 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3065 64),Z6510,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4636 u103 103),Z7349,(R Z1169 u24 24)⟩,⟨Z1835,(R (R Z5415 u62 62) u126 126),Z1835,Z1835⟩,⟨(R u113 Z2556 113),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,Z6682,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37147 ok37147)
