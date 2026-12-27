import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s35847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975031351) (lf 9298167931624653324364) (lf 57349)) (node (lf 29140078338053) (lf 3309923) (lf 1044943972181000240) (lf 29140078338053)) (node (lf 1630403) (lf 864790088998453300) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 117661166649416) (lf 14832738461) (lf 14832738461))) (node (node (lf 11208351879) (lf 68727329366109) (lf 8560117987306438590472) (lf 11208351879)) (node (lf 128104447385737) (lf 810737552788455440) (lf 9076897092324469669996) (lf 128104447385737)) (node (lf 15638012041) (lf 1008918479804039244) (lf 15638012041) (lf 15638012041)) (node (lf 7852630117) (lf 7822338307344378200092) (lf 7852630117) (lf 7852630117))) (node (node (lf 81604190059559036492267526) (lf 3326217) (lf 6125057700878335901710) (lf 81604190059559036492267526)) (node (lf 35737416572945) (lf 14228676692) (lf 35737416572945) (lf 35737416572945)) (node (lf 16174882961) (lf 7084261372214724771856) (lf 16174882961) (lf 16174882961)) (node (lf 1925227) (lf 8855355982071061905448) (lf 1925227) (lf 1925227))) (node (node (lf 10256632915856606773254) (lf 3359031) (lf 972867685371478052) (lf 10256632915856606773254)) (node (lf 66524816023605) (lf 954849988058832926) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 112161460944936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856913457) (lf 8855446057362144362542) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597573) (lf 9372063017957968363734) (lf 91262686642203) (lf 1597573)) (node (lf 8412490009117514285188) (lf 3375473) (lf 140753998102576) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 1144013272338382900) (lf 125908377182341) (lf 125908377182341)) (node (lf 2089183) (lf 136353669906516) (lf 2089183) (lf 2089183))) (node (node (lf 110512261111941) (lf 1153061708850118878) (lf 8560262102494514708488) (lf 110512261111941)) (node (lf 59926403964941) (lf 1080971122617221136) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 1144030866671910996) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 7084306415907579953182) (lf 15369543845) (lf 15369543845))) (node (node (lf 6420178585566483398790) (lf 3277079) (lf 1153030365788028942) (lf 6420178585566483398790)) (node (lf 64324987412501) (lf 16912449571) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 9297942718657935556624) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727060930637) (lf 7379508371979579588652) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 221203) (lf 3440961) (lf 7969885242734605287460) (lf 221203)) (node (lf 136902151184553) (lf 963862690173468712) (lf 136902151184553) (lf 136902151184553)) (node (lf 12691900403601495457864) (lf 123156845821996) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1990771) (lf 7822320306140008218676) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1409392645) (lf 13872496543863466164312) (lf 1153002877594271752) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 3424633) (lf 8560181070686570725444) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 1144014371850010678) (lf 14430036103) (lf 14430036103)) (node (lf 17248821465) (lf 139654620758136) (lf 17248821465) (lf 17248821465))) (node (node (lf 24740152582155) (lf 141304224751841) (lf 1153002877862707212) (lf 24740152582155)) (node (lf 61026184060967) (lf 13087522846) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663175) (lf 1144037461594194016) (lf 1663175) (lf 1663175)) (node (lf 16577847527) (lf 9372080983420424912926) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187977) (lf 3227941) (lf 140747420860436) (lf 1187977)) (node (lf 31339772796967) (lf 878307490923020316) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 98966515908636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298240007368016167116) (lf 8265060173910305767468) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 52228882882575) (lf 3457353) (lf 140748628820006) (lf 52228882882575)) (node (lf 1482909) (lf 954870334929666092) (lf 1482909) (lf 1482909)) (node (lf 778323) (lf 139649654702126) (lf 778323) (lf 778323)) (node (lf 68727329169461) (lf 9371954894725486215220) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1105927) (lf 136905641107641) (lf 7969741112153366380552) (lf 1105927)) (node (lf 57727649128485) (lf 3506559) (lf 8560262136579375169606) (lf 57727649128485)) (node (lf 128106595147973) (lf 1144021520621748288) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876131) (lf 8264916049926136627228) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 3285391) (lf 140746883989516) (lf 95117487743109)) (node (lf 26941189365801) (lf 12215148598) (lf 26941189365801) (lf 26941189365801)) (node (lf 1974477) (lf 92368640737296) (lf 1974477) (lf 1974477)) (node (lf 136905372803303) (lf 9297969753449839362088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117108525670547) (lf 3391789) (lf 7969876227838769135638) (lf 117108525670547)) (node (lf 101717107859607) (lf 1135014318951071772) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 100066161770526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13503584176538450182190) (lf 7084369475098456277038) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 105563720745104) (lf 3359067) (lf 1153055656166457382) (lf 105563720745104)) (node (lf 1581121) (lf 864786790463569966) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 123157516910646) (lf 8389402717) (lf 8389402717)) (node (lf 136905641074869) (lf 8855355995265201438784) (lf 136905641074869) (lf 136905641074869))))) (node (node (node (node (lf 155655) (lf 140204444672243) (lf 9150666047623862812768) (lf 155655)) (node (lf 88255274414894044227608610) (lf 3211625) (lf 1044953867785797680) (lf 88255274414894044227608610)) (node (lf 46734143692805) (lf 918833285130903604) (lf 46734143692805) (lf 46734143692805)) (node (lf 6510338135) (lf 138551887888456) (lf 6510338135) (lf 6510338135))) (node (node (lf 13356032135) (lf 1711436586065690716) (lf 7305793433487435923464) (lf 13356032135)) (node (lf 1044928033423917192) (lf 864770297789153296) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7181279307) (lf 1135019269370642508) (lf 7181279307) (lf 7181279307)) (node (lf 7852564517) (lf 9371864809538799108124) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448981879765196806) (lf 3162383) (lf 1153012773601722382) (lf 9961448981879765196806)) (node (lf 91882494582086001678942224) (lf 14362894422) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 8264898028930557345808) (lf 5839167571) (lf 5839167571)) (node (lf 7449960491) (lf 9298167911833444024360) (lf 7449960491) (lf 7449960491))) (node (node (lf 100615985488019) (lf 3211577) (lf 140748494602276) (lf 100615985488019)) (node (lf 11511308769138242404404) (lf 1080971123556745246) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1777753) (lf 131952670539816) (lf 1777753) (lf 1777753)) (node (lf 1657386792527921200) (lf 9372026949020989390894) (lf 1657386792527921200) (lf 1657386792527921200)))) (node (node (node (lf 1597575) (lf 9372058511608756486326) (lf 140750642700356) (lf 1597575)) (node (lf 30239724199943) (lf 3424627) (lf 1153029269094957112) (lf 30239724199943)) (node (lf 8412670170696942895236) (lf 918834390481076278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 131955757547606) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454313395251101828) (lf 140204243271902) (lf 9076770936559321677832) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 1134996725959720976) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153036) (lf 1080981571400237142) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7047274567) (lf 7084324430306089467934) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854089) (lf 3391773) (lf 1153055654555844622) (lf 26939175854089)) (node (lf 64324987297813) (lf 17046986878) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 7822284257551779889168) (lf 119311307530437) (lf 119311307530437)) (node (lf 68726792429613) (lf 9297969755648862617644) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1279072873654468628) (lf 3547567) (lf 1153040262869221412) (lf 1279072873654468628)) (node (lf 1116998273120764072) (lf 878297596391964716) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 136904298930391) (lf 139649520484396) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577896691) (lf 9371846808334429126708) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630683653) (lf 136905775554793) (lf 738665108900970504) (lf 4630683653)) (node (lf 26940786663461) (lf 3219847) (lf 1153030369411907652) (lf 26940786663461)) (node (lf 57729259987013) (lf 918841539252813888) (lf 57729259987013) (lf 57729259987013)) (node (lf 942181) (lf 8264852999531353325596) (lf 942181) (lf 942181))) (node (node (lf 42333143965709) (lf 141303956250849) (lf 6789140486433576091660) (lf 42333143965709)) (node (lf 34637770711055) (lf 13087604776) (lf 34637770711055) (lf 34637770711055)) (node (lf 1958087) (lf 1135039060579942512) (lf 1958087) (lf 1958087)) (node (lf 16577781927) (lf 7379472340983537303592) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422740499) (lf 3162407) (lf 7969885233938512265236) (lf 3422740499)) (node (lf 31339772698647) (lf 918841536836894748) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 112160655638556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298226494919463764140) (lf 9371900847131911159852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546511) (lf 3375437) (lf 1153022670817132582) (lf 10671546511)) (node (lf 2072733) (lf 1008913530458210348) (lf 2072733) (lf 2072733)) (node (lf 679963) (lf 112162266251316) (lf 679963) (lf 679963)) (node (lf 112434528969722038816768052) (lf 8855392018564662329398) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4764803079) (lf 136904835801273) (lf 1153012773199069192) (lf 4764803079)) (node (lf 31339370061833) (lf 117660831105059) (lf 1153040265150922822) (lf 31339370061833)) (node (lf 13490512009) (lf 963880284506996808) (lf 13490512009) (lf 13490512009)) (node (lf 1892515) (lf 8264925057125391384604) (lf 1892515) (lf 1892515))) (node (node (lf 6346382602072256233604) (lf 3350935) (lf 8707745985290935238668) (lf 6346382602072256233604)) (node (lf 35737416622121) (lf 12886237248) (lf 35737416622121) (lf 35737416622121)) (node (lf 1646737) (lf 100065222246416) (lf 1646737) (lf 1646737)) (node (lf 136904835899561) (lf 9150404808059149271080) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 810733704834072708) (lf 3359023) (lf 9076861016248450646038) (lf 810733704834072708)) (node (lf 101167352037526) (lf 756694358199435294) (lf 101167352037526) (lf 101167352037526)) (node (lf 122610110881943) (lf 116558836432926) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203907735727) (lf 7822284274044454305838) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 123158188490896) (lf 3318163) (lf 1044936275599491120) (lf 123158188490896)) (node (lf 175926223028280) (lf 954870335063883822) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820701) (lf 139650191573046) (lf 6241820701) (lf 6241820701)) (node (lf 9298276040563618513108) (lf 8855401031261475225664) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 286731) (lf 140204444672215) (lf 9372081028500401651824) (lf 286731)) (node (lf 99517413531813) (lf 3244397) (lf 140751984590896) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 963869287243235380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054815) (lf 123158993305676) (lf 6376054815) (lf 6376054815))) (node (node (lf 40134926016521) (lf 2089087) (lf 9002893888271801679880) (lf 40134926016521)) (node (lf 3020251147) (lf 954870333050617872) (lf 3020251147) (lf 3020251147)) (node (lf 15772262603) (lf 963886881576763476) (lf 15772262603) (lf 15772262603)) (node (lf 16443580645) (lf 8265105201110486532124) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745239183) (lf 3408145) (lf 972855590743572494) (lf 11745239183)) (node (lf 7717969971) (lf 15033983072) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 7527046280379342618640) (lf 16309215443) (lf 16309215443)) (node (lf 130857723322570) (lf 7084333445201925619756) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 118209782210711) (lf 3391803) (lf 8560118002699601379364) (lf 118209782210711)) (node (lf 106115288719541) (lf 1135014319085289502) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 95669054717996) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419363561) (lf 8264961099116549947444) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1335443) (lf 66528440393785) (lf 7231754255613330292744) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 3309941) (lf 8707836081472738623544) (lf 88859811084653856798556166)) (node (lf 47833655336967) (lf 954870335600754742) (lf 47833655336967) (lf 47833655336967)) (node (lf 193520556818520) (lf 131956428636256) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1138699) (lf 141304359002305) (lf 1153052355618258952) (lf 1138699)) (node (lf 11068532857727317475340) (lf 1143993478645571600) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832738501) (lf 1135024766928781398) (lf 14832738501) (lf 14832738501)) (node (lf 7449927719) (lf 8264952079822667284510) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724190736521) (lf 3522845) (lf 747678905225494548) (lf 79724190736521)) (node (lf 12416622741) (lf 878288799225069596) (lf 12416622741) (lf 12416622741)) (node (lf 121510599237829) (lf 9298077826646756917264) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507057873069) (lf 7379562415175108132908) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14832345237) (lf 3293509) (lf 1153052357497307172) (lf 14832345237)) (node (lf 1007679) (lf 878301994438541356) (lf 1007679) (lf 1007679)) (node (lf 1008925627905638600) (lf 109962840309806) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 66528306159669) (lf 8265096207105371308084) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 11074084997) (lf 141303956299961) (lf 7969732104954111623176) (lf 11074084997)) (node (lf 31339370061863) (lf 3441021) (lf 9002983993249698086980) (lf 31339370061863)) (node (lf 57729259986953) (lf 1008911876090257472) (lf 57729259986953) (lf 57729259986953)) (node (lf 843843) (lf 7084306414808068325404) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 9482770504547611443392) (lf 747674507178983436) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 11678277678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1958031) (lf 1135043458626453624) (lf 1958031) (lf 1958031)) (node (lf 66528037642341) (lf 8855211866882985787432) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 3309863) (lf 1153051256911921172) (lf 14161191059)) (node (lf 65424633258007) (lf 963859940924637212) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254343) (lf 131951865233436) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856929839) (lf 9298167914032467279916) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 15100797085) (lf 3539277) (lf 7969885243834116915238) (lf 15100797085)) (node (lf 4362592287) (lf 1116999921515298860) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 131953475846196) (lf 1810635) (lf 1810635)) (node (lf 136905641320629) (lf 9371954895824997842998) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 2617434119) (lf 9187586568371679461560) (lf 972852292208689160) (lf 2617434119)) (node (lf 101716168335525) (lf 702640711203520528) (lf 1153055658313941062) (lf 101716168335525)) (node (lf 14564270277) (lf 954875282128011340) (lf 14564270277) (lf 14564270277)) (node (lf 1990851) (lf 8264952078723155656732) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 9076861010750892507148) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 13422362691) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101173961) (lf 116557896908816) (lf 15101173961) (lf 15101173961)) (node (lf 132506789159081) (lf 9298023796645367906344) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7822230220957683957892) (lf 3506479) (lf 747687701318516772) (lf 7822230220957683957892)) (node (lf 135252212498582) (lf 810737553727979550) (lf 135252212498582) (lf 135252212498582)) (node (lf 118211661586583) (lf 136350046027806) (lf 118211661586583) (lf 118211661586583)) (node (lf 16040943791) (lf 9298023799943902789678) (lf 16040943791) (lf 16040943791))) (node (node (lf 352291) (lf 3473761) (lf 140749836845104) (lf 352291)) (node (lf 2105537) (lf 1080959575597277230) (lf 2105537) (lf 2105537)) (node (lf 15101305045) (lf 117660629778496) (lf 15101305045) (lf 15101305045)) (node (lf 2023543) (lf 9372081002112122585152) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1106053) (lf 136905775308983) (lf 140746616168456) (lf 1106053)) (node (lf 125905692565637) (lf 3244399) (lf 1108015258624950320) (lf 125905692565637)) (node (lf 125907571875973) (lf 1008913530995081268) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114603743) (lf 139651667968076) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740205152082650513412) (lf 14093884496544365527102) (lf 8560181037701221892104) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 1008895936393117712) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1117009266760155220) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 9371954881531346681884) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 3195157) (lf 1107963581577953294) (lf 96217938911367)) (node (lf 31339638579221) (lf 16107724912) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 6715398548333900709904) (lf 64327135158293) (lf 64327135158293)) (node (lf 68726792478797) (lf 9150368781461153497132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 963870385950048390) (lf 3522875) (lf 7305793448880598712356) (lf 963870385950048390)) (node (lf 136902151184567) (lf 878296496611885096) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 109962706092076) (lf 66526963769429) (lf 66526963769429)) (node (lf 16175177961) (lf 7822284277342989189172) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 872488965) (lf 66528306077785) (lf 7231763262812585050120) (lf 872488965)) (node (lf 127005338443943) (lf 3252619) (lf 1153051259327840312) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 1080963973643788342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305049) (lf 136355548954736) (lf 15101305049) (lf 15101305049))) (node (node (lf 9597722763) (lf 141304358904033) (lf 1152999579327774732) (lf 9597722763)) (node (lf 26941189349415) (lf 13087506460) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480269) (lf 1080987066810892384) (lf 15906480269) (lf 15906480269)) (node (lf 16040927463) (lf 8855446048566051340318) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187983) (lf 3473695) (lf 972858889278455828) (lf 1187983)) (node (lf 134702591025301) (lf 783715955829489692) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 86871887822876) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104396091597) (lf 8855301941074556616748) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537312397) (lf 3227975) (lf 891803990382477350) (lf 10537312397)) (node (lf 1581229) (lf 918828892922937388) (lf 1581229) (lf 1581229)) (node (lf 778333) (lf 123156980039726) (lf 778333) (lf 778333)) (node (lf 66528306044981) (lf 9298122882434240004148) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 13221601413) (lf 141303956283609) (lf 747672308155727880) (lf 13221601413)) (node (lf 57728185999399) (lf 3359103) (lf 9076861041537218084932) (lf 57728185999399)) (node (lf 57730333745161) (lf 1080971125838446656) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892581) (lf 6420241642551826022428) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136196747268) (lf 3195139) (lf 972854491231944716) (lf 81000834017453136196747268)) (node (lf 15973343398) (lf 12080930868) (lf 15973343398) (lf 15973343398)) (node (lf 16040648847) (lf 1144052852273938499) (lf 16040648847) (lf 16040648847)) (node (lf 108807751488355205487820840) (lf 7379508369780556333096) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 29139004465157) (lf 3244331) (lf 891795194289455126) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 1080971123422527516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907527) (lf 92369580261406) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826438291503) (lf 9298276000423524368428) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12953297041) (lf 3359063) (lf 1153049059096592422) (lf 12953297041)) (node (lf 8523341879) (lf 1144021519279570988) (lf 8523341879) (lf 8523341879)) (node (lf 122060556353738) (lf 105565330604086) (lf 122060556353738) (lf 122060556353738)) (node (lf 139104933028053) (lf 8855337980866691924032) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 10134560903) (lf 1040507) (lf 140746615554056) (lf 10134560903)) (node (lf 128105521160359) (lf 774698305241579536) (lf 1153052360986968152) (lf 128105521160359)) (node (lf 119310502109321) (lf 963882476215304259) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315726437) (lf 7822284264148849655836) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 3211529) (lf 1153002877996924942) (lf 17043571204103)) (node (lf 62125695672361) (lf 13690830915) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101173905) (lf 136349106503696) (lf 15101173905) (lf 15101173905)) (node (lf 8855486620552901755048) (lf 7896107275837910876200) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 47830836371475) (lf 3195187) (lf 8781397866791225835556) (lf 47830836371475)) (node (lf 66524279136309) (lf 878307491057238046) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 95668786282536) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114718383) (lf 9298113871936450363438) (lf 17114718383) (lf 17114718383))) (node (node (lf 1351717) (lf 3162467) (lf 1062957271447273520) (lf 1351717)) (node (lf 581699) (lf 1135014320159031342) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 138551351017536) (lf 14832804045) (lf 14832804045)) (node (lf 69826975260759) (lf 8855392030659290234956) (lf 69826975260759) (lf 69826975260759)))))) (node (node (node (node (node (lf 90117) (lf 113039213253971786519593046) (lf 8855446078252865290324) (lf 90117)) (node (lf 55528894341157) (lf 3342691) (lf 1062958370958917680) (lf 55528894341157)) (node (lf 1663171) (lf 878307492533633076) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 123158724870216) (lf 16980353181) (lf 16980353181))) (node (node (lf 13355835527) (lf 14020088513050675347548) (lf 8707691939896383438856) (lf 13355835527)) (node (lf 128105521160329) (lf 810727102260609040) (lf 1153055660864077932) (lf 128105521160329)) (node (lf 128107668906121) (lf 1080976073842098252) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693637) (lf 7896125283639350624284) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961376916589078724614) (lf 3178765) (lf 738668407435853838) (lf 9961376916589078724614)) (node (lf 62126769446953) (lf 14362001443) (lf 62126769446953) (lf 62126769446953)) (node (lf 16175079569) (lf 6346436645261274316816) (lf 16175079569) (lf 16175079569)) (node (lf 7449976939) (lf 8855392010868080934952) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256777044239291965458) (lf 3408183) (lf 1044925280483147812) (lf 10256777044239291965458)) (node (lf 66524279119913) (lf 963857187447791646) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076770979996205891734) (lf 116559507521576) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1657386792662171752) (lf 9150593962542034059310) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 1138823) (lf 9372063017957968363702) (lf 17180262427) (lf 1138823)) (node (lf 8412526037914533249156) (lf 3408241) (lf 7305793459875714990136) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 1144021519816441908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 138552693194836) (lf 1826975) (lf 1826975))) (node (node (lf 110512261177481) (lf 140754603131118) (lf 8707836055084459556872) (lf 110512261177481)) (node (lf 26941055082509) (lf 1116982327450206224) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153092) (lf 1008923970718318659) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9003074085041038983332) (lf 9297915704756752678942) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187857) (lf 3293463) (lf 1153040261392826382) (lf 1187857)) (node (lf 31339638464533) (lf 16912769148) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9371729694952907980816) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727060930605) (lf 7527082324569524437036) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 221195) (lf 3473729) (lf 9002902910864219226148) (lf 221195)) (node (lf 864792845495992488) (lf 1008913530189774888) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509781) (lf 131952938975276) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913395) (lf 7896107282434980642868) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2483134469) (lf 13872496543863466033208) (lf 7231799291609604079624) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 3449251) (lf 8707755023276515573828) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 1144021519950659638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105569) (lf 139654889193596) (lf 2105569) (lf 2105569))) (node (node (lf 42333143932939) (lf 141304224751809) (lf 1153003977374351372) (lf 42333143932939)) (node (lf 61026184060943) (lf 11274616867) (lf 61026184060943) (lf 61026184060943)) (node (lf 1958091) (lf 1144037463741677664) (lf 1958091) (lf 1958091)) (node (lf 16040911047) (lf 6420241649148895789096) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3260709) (lf 1153022669609173012) (lf 1204243)) (node (lf 31339772796951) (lf 900827138327379996) (lf 31339772796951) (lf 31339772796951)) (node (lf 8117540287063797563540) (lf 100066027552796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298240007368016167084) (lf 8855355984270085161004) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10551816850382935736334) (lf 3162443) (lf 7231952430489609371686) (lf 10551816850382935736334)) (node (lf 2072757) (lf 963864889196724268) (lf 2072757) (lf 2072757)) (node (lf 778315) (lf 100067638165556) (lf 778315) (lf 778315)) (node (lf 112434676557187077582389332) (lf 7527136373262611120182) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 1006706695) (lf 141303956185305) (lf 8560036922513145774088) (lf 1006706695)) (node (lf 31338833158153) (lf 3539327) (lf 8707836089169320017990) (lf 31338833158153)) (node (lf 110514274869385) (lf 954873085252239432) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 9150359765465805717532) (lf 1925351) (lf 1925351))) (node (node (lf 112710479126669) (lf 3293443) (lf 8707691942095406694412) (lf 112710479126669)) (node (lf 35737416622125) (lf 12214362166) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679505) (lf 94567664025616) (lf 1679505) (lf 1679505)) (node (lf 136904835915977) (lf 9371756729744811786280) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108525670533) (lf 3457325) (lf 1153029266813255702) (lf 117108525670533)) (node (lf 135802102669479) (lf 1144003926019784732) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 105563719991326) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203907735787) (lf 8264961095818015064110) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 123155906789520) (lf 3391835) (lf 882806686598234160) (lf 123155906789520)) (node (lf 35738356228145) (lf 878307492130979886) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321693) (lf 131953610063926) (lf 6510321693) (lf 6510321693)) (node (lf 139104664461525) (lf 9298077853035035983936) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 286727) (lf 136905775538391) (lf 9298240000213807661152) (lf 286727)) (node (lf 88255274378863047984037892) (lf 3309929) (lf 1062968266563715120) (lf 88255274378863047984037892)) (node (lf 55530505150469) (lf 918841538447507508) (lf 55530505150469) (lf 55530505150469)) (node (lf 8523620447) (lf 139651399532616) (lf 8523620447) (lf 8523620447))) (node (node (lf 1122313) (lf 17249050869) (lf 7969876220142187741192) (lf 1122313)) (node (lf 1044936279962468488) (lf 918813493921603600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5167996939) (lf 1144026466477916236) (lf 5167996939) (lf 5167996939)) (node (lf 6778560549) (lf 8855392004271011168284) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3211535) (lf 828740400520232974) (lf 9961448981879698046982)) (node (lf 91882494649641645491159056) (lf 15033172003) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430150867) (lf 6420241635954756255760) (lf 14430150867) (lf 14430150867)) (node (lf 109412288176133265261412394) (lf 9372080988917983051816) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118208171532435) (lf 3277113) (lf 7231952429390097743908) (lf 118208171532435)) (node (lf 11511308765289750364200) (lf 1116979577060089886) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332287348821) (lf 136350717116456) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192107241) (lf 9298276001523035996206) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1204363) (lf 2039929) (lf 1108015258624950299) (lf 1204363)) (node (lf 56628540203047) (lf 3178869) (lf 7969885253729721565240) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 918834384642531382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348696) (lf 136353804124246) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 900812293645844612) (lf 141304359002361) (lf 1153040260990173192) (lf 900812293645844612)) (node (lf 11068262641749675245580) (lf 1134986279256612880) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124504285601103884) (lf 1117010366271782998) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7047274535) (lf 8264916051025648255006) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 3440925) (lf 738671705970737172) (lf 26939175837705)) (node (lf 11363446580124630417428) (lf 17046683715) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 134704738771155) (lf 8855301925681393827856) (lf 134704738771155) (lf 134704738771155)) (node (lf 68726792233005) (lf 7084369473998944649260) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1279072873654468620) (lf 3178821) (lf 1153049058962374692) (lf 1279072873654468620)) (node (lf 516147) (lf 810742501865848876) (lf 516147) (lf 516147)) (node (lf 136903762043081) (lf 98967723868206) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577880275) (lf 7822338320538517733428) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630814725) (lf 136905775554745) (lf 6789140484234552836104) (lf 4630814725)) (node (lf 31338833174565) (lf 3375485) (lf 8560262135479863541828) (lf 31338833174565)) (node (lf 40136939708425) (lf 954868679756505152) (lf 40136939708425) (lf 40136939708425)) (node (lf 827427) (lf 8855148809891132719132) (lf 827427) (lf 827427))) (node (node (lf 42334217707533) (lf 141303956250817) (lf 8707601870102859120652) (lf 42334217707533)) (node (lf 61026049777679) (lf 11544059948) (lf 61026049777679) (lf 61026049777679)) (node (lf 1630351) (lf 1144046257687216240) (lf 1630351) (lf 1630351)) (node (lf 15503777959) (lf 7822194198753371848744) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570224147) (lf 3211559) (lf 1153030366190682132) (lf 5570224147)) (node (lf 65424767508519) (lf 954852741669879836) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 116558702215196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298240007367613317292) (lf 8265105209906579554348) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122056462221454) (lf 3391821) (lf 7305793449980110340134) (lf 122056462221454)) (node (lf 1135012671294636188) (lf 1080958479508570156) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 104576584825608356753915930) (lf 116560312827956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 112434676557187076642734132) (lf 8855446061760190873654) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1543626759) (lf 9445854497302812360920) (lf 828737101985349640) (lf 1543626759)) (node (lf 57728186064937) (lf 10939924496) (lf 9076861042636729712710) (lf 57728186064937)) (node (lf 128107668906183) (lf 1117002671837872200) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990891) (lf 8855220867485170778140) (lf 1990891) (lf 1990891))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 8560181039900245147660) (lf 7526974222789667537028)) (node (lf 26941189333009) (lf 12885450816) (lf 26941189333009) (lf 26941189333009)) (node (lf 1974497) (lf 105562780467216) (lf 1974497) (lf 1974497)) (node (lf 128108474212521) (lf 7379562412976084877352) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 954848892909928580) (lf 3408175) (lf 1153051257046138902) (lf 954848892909928580)) (node (lf 135252279746726) (lf 774708756708950046) (lf 135252279746726) (lf 135252279746726)) (node (lf 119311441649815) (lf 117658348077086) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194287) (lf 7896071250339426730030) (lf 16175194287) (lf 16175194287))) (node (node (lf 1335331) (lf 3375457) (lf 1062950674377408560) (lf 1335331)) (node (lf 175926223028272) (lf 963865983540813870) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369933) (lf 109964048269376) (lf 8389369933) (lf 8389369933)) (node (lf 9298276040563618513076) (lf 8855446067257749012544) (lf 9298276040563618513076) (lf 9298276040563618513076))))) (node (node (node (node (lf 286739) (lf 140204444672183) (lf 972852292208517128) (lf 286739)) (node (lf 95119098552453) (lf 3309933) (lf 1062977062656868400) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 963869282075697204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523603999) (lf 131955086458956) (lf 8523603999) (lf 8523603999))) (node (node (lf 9740061023700435124228) (lf 14093884496544902529118) (lf 9076680864566774104072) (lf 9740061023700435124228)) (node (lf 7181033515) (lf 963859940119330832) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 1008922871206674499) (lf 13758980235) (lf 13758980235)) (node (lf 15638241477) (lf 8855446047466539712540) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3457297) (lf 1044913185855242254) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 16107044899) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 7822194185559232315408) (lf 14430134419) (lf 14430134419)) (node (lf 1941613) (lf 7527055302971760164908) (lf 1941613) (lf 1941613))) (node (node (lf 819742003734659206) (lf 3440955) (lf 8707691955289546227748) (lf 819742003734659206)) (node (lf 101717107974313) (lf 1144003926154002462) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526963769431) (lf 98967589650476) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175194345) (lf 9297978767246163886132) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1597587) (lf 66528440295513) (lf 7305541231908302716936) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 3342709) (lf 1153040264211398712) (lf 88859811120682653817520134)) (node (lf 12027736550504451858498) (lf 963870381587324982) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 193520556802136) (lf 136354475212896) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1006739467) (lf 141304358969585) (lf 1153055654153191432) (lf 1006739467)) (node (lf 11068532859376786243596) (lf 1144021517400522768) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15906480325) (lf 1144031964036055126) (lf 15906480325) (lf 15906480325)) (node (lf 7986798663) (lf 9371765731446508404766) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956877) (lf 3359007) (lf 1153012774004375572) (lf 9731956877)) (node (lf 16443187381) (lf 774708756574732316) (lf 16443187381) (lf 16443187381)) (node (lf 134705007239381) (lf 8855446040869469945872) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104127639757) (lf 7527136367765052981292) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1286285) (lf 3342661) (lf 1153055656032239652) (lf 1286285)) (node (lf 417835) (lf 864785697394393132) (lf 417835) (lf 417835)) (node (lf 1117015867454570708) (lf 112161863598126) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727329415221) (lf 8855392017465150701620) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 13221568645) (lf 136905775456473) (lf 8707601867903835865096) (lf 13221568645)) (node (lf 26940786663433) (lf 3473789) (lf 9076770969544670511172) (lf 26940786663433)) (node (lf 57730333745221) (lf 1008913531800387648) (lf 57730333745221) (lf 57730333745221)) (node (lf 942187) (lf 7379454319987958022172) (lf 942187) (lf 942187))) (node (node (lf 80999653353768227677749252) (lf 9482761497348356702400) (lf 6789149493632830849036) (lf 80999653353768227677749252)) (node (lf 91277957943850287122137102) (lf 11677491246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040681671) (lf 1144050655733727352) (lf 16040681671) (lf 16040681671)) (node (lf 66528037642313) (lf 7084333443002902364200) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161207443) (lf 3326247) (lf 1153055654958497812) (lf 14161207443)) (node (lf 65424633159703) (lf 963877533110681628) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 136349911810076) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826572574823) (lf 9371954890327439704108) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12953313425) (lf 3391829) (lf 9002902911963730853926) (lf 12953313425)) (node (lf 8523358271) (lf 1135001675037114412) (lf 8523358271) (lf 8523358271)) (node (lf 1827027) (lf 136351522422836) (lf 1827027) (lf 1827027)) (node (lf 139104664576213) (lf 9372080996614564446262) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764917767) (lf 9445854497302006923448) (lf 1044909887320358920) (lf 4764917767)) (node (lf 92919941079177) (lf 734173610343907344) (lf 9003074076237361938520) (lf 92919941079177)) (node (lf 15638012101) (lf 954875276826345539) (lf 15638012101) (lf 15638012101)) (node (lf 1990819) (lf 8264961085922410414108) (lf 1990819) (lf 1990819))) (node (node (lf 7527046286980976582788) (lf 3547567) (lf 1153051256375050252) (lf 7527046286980976582788)) (node (lf 62125695688721) (lf 13423370312) (lf 62125695688721) (lf 62125695688721)) (node (lf 16174915785) (lf 117657408552976) (lf 16174915785) (lf 16174915785)) (node (lf 136904835670185) (lf 9371810772940340330536) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954862087519248516) (lf 3178801) (lf 6789149506826970382372) (lf 954862087519248516)) (node (lf 1515577) (lf 878300893987373086) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 138549069316126) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114718439) (lf 9371810776238875213870) (lf 17114718439) (lf 17114718439))) (node (node (lf 417827) (lf 3490145) (lf 891820483057057840) (lf 417827)) (node (lf 17248559289) (lf 1116988376039227438) (lf 17248559289) (lf 17248559289)) (node (lf 15101305037) (lf 123158187999296) (lf 15101305037) (lf 15101305037)) (node (lf 69827109511255) (lf 8855355999663247949896) (lf 69827109511255) (lf 69827109511255))))) (node (node (node (node (lf 1138821) (lf 140204310421719) (lf 140747018035214) (lf 1138821)) (node (lf 125906229436549) (lf 3285391) (lf 140753326932016) (lf 125906229436549)) (node (lf 125908377247941) (lf 1080962877555081268) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827031) (lf 117661971955796) (lf 1827031) (lf 1827031))) (node (node (lf 9740205152083120300038) (lf 115457101795695841518534718) (lf 8707754990291166740488) (lf 9740205152083120300038)) (node (lf 59926672416811) (lf 1008913528579162128) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 1135023665269669972) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676901) (lf 9298275991627431346204) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 3277077) (lf 140747018207246) (lf 10671480967)) (node (lf 64325255864371) (lf 16644333688) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610181) (lf 7084333429808762830864) (lf 64327403610181) (lf 64327403610181)) (node (lf 68726792478765) (lf 9297942734051098345516) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 963870386419851398) (lf 3350935) (lf 7969876235535350530084) (lf 963870386419851398)) (node (lf 136901614297257) (lf 810740295393411107) (lf 136901614297257) (lf 136901614297257)) (node (lf 66526426865737) (lf 112161729380396) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248952557) (lf 8265006135112823734324) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 1409359877) (lf 66528306077753) (lf 7969633025762309292040) (lf 1409359877)) (node (lf 127005875364007) (lf 3277175) (lf 1153052358839484472) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 1080971125167358006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1843421) (lf 138554572243056) (lf 1843421) (lf 1843421))) (node (node (lf 111060205011083) (lf 141304358904001) (lf 666609713886167052) (lf 111060205011083)) (node (lf 26941189349391) (lf 10603487262) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629957) (lf 1080987063388209219) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577798375) (lf 9298167906335885885470) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940489) (lf 3490079) (lf 1044916484390125588) (lf 9731940489)) (node (lf 134702322458773) (lf 783712101566103580) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 92369446043676) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104396091565) (lf 9371810775139363586092) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 121506572181645) (lf 3293511) (lf 972868784883105830) (lf 121506572181645)) (node (lf 1581213) (lf 918828887084392492) (lf 1581213) (lf 1581213)) (node (lf 761931) (lf 131953073193006) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 8855446060660679245876) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11074183301) (lf 141303956283577) (lf 6789149491433807593480) (lf 11074183301)) (node (lf 57727112241161) (lf 3383707) (lf 1153051260133146692) (lf 57727112241161)) (node (lf 12101532535098123534404) (lf 1116999922857476160) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1925349) (lf 6641602571436743295004) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136398098436) (lf 3219847) (lf 1044912086343614476) (lf 81000834017453136398098436)) (node (lf 15973343374) (lf 12080144436) (lf 15973343374) (lf 15973343374)) (node (lf 1071978770662473870) (lf 1144052856904466556) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 108807456308923179341512744) (lf 8264952085320225423400) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801187861) (lf 3309867) (lf 1062931982679670806) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 1116999920441557020) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 94568603549726) (lf 65426780905495) (lf 65426780905495)) (node (lf 13503521126143666995246) (lf 9372080991117006307372) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 15100780689) (lf 3424599) (lf 9076861025044543668262) (lf 15100780689)) (node (lf 4228243487) (lf 819750800632234030) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 109963377180726) (lf 1810525) (lf 1810525)) (node (lf 139104933028021) (lf 9298059838636526469184) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 11208302727) (lf 1007731) (lf 7231952413996934955016) (lf 11208302727)) (node (lf 128104447402121) (lf 878296495001272336) (lf 1153055659521900632) (lf 128104447402121)) (node (lf 128106595131529) (lf 963882483530252364) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852597349) (lf 8265006121918684200988) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603766799) (lf 3227913) (lf 6124994650483552600078) (lf 25840603766799)) (node (lf 35737416605713) (lf 13691805772) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174915729) (lf 138548129792016) (lf 16174915729) (lf 16174915729)) (node (lf 9150634525732254580904) (lf 8855337967672552390696) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 30238650327047) (lf 3277107) (lf 1153012775078117412) (lf 30238650327047)) (node (lf 35737953558569) (lf 900827138461597726) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 98967321215016) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372026984762366017710) (lf 8265105211006091182126) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29140078370853) (lf 3195235) (lf 1107993268392067120) (lf 29140078370853)) (node (lf 614467) (lf 1144021519413788718) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 139650862661696) (lf 16980353237) (lf 16980353237)) (node (lf 69826975260727) (lf 9298113888429124780108) (lf 69826975260727) (lf 69826975260727)))))) (node (node (node (node (node (lf 155653) (lf 113039213253971786519593014) (lf 8855446079352376918102) (lf 155653)) (node (lf 55528894275589) (lf 3457381) (lf 1098987168514752560) (lf 55528894275589)) (node (lf 1728707) (lf 900827139937992756) (lf 1728707) (lf 1728707)) (node (lf 9298167940976408625308) (lf 131954818023496) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 11208417415) (lf 1711436586065756268) (lf 9002839845076273135624) (lf 11208417415)) (node (lf 828755251310133384) (lf 819744752043212816) (lf 1153056760375722092) (lf 828755251310133384)) (node (lf 8560262138234951729288) (lf 1117004865827602499) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693605) (lf 8265060165114212745244) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 3195149) (lf 1153011674090078222) (lf 9961448974183116652550)) (node (lf 62125695639569) (lf 14362632278) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069563076752) (lf 6420223621556246741008) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 7315742795) (lf 8855401018067335692328) (lf 7315742795) (lf 7315742795))) (node (node (lf 10256777044238822162438) (lf 3424567) (lf 1062939679261065252) (lf 10256777044238822162438)) (node (lf 66524816023593) (lf 1080953531370700830) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002144061472918) (lf 117659019165736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1657386792662171696) (lf 9298167915131978907694) (lf 1657386792662171696) (lf 1657386792662171696)))) (node (node (node (lf 1204359) (lf 9372063017957968232630) (lf 17180876848) (lf 1204359)) (node (lf 8412526040113556504708) (lf 3457393) (lf 7969876246530466807864) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 864791188510081078) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 139652204838996) (lf 17114587295) (lf 17114587295))) (node (node (lf 756683911430455428) (lf 140754603131102) (lf 8781623031379431981064) (lf 756683911430455428)) (node (lf 59926672416805) (lf 1116971880478695440) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249052438445024641036) (lf 1008923977362178134) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449944167) (lf 9371702681051725103134) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 3326231) (lf 9076861011850404134926) (lf 9346855575561)) (node (lf 64325255864357) (lf 16912449603) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 7084360451406527102992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722466349) (lf 7822230229749414133804) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1286173) (lf 3506497) (lf 1153030367264423972) (lf 1286173)) (node (lf 1116998273120780468) (lf 783720904101576748) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311441764553) (lf 136350985551916) (lf 119311441764553) (lf 119311441764553)) (node (lf 7852679219) (lf 8855337974269622157364) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630618117) (lf 13872496543862660726840) (lf 1153003977105915912) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 3539321) (lf 9002902928456405270596) (lf 8486322024707295297670)) (node (lf 1646665) (lf 900827140743299136) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 6198817663272125448220) (lf 843877) (lf 843877))) (node (node (lf 15944059559941) (lf 141304224686305) (lf 6125057699778824273932) (lf 15944059559941)) (node (lf 25841409253391) (lf 11275624488) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663119) (lf 1117024662070427760) (lf 1663119) (lf 1663119)) (node (lf 16040911015) (lf 6641602578033813061672) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 3309861) (lf 7969876226739257507860) (lf 1543675923)) (node (lf 65424767508531) (lf 918823944650850332) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406036) (lf 105563585773596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8855504637150434525356) (lf 8265096202707324796972) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551960982613777399830) (lf 3244363) (lf 8560118003799113007142) (lf 10551960982613777399830)) (node (lf 1417373) (lf 963864884029186092) (lf 1417373) (lf 1417373)) (node (lf 1007711) (lf 105565196386356) (lf 1007711) (lf 1007711)) (node (lf 112434676557187077582389300) (lf 9298023804341949300790) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1543577607) (lf 141303956185273) (lf 8707610875103090622472) (lf 1543577607)) (node (lf 57728185999397) (lf 1335363) (lf 9002983994349209714758) (lf 57728185999397)) (node (lf 14564270279) (lf 963880277192015907) (lf 14564270279) (lf 14564270279)) (node (lf 1990887) (lf 9297933718055750565916) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3318163) (lf 1153022669072302092) (lf 112711552868493)) (node (lf 26941189365777) (lf 13087719478) (lf 26941189365777) (lf 26941189365777)) (node (lf 1843401) (lf 95667175669776) (lf 1843401) (lf 1843401)) (node (lf 136905372803301) (lf 7084369471799921393704) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117110136348821) (lf 3506477) (lf 1153030366324899862) (lf 117110136348821)) (node (lf 135802102669463) (lf 1144000075715338268) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 109961766567966) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203907735783) (lf 8855256906177794457646) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 123158188507292) (lf 3490139) (lf 891813885987192880) (lf 123158188507292)) (node (lf 1441187619047669808) (lf 918829986596020270) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820749) (lf 136351656640566) (lf 6241820749) (lf 6241820749)) (node (lf 139104664330421) (lf 9371864829330008408128) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 548871) (lf 136905775538359) (lf 9372026976508780085344) (lf 548871)) (node (lf 88255274414891845003001860) (lf 3342697) (lf 1098997064119550000) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 954862087988478004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338079) (lf 116561923440716) (lf 6510338079) (lf 6510338079))) (node (node (lf 22541129293831) (lf 16980549869) (lf 8560172030501967134728) (lf 22541129293831)) (node (lf 1044936279962452104) (lf 918841536031588368) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12175328511995280900106) (lf 1144026463994478659) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 107598678076773038304034852) (lf 9298113862040845713436) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 96217938927759) (lf 3244303) (lf 882783596853985294) (lf 96217938927759)) (node (lf 3691421747) (lf 15033720928) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 6715389541134645952528) (lf 16309199059) (lf 16309199059)) (node (lf 16040960235) (lf 6641611587432091074604) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488007) (lf 3326265) (lf 7305739405685070168100) (lf 100615985488007)) (node (lf 11511308769138242404392) (lf 1116999920575774750) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 48934106603593) (lf 138549740404776) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419363565) (lf 9372080992216517935150) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1335435) (lf 66528440393833) (lf 1108015258960576620) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 3195253) (lf 8560181064089500958776) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 918841538581725238) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348696) (lf 138552827412566) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 900812294115631238) (lf 141304359002353) (lf 9076861008551869251592) (lf 900812294115631238)) (node (lf 11068532859376786292772) (lf 1135014318145765392) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980293) (lf 1135024764781297750) (lf 13758980293) (lf 13758980293)) (node (lf 7986864231) (lf 8855211861385427648542) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225005488064806924) (lf 3473693) (lf 6789140490831622602772) (lf 1225005488064806924)) (node (lf 11363716797751741530148) (lf 17047249022) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311307530389) (lf 9298023783451228373008) (lf 119311307530389) (lf 119311307530389)) (node (lf 110016382146554406048989228) (lf 8264961094718503436332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10537312397) (lf 3195205) (lf 9076861023945032040484) (lf 10537312397)) (node (lf 516139) (lf 810742495423397932) (lf 516139) (lf 516139)) (node (lf 136904298930389) (lf 100067235512366) (lf 136904298930389) (lf 136904298930389)) (node (lf 135256306770130) (lf 8265060178308352278580) (lf 135256306770130) (lf 135256306770130)))) (node (node (node (lf 9463472261) (lf 141303956300009) (lf 7231862342004387381256) (lf 9463472261)) (node (lf 22542605918217) (lf 3391869) (lf 8707836088069808390212) (lf 22542605918217)) (node (lf 57730333745223) (lf 954870336271843392) (lf 57730333745223) (lf 57730333745223)) (node (lf 876647) (lf 9371657643955939688476) (lf 876647) (lf 876647))) (node (node (lf 24740957888517) (lf 9482770506747171569856) (lf 9002749775282748817420) (lf 24740957888517)) (node (lf 91277957943850287122169894) (lf 13087637548) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1958111) (lf 1144046259834699888) (lf 1958111) (lf 1958111)) (node (lf 1908841) (lf 7895981175048344272936) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 3227943) (lf 1153040261795479572) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 954848888547205148) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 117658213859356) (lf 1761367) (lf 1761367)) (node (lf 1957999) (lf 8855446056262632734764) (lf 1957999) (lf 1957999))) (node (node (lf 10671595665) (lf 3457357) (lf 7969876236634862157862) (lf 10671595665)) (node (lf 4362592311) (lf 1080971124496269356) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 117659824472116) (lf 1827037) (lf 1827037)) (node (lf 139104933028083) (lf 9150593966940080570422) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2617368583) (lf 9445854497302812360888) (lf 882780298319101960) (lf 2617368583)) (node (lf 57727649128457) (lf 9664225296) (lf 1153051260267364422) (lf 57727649128457)) (node (lf 119310502125705) (lf 1135017070347386952) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925315) (lf 9297942725255005323292) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 1153030365653811212) (lf 7527046280383705464964)) (node (lf 62125695688745) (lf 13087801408) (lf 62125695688745) (lf 62125695688745)) (node (lf 1843345) (lf 109960827043856) (lf 1843345) (lf 1843345)) (node (lf 136905372803273) (lf 8265006128515753967656) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 954862087519248530) (lf 3440943) (lf 1153052356557783062) (lf 954862087519248530)) (node (lf 135252279746710) (lf 878296495940796446) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804250415255) (lf 123155906297886) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114718443) (lf 8855301942174068244526) (lf 17114718443) (lf 17114718443))) (node (node (lf 303139) (lf 3408225) (lf 1098979471933243440) (lf 303139)) (node (lf 175926222979120) (lf 1008901984982138926) (lf 175926222979120) (lf 175926222979120)) (node (lf 6241755165) (lf 112163071557696) (lf 6241755165) (lf 6241755165)) (node (lf 9150688575524852891828) (lf 9298167925027583557696) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 548883) (lf 136905775440087) (lf 972852294557827080) (lf 548883)) (node (lf 99517145063557) (lf 3162479) (lf 140753058463792) (lf 99517145063557)) (node (lf 117111747322053) (lf 1008905279020367907) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321431) (lf 136353133035596) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205138888510980100) (lf 14093884496544902529086) (lf 1153029265873731592) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 963849490866397200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925323) (lf 1008922877850550356) (lf 1925323) (lf 1925323)) (node (lf 15638241445) (lf 9150593952646429409308) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 3490065) (lf 1062927584633159694) (lf 10671480971)) (node (lf 1482805) (lf 16107462768) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 8855211853688846254096) (lf 1744981) (lf 1744981)) (node (lf 68727060930667) (lf 8264925065921484406828) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 963857191810515078) (lf 3473723) (lf 9002839860469435924516) (lf 963857191810515078)) (node (lf 136901614297269) (lf 1144021518340046878) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882121) (lf 100067101294636) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248952559) (lf 7379562419573154644020) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 7158066364012550996100) (lf 66528440295481) (lf 7969624018563054534664) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 3162487) (lf 9003074058645175894072) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 1008913531129298998) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1843423) (lf 138553498501216) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 141304358969569) (lf 6789041407241773760524) (lf 2885804043)) (node (lf 129753983254668) (lf 10940022812) (lf 129753983254668) (lf 129753983254668)) (node (lf 13758931085) (lf 1144031961552699459) (lf 13758931085) (lf 13758931085)) (node (lf 7986798631) (lf 7527136360068471586846) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956873) (lf 3408159) (lf 828743699055116308) (lf 9731956873)) (node (lf 101716973625493) (lf 774704902311346204) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 9298239956233342550032) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104396091621) (lf 7822284272944942678060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14832345229) (lf 3162439) (lf 828753594659766310) (lf 14832345229)) (node (lf 11585104751532353863706) (lf 864785690951942188) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1117015867454570696) (lf 116559910174766) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727597867093) (lf 8265105214304626065460) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 10000375941) (lf 136905775456441) (lf 9002749773083725561864) (lf 10000375941)) (node (lf 57727649128487) (lf 3506557) (lf 1153040265016705092) (lf 57727649128487)) (node (lf 48933166948361) (lf 1080969474624847936) (lf 48933166948361) (lf 48933166948361)) (node (lf 942147) (lf 8855193845887406506012) (lf 942147) (lf 942147))) (node (node (lf 81000833945388945089052676) (lf 3162371) (lf 1153012773467504652) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 13087653934) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 1144050657881211000) (lf 13624729743) (lf 13624729743)) (node (lf 66528037642281) (lf 8264925063722461151272) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220629) (lf 3162411) (lf 1153011674626949142) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1008892084880695324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 138548935098396) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826572574767) (lf 9298239971626505338924) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15100797073) (lf 3424597) (lf 1153030367398641702) (lf 15100797073)) (node (lf 4228309039) (lf 1135014320024813612) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 138550545711156) (lf 1827019) (lf 1827019)) (node (lf 134706483601589) (lf 7527172407557188288576) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4765048839) (lf 9445854496202495295672) (lf 1062924286098276360) (lf 4765048839)) (node (lf 128104447402149) (lf 711647910458277904) (lf 9076861052532334362712) (lf 128104447402149)) (node (lf 13490495625) (lf 954875284275494988) (lf 13490495625) (lf 13490495625)) (node (lf 8929278100447367282850) (lf 9297978754052024352796) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3383707) (lf 1153055654421626892) (lf 1171471)) (node (lf 35737416605737) (lf 13690830883) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758963857) (lf 123154966773776) (lf 13758963857) (lf 13758963857)) (node (lf 9150666052579048063176) (lf 7527172394363048755240) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1237015) (lf 3211569) (lf 8560036937906308562980) (lf 1237015)) (node (lf 35737953558581) (lf 819744752982736926) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 139648580960286) (lf 135804653068487) (lf 135804653068487)) (node (lf 140203773452463) (lf 9298077843139431333934) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1351843) (lf 3514795) (lf 972885277557686320) (lf 1351843)) (node (lf 1597507) (lf 1135002774548742190) (lf 1597507) (lf 1597507)) (node (lf 16980386013) (lf 131954281152576) (lf 16980386013) (lf 16980386013)) (node (lf 69827109511223) (lf 8855392028460266979400) (lf 69827109511223) (lf 69827109511223))))) (node (node (node (node (lf 1204357) (lf 140204310323415) (lf 90163174998043) (lf 1204357)) (node (lf 6641602578041397330052) (lf 3309935) (lf 140753461166128) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 1116991674574110772) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 123159530176596) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205152083120300036) (lf 141304358953199) (lf 9002902895471056437256) (lf 9740205152083120300036)) (node (lf 24741897609229) (lf 1080953530431176720) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 1135023662652096579) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547845) (lf 9372080982320913285148) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3162391) (lf 1153022669206519822) (lf 11745222791)) (node (lf 29140480991253) (lf 16643981379) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 7527055287578597376016) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727060930661) (lf 9371729710346070769708) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 237595) (lf 3375425) (lf 8707745998485074772004) (lf 237595)) (node (lf 106115288703145) (lf 810740296400142376) (lf 106115288703145) (lf 106115288703145)) (node (lf 66526963769417) (lf 116559775957036) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952553) (lf 8855301945472603127860) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 2483101701) (lf 66528305946681) (lf 1152999579059339272) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 3309943) (lf 1153055657374416952) (lf 6715398561535624495238)) (node (lf 14430052551) (lf 1116992774085738550) (lf 14430052551) (lf 14430052551)) (node (lf 17248821465) (lf 139654083887216) (lf 17248821465) (lf 17248821465))) (node (node (lf 1155085) (lf 141304358772929) (lf 7231790286609372577804) (lf 1155085)) (node (lf 61026184060971) (lf 10940039198) (lf 61026184060971) (lf 61026184060971)) (node (lf 121509793800333) (lf 1080987068958376032) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257863) (lf 9371954882630858309662) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940489) (lf 3178789) (lf 1062930883168043028) (lf 9731940489)) (node (lf 1098979476296204436) (lf 810737553593761820) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330671253) (lf 94568469331996) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057627309) (lf 8855337969871575646252) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302559) (lf 3342663) (lf 1044926379994775590) (lf 1302559)) (node (lf 2072769) (lf 918841537910636588) (lf 2072769) (lf 2072769)) (node (lf 1007709) (lf 136351119769646) (lf 1007709) (lf 1007709)) (node (lf 68727329300565) (lf 9150593965840568942644) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 13221666949) (lf 136905641238745) (lf 7231871349203642138632) (lf 13221666949)) (node (lf 31339370061861) (lf 3408255) (lf 1153052359644790852) (lf 31339370061861)) (node (lf 13490512069) (lf 1135012667535679552) (lf 13490512069) (lf 13490512069)) (node (lf 1990885) (lf 6715389547731715719196) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 3227907) (lf 1062926485121531916) (lf 95117487743115)) (node (lf 130853629116558) (lf 13087703092) (lf 130853629116558) (lf 130853629116558)) (node (lf 1679561) (lf 85771570872336) (lf 1679561) (lf 1679561)) (node (lf 108807751456828358694338600) (lf 8855247895680004816936) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10182981046450943836164) (lf 3326251) (lf 140747555078166) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 1134996726765027356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 95668115193886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13503584177088541573166) (lf 7084360467899201519662) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 15101075613) (lf 3211609) (lf 1153051258119880742) (lf 15101075613)) (node (lf 8523341871) (lf 819750794189783086) (lf 8523341871) (lf 8523341871)) (node (lf 6510321749) (lf 112162400469046) (lf 6510321749) (lf 6510321749)) (node (lf 136905641205973) (lf 7822338327135587500096) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13355786375) (lf 1007723) (lf 7305739390291907379208) (lf 13355786375)) (node (lf 101716168319113) (lf 783715955024183312) (lf 9076861061328427384936) (lf 101716168319113)) (node (lf 15638143177) (lf 1008918477656555596) (lf 15638143177) (lf 15638143177)) (node (lf 7047258181) (lf 8855337961075482624028) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603750411) (lf 3260681) (lf 675618012652552206) (lf 25840603750411)) (node (lf 62126769446957) (lf 14228414548) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079625) (lf 139647641436176) (lf 16175079625) (lf 16175079625)) (node (lf 9150666052579047833768) (lf 9298059825442386935848) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 47830836371463) (lf 3391797) (lf 828752495148138532) (lf 47830836371463)) (node (lf 66524816023607) (lf 918821190502998046) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571270) (lf 105564391079976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1974385) (lf 8855401021365870575662) (lf 1974385) (lf 1974385))) (node (node (lf 24741763391493) (lf 3228003) (lf 140750642249776) (lf 24741763391493)) (node (lf 680003) (lf 819754099167117364) (lf 680003) (lf 680003)) (node (lf 14832803997) (lf 112163608428616) (lf 14832803997) (lf 14832803997)) (node (lf 69826975162455) (lf 9371900864724097204300) (lf 69826975162455) (lf 69826975162455)))))) (node (node (node (node (node (lf 90119) (lf 113038991888536552793096246) (lf 9298167937122211463254) (lf 90119)) (node (lf 88253503491431971867082756) (lf 3178857) (lf 140750776483888) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 918833290969448500) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 136352864600136) (lf 1826911) (lf 1826911))) (node (node (lf 13355901063) (lf 1711436586065756252) (lf 1153022668803866632) (lf 13355901063)) (node (lf 1044936279962468516) (lf 864780748316999696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 1117004870861127756) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 9298077833243826683932) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448981879765196810) (lf 3244301) (lf 747675606690611214) (lf 9961448981879765196810)) (node (lf 62126769446929) (lf 14362001475) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 7084306408210998558736) (lf 1728595) (lf 1728595)) (node (lf 7449960523) (lf 8855446054063609479208) (lf 7449960523) (lf 7449960523))) (node (node (lf 10256777044239291965446) (lf 3178809) (lf 1098968476816900132) (lf 10256777044239291965446)) (node (lf 94300641436780481776877608) (lf 1080950779504255006) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9076798001593970114710) (lf 123156577386536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1657386792662138928) (lf 9371954891426951331886) (lf 1657386792662138928) (lf 1657386792662138928)))) (node (node (node (lf 1335431) (lf 9372063017957162926262) (lf 972878680487821339) (lf 1335431)) (node (lf 1368103) (lf 3482023) (lf 8560172056890246201400) (lf 1368103)) (node (lf 8412634141899923931268) (lf 878307492667850806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297))) (node (node (lf 900799099506311300) (lf 140754603065566) (lf 9002983960264349253640) (lf 900799099506311300)) (node (lf 59926672416781) (lf 1116999919636250640) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124496039062568972) (lf 1080981565829988419) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986815079) (lf 6420241643651337650206) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175854093) (lf 3375389) (lf 1153052356020912142) (lf 26939175854093)) (node (lf 64325255864341) (lf 16913031292) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 7527136352371890192400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68726792429645) (lf 8264952087519248678956) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10478164980977407000588) (lf 3522881) (lf 8707836070477622345764) (lf 10478164980977407000588)) (node (lf 1116998273120780456) (lf 783720897659125804) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 136903762043093) (lf 138550008840236) (lf 136903762043093) (lf 136903762043093)) (node (lf 111830139851395719213236274) (lf 9298059832039456702516) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2483200005) (lf 141303956300021) (lf 6125057697579801018376) (lf 2483200005)) (node (lf 1384489) (lf 3187075) (lf 9076689904751377694788) (lf 1384489)) (node (lf 48933166964805) (lf 918839882200670272) (lf 48933166964805) (lf 48933166964805)) (node (lf 876645) (lf 6420178592157042720796) (lf 876645) (lf 876645))) (node (node (lf 24740957921293) (lf 141304224686273) (lf 738667307924226060) (lf 24740957921293)) (node (lf 61026049810447) (lf 11274838056) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827015) (lf 1135039055815114819) (lf 1827015) (lf 1827015)) (node (lf 16577781959) (lf 7084324435803647606824) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422724115) (lf 3326245) (lf 1153029266679037972) (lf 3422724115)) (node (lf 34638441930791) (lf 918820090991370268) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 109961632350236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298240007368015970476) (lf 8855392013067104190508) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10551960982613777399822) (lf 3293515) (lf 8707691956389057855526) (lf 10551960982613777399822)) (node (lf 2072749) (lf 1008900885470511148) (lf 2072749) (lf 2072749)) (node (lf 778267) (lf 109963242962996) (lf 778267) (lf 778267)) (node (lf 112434676557187077582258228) (lf 8855337975369133785142) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 2617319431) (lf 141303956054201) (lf 9002758780282980319240) (lf 2617319431)) (node (lf 57727112224777) (lf 116561319460899) (lf 9076770970644182138950) (lf 57727112224777)) (node (lf 15638012103) (lf 963880277192015939) (lf 15638012103) (lf 15638012103)) (node (lf 1892547) (lf 9371720694350722990108) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3326211) (lf 7969876222341210996748) (lf 112710479093893)) (node (lf 62125695688749) (lf 12885426211) (lf 62125695688749) (lf 62125695688749)) (node (lf 1974473) (lf 98965710602256) (lf 1974473) (lf 1974473)) (node (lf 136904835899593) (lf 7379517376979811090472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136283269) (lf 3522861) (lf 1153040261929697302) (lf 117110136283269)) (node (lf 135801968320663) (lf 1144021518205829148) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 112160789856286) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114734831) (lf 9371765740242601426990) (lf 17114734831) (lf 17114734831))) (node (node (lf 123158188507280) (lf 3539291) (lf 972878680487821360) (lf 123158188507280)) (node (lf 1441187619047669808) (lf 918841538044854318) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369941) (lf 138550679928886) (lf 8389369941) (lf 8389369941)) (node (lf 134705544077493) (lf 8855392024062220468288) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 155659) (lf 140204444672231) (lf 9298276029010826690656) (lf 155659)) (node (lf 88255274414894044026257412) (lf 3359083) (lf 1108004263508508720) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 954862082686738484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604055) (lf 117661435084876) (lf 8523604055) (lf 8523604055))) (node (node (lf 40133315338247) (lf 1153060609204256988) (lf 8707745983091911983112) (lf 40133315338247)) (node (lf 3154485291) (lf 954842291477438480) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 1144026468625399884) (lf 1679563) (lf 1679563)) (node (lf 15906709733) (lf 9371900838335818137628) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671497359) (lf 3326223) (lf 891790796242944014) (lf 10671497359)) (node (lf 3691405331) (lf 15033172035) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 7084324422609508073488) (lf 14295916691) (lf 14295916691)) (node (lf 16040943819) (lf 6715398563727063498796) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532423) (lf 3359035) (lf 7969822192339821985828) (lf 118208171532423)) (node (lf 11511308769138242388008) (lf 1134996726899245086) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 66526426882133) (lf 139649252048936) (lf 66526426882133) (lf 66526426882133)) (node (lf 16175194349) (lf 7379517383576880857140) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1597579) (lf 66528440393817) (lf 630578717843881992) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 3277173) (lf 1153030368606601272) (lf 88859811120685952419553314)) (node (lf 56630687899719) (lf 954863182198366262) (lf 56630687899719) (lf 56630687899719)) (node (lf 193520556818524) (lf 139652339056726) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 900812294115631236) (lf 141304359002337) (lf 1153051256106614792) (lf 900812294115631236)) (node (lf 11068532859376786292748) (lf 1144003925214478352) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130305886871749) (lf 1135024762163740739) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927751) (lf 9371720695450234617886) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225005488064790536) (lf 3490077) (lf 8707601874500905631764) (lf 1225005488064790536)) (node (lf 11363716797751741530132) (lf 711654507528044572) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 117112149942421) (lf 8855355968876922372112) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104396091627) (lf 9297978762848117375020) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1286293) (lf 3260741) (lf 1153051257985663012) (lf 1286293)) (node (lf 516123) (lf 819749701120606252) (lf 516123) (lf 516123)) (node (lf 136903762026697) (lf 105564793733166) (lf 136903762026697) (lf 136903762026697)) (node (lf 2007157) (lf 8855355988668131672116) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 141303956299993) (lf 7305649318299359805448) (lf 10000343173)) (node (lf 57727112241189) (lf 3416479) (lf 8781623064364780814404) (lf 57727112241189)) (node (lf 48933166964745) (lf 963875879145463872) (lf 48933166964745) (lf 48933166964745)) (node (lf 942183) (lf 6641584557038233780252) (lf 942183) (lf 942183))) (node (node (lf 42333143932933) (lf 9482770506746634698944) (lf 1153011673955860492) (lf 42333143932933)) (node (lf 91277957880799342247591950) (lf 11677319203) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1826959) (lf 1135043456478969976) (lf 1826959) (lf 1826959)) (node (lf 66528037642343) (lf 8264916056523206393896) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10134659219) (lf 3260711) (lf 9076861015148939018260) (lf 10134659219)) (node (lf 65424633258023) (lf 954870333855924252) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 123155772080156) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826572574827) (lf 9150593961442522431532) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12953313437) (lf 3490125) (lf 1153029267886997542) (lf 12953313437)) (node (lf 4362592303) (lf 1116987276527599660) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 123157382692916) (lf 1810643) (lf 1810643)) (node (lf 136905641320661) (lf 9298167919530025418806) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4764852231) (lf 9445854497302812229816) (lf 891787497708060680) (lf 4764852231)) (node (lf 57728185999369) (lf 13087408144) (lf 1153052359779008582) (lf 57728185999369)) (node (lf 128106595147913) (lf 1144024269602144328) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925283) (lf 9371729701549977747484) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 1153040261258608652) (lf 7527046286980976582794)) (node (lf 35737416622097) (lf 13423108168) (lf 35737416622097) (lf 35737416622097)) (node (lf 1974417) (lf 112159850332176) (lf 1974417) (lf 1974417)) (node (lf 136905372803241) (lf 8855301938875533361192) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 954862087049461892) (lf 3457327) (lf 1153055655092715542) (lf 954862087049461892)) (node (lf 1107986675685179542) (lf 783713201077731358) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116164807) (lf 131951999451166) (lf 135804116164807) (lf 135804116164807)) (node (lf 140203773485231) (lf 9150449847353957941294) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 319523) (lf 3440993) (lf 1107986671322202160) (lf 319523)) (node (lf 1581241) (lf 1008913530592428078) (lf 1581241) (lf 1581241)) (node (lf 8389369885) (lf 116561118134336) (lf 8389369885) (lf 8389369885)) (node (lf 9298262528114529304756) (lf 9150666030031676768320) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905775440055) (lf 140746615382024) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 3211631) (lf 1099008059235991600) (lf 99517413499013)) (node (lf 117111478853765) (lf 1008905279020490804) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 138552156323916) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605864921497911300) (lf 14093884496544902398014) (lf 7969885227341442498568) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 963877532305375248) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 1080980471888609364) (lf 1663115) (lf 1663115)) (node (lf 16443613413) (lf 9298167905236374257692) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 3424531) (lf 1098956382188994574) (lf 11745222795)) (node (lf 31339638579237) (lf 16107044931) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 9297933711458680799248) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129722712141) (lf 8855220876281263800364) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 963870386419851410) (lf 3506491) (lf 1153022670682914852) (lf 963870386419851410)) (node (lf 106115288719529) (lf 774711505823563816) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287332425) (lf 105564659515436) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303419347177) (lf 7527136372163099492404) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1089541) (lf 66528440164409) (lf 1152998479547695112) (lf 1089541)) (node (lf 100617059377319) (lf 3211639) (lf 9076861034940148318264) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 1080963977066709046) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345474265) (lf 139653010145376) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5033287691) (lf 141304358969537) (lf 7969633027961332547596) (lf 5033287691)) (node (lf 1433647) (lf 10469531676) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 1144031966183538774) (lf 14832738445) (lf 14832738445)) (node (lf 6912794663) (lf 9298023791147809767454) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956873) (lf 3440927) (lf 891794094777827348) (lf 9731956873)) (node (lf 134702591025317) (lf 878296495806578716) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 9372026932528314974224) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057823917) (lf 8265006130714777223212) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1810589) (lf 3211591) (lf 882796790993518630) (lf 1810589)) (node (lf 1581237) (lf 878307491996762156) (lf 1581237) (lf 1581237)) (node (lf 1117015867454554312) (lf 117659421818926) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 68727597867061) (lf 8855401024664405458996) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11074117765) (lf 141303956283625) (lf 1153011673687425032) (lf 11074117765)) (node (lf 31338833174537) (lf 3539325) (lf 1153049061109858372) (lf 31338833174537)) (node (lf 57729259970569) (lf 1080969471201927232) (lf 57729259970569) (lf 57729259970569)) (node (lf 106994141370981130044981282) (lf 9371702679952213475356) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 882782497342357516) (lf 81000834017446539126980612)) (node (lf 11745411214) (lf 12080021539) (lf 11745411214) (lf 11745411214)) (node (lf 14966907023) (lf 1144052854756982908) (lf 14966907023) (lf 14966907023)) (node (lf 62129453998121) (lf 7084360464600666636328) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29139004465171) (lf 3195179) (lf 1153012774138593302) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 1008892084880957468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003799) (lf 139648446742556) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826438324271) (lf 9372026947921477763116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 15101075615) (lf 3539285) (lf 1153040263003439142) (lf 15101075615)) (node (lf 4228309023) (lf 1144008874291871788) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 139650057355316) (lf 1728715) (lf 1728715)) (node (lf 139104933028069) (lf 7822320312737077985344) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 9597689991) (lf 1024123) (lf 1098953083654111240) (lf 9597689991)) (node (lf 101716168335497) (lf 774708755769425936) (lf 1153051261475323992) (lf 101716168335497)) (node (lf 128107668906181) (lf 963882481382768716) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 7379562406379015110684) (lf 1876069) (lf 1876069))) (node (node (lf 17043571204107) (lf 3178761) (lf 666610813397794830) (lf 17043571204107)) (node (lf 26941055115281) (lf 13691543628) (lf 26941055115281) (lf 26941055115281)) (node (lf 16175079629) (lf 131951059927056) (lf 16175079629) (lf 16175079629)) (node (lf 9150666052579048063144) (lf 7822320299542938452008) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 30238650327059) (lf 3244337) (lf 8707610890496253411364) (lf 30238650327059)) (node (lf 31339772813353) (lf 864777994370547742) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 94569274638376) (lf 122609976533143) (lf 122609976533143)) (node (lf 16040911023) (lf 9371864819434403758126) (lf 16040911023) (lf 16040911023))) (node (node (lf 1368227) (lf 3539297) (lf 1044942872669356080) (lf 1368227)) (node (lf 565315) (lf 1135002771931029550) (lf 565315) (lf 565315)) (node (lf 15101304989) (lf 136352327729216) (lf 15101304989) (lf 15101304989)) (node (lf 66528440148023) (lf 8855401035659521736776) (lf 66528440148023) (lf 66528440148023))))) (node (node (node (node (lf 1335429) (lf 140204310192311) (lf 90168208261156) (lf 1335429)) (node (lf 8412526040113757855906) (lf 3342703) (lf 140753863868464) (lf 8412526040113757855906)) (node (lf 125907840311429) (lf 1135006073083625524) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 131955623329876) (lf 14967038111) (lf 14967038111))) (node (node (lf 92918464454789) (lf 141304358887647) (lf 1153030365385375752) (lf 92918464454789)) (node (lf 59926403964965) (lf 1080943082922860560) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132458639373) (lf 1135023667417153620) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443547813) (lf 6641584558137745408030) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745353871) (lf 3211543) (lf 1153029266276384782) (lf 11745353871)) (node (lf 64324987412517) (lf 16644595832) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 8855220860888101011472) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722662989) (lf 7084360466799689891884) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 253979) (lf 3408193) (lf 1153029267752779812) (lf 253979)) (node (lf 136901614280873) (lf 819747502097350696) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900407449987498068) (lf 117659287601196) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1153054011731837160) (lf 7527172400960118521908) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 4630585349) (lf 66527500640313) (lf 7969660047360073564168) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 3342711) (lf 7969885260326791331908) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 1135014320695902262) (lf 15503909063) (lf 15503909063)) (node (lf 1843417) (lf 138555109113976) (lf 1843417) (lf 1843417))) (node (node (lf 15944059559947) (lf 141304224751857) (lf 8707529812508821061644) (lf 15944059559947)) (node (lf 26941189316623) (lf 10603749406) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 1135030264486920288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257831) (lf 9372026940224896368670) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187981) (lf 3195173) (lf 1098959680723877908) (lf 1187981)) (node (lf 1499191) (lf 878300893853155356) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 95667980976156) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104127590605) (lf 7896125292435443646508) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 34636696838159) (lf 3424585) (lf 1062940778772693030) (lf 34636696838159)) (node (lf 1482925) (lf 954857689941966892) (lf 1482925) (lf 1482925)) (node (lf 761883) (lf 138550143057966) (lf 761883) (lf 761883)) (node (lf 68727329300533) (lf 9298167918430513791028) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 13221798021) (lf 136905641238713) (lf 7305658325498614562824) (lf 13221798021)) (node (lf 26940786647049) (lf 3473791) (lf 1153055658179723332) (lf 26940786647049)) (node (lf 119310502125765) (lf 1135014321366990912) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876163) (lf 7895981168451274506268) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093899) (lf 3260675) (lf 1098955282677366796) (lf 112710479093899)) (node (lf 130853629116558) (lf 12214255651) (lf 130853629116558) (lf 130853629116558)) (node (lf 1843405) (lf 86871082516496) (lf 1843405) (lf 1843405)) (node (lf 108807751488355205487591464) (lf 9150395800859894513704) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10182981059645083369476) (lf 3375405) (lf 1153022669743390742) (lf 10182981059645083369476)) (node (lf 93696104730988573316399126) (lf 1134992876326379548) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103366625961301253300994070) (lf 98966650126366) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13503584177088541540398) (lf 8264952088618760306734) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 15101075601) (lf 3277145) (lf 1153052357631524902) (lf 15101075601)) (node (lf 8523341855) (lf 864786796906020910) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 117659958689846) (lf 6510321741) (lf 6510321741)) (node (lf 136905641205941) (lf 8265060184905422045248) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 10134610055) (lf 2072701) (lf 7969822176946659196936) (lf 10134610055)) (node (lf 128105521160357) (lf 783705504496336912) (lf 9076870070726705397868) (lf 128105521160357)) (node (lf 14564270217) (lf 1008918473160097859) (lf 14564270217) (lf 14564270217)) (node (lf 7047258149) (lf 9298059818845317169180) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750407) (lf 3293449) (lf 1153003977508569102) (lf 25840603750407)) (node (lf 62125695672337) (lf 14227767363) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101141137) (lf 9297861653864642740240) (lf 15101141137) (lf 15101141137)) (node (lf 9150666052578913616040) (lf 9371846801737359360040) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 47832447049751) (lf 3424565) (lf 891802890870849572) (lf 47832447049751)) (node (lf 35737953542185) (lf 918841536971112478) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191327264458147414166) (lf 109962437656616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129856946225) (lf 9371909855430677545006) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 55528357437477) (lf 3260771) (lf 972886377069330480) (lf 55528357437477)) (node (lf 1614019) (lf 819754092724666420) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 116561655005256) (lf 16980353229) (lf 16980353229)) (node (lf 69826975162423) (lf 8855446073854818779212) (lf 69826975162423) (lf 69826975162423)))))))
set_option maxRecDepth 524288 in
private def p35847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa410548278f521fb2412c8250cca209a9a9c1f7048b1b241224999876a26a44cc53518a26187c2be4985948626126e5c51f1b954d3e28687aca69b26dc516ca4914594ce60349338a6970d2c11953498d6e10de1fc8436a68f0fe403a8438a68b250c517ca1b145d4d0e95088f6a683025c49fc93f267f292447c4977947225da99ec6db04624cee9508a0692e7291c4b9533987f210dc04b9337936a291c47b4a518a4a29444eaca4313a94a7643b929ca66b0ffc23c933380a610a2998c6b90ded4cbe0f692d3041d4cae1e783e6949b17bc99588eb949a23ac996c9ed0c594cae2f788829483294442188ed91da2902994c5e11105103e1fb840ea64f291c4da532583da082a991c079014d220e43b8882a64333cc674817f19bd221643b8884a63f0c8c33f804704194c7633e84530db94c6e0f78071069208c498cc38b1292291c4c35317829e05aa079c625114d03be077801b01e54c562dd862ca627187440f88a4a6232024987c8b711491f8e1e783ea8fa71f8c3e98674a61b1cac44453058bc2182496bc62f0b770fac255c9f313ea2692253c4a70b7612aa965c5dd0b2e18a28acc5eb0e424a722b0c56113b624da0b9c19d0c5a147c0d4416d8c421db445340af82da00740b940ad815e0064056513580ba109246dc8f911b3005c46d88d8a233202445285d30f59445e3178899221b4a444f5510b8d26108a87ec69504ea1be287dc1f706c209e412145f78cfe082a19dc4010675002e005812b21f9002e005812b00d2018c88781230392002c09580690bee43ec0f345f78c86481a278c3bb03c5002e005812b00ce018c2fb44658fc221c20aec40108ce1af4221408f91d22622046ca47140d002e365840109e204ac046808f0246018c04580610996002c886845d0886130426385710bb218ec25888331bb635fc1b08191051a078c34985fd0845002e031812b09961b2c200808d011e018423292e506c20d9c88c815d0016110a0aec4c70982048c2b58571087a06442ec815d0c7606c40f1446580c6023c046812b0d96132c20080612216110c26e800b22320d9c27880610336377423280c9039e350a885c08f011a13c421e8ddb046e35fa4c5ca1b131543f6032806900c643f2883c3ff03ea017c01a51038a16176287dc3f1240d43de2fc85d89233292448c4a15948e2852472c8e51461277e26084c70ae2176248dc8e9141120ce350805f084d13c619f812b00ca01a4278883322b20194033806300c24b9448d49dd93d226c2419c4f1067e04ac091806900c601844a38833221d251e0e4819300560482419c33f09e201840318067025620ca48dc4cb21f523a6524893e90674b942fbc4cb220d13c619f84f108cb04ac091806500d2018c03090fd2606443c0e484c5099e079c0f081930bee054c2ec433b8ad61194221400b801a002c000846508ce4444889867d0d4e4b2c41980cb0dba282446d893f135a082c20891030a2a147428d90f7222e053c02d833b02dd1036474894682bb04ac047812300ce018c03084010982132c26391072216444487b86cb0a3a110c2a6857b0ae244642ec88370c76103424c84a10192141488a815d0f32444a470ca1b13bd057633e800d0012000420889ad135e236c47089dd123616840ae883f226924ce96b893289e3023c091930509e2069406481e309be13946fe530389964c0a0b1c16312654c2e3a682da89e313c41dd9309877234f247ac93311ea4c1e4f5862e89e34c140478123018e032c27850fda2b2132c87e44f1877635240f184f11a8d4c16095806900c6047c887930389920b6a965c8330d4e4b2a980c2450d8a1b2445452ff8d92090a97ec1f704894bee0a78192a5f3358c0e88d4482c7296c4f5416182c6058401a52f78772356a97ac66b0fd54bce3bc92f1823e0b6a977c5f90a854bb626e8d46a5d7075c0ee8d38a5d34b6431752e78c421de445352e583ee1b2c12249079472241a971ca1b1235284651c8a10a5c329244d652df8d96090a96ec9eb13b3296c4ec52db925227b24b0ca4f12c14b6694d89eca5af296c52549db91da276a96acd751bf6073c6ab52d3936227a44a252d18bfe12fa206c00d00021034967c5a1135a29244ee52cd92fe290c49552cb801a000433e840f0dba4b264d68a4914114b1e3868742944b28943c246ff8cb2208a37ec6fd0cb21bfa52cd28914a9289652c8a5b144123be4778a24a58b4a4452552c39292291c4d552a590ee4a92960c8f513020d6295fc8770bde4af63db8886a54f0f3495352bba5560fa24aac99f1253293c4944915a5560f9a478c8f11229235e46b8955052925f6527897ca573100c20285d89447288c3c452b7860e0faa95ac1550f5e1512959c723055d4ac62f7872311114abe0ce85ef03514ab643b83810f6e0f9c44292aba536267a954c3b306b14a9e1868358a54b17bc44352a38d3a10a2950ca471291269e53183e711e723cc4d349f991ae27e432b496f944e25ba4b4ca5b12d14a7e2858544a53b1e144448a2394464a6e5278a4ca533067c18383d107d6071c94bc99d252b296c499529394c224ee4fa893aa523296c52c528f87d64a3652c8a5b13394a2e1e7819d05c60fac06389a503564a26478892e9223067406381ab025a24a45278910a50f06742f181a88c67067c30683d1038918c631985b90c61) (ReplayFast.packedGroup 6 0x26ea491c9e912451a36513868c939b289c4e649c1944e2702489ca2712251e9e52187a6829b290c0a649bf948626fa4bfca4312fd2646527899092b7293c4ad49cb949e272a385ca5b0e15265652d89949303296c4c04959943625624f0ca1b1475123651c848c92af28e44ab431394920c4a48bca49122d2416524890492f7291c4bd48d5948e23523d3ca290f4d1c2e507870a8d1b281434646579406195a4e3ca010cad27164ff8656938727f432b45cb93ce172a4cac9e10b95264e4f285ca9323278c2e5448d938a12324bdc9c3091925e64e3848c876b264c1da495d932a0ed24adc99107690c4e4bc831292b325ec189429592b60a524abc9590529245e4ab829491bf257414a414d922e053200bc8df002d237646e801691ab235400b48e391c6005a473c8e7002d4eae03793bca6b301d49d5468583ea4d62105c68504154d2603a9348a6c718649b1531f84ca4c7a89ac3ff2269442e1ff910a8677021c19d50fd8d7e43f2120c1f7048108fe0fb823e844b07d4112422383ea088a10fc1f5043d08860fa8220847b07dc11e442587fe1092215c3ff0855110e2008442843b07d410e442787fe109a211c3ff08454bfe04292fea73b1884a0346c78d8e4ffa87dc08521f54b9604492e490670ffc419538b896a109a219c6a907f24e74219533b88a6506a119c6ab03de4cec119466b829e19aa4cbc5cb076a265c4f2538988a64e2a9bec04927154cf612a933c929311b403e84010d864df4221856309a617642999388811b1aa44a4808d26b924be49783b5132f27d44cb53cd862a05ba4a9c99b12a526d612c93cc929307bc1fc8949136a08cc99f8438a67b07bc16087812679508602984792705507e30e88a8a83b0f841c7541b80924c74964938aa833096441a934b26774cec36e52ff83ee0d9c97f5399a7321b6aa0bc5d70b0d4e9643393a4a82b27b44e9ca4f13a54e2e1fb867d2715502e4aa83e48a7b0fe4a05452f8a7a14ba208c3f70821504e0f78232a79b07bc35593cca823049404b4245810a07dc1b38244a81f19ec41c935ca81b00ec04c540b8aa610e29cac1ef2729502635593a8941b283448054078ef222a24d6c9ad01314f062ba93c0a6e7021c9b954059292291ca01c8f7012514b629685d8a803135c2ec53ff8802021c2bd8442a7fb04a404949fb8eb6195c50b8a4913f54dbe038936ea7f317e42a253b9801e041288bc25700ce1ad441893b89433182c88b49b98b2e3882009c6ad0025243e15f86b703de0fe49fc8a19143e28e44cd89b9129a243c21d823502fe04229fdc3e103c14fe6381877f0eb54fd6193883127e94fde24785d8a7eb095c1a5931926954fce02980aaa7e30414484ca4712114fbe51c8a18a7db0a9c34184a1278d25ce0f78972a7d7013c05553e992a6266c50f44778d2611da9f3c1c903294f9609a80a6a7c7014c053498f8c424ae223bc53908ed249652d898f0769004e3818807146e28fc524899b13f6249432b801303094f860f78129057e026c9a1822ca75307bc12993a8a7bf1a3c386878b0e894cce480899b137a4cca9eec34927554f6e02780a6a5bf07dc96f53d9a6ea04129dcd34b0f46201c9dc89528a97013c05245478a8e173c2a5442987fe10a29ebc90d13714f562eb85d50af94f4e026813b014925ce118830b12e625229e8c04d0276029a9dac47b27692476523891ca79f0d940cc464b8c9619149e6c349046526c64dd89b1100d4f2e19883a8a793147c3e4534b83de4d2a9e3c7030e594f160d680eaa6e71af4200846b26e512f6200869300b211842138429097a00d49e1c50f0bb14f062b785d8a77f186c2ec53bd8d5e10da9ddc8090ce94ee64cd8a3ea76f29244fd8656936327a451e424383ee090a472c8e5136128d65238a34a76b1a4c37d53b3805603c29d8c1ef00ce4d2e35a934a813b1c343a2409b8136000404e533f8a9a0cfc0cc447787fe11da4d6d33f13594ebe0dc8170a75b00fc9c9447780ba11da9d5c1ef0d6e08ca87dc6bf21f511de23b8428a7530afc1185317835a015498b53a787f21acc2a88438886b0fe42a98434a74b19042da53a3a72202629d0c5150b6d4e7e97089b68cd70ce40b745698cd61dea2b2c5690aca17629ced3970db94e6e36e9399886e4e5e9938a06a72b0b04118539387ee1a1c28d8410a72324044cd89bd086d4cce1fc84348b0b100423193328b07160c2e98584a71f142c2c0538d8f521a7433a538b8a3a10429c4c6370b6e10f42d953358d3a14dc99a52a387fe4a8a9c3c03f01314e16359855b087123fe4f488fea70701e405553818d22217437d537f8d22217c37d531f83da4c7a9bec07d0d86159c221537b8a6616da9bcc07d01554dde0cc8197003a043c0535375929a243651c890ca6e715ac2215371803a00640c9536f83de05141a48233030a253c490ca1b12414db6141848301594dae0cf88790c160f7c44b929303894da630d843d0af94b7e04492de833718843b388a0832f066c0128196a6cf204c451474b86fe1d2a9b2c1f500ae08723a5cdd3070a37123a3c14f02d1196e3a5865b0e8d4d8e45788a6a6c321dc2f580cb261a1cac157935f94a6258e513896292cf26a44b3535d8d521b729adc28f05a14d6635082248a5f14bc2ec53578f521faa9aacd631abe0dd46b04a0d93362832105c1ed0086)) (q (ReplayFast.packedGroup 6 0xa8c990466b8cfe113435489a900f24864a1180a704ee476c03a917510724a04335847524b119ae99185150a3a19ac8a75323809619fc990841113564b849508a0904620b9c36d517580ea113435489a900f211d40469259029e50d2689c57724d6050c93a80511a2649f48ba923704fa508a8bac051284645d413991daa2eb014441f844d135201e403a9175229e053c053808d08ea19f492c517580a21aa441f89a900f24cec92c8475014d344e02881430502508a4d4d219048e26a48d68051284526a6130824904ba49f48ed90fb246d15de0a1807924ea48644d4803700a60144027804d24b246b48a790f1056a14741519175264249f44a485710aee4e5c151868b271a4c949c48941128a44944bb89dd0982132409384130bb249fc6898499058617c4184877d0a094c861308453271945d690c844508de4e34130927c9353050c23493228b2b023c1c744d78f02511a119c6a5288d050e0a1926b08d2050c935807d0466135c8784143a2d2050c892806b046643c402692750aa616544d491db00f64644054927d048e09dc13986a9089a48dc8d68439107e19fc99049a98aa601ac0269219057e1adc4d4927d22ea26f44a993dd272f091c05651758aa610e42239107a4b21a4c51449a98d6e113412a9175087116568b48553224a01ac90c8445090249f43548439137a254c2ca91db04aa4f722cac44522d2154c892806b090249f435484391376282c4db92e100f611d492c89a9229e152c1238277263a20fc91b4143846643c40268077014a08cc878916924ea091c0a191ad0b2a111488391db04ee09ec91b927d107e19fc234926b00e6154c354843926434e5c9ae5107888a51440388227028646b490c9441050649f433f8a43136b134493f4595846643c403b84d7809a029a231c6b92751050e12380b900ee09f41398281246e476c93e80710d5626d41a4883f129e4a844908a07263a49643509107028606142a9926b08c6161426a84d7106617e49e14233a2d249d42ca9125264208caa07c051014d08ce03b823327c64962119c0ad048e01dc05e92192712503c15191ad04fa09cc1408233246d503e0538d9900a20ad2119d1db046649f29c6c68b264a4b4c2085389888e50da990d27522d21654892807726421114234944b0902152c935925924fa453c0398553008a1aa49c69388a64311148b492752432091c9908469090211d4935858324fa496403985530d52011433e8439136e26ec9708a0b0822103c36d86dd01920c1c2cc8d4d1be207747135321848e11148b492192642476ca07923704fa0a0c8d6927d00860a8c2fb893d27fe5146234926aa81f0dcc1a4836f19d14c8605e921904e64c82110c69504460efc11045958b2a4864093916924ea11a49358583281d165690c812701ea02f493a93e10b2a160c03e80a700a24c868d682b50546338a2cac0ad22d233b467993210aa616549358cf900fa296c1cd836ea89f0a0c91b544d85c6338aa25c05308ea02a2a24d3e3136a01e48b45447899249faa22c61b0af9510e474820ca88316240ba842d0b06154c8ed923706de0d246ef543fa5c6250aa1ec05308f602a2a1dc63d250908ce0388349046550e622280a6a86f132c9355435a676453aa19c4d924fd4fd6992840f052e4fd29e6c04b0822083428a93cca8631aac12d8230a5d71adc03a82c125d50b5616a85358d8a4bf2296c5350a5950be18a80ae8a7b01cc29e542d92c62572323c62d132227b2084c6472855041e0848007020d50ae161875aa853189c0f25427834a509631381e2a84701e4052541b834a07a2a0cc995124d503e2a98cf2a813164c6795407835a02ba9ffd32726914fd624c80ec846719f441f8232a7db14e421453e18c46072a9eec2bf0461005e4c5801691bb237408253d780a61a4c21352a7857e4a9a9dec10527ae10ea9d4c7910de9464613d807b015145668ac919122e609548be48dd921a23729c6d39f08714e2e0368a3aa54714fc951538580fa25229bec62503954dde24980baa6eb4c0433e804914124b84208533d8b263802986c06d057e1aac11853018cfa1b6a97cc06f25614bae8ba9348a57b1aa499d52b1a6921adc15f9174a54f04149ba8230a2eb26f44a98230a2b345648c1825122e9456612c826b22e1445e971801694b71b2c22149498d7a110a0b9c5e302e5216642c8948921f01b44874a4f84a64f82524c07f26ed291e43b915894871aac99e4a3b8d5650624a3c07f128d28e60fb930094530ffc9c54a27889a503a50dc0632811283e1a59116940b019c9fa4a038efe4fb2500c0672751192e038864a93ff0ffc9c649fd87f24e124fac07527b91d2e1f0874a8bef07b42fb49f390ee4c324f4d2eb25f106a60ce81a88387067c0e141c7833e071a104c1ed0411083e0f6820e840f07b4103420d83da08320d5c19d0355069e0ce81a688270fdc20949e786ea4a9a0e2c19f038908d60f78234845b07bc116443987f210e2118c1ef046108be0f7822e912b21e444a489b90f2226a44bc879112d224e43c889293cb21dc95849e390ee4af2443c877110d10ee1fc843a911321dc444489990f222624d4c45326f924c64d48930932727d44c949cf93ea27ca4cdc9f5139d237e4cd88de91cf266c473498d93362632480c99b120125e64f4897891c727a447149bb93d2) (ReplayFast.packedGroup 6 0x4856827324fa09de136921884e748641238001215a097c11091ac846746b412f921881db000485684450896441a030d3370129000600080ed04e601841239219090649f412a91db00f64f4a076c061048e09cc09d80ac80c30004139806124d601f423693d080c309cc0268001046648dc03086a90d6e49f48ed84830506344a030c273000208cc91b806124fa04ec9b6406184e601340008233246e486413b802300f601dc8ed9125261a252c474847f027a02b413e91ad00c2112492c84b5084a03b429c8297229e011c2fb406180024864990827700f6476c03b9125261a4a84503847f12a226ec03084390dba1534415943b0b6909de77482738c7a091c119923704ee476c90c827322d201c4141927d0d5609f48d690f100860a8c2fb893d25424f748928231058226d231ec00108fe135a2b5c8d51206035a139c00108fe43c413984d7828202b2139c233246e4864123827d050609dc8d6927d23b619fc35589a9127a4a849869125000211fc09b856b286d08ce000943b243209cc8ed82510002135c2418859046620ac31e912500da4f744a889bb0b6a16dc2a6861b087649ac9b984c122d214b49b7914e8c7b486413991db04a2000426b848310b208cc41584cb09a249ac93f8075058208c44a889bb087615342da42738002135c2418233105609ca26bc2331056000493e883b25024a1499a925908fe18f4521926b0892135c03791250b6a16dc29984c50aed290e52191db00f608cc93e9285000218f423f883b250220ac52d85630ace13049bd85d889af290c8ed807b046649f494280010c7a11fc41d9281266a4964990921904d62164415814127b6453c02484d727424dd226bc77d09ae14149358499086e4e7c2074a43846649f4000883b25024cd492c921904d6290c030807d00ee49ac89284492561290e119927d000220ec940933524b24c8490c826b1dd243c499f926b089201d4521927f09a24ac4892533fa43209ac42c84cb224a246e036891a9dd3000423f93d0949301dc09880a690b308cc0008a4924fa20ec35286a925024a1493f885924d529260008483046620ac52491db04e709ec37e879d250908ce11991db04e6292635b86b1288e49aa139c273149126a602182a3264909ce0008273235a1a2434589a884e709cc93e92190466476c128837300020a049c1916906de0d247744a4984e649f490c823323b609441b98001149245a41b7834908f2252c474933f235a0a04774ca091dd14cfe139927d243208cc8ed825100024e0492c933508ee4a048a78327267d4e0611991db24320944000804b27120834992914f062a0c94151928121e214eca034a4984e649f490c823323b60944000937324d601d4524912527ba252c474938124b24e0c8d693890096453c106804f029e0c54192816f0a764a029c4c049064608329c1c48300a20a049c1538184e649f490c823323b60944000933508ee5084940914f05020c9c8d6933f808e0832524c27324fa00049b9926b0906486411991db04a204d42b546d993160e3a2b5c07500f24864053803700a201348d690f105464c9449e92a1264e4d6419f8a490a9a10ea23cc0710692504a139d2190466476c12880010d5609cc935846d09ae4c8436c8a0725424c3423c912500e213648b4927f0ad60b04117833f14914c86000867d0cf626a692c9335250111e6355930d04624494160943284e708cc8ed86ab24320944000807504e6496499a8479250219ec0a093e3289201dc9509125140e1b643be92850c7a141425a90f1123702cc09392a684e708cc8ed80750d564864128867d08924e6a119c00108fe246c13991ad04660c8c8a7807b26b908ce90c89a924fa09ac119807b1dbf0504053491b923601ec9f5914f1dbe0c9c1919281235a014434f82229dbf01ec90c89a924fa09ac055823380a6014492c8233235926a648d807b00024864241827b13521afc9f591ad2702453c12e928106523b7c504c8632509246e0009321123649f4241827b0d7e4e0248dc00126424cd492c831500f648641358233267e46b2119c67d2432012c48d820d24d623a426b8a0904661b62990c31500f60dcc90c9281271246b419e825d0d124c8413d927d272e4d760a093da9237012c224820d12364d729cbc001088a11b423c926b24b24d74025944314114c8699093eaa71301ec99fc05104e602ac990c47f00014c7e2e68580a2eb4be490c4d1380f602aa4d4c28100a20882335c8e914121b6a000c141000115de28593be828726cc206820c800349d490c81430aee49ac4d48d13235a000401b8053009e013492c914f21e2111c28e82a3271900060a18079287249d40a1857724d6344c000927d235a01e48ba868b0cd545d6000927d235a26a403c932122ea4c7c92c814f0096453c99189b3081a0834191944f01494c86000927d235a0c5499053238a3a1042990c9a900f20294053827b08f6476c92c804b041a4ffc49e531f935201e498f894b136e029413d91db00ea1adc9ac933f08714c7e03c92e1263e19ae3359258a63f012c20885150a3a05bc8a7517580f219ae23d80a6800346b44d486a9089a19fc8ba866b246e20fc36e8a09140e4b844749327263e453c0a793cd24b2000418a832502de14fc9404001841a000421b5175a43200dc029804f009a49648a790f10a3a))) (q (q (ReplayFast.packedGroup 6 0x251447f80928677002c19d8010886f117c9f6433b800242b422886a9224a018c90c81292722091c04dc001013642b2138c4c9001508ce350805f085502e600587952509020e2288011899249aa005d27f0466004493e80b921e2020c00591ad243219fc35287810cd626a2103c03900c65042005d27f002249f4103827124ea002c47f8a0b067509c600588f7254249fc1198001215a09c48ed806707c64862138c85d001623fc505808324fe004493e86a504664c0436d86df24b219dc33d883f00be4a0491b833704e2088a005c083017243c41198001215a10dc005809a886f020c00090ad017243c401c8233012e04ac90c433b810649fc008927d0d4a08cc36d93010cee19ec92c928108e214dc13bc05f0851042621b926a8107004493e810922d209dc8d6867f010509de00090ad088a004493e845124d6116493a845724b21a84419805f095a12c42148529098e1762084c0b921e2004493e8001215a1144935845924ea042493f833b0d96132c8ed912500ce0b2c05993d91359020e05c90f1002249f400090ad08a249ac0848039046601940498001215a004493e845724b2116493a845124d6111405c90f1007208cc47c88f711d24a8410680830ace14c426082768a6312c42988423226a1a748a783292501020e008927d24fe000485680890106158a2b3c001215a004493e845124d6111493f8a5b0996158e8ed89ad224909de2b385630bb1042600090ad024a216205cc01124fa08cc00090ad01721114228845908ae49ac93a925900b212d40768833084a19dc32c869d235a145429c833b250200f48a791690652051413b820c817319f41198001215a02e48928063013202e4892927f002249f4352823311ee23fc50a8a0b24321e0408486da817302e4a1b49ad859650c233ec0b924d60004856803d007e46b492c86a101db117451440b9a4fe004493e86a50466000485680690172048c21b9339137600dc50580ec81730004856806924fe004493e86a5046602e402c92590cfa4e6442ec01124fa49fc103c781243102e600090ad00d249fc11980b9224a4eac4de89bb1202282c04c80ed802249f41198001215a00f401f803b235a49648a786a1096a28a421584710a7e49d45139280817302e400090ad01da00fc01d9259229e12d49e240ed802249f400090ad00d249fc3528233274500461198001215a48640088207024604ac87884cb017249ac03480ed0ebe496442e847d24ea26b44da940d229e13749e249ad800242b401f80ed00ae01544d691ad229e1a2c991485d800242b490c8207025643c43af9259007e0044265926b01da08cc689805700aa46b48a7868b135a4c8c20892750a2a148c31f928110ba16da4d6c001215a00fc07680691359344e00090ad2432081c09590f10ebe496401f8011099649ac0768069046602644dac001215a4864103812b21e21d7c92c803f0022132c93580ed00d202e4091823324fe23e447b92e111d24a841f191db0c9a46b434593f48ebf1a4c2398a28840f4864119927f000242b44da926b00d2344c22280ed089e112c878927524b200e423b914f220e23e447b88e925420f8c8ed86bf1dd246b415189a9040e1a2419192810ebe48da883c001215a43c401c80929a2749fc4da926b243208cc68992eb23b5344e689925924fe26d493586af000242b41198ee9235a00f499c4ee980be1932514c0591451344e93f89b524d61abc00090ad046600fc99c49b5899600423afc27926fd193613a822089ab1a4c23644bd89aa50021f1c6b12729004690c927f000242b48928063058604a400892370c9a4a84993890907c6476c35f8279020a02cc87884bd24d6022416d82408ebb04fc074464d802248dc31e8001215a486409480630466500a31ec001215a00dc01e803b235a453c19ac27f0d2a0cd41114011800242b490c8129046649fc31e90f1002200dc001803d007e46b492c86950c9a23dc04d84451451193600090ad02520b0c03193f0802318f48788001215a4864094927f0586018c1198a4311f223dc47492a1264e28541f191db0d7e12f49358467002219343be90fd250a46b40588107250112f607693aa87c71ac45004107864a26d2058c69110ae1bd2008d21924fe40b481582330586000485681290c7a018c52188f911ee285447d89771212041c0828011001e02d41f1877d08ce02c495088e921e2184c1ef8753112e4f7452e91db03ee022487e91ad098e130425e92590d16083418b895a87c723a4184830b0c9a0f8c309889714ba29844b0895b12760ac418b81c5041a0d0c32483128c9b1d74326875e8c7b00048569219025249fc1618063046600e4059863d1487000404990ac940f1a2c20749b58d120832481d28510ae4a02248c4910e21023e047838a84ef50fc0af4273a7fe23da076c001215a03b4225805924b108ce00090ad04e609dc93e89b5120643c402b8232936b48642228247000242b4129826904be476c91b91ad0d7e017c34a86fb24b221a448ec45524e9240e13b927d006e00641238001215a4864129826904be04ac8ed9237235a1afc87d805b0d2a090c8b4914f067e01940a2809511ee24740c2854d02ba49ac2a9927510d211f437d48598996449241dc6bd10d211ac37d463da7e223da236c461084d09de000827721590a0e365824084e7) (ReplayFast.packedGroup 6 0x12a2008c05b0021042602d821c820705d43f8836c81ab08dc16b40b9825a244c49c40498a3a01249678410815f11bc9c2408f820e0c94047409b80c64ff2041c6b7046101864d4812b2681015e04082d4802305440b4400b8c322292000c00b09a2000485680b923b6015c008824d0136016c8d6401180220004856912500c6018492c803f0106025c47b92a10172476c11080d500220004856912500c6018492c803f0106025c47c88e925c2015c05c91db0c8a1aac208927d0a2a14ec8d6820d062a02bc90c89a9035a43c206ac011000242b4892806300c2496401f8083012e23dc95080b923b6035419f822d057e486206ac011000242b4892806300c2496401f8083012e23dc48488f925c2015c08480d5037a053432284110a2a4c5c87880b3020505360088001215a4494031806124b200fc041809711ee4a8405c822123b5042691b8011000242b489280630172476c8b48349149e486206ac057029e004400090ad224a018c0309259007e020c04b88f7264e02e48ed8193032e021c2a6926b0d6e10e2041c14d22490046030925900160004856844b0021018602b80b923b60004856912500c640ac816805d00c243c404d808324ea11dc29c927d01aa46b401e8109029a025c22284b52269053600082232159042633f803d0d56018c47c88f711d24a842fb820d143650c4a09830d058a0b24492895f055d035605c91db00ae017404d808324ea14e489286a1086e10a4935844522e9026e02b80b923b60004856824d04ae096c8d69237066a49f2041c06121e2020c3af927c81070004856912508b2088c04d80b923b60004856912511ee4a84041927d14364862041c0610ebe43c2030c05700ba02e48ed9125000242b4030927d04b61aac08492a3250219ec041927508b220e41038a0d0db9020e030927d00ae017408492a3250219ec05c91db000242b412d9125024a02cc01c8063001614e421484250d4212648d680d511f2020c04b40d5800242b401c890511d2035410681a5285d042622280b923b60004856912500c249f4355825b040e23dc9508a01243101868928001215a049401c80570172476c031847724ea09c493586b7089e05340308108829b015c23b9275000242b4138926b089e02e48ed86b707f21a4c00586b9224a02cc01c815503de018c815902d0f261be4123820711f223dc46c92a1264e08c49ac853d08720b14164830f0a9e05341da4221a7ba486202bd219229e00048568057246e02e48ed825700764494031800b0252024c47b92a127ba1adc0084057a29e015c93e8221243109de3508276844302e48ed8001215a096c01d912500c604a4a02930c80af02e48ed8001215a015c8d6824d0076449403182210126088e0949218844302e48ed8001215a015c8d6824d00161ae401d912500c623e447b88fb25c223a49508977243204a415f93dd08be08b432286b725020cfc106926b0d22217c18a822324ea088422287930de9088e00586b908d61bd43be830b07c20e92110c001215a00ec005932324b21184231928480af486489280b923b60afc00090ad0252094c13f86950076018c04988f911ee4a8448493dd0ca21adc935883b24ea4ee448c8001215a00ec05c91db03de449403188d9016643c402b8223062a0cdc0af851f250102e600090ad224a018c0059219025202e419d927d044248dc31e90fb04f219ac8b49281086a453c22f91ad0d2a43f49988445105621a404a927511f223f428f92e111c216849c985530a6d117e12f86890652117a21ac33b24fa088491b827921f602e490c800b0d8a0004856853b235a097c21a846724b114ee02d833488cf1a4c23b86f908c214fa21ac33b24fa088491b82790c7a02e400090ad224a48640948063086a251447f8097088a115437e886924e910d600580b9067649f411092370cd64a04344863d264a0cec93e8221246e09e405c92191b120bf41f78d7c84430cec93e80b9000242b489292190252002c362806304d208848d6803d148623e497088e9020e4a042339169086a158c92c831506461a2c8a789a90a76501c8784467810a0cec93e8001215a48641348221235a00f489280630252290c47c88e9020e4a0434892e10172002c36281f70ac60c54191914f029e119c37a84450ace43c44d4868b08e649622b3c56700aa496434593cc88cf08848d6912524320cec93e8001215a09a401e80630252290c47c88e9020e240a110c001215a4864134833b24fa02e4892812900161b14031869504ea4cc44158ee924b20fdc01f8a4311f223f4482898b08ce0214110824300ae016c19f90f1229e02cc6c48ac3071a0e2c46c82fd02ae034a233c33b24fa1a5400580b904ea4cc487e8001215a48641348a0908ce14fe93a926b0b0645a42a98d84886b000485682690d2604a4031803d0ac60c8c5218325229e23dc94084770a7e0174993927508521114230843524d519ae348827910be4cc229dc001215a00fc28a853b123a10422b3c05507fe14fc01a842b01be05c22b1c001215a09a401e812900c6024c47c88e9020e4a0447b9327041a19143459259021202c49424109800242b40318461088a042229bd25908c249aa298c055275d0cee298833b000242b490c826d224a04a467084e91afd0d860428361048514c600090ad08a209c4935445f841a)) (q (ReplayFast.packedGroup 6 0x1c8c444544f8eea19d2a25c301060e3c1aa24c2ef0fc5511e9d481e6a7cf1cac9f3544391664b9aa20c0cb025950fe409939ca8770f3495d543991e60fa2a1bc611038d50d64948530a8671da43cf5431902e3a62a17c73126c2295c1d6942191e60faaa0bc17f0c220712511c72114460cae390832aa80717bc3c7481793ca17bc52c878e847719d4406823b06d5203640688170ce94f9e06582aea7bb022c0975389887a160a030c25f00c1117e023845e943321e450c41b9808e06e29c2c481271134ae1298d2aa687019c9a15301889e4c0233ec3dd0cf94c8e3449384a59f0bbc991403b80764b3a9c6c07f27cd4cf6025938c90fb167499e487b80da4f72385c87d0e151e9e43d87a692b307cc4ac431383e60c4a14ac1f10529237e0f888de91af07c446b495783e2255a48bc1f1122d12361fd848c92f30fec4bc497b87f625ea9d6c613280509fe1ec827e901f1884407536f80fa4dba503c04b140d020e03a80828d53179c35449fd88aa4eb2039c07313f9245648a88848d5f1dfc35782c30e061d6a9f8c62327e14f5e23d93d694b7022452d468580be1a12a09c3df252a4a443099403038a1fc40ba858084731dd411c82d8a823177c31752858bda4a12a05c5ed28164a12a03c5ed07d2255494254058c26292c52b9295252223cc0e3895f05861f8aa01c3df112d500611b836884ff183c13f53ff85f60f929fec5e90f1d4fd63099295252207141a688968a6317b429853f1823e072a9f6c60b0c594f8e45d88a6a7b7234c97353d38c12178c31653d18ed222cc07953cd83224f822b0c56103890d3e9488899112a171c1a78924a78b0dec1f651178166010488b491185fe24429e1c60d10f218bc50c89eb0e9a4a5416d80f5038d4eee31693b9a21a225a9d9c3d30eaa0bc423153af8c4a22929d4c76701e54e8e2f781aa901f1dcc40788a0a74306ac9cdc93114ae22229ccc76d0ce94e5e31381e6a72b23d40e34531819206aa257c76911450eae40793ba86bb12bc25d85d886b70d741d5835a8373147c194815e80ab01540dc93b30a614dbe234936e8b0b02bc30d846f0d2616149eb85f90a164fda4a4c04b0d161042236c69308c211b4044842912924e462fc848f0aed4e2635f827b232213ec37c53858652083298bc68b262d4e0e03e80a6a62f012c98b532580961a2c9925317881e4b4c992447388e64c5a9c0cce702b6337222ec45d262d4dfe9748888a6f712cc41953758c8623424cbc81f06e106fe0df81c1132d4dce09f84bea687094c15f834901364d0c116536f827a0134054536d83de24249508231045a0404328817711a94dae30981c6a68317bc444533fa52e0fa2141c08905054ce64b189a2a22f445c0af53378942287299ac8110af94a9e03692a6a61b1a64029847526194cc63b582d8886b184c21a4d2b80ce50141f14d1f9a3e4c8c68782e71a554c8e17182f11a29347e68593231a3d4bd697a8742a6470bf468d532189a20b5a04ec69901391d1e02e8746813b12cc04e53178d324c362598426a60301a41318098a5d74cbc20752cf80ca024a50ec0b3024e035a509ca1313ba103a4ddc9bb143940b6306902ca583035c0038092a5630f441f452a381460a22942c0d103554a0620284010afd49fe2f092bb111149f630f88190322160293ac3cd06aa0fa4935c98513411c3e38785d8a4b307dc16b523782ce1f842a352198316063c01a51db8c1621e40ce85e3132146b62c185870a1616da8bac50b0b4a150a8b4c60b04e2453e886862ca26b178c3c7427187b209c2892c5e30f1e441e96d862ca1f7178c3c790f1a5b618ba856c2f7012204ba816c1c72057058c3164ee9a5224a541ef895f038e1d3407a84da9a27186ca0b84da9587142c30d843d0b4a4da42bf87f102ea4daa3c7c0c7035502763c7809c949f478c8f3845520d5291611b82dc8cf721dc33d4a1b85c6286a521c77905b928a6408861d1149289e088876b05b5066e459881103352896408939c93e7177c47589f294370a3c1574a0d846e0dba505c8b914131da4453467b8cf622224ebc23705b111de1c08476936b4a3444b423f8d9208fa4d6c5e113c5266e14782e526c125de040823c92e31d544afc3df0c26226249bc61d114d199624b80ba8ad319942b4432b8bd6222214cc2990655247607a930a9207188445348fba312486c10fc69b043d217640988a490b324ec4b846fd8e46279406386fc907f17742cc862884e3182c138483b851e0b9c15747378e5617ac44147318bd627ca37ed35f05651b7e459876926cd1b7647189c68db71cdc39886748a57183c29546cb87a6225a354c7c1110d1a9608886a18ef20b6a33fc37f06060f9a33ec755113119ee4c98a548cd72454443463d8c2609e22fbd2ab1111159e0cb84a28ac7261449b454f8d8a08fa29fd291113114ee12691bc8a7324c44eb453791e62912295c7f3112d12d636a83050f111296285857e88ef1eec421446b82aa0cf2233c75508c7289444c44378b2618c221ac3df112e4a4c0e3442582ea4b021dad29b13c50cee2858540866f179c19ac7b5110d0c2e2e184a885ab1ed495242c9a58a221a158c52b0bb109fe400889684f30f64138c7f5112d088e186892484430c7c1584207840e129210ec10d05b5081e4e6892c832f266c52a41518d3e087a0a6ca53139a) (q (ReplayFast.packedGroup 6 0xf7c48e554fa8063682aa6c53114b20caaa0bc3d7282d552e3db9490aa93542c7388f27102e3eeaaa3c92925364abcaa2c3272549158e0bf861106b2158c0e25543aa16373aaa0c1fb232d53e618694ed851e500c1ea887729f14b360fd94ec865f4b34197553faa163f04a6a8fbaaa7b1f7433a4ebb8bde3aec9d1544f880a0ffc2a047cb915a52723e3cf37018e39ea324c7cb0c921f1a3b7c76f289d54ee26d843d0a0954e606390e0a7eb0f649fa8926aa6f184c1ef81c4aa6b0f7c9fa536b87be4daaa99c5f9097e175c2a44e03820626722cdce331c3a166c701553192aa4ffa0cbc4a7032e1cc2a97d45306ca4df2a96c72b1ffd54ae312811f27e21de49ce94dba9b61374363429f853e2212a59d4b31be511ae3d7846a9ea738c46d088171a9d1a4634a869106793ae675c8f52a8ab515479b82ff1fd554a61e081e8aa4f1d3407a82dcaa4b5004a91c1c901a9529646791f08437086c19e47dfa94a22623e8c4950aed1dde400889a84771f7c3e8823a831b1dc43bb8674831306340c48034aa43047c9f8951b010a0b5aa8fc3d90c264eb41a881c49d333a5473987f51d315476a8e8ecf05fe3c1aa8ec2f7060a3d32a8dc2db05ae1b1412151038bf2440aa8cc0f52799545e07790e0aa2b073c6f947a9a722401237fc7a90dfe1fa2a89c6f3014d31f663e8c810069544695c860119013a463f085fd1d21040e30983df252a4a44081550b8782542a75ec7f10b0d3a5e11382849d230594a824e618542256a724c287051a01ec97e4a5fa91e0aba4b7ce611d2e3a4c391828f05ca3a6472483dd0eaa3a44168896b12de4a6c52f8ebd11113a463aa8877051e0b9407a8a2125220b34a638e73279a3a42510c72314421e12166c3dd12d20b32a87c3e103d154361e983eaaa17048c115c3b703d108a611582290db9542603f8192aa0f22dca6555058b4e4a7a7a5d4c727223d2aa81c61f03955406409836c9f033e1478a88171f01525e7c294971f0153fe95583eaa9fb1d344b254fba5564a92a74c3dd0eaa0b427e8c6d30f113af62dc88989d570efc6d048db87aa0f747e8409991b60262724ceab1d7a53a472494fb1d32535474954fb851e031ca018927125a4a544b1834f25664032755cf531d5653547a654e985e60b947a65491a922500a132c26523793aee49894e89c93392475d548d9f0a39a4a48948c9d7b0f6c1ee8ebca9f3067449754f79176240aa7ac92d12c60acaa76c92d018e0a3c4b182aa9dab3b5417282eb1d9d3b5676a82f71e291fde31292b88ac325541f445098fee14243088560a897512c77683051fd5460e24285048a7753b48c1853b20e553ce07a812ca9db53b412d826722e15206a408df2a9e313449be54efa0f247041269188a9db41241279058a9d70d640ba93f0a9471fc40ba94a284db09a4136825323891eb6288880b0fa21eb2a50c3df0c2652844af529387be4a4a26cc4d90b05515e03c9456a74317bc9d054e994ae220aa73d4ab20f15396948827ea9c704549f054e18246078aa6fc5cd0ba2136aa6ec79d0ded536e24784daa9b312040534825a7222092a3dd47b21c95336a668d6ca733147c88b480f8c42203c9cc88a6a9af18441ef827f02fe5282a6ac3db2999534e1ee852aa9a34724834826322f51b0603c81988ad31b042b48822a5270b5c16c80f50e9a4a4c9b554cf80f6090a888d0d920e204948884535851a0a1c03d8534a99b1d541a79293a526257aa65c813275d532628d9228a98f183c33e54c5a0120cdc80154c38246079aa60c819297f06441b654bd8ece2592a5dc61b103e52b2689c0851a2552e611f92e5047a02142c154b79166240aa5ac12303d152ce6f0837b1b0d52c69a287c89473189451c54af903e22a2a56c76711515206a408e329273258c49c52f18ed64bc2a55d0e1024a446aa3dc125210d084610882b494371c94800473d8e7a0ad2364ca1b12c21b22a18d4850a6128e651c947b28a5240e3b389029c9339247554eb9a8624032724ceb9102e3922a54c6f310e9529e7e588171ce55296a1c8a62a9474eb4a50d2930389040e9d681030389527e2e785d7097d519e49482fb0d93267c1f544af8ed212bca3386c905b152763b480f2a8bf0f4ca4e491d92be24749b5434f8c26517a166c34f059952765258a5729374fd4a1c549980ee02a2a3bc81328ed525e78a88171cd14d9e391828f05592596459936691e304b44788964a91b3c54a018e68a87f52347964115823604529edd43f27b552561ed81c6a92717bca4881a8a8eb0464a3a543781f60f6ca1b549194b24a92a47c96312595236a018e72a9171ebc4435489882a45d2a43c5fd257109060428240a90b25541f55483a52e0faaa40c3851b0d51fe0b281e8822b045401a4a39848a28e4040937ca71316ac9c4547d85de0c1c7c0547b80ae28e404281caa8f302f49d154778c4222927a7d0091e9e205c74a5475822600d2a39c8ef134532f65e38bc90ce932e665c8cbd0ce951c63918f40a8df51547ff942f1e9951b63bc92f103cd51ae408941ea73717bc9cd9402a8d324a4a01546785b2519c16d5461879e5182a33c081048551964aa83eca8c70beca175461879a3d8aa2fc0fb038d51760428a38a8b74a5c1f25459805606623d5c7ab0ce9515e03b937ca8ab0c1c17d8f4ca8a7189445454518bce) (ReplayFast.packedGroup 6 0x48c50d921b12fe53b47c287231e2925fe4bf81e694374bd475c921f1d0a48743db87551f0925fe50d897f0e463d2c78a497f9f0a1d5474a947124391ea61f0945507da267c94d899d25220f4c805900928de531429587a892df1c8c956453587a64a6c29a896f1b4114d6807852b200d0d5671b8011079214d49b380112a160d544bf8307078a0f4c1f5899f25362674948897f1f220dd46f04355a6ce14d4a468011078a0f845aa83d3060e0fb44ce92910246079c4cf929b2a163e441aa8f2d1f9d2d567e59551133a267c948929b287e2d52a89c61b282550fea858fbb20161aa480183c520164e44a374f919f7e3e44793832b04fe1c8c7d68fb51112179c9c88fb0943750fc50d8f509e5b4a6c1e98f2d12df1c8c08f88890b724c2c44c4535a6ce52347188307046e0f4c1f5896f133a4a446b6839b0a6a1fc440c88970c1e389a803d00729f306449f8548d80220f24a46497f92fe3eeaa46d367291a51f4008950b1c6254344ce899f253636e41e294ed8eaa48749488eb9243653b4a1f87231e963c9aa76c8791f9e3d4414782cc9e971c8c3548f4b1e895386a6687eea91b4d9c1cd8e3128fa54344ce929107a652346dc94c72982389aa66c80b0a2215f2a61c5fd0aed529e147895aa94717ac4f1540187365002a4bc61b2a754d9e008951526ce530aa47c23707be184ca0094a306d5523671b94cd1b714d9e1dd80109d63542c758953f1ebd0c7e4b0895b063e0ab218bc72325360c5c2df88889d734b1c3868eb8862f0a3c43b896112b60c5c9b3547189a24f32800d43f20023d44392900aa87f50fc3909470a87f54b47a6526b861a0f34aa8926b06ad50e61ba945aa85b4a5caa853dd87360daa93ad559255d279e1ba89e6865f0cbcaab5259805a009c0904e9990223a62806c813115127864f08804a00b16cc2b68f4e87ab1c4c15a422387aa088a7ffc3752aa10cb6186832c8fbf0f4c3ef491d861a24727e6cf8111313f0608f92589f7b544c142491d86ea49d23bbd295252224721aac30d06a9061e30787768307061c00481829f0f0bbca1847a7a55e4a940aa87a69f07555c52c86a89f0329745318f7baa8e50e27b1c1f503ee0a1a7a7c4d127c1004600894b49ce73ef47e08f910fea3d7c7dd82f30eaa39ca008c3b900210cbe0ad832e9d7319643bd4e998b4e4e3a74ad00b298e401a742cf8320120bcc3aa921c9ce748742b492209ce30f4c734c38107d12d5e4ce92910a552d56806827f200928861508924930b0eac39fc5ff0e7d25fe1ba8fca85330a646f9496f87a6184c1f5899d252a4a440e293ad02ea1fc41b8496d823e03523ebc0ef2a711cfe39f87b98fae223a3d8c7b10f72195a4b5c7d9111d24be45693a891cf22aca654011802252d2155c323063250b4155483b9076523c9424011877a0042168c755252225a4a6382d12a323ed246dd297282d224e11b837091071bcc1454825846e209449d8a6112be1d3416c4825a6d603d406a47a78f5e541237fc1752801004600894e08b9322cca654299870238ca146c5890a8d004600894b484070f349ff4011802238d20fcc927125624944bf82988343249c496892512c61e9a008c0111a9e3684a858dcf2a9e500a008cd8703f2080c6a7950711963ae42e48da10342542c40b939b29221cac3d787c11ffe400c2fc828d292e08dc29a884f109a0a1c342854700221502146d403125a258c06382e5051e0f74155831f0dfd080e0fc8d87034254946a78d8703f23684a01892d12c6244c063950703423d4c37794c104063e1c7bd860f2806249c948939b29221c4c3d7828d0f3d1e9e1d983170555080e172828f04060aaa29ad523141907e66c38da12ac6542c0fc8f5f1ce20b9414780c7280624b44b192b327ce559c7dd41f9aac61e9c0fc88b71196525c4b794f9294d07e63d39563034220947b18e73287e0b9414780c7125a258c95982af05563f2c38981f90dde14d43cf48259a9e0c34ab194ed1b711e9eab1948d0f4e3f34aa58e728f4f0a3c18683d51a9e1bfe43b819d125e500a1aac98127e2047c0ba82d7044e0d522e4c8cb2a91109645b92e682b3055c0ac88e6851b21b43a687f11125080e0fc93dd05190686a858da12aca06847af8e7105ca0a3ca019549125a258c9f39566834355941b983a1072e368437f88251cd239cc1f98e950f6e0f5418682e516ae2d5431280f3275e06849d4874d0fe203d474981cb084a28820d0c3d5061a0a3c43b80f3275e1d343f882d112d625b44be929b12b6261419685c90b7e06840d183570402080c3d388830e3608a2412cda1018e500c496893112c6295c7a793a91f020b9414792b31c611bfe1d083971b42523417288db051e55a474c8e950f6e4d8474283f3243e488441286feaad321dc0ce9403124e24c44928a57061a4afc7e652f58d2e4bd27a7c8bb257e3d3aab2c3a11b42542cab28e712a924e6c395956789c23eb2ab2cd4f280624c452b92bf25e23d3a76ace351daa53841dc9563a5e23d4aab0c1fb2abf43849b29188aabb1c8c47d42d38206292c95f42cf85a60eb41674ed59c6a3b546a7554f9c664b364988a57257d3b561dc8ed52a86553c6dc92cd1b4152367c187b72919279e4f3926b07c9556e95791972ab30ca495247dd8fba21d2aabc5e92aab056c0d45553933e55461e683e8923b))))) (q (q (q (ReplayFast.packedGroup 6 0x23603a808ca7870f7c9e141bf833e06fa9b6c06b26d93ba63098ee8a6ff17849bf55259bd6165c6f7552387b23d82463c4ef118d50161e794048a7f182c29f862c9ecf0f4c1e783cd1ecd54766c195158b2e35fa4dcc59d1371543ea848c690b16318aa84c5910b2e32422b0c5610355525607d8eb4a65b18349964a5994b21cc2a2bc0fb2929399e2988e66a223186c2bf4eed8ba63bb2043c0870885058e0b1862ea1e3183487850b793da18ba81dce410b3a382a81ad111206a40ec09590b6a7774eec6765409a81233b2916d2ff0af9112683d844920f948068fb844b2401489e913844b245941ce8459457214141be839906d089241ba82cd0590a9140d60938129206953fe2eb85d10a893b0e7618a60a7734ee4317453f8a7e27aaa7ac62d25ba157aa76c60b0d95531697293cd14b552ce30583d325ad52962ef85dd1c195236318948189560fb2a3dc3dd143151be1e98a18a01f403c676545599de33f467d860b13e6338a411c4050ce2199c411857c84d709bc12cc26b04b125ce1608972a4c3182c317524ba8aa492c2259260a8b3515484594578892425aa2ac45108ae48faa25d1e720e2098c8c0543f8bc2177464f54098b2e33c29ddc59119e5231e46388cb271f189ca9448c78c4e3b549dd88c7271d4eee31383b7119925ce3588972a71f0f0c4664215842a017419e53679bde162c6f8536587a63d7a97ace230b1638b2962c5e10bba388a740c5e30bbe177474052bd85ea502a831c62303cd09b630593ba84d709b4831825504d6416a831c26d20c6094484051bd87b63ed27f6c1f51fd94166419833ca01f167467c5009884e007c33a5007a00e29f41718a76a00f0bec1778ba48e9319843378748a0070f441f54e878bc2178c2ef8e869ff7006c00c81208a67502467c42b18a660ac24e9c9d30a493a362f085e30bba3a3276ac4ef1da93fb60fb82849fc724a49424fcf8d32108a0b1c16303893ed6306902b0389386e1a4808e84b7096c2c985991c353e6e304862c84df35fc2ce8d8a84b738ac2c58e2084b309648da91bd04de416212cc25b20e60964835425b84b6095c8f44f91879a3ae276ac3c111763b4e31381e89a0f178444342e985d2341a763c5e10bbe3f8a761c9cf0c5d346e95583ec9a0f346c76a8d071d8d346e7888ed305ee346a174cec305d13e166b885991ad13d7ea7f88869ea74aec19b4eb78c1a0f449ca4357879a0d5a75ac3db20593aa65bf8b6d0e622e42680ceb71a023ad44cd8ea89e9b04ac6954d0785c20b946834f4b8bc2177c2ee8ffa9e5b189c78ac4ef03cd3c266f785991bed3bb62eb84da90fb21f471585911c0d34164e7863085d30ba468582f51a093b0e17d82ef06023b0a76dc2ef05f636422aec6090ab9340e011945885d30b8c1748d029dab0bac1708d0e8f9f1f3ca9e4eb9a90a4a124d3c3d3134e14aa3e9c5fb0c4205b444787d30ee6229a4b5c5fb12d53ac6068872529ea4a1241dc0d10e4a20ea0fcc19d02b607e4aab4e9583b233d21eac92925364e8c9a080bd07a93a4e33e92c506553a1611b811105ad1ea6962888888ff07ec7cd4109821200461dd80108533021497e4109824604240f3402b80565422084c1090022073ca858299289611fca6587a888ff0ea4a4091f0853300441e2829888d317f42a142998022542c08481cf01e64ebca2a8469053247c460a83a488d3042407994f1039200440e79455048e0424091882b299628a40d981af2956450483c94570d82007405386f308fe11a423a92152422481c95e91fc9cf7532c51481989ce751ec88e49e7879a279a008c12303d20ee40084c1586ca3d3a015c02b004a04823d5d2b90f56176250dc031004e06541b8497f8c4213244534563864a0c8c89f4011a96a0ef4008434f8fe20c341eb85628023048ca87897f1fda3fac73d8f372a1600441a78f9a92ff00441238ed491f717ec2a047c78646462237ec3750d520aae955932a834306740d082ab034d0d3e18281fb0df9042671b8109078a0d3a3d4c3a3296647c21a7c12303d20ee408441878e9a0f640c342d187ba0d3a0ffc61f271d0426168950b2a3a1ea40848fbb0f8e07fc1e48fbe83ff0f4ca858f2707d6267c94d899d25223b6c60b8c15285e1c8c7d688fb111222140ff85b90bce1b2c44c8fb10f461d3c3a9939113f23ed451587f30f910a761e487c682131ea4168897f079204220a8cf0703f63d32084d51d07a60fac4cf929b10f2542c50d8da120460a7478481fb231223ecaaf815102120a8490f914116ab0c844ad429da536408c39188fb110a0ca418f9141053a06b48704a1baa3a542c7838f4d201607eca3786a92312400c10fc151043e4d9434281092a6525fe3d487c787c252d23d4d54305a25474a8587a907763bb47f58f3703f623ec39183c91fd91ea6168951d2a1600443d48f370f8e55823d4c7a9077a3d4c7a847a985a21ea4a8e83bd002207eca85955d1c691ea6008951d2a163a4c7a680c72ac114d640c8194865f0c3419742d185a238da1aac2cb23810b46123936706aa0b44a8583e105330a646e74291874a47c2060c29101820aba168c011079200441e2936707c20d54a85812328aa0fb44ce899f25224a6ca5287a905a20e941f0853503cd0b461f0945507a6542c4bf8f5f1ce63ac4793828f05a125fe1f094552522) (ReplayFast.packedGroup 6 0x24a495740a98dce1b940548e0482a3182c76186ca81531b940088df512fe2134424885506fe48f4426885310aa1a3c37386950dca1a4c374897f06fe48cc9149239232e111c22a815103f648bc84380a926de0ad47a1498d8d261a548d4919f2ac21154057905692ff1ba43728d888d2348cc2cb84df1fd502a68439197245e0ca403e9143009e138c05441518942421c917936f21c900961e483c312d60f1c39f888f0bea00947f58fe11f3a3ce47ec8eef1fce101c0fd8597233500960128efb1cfa3e947fa8f3d1fe60dfc0ad81fb01a244b402a90c8804b009472a8edd1e063b447808f070b2e056c0688407228a01548734025804a0dfc7dd8fb312fe559a012c025079a2634699869102a2165c7d94d33a32a462c28d8e8b1e8e4af47fc498da44a463c4bf81fb1e8e101c7a1497f9f66101c7d74025804a48ca0a8c1511f7500960128fc90b2e3f2a012c8190ba200943488fb70b223eea348c1fb02a2165c7a345d18d8e296c1b445958dca38ea2b1d1c708aa4b7c8c5824d23850e2683d851b2109004637283bd1a6638ec00888531092215437386950dca1a3c34985951a6617441de8cfa80232134429884910aa1b9c34a86e50d1e1a4c37485951a66413c2e88091002202b48554025a316111c8c64023a3aa111c8e740118dce2134429884910aa1a54372868f0d261ba42ca8d330ba202b4827809120ae421c0088617109a214c26f86e70d76212442a86950dca1a3c34986e90b2a34cc2e880ad0cba413c182809112fe0ef41f0882b04960e2440c94d125fe4b7c12184a50046009400c81dd01d605ac8178691077241d42b182a91e510e2612580911052424419f832529a24bfc52d83892112410c2a98e2c8713146c3248a33131a0e224bfc813015a25fc9738ecf047e4174125905fa0f6111c83e505da0be111c82e508382aa151a008c6e5109a0044429884910aa1b9c34a868f0d261ba42ca8d33209e02442e883bd015a55e485990ab0a3614142c88e23272238b2827c3bd1c114136306862f221a4eb22e8c3bd1c120ee41de8ecb0ba20504a2582f91b4d17461dc83bd1b4e413417c83bd03be076471a8d550b2e3ac471185d11c2d41361de81fb076e3752767d04d088e413a765c3bd1c7534ce2ca86e50d2a1b9c42a8853109a3b3c69985152106077cabf8eca9a1334248d45083909a214c42488550dce1a5434986e90b2a34cc0568ecd2af2146c85991b304c648f2699d5731d9e1654349868f0dca1a5437388551092214c42690831a66387c1dc83bd0ba255a40ef90008ba317442fc9372aad3151c0aa95692b0155e6abc9094ab03178431789ed12524abc0ec8d50aad318340e98d6e9a673b346998e1ea38f1154227922304c646628c9d19320ae092c8435193a9a2425452d8447213d42468489067088e296c84e4d338a8e05543f891931c0a38a42c88d3303ba075c6a88d6f0bde06a449392952522505c6f18813275a38f28c9c50b0a8217c42fc8504a1073b3c37486930dca1b9c42488532106387c2a3804f0156009402781d9076e05a22e8c5d70ba215028bbd569250534ce0088d32a1071ba437380aca0cb384c6d180d11aa1414e8bb90532106092c8325177a326098c12b9176a327464c12691c6aaff387c71885971c095596134826323093b3e42688550d2a1a3c2ca8ecf2ac955de025824b2afe47844a2851b2ac727742094ecf909a214c42a9577109219dc37386950d1e1a4c37485952ac63b3aabfc20f04960c948f0557baac24754125922eaad7182c9dc55638e4655ecab584f91b3236842c885971b3e558c6ce557d8bf21502abdc723093202b41dc957b19c61c8c048909520ae421c859932f8096146c192932eaaf71c8c6cc5579a33e098c9145577aae61c8c39095758772366a997d32f082555ce2ca868f0d2a21544269564aadf48e48d7824b23b9559690d923904ba46baa8aca5b1e0b206496f4ecf8b2a1a5442a8853109a3b2a766d2332352098c8554ecba35248cc684c25d2421165637486930d1e1b9434a885510922134ab2956f09be2134429884910aa1b9c34a86e50d1e1a4c37495652ade0f8433b882b1e0a1654ab687231a12545441583e12ada1c8c68483b91d923b2c2c885f906763b32684c0111d9e3424ab5c0e50569165624c925524f655c492a87c1246646a41f0804b0b2a0832782c84d10a6212442a86e70d2a1b9434786930dd25594ab783e10cee20ac77d8f071e0a4954ab98f03081246a493d92330f8255aaab9cefb1e0e3c1492a84990a2a55c68d4927b2466012c08392d3a5a6104a782c5970b223c0cab18f04aadf36246c0872107c220acab6d283247246bc92d8325009655ae2ca8106aad349dc28d925aaacf165c92a5345a68a1922ab2c6e9077a3632ab1c5f9067555868d28447233d245617e872312294a7e2f885a3253d557e17e83eaaabb182c1e9862f13d627b44fb9291253623cc365888707d21fc43d7837310e155669f6826d13da27dc94d88f32a9f221c41883e8aa932904443554385fa1c8c2fbc5f707d554b63c288ef13e126161c0952c8e6722ac4b593af0e662612a9fcd05134954f645f896aaa77178c66e55398e661242a96d481086d54a61ef852aa40318242c9862ca3e70f741364451a402115c22891f2a60300f49805323808e4c8a332c1170cc9)) (q (ReplayFast.packedGroup 6 0x1ba4012805500f61a3c05490950217113c22a919f24be48a4415803d064a0834047893d12860cfc9508a2f0f8a193c92486c725be473c23c9162815302a4857845524b502a641580a9089e1154914924924be467c363803d22c6023c19f834925be473a054c7230e42415c85990950a364c9402592d280f7015437486930d2a1b9c42a86bb10a62134054807b2af23b3422a84472326415c40c824b29a2427c044824280f72134429807b0ba202a203dc0a90d261a54426807b233e09748fe407b83fa009403d87230e4202a402a86e90d261a54373867710aa212435d8853109a111c0858819299e55ecabb917b0d8e4dbc26584c9136a433c882915500e246c4022834905961ac420992c30469042e2238677015e2634997927080f7015437486930d1e1a5442a86bb109a496cab7844700f6090c9368819015d02a60fe80550d262154429884d246648a422a908700aa2134429884910aa1a3c91986932452111c1fb8877004a1ba434a86e70cee02a49179197247248f426586c7015e4dbc0f6804b0e421c543918881223a457c264881921ca104c03580b324764b7c4d588d5239224244bd814b02920b2c08588d7037d07f60fe847f002237e20fec47f03fa369c012830300aa1ba4349868f0d2a215442982b5041e293c8f191e726de111c8f2420f90921a541df81fd004a0c0c23f80550d2619dc429884d10560dfc1bd8f9310323ee48c4921f23fa4844131851b088e083c2c8907911ca250a4bfd22b2446115483e420f8096083a472c8e1145e167c324854d015e49c20fec02506061a54426897f140e015401286e90d261a3c34a86e70cee21544248853105607f490591f923d65594223824b20ea480c8df8f05015d07f60fe81fb0e4a0aa46328a4f04c641b483b841311ca1922632cc67082631944d7920d145e1922633d1e321ae092c09e804d232246da632c447082626bc5178649240a4dbc86f4a07860646224dad19f2366146c8d4497f804a0c0c349884910a62134908921f0a3647f2348d1ed0a36478a23fc055004a0044349868f0d2a21544248853109a0f241e1896b078e1cfc44785f508fe0c0c348897f136a281c1bf8c66940f3eb4203872523f126d61818597242125fe181897f1f561c9490d497f86fe5502348c3030d22281c79246918d223d04791859706fe48ca348c4070d220dfcab38f268d23101c914447f88fe3c7c79a8f371e66165c2039251244a0c948cd447f85f211fc7cc8fdd1cf207ec758447f88fe1c947cb8fdf03f6165c8d4447f88fe101c7cb8fdf03f6165c8d3447fa49a46742cb847e80ab009400886e90d1e1a54373884d0d2225fc7ed8eeb07920f0c4b583c70e7e39dc7ca8fd71e623f540ad81fb01a21c948978055219525fe34880250dd21a4c34786e71092214c426897f1dfa25ac1e3873f1dee3b244da8ef492ff2134429884910aa1b9c3478693004a1a44632897e98cf07ec8ca918b0a36463a4bfc97f1f4e25ac1e3873f1f423c847cf89b58e4a45da4bfc3c31c111a4601280110dd21a4c34786950dce19dc42a884d12fe37ac4da8c671db21a441bd8f8e98cf26d442688550dce1a5434786930dd200440128deb18ce3b9c1ba92292472465c3908723262d319e012884d10aa1b9c0088c651bd526d6012884d10aa1b9c34a868f0d261ba4008897f1bd61fc440c88131a1226d477f8c658606281e1bf91f0936b1fc4426884910aa19dc37386950d1e1a4c3748025002225fc6f58819102634241e989b51df23194633837f0cfe48a491e9239232e26743d987210e2a4a44503889513561d4c4fc49b5909a215437386950d1e1a4c3748011004a25fc6f587f11032204c4da8d099f523b647d1830300f926d603e89b505fa0c0c1e28ec8936b0f4c307807d0d960c0c7c08e5292ff37ac18a86770fe21a444bf8ddb1032204c7008e0b077e0f4c3078d990782225c3918d4714ba4a6c9a0497f86f635fa348d2292472465c390872300964baa1c4d485250d02a62b1923280fb0f4c30789b52a19009637286e71c0a213442a86e70d2a1b9434986e9004a135cabc8d88804b0e2442a8695109202a419e884d0dce1a4c374802512fe1a4422384550a3601f484e90552326092c40c92df20cd01f69f5807b00fa474c12591a28d2325fc1c4884d10a6174634a8d088b2b49a436392df22ce0d248eb40258dd21b9401284471b121b9400883891bea0dec6f1884d10a621543738389103217444c6825d240d009642688531092215437386950dca1a3c34986e9002200942ca80a91bea19dc1df86911b460bd490846919da249dc39595708cbb0dec6c443898152213442988550dce1b9434986e9002248cc914865d07121a447f392371ca91a4691484070d223f8232ec84d1092215434988530dce1b9400892331fb219747fa8563a99248f21c4c0a91092215434a833d109a1b9c37286930dd2214c919865d1b12387c2c68e291032158c1c4804f1caa48a232ec6e50dd236244298693015248dc42488550d2a0cf40b2884d0d1e1b9c37286e9002200942ca92330d7648a419e81551caa39f432e955112aa4aba32ec65d1f8e20647fb4e55888e11549179379210d197632e8e3d1026378a32ec54d0cba1fc444883d30c1e20a43658a63077e23cc2e883e7245e0bd42238f3c81531b940548dd09a67) (q (ReplayFast.packedGroup 6 0x111437c808109c2109a040c0812156112c92a4081888e113c84a407f888a135a03dd5612351018612591c080ab16148d2403b888a00ea026c5f927f2174c24887aa8077004421386bb09c21be2012c01110aa212435d8853109a48cc012804d088a00ec37c8055084e01848438585245e4c343af93850f2613ec8f8923921ca472491d943d293201e488e915f024e243a030c6bb088a1be4227922f01da1e4c236806121ca47c491d91c9007234aa02ad23d2466017402f805900a6450c19e9197210e0ca4227922f00c213bc673403b809a111401288551092213491e885324660044123805500ba017c02c80532286465c8439323089e251491788ff0d8e018401d915e80ab091c2228055210e113c91780ed09961b1c23690e500c244748af91c90072018c059809311ee4db415f91f080ab091c2c2828104f648bc8cb91f1239201d435b930d0ebe48e4872820b127a4a8443d83e3223a134491d404d804a2154424884d247a214c008804d210e014c9eb847b0b0a10a4917805522be01e403f8247050209ec8cb91f123921a240538081029e022c87289a9127a4a84993935900f60cfc2a686c081171614917813125f24472040c5f9247a450c9fc95052646143c0cc893d067e4a849ac407f80f211ec9f94055909a2154012804d210e1614917801110a648cc424923d08f64f5c02986bb00aa1be427d80ac80ab154c123828104f6465c8f891c90d121adc03d89b7137a23a44a989a910f64394524911c809b213442a804d22be019403f90e50072015404a812b23e10156429884d10aa48cc026915f00aa48bc2a98065266501fe3af802480ab213442a802500aa1d7c030c08b099639ca02ac84d10aa0094424804d22be118402a84d50932019400880ed08ba132c8729239223a00e4059809511f2241406b82a723e1015691e805d00be0cf48a191970652371a026c02510aa2134026922f08c21b1a026c84d10aa01a402a804d2391015601288551092213491e92ff04ea47c48cb8689007a01843af90e4809b21544268273009a26f49a4404d8d6e254c026911d140247c2026c07f12a60724026825323e10136034940d26b2450c19f92fa804b2154424884d247a214c919882b2452158c012804d210e27f44d589af13664c9c470890123e2025c094911d099648bc03480a922be020402a40a98aa61682040c08125fe0d9c0e4824725f650348a14097909a21548f8922910a648cc424923d009a421c4fe89b3120200fc0128097239202540348065245e457c36386f325fd025e0338253012d01364268855009a47c203dc6b7268d01569a491c8809b009442a8849109a48f4914868700221aec24080550df21e643c99239247601ec872813d009901ee25080451426280a026c04d26de5264917911d275626ec3574055804a2134424885510a648cc2b19229048e0a043779197267a0a5c15282a32472439425c813d0cb60f24077402590aa2124426923d24521a1c42992330ac6004435d844508aa111c843922f09961b1c057911d22be132440c856f0aea01ac260923b0bb247c40128247050209ec8cb91c900960f8c4a592e111d2104c4d49325264612648728297228604f40dd80ee804b132491d84cb223a47c416186f926de533c277879909c2439416e92390942049c68e401180f61a4c347869510aa21244268011131223a40129239235e496c0df9282804b1ba4054884d1092215433b86950d1e1a4c012805500f6042c008898911d2083c13181fd233d083e107956103fa111c025922f020e49c20fed22924be47f419282a50411004608580550d261a3c426801103fa083e92d844724d907f6008810b015201ec02a80250dd21a4c34a867710aa212435d884d105655841078447009648bc938810703fa146c4a287212ac5083e924922924be47f419282a5041224f4950838f07160bc419f8083299e473a008c0a900f6009437486930d2a1b9c42a88490d7621340578819299e11e40088a33081a083a23cc6c7105648a492f919f22c611fc8e740118dd202a403d80250d2a2134008893d041f083c131c263231213243bf91b084c74c9410582a526de4382107c6bb0dd202a40578819299e1b9c363807b004a1a4c347869510aa2124426882b041e46bcab682fd2649004695082630d761ba405480af1032533c37386c700f60094008869510aa2124426882b08f247048ae91f12312487c23fc349064a0e2a23cc6c70efe11fc23c84c922d911fe26491de88f301c423c8349099248ea23ccee505e208b2131d2a10d761ba405480af1032533c37386c700f61a4c34786950cee21544248853109a20ac91c91af22ee4774941916b064a08d63e4864f08f1083e8f89185242e456c8df804b1c35042e42688530dce1a5434786930dd202a492a810b1282241c93b91a92422012c15280ad027a04dc87793372245042e42688531092215434a868f0d2601ec92a810b234e48c493981bf8096041a085d1a900964c9415291f1020e4832054c69310a621340549255109a214c05490ab109a214c42a86e700aa02a4919807b0dd21a54424803f089620ac8d4927b011e0cfc2ca40a980f6015401286e90d261a3c34a86e70cee2154424884d105602a408581bf2166415c84381fd8096146c1929345020d06fe426884910aa19dc37386950d26) (ReplayFast.packedGroup 6 0x146c021807b22ca0c940044043905621344298849004a00ec002800f0a361a1c22a82470086012c1928107001224f44a192a1145e132c3e490ff22ba193c43d4043909a0094113915520ae0d2426580af220a462401cc4c910320afc16e8dac801f089c222925524f6003c04090ab24d21b1c265813d0151003e1238281235248440258107127a4a8400786c724d21adc03a887b07c6060a007ce1b22cd00261a4838b130e0024950864a801326244c38a2d254208d2002c445000a00ec42a85850012017c74b80050b0a003c22284cb0d8e00ec012885510921aec429884d0032085402e805f0992110c40c803920d247848eb9157221244cc8bd8065064e05140f68adb273100e616d9352801f001426584450d8e1d7c01d86ef1092213487a90c3217216140359037001e435487e846d219e438402e812908be4302007c75f109a009422280050d8e430c42490f50076091c4158349001200dc02f808f219d0026263801110921aec4298429084e11cc25884ad0a5e54140ae802709920132002c75f00761bbc1238445004a00444248853109a20ac004803900a60a04986800521ea43b486790e121e643541928689054a082449e92a113ea019c86140058022111401c805327ae1264986803b050220ac4268853109200943778009048e00148e0917b23ba010c151820b1282241c50e80572211001600884450072014c214851527ae1264986803b0502091c0128853109a20ac007804300aa46a48d79189054e00140339154801f0044222803900a610a428a93d709324c3401d882b109a214c42480250dde00241238059001e49ec9389283243e0aa4002806722dd003e28a882b011e0d24007806722b9003e19281071286262c51792e31282241c49e92a1001e06ec033c0791dbd003e1c7807501060bbc0074059888a014c9eb8499261a00ec1408247109a01548d791890d6e0a9c03f910500af01dc9f240399056213442988490022009401d86ef00121d7c1238057012e019c0a7803900b2254447f815e80b3015c42688530ebe053c41588490022009401d82470dde00240458039012e019c02c8445085209dc02e81fd01ae0c943448107011e250c4a28349145e23fc0498123024a036415b82310106193c9e4926881b3036c22781bb01b2448206dd167224603660e48ffa8117015c42688530ebe053c01c882b10920044012803b048e1bbc00480970116126403380590a2a107406d809311f223f4482891911d228b44c5810703fa03641f1800f062a089414b8a1d02da113c0c1d12309a249e20b6c20f09a24482007c00f0462191432787c8801f0e2c1a383410572003a0afc09301b704ac06c40d7a29a113c8a5400f8c920e3c43b82e301ae036c0d1800f0bde24940af89270351053e877844f21d90366908844f240d022e02c83ff088a1aec88584271066145401b805d03fa023c08381bf29fe1a2419f893d128625149508a2f11fe1f2432787a10116402204bd1d7089e4752045c03700ce08c404982b70246141430b929f10521db40798ffb09b5015e4268853109201644158011004a00ec37780090ebe215435d909f20d240dc8558247088a20ac1428fed20f24dec13b8833215e145424c84b1095a0a9c002904500ae41049fc9505064e174c28687ab00d20cfc0b6882880ff21ec50e8907129901a698c935880af015c297400580ea154c4fa83491296253c4828921131623840c18185071a167c002800f143a03642f18eb680af41e435b90370af2053c9c6891b207900263af8247088a09ec87e81fd00b2002402e8429084e11cc28a849900ae00f40838941128a241c47f807f089e01a490890ef0256024a03fc03d240e43b409582a32581015e192868920f240dc857820b0546010c4a08943011e28444838a2f067e28743e4903d0ca6015c396877f216100260df808b0012410481b80412646023c4a1807f0db1002601e8009020d022e855926924224534877806904c501fe1e68943145e4b8c49e8689044e1fc40049017203241e482090370a3e06e415187c9001e05141878653208a0d7c1228983056e235c4ad4009928a23fc4a192e32602481c8a590ed037204ac004845e80b349ec859844f24e100ee222801110921aec42986f90076008400c801f00fe017402c8243101a1e643c984910e2253fc8854059909a214c012803b00fe0174029884910aa017c19e8059006e004435d84450df2022c3cc8793056a025c0fe8273216642bc83c8325054a3b12139c20f089e01a493d9211229a43bc131c12b08bd083e90391d521da3d34937409780221aec37c87930f32213421684cb012e0b742778d771af2338417294aa83fb415c8d4844f2349022ea6882570496415a03fc07f088a022a0dfc323064a454a0ddd27123aa386c8b2410ba422481c22391fc8117004435d86f909de02b203fc0110d76111437c87930f321df40128853109a0204085403b80221aec22286f90f32004435d84450df22134429807f00761e4c012808b0efa042e04b80ed099602a4a8a86c700c6042c09ec455007e475c908934322cd042e92d925d239e47f4381809481db492422a92688153448c22a911e812f004435d86f90f261df4012884d213e42bc83c90b10d8e132c3819045207a01ac04a951520d1025616182510d6208c49f4942a8117)))) (q (q (ReplayFast.packedGroup 6 0x89211ac06f01ae19b432f840107fe101422382350462060c2a085fb0e82089484d42358cbe199c222840100de111c22990990dea42741ff8405046a15042e68243800615f211ac06f0a362c02037c3ff00de41b2118d509194a163464a406f8cce11141ff908b08024224226908d00de08be058800e845b1004202944480df0ffc84580d700de165c588422598f632a43908cb080df2c0403784450cbe199c1ff908b08024224226908d0df2035c3368033004210141de81830a8e15043a085050362423c09f8169206208441538acc80df2bb458c83ff0cbe199c222908b08024224226908d0dea003c83680d7000602c48498551041e165c35982f1060e01bc0c18b0080df141409c813f207240c403780b32779083e2008405288a32920fec62103f901a61a5806884134224229909883832a84556872314f5058e30683d702c506ee04b8b368373035c06cc0d9162103b652c928481b710041ff905f089241fc431908081b3036406d8021034a00bc07680eb03761114282820903722bec0dd85ef038214c44f686310c5e16742c8860b041d06e60dd85ef080224a449889ed14ae18c49a084530b3a111c0dc84a121d61e748764209837617bc10489ed0c6218bc2ce85910b86182c0dc820f042b068c298420f954e2a5c0cd8ab2837318bc30381b9190d05b60148021014d03b6277816d09de050409f80d9041e036e58085f901da036c2c489ed0c61083e0dd85ef10fe19b432f8741041e27b40e08afa841f1114333865f080218c4317845308aa111c30390992066426c37a84a1037104060f881f312b5036606c8101041e13bc0b6cb1909c605b457d420f837604042cb863113da3e0c4948add14de500c1df8acc841703ec88f404387b6010a104ca6f125214c457d414f85e21f8a080c0d91f0606ec33686670cbe19c40a78c19027e0504271810109de32e2103c5ef0ace4d02080c021006600bc0148c7d10fe19b4333865f0ce20ffc3be87210e820404874821101a232f2080c6710cbe199c3368cb9088a10041ff86f91746026c36b830324ae4234629826907e6489a06ccf830376101c08080d913da18c40a784e3190103b61ff840525de03b40c141fd8802101499a41bb83762bec26e8af2838324a494d93a309424d020ddcaf309ce13a40dd413d827a32da0ddcb192a9a29ba0dcc401080a18c431785890c12182c63d9335191d069e2e1862e8347032410341838bf2513a0b9c519132905b62f7806706561c842e1856681af18ec06b415f87a60fa20aec32b15f5053e54d950b183104f69408401104606445ca41379612162c5804125963e164c584410b9602166458f410192524a6c9578523254903b63d781552925036e1ff840512524a6c95792a502aa1ebc2a440d98a361474a4940d78c6a4ae2069c6590cc61d12054c0030de9026e228906e812f1c8c2f08888808b1a0c0224095a20e069a049c04b0821023e40a857c81174aec9a0408980ea1e8c9d3934d0f9101e643286f680e34e4c9648078808b01140384083a5ba18aa040c075147501fe63a8c970e42327a03dc257276101e641c931c80ef1af414540718942103a036c5e12ab9019e390937e80cb019469a872b1a5d019639287231a61017e35c86c505110166424935680af0f4c2f0955880ab1d5450c404381f6010a027c3d10c1a4b5a026c72326fd010e30685e1272900ee306937e8073267c4d2802392524a6c4e78173254900261be9550800b123c87b4003804a2124429884d1056111401d82470dde00140018009050209ec8e791e123ae45ec343851b0046012c08380af128625142a688e113ba167c2098627093205042824009909a214c0028009001f0204076909e801300ec4268849004a111437780050006214c0408009048e132c007906914b6022440c930326a5003e222803f08aa02a493d91d72422026c87e88f9235223a40834009848e497c8e79095249243f4265919f23fa447c01e809b127e041a001c82b109a214c4248855004a00ec002800f0012091c22291fd0086447c03682bf0072020484a924902521b1c8b18349268608b400193d88073497c140919f064a091c01c804d24921b1c8b184c926361ac492e404d8d6e4c6c03391628087497c123844509964924040828100f60c9401c806700d20d248b14039a4be013c2a3833d1b96451a004c82b109a214c424802500761bbc002800f048e111435d8455088e0024363909f24e20a04343851b00f6042c0258325020e24f44a189452542285451789dd0f92104c329864f0f42126443d9121026e141426884cf098a49bc1608761045e224419f88290ae618ec2ec4009905621344298849004a00ec3778005001e111c22a8247002200e428d804303ea0a04822909f20f2132c004834900e240f418a8327057e4104116805b129e08944c5838d099241e414b824700e20d2481e82bf045a2534486894b120a25441939019202e1a1c1fb822703de42c416e86b1009a048c09f9037008a02cc03f849f0936238c08080d302960704a0c81a8809b1ac412382bf045a254c20081ef009a20341e387010cae02543d983071a4101367b283071a3100e6415884d10a62124012803b000a003c2238455044e49c48b790b309960d2405791290072487a021c82b109a214c4248025007600140078447048e) (ReplayFast.packedGroup 6 0x49448cd86b30f4600f4083893d146a200c402855b067e06648b0403f80fe0c54007840107fe001c0198021247e499c93291a1007e1a1c3d18107128628bc3e48515078205aa117c3ff0802001c037865f0cce111437a8225109a02c40c180a91056091c00780d7046200fc225926724ca1a1c3d1824323a209d411791a08487100493287a300f60d2c502894b129e4524516898b00fe0c543e2838710fe0f84467407f806600841ff840500fd08c61ff8401000e01bc32f8667088a1bd442680b10152003c0198029004248fc92992510462466c32691cd141e15342ad9161046b0dac0cc407f80fe05ba118c00f07fe1004003806f0cbe199c22286f5109a494c05892510f4602a441580d7007a08be0838325045e250c43f898b283a233a117c03d020e1a241928943145e1f12107cc232aaa2d9a0c1c65f07fe1004003806f0cce111413140698cbe0ffc200800700de199c22286f500d2090c054c00f000e10041ff922b08964892034c00f000e01a422583ff0152494c33880d70cbe199c3368cb9080201bc22286f523ea08940c18c53041e0c1c1788a9b17de3a143528c351002330a0c1c3ff24a619c432f86670cda32e445b8cc30306493c3aa822d17de329440089d71869060e661866d0cce1dec11684d1194a03544008c348153001c32f866707fe10040378445015101a632f83ff0802001c0378667088a1bd400183ff0802001c0378667088a003c034822f24c901a6200800f000e0ffc1b9867101ae197c333866d197201bc22286f50f5e21bc03488c318a60f1c5e482fd23fd01a63d786710cbe199c3368cb9080232fc0348183192a1f0460c83bf0e862f24391926280d319b432f84010e8201a4931400f87fe1004003806f01ae111433686670cbe113c22a82350dea1be4415827312fe003c00180b1248e491413b822d0462036c0c1874100d2490a13bc7a3048e1154227840107fe16442cb8a0f239609d48cc803d0d12041c19294b084e70ffc200800700de111432f8667046a098e37a824390ca003a11ac3ff0802001c03781718f3a003a037d24b089e116422a9240800f001c112879d02e201ba112c3ff0802003a104c61d0bb105c620083ff0412111c226908c81b71f640b8409582720b7203fc5410bfa05a2037c40107fe41ca003c4450cce10041ff800700de516411790a080df10041ff80070cce1114037844708a608bc84c40698cda199c32f8671197232043908cbe800f01bc06b866d0cce197c2008671000e153403484470b2208c465c818302e232043a08cbf0e42426a034c007088a199c32f840100520ffca2c90a10dea01a4112833f00fe060c007800310ca036c854880106963284830939d25f901fe1128069088a197c33383ff0802516485086f5000e01bc06b807f02e2003c42688ab21522004650407f8cda197c3a090a300fe19b432f87412146199c33883ff080a151c2a081550bb617f411a8cb9190602545ac4235880a0ffc2a085fd0bb6151c0aa90a3046a322465f8b61012b12843048094846b428c39081b916910896034866d0cbe08946188c3b030605c46168741187e1c8485142258cbe199c22283ff0802516485086f50006197c333844507fe1004a2c90a10dea1be41cd907f00d2091c415806f214e1a1c0039097086210bc85487a3044a22444028a37147e28b44a987c926960c94830827520a1089632f8667088a0ffc200945921421bd437c9097000e42a42ac90a70f4601a4415806f0d0e10bc06b82250306299c64b8c95194208d464f85e10c5227ac94894c717d208dc99089d6846b0fd4201840510fe17fc3e185d9145613344fc874f214908962009097000e42a42ac865f0cce11141ff945921421bd437c806901ae14141cd886f0cda199c20083ff080a41c4742877b044a325c2a0813929bd0896333866d0ef6429432f877f21461d044618171189a32849d98be882e30ffc20288fa80d3111432f866707fe1004a2c90a10df21bd4003806f01ae101c0b880690a0a32046418c8f0c12000c96590a913d620049488c2d298e3a145f3406987fe100400790a700de148c81f85210a2e102428a84450cbe199c1ff840128b2428437c82470dea20ac3438007212e10bc809901501ae219442680db21521e8c2ac8225259627ac4ca8235062a01a482883bf048501a61238401212e0084326806920c1090e32f83f503da041c49e894313f228bc38387050f8a4294851887f258d08d6019802102dd089632f86670cda00cc01086711972138c54d816f077e2f2417f907082e3429c0378523207e101c28a80d7006600841128c810c42138ca888a9b2a1605c2112c06f214e148c203865f0cce11141ff840128b2428437a80070c12003c96588ab13da4a6c1128c8319121f0404b8c0b077e2ef2112d03f0a2a00cc0108621257218040b5400780de08d48538225048632442038c7b000e188495c85ff0c0232c40dc8b52800f01bc28b840701ae32942ee8ca914d2197c333844507fe1004a2c90a10dea1a1c84b9013202a0fd465b860b00064b2c85489eb13e21acc3d1899511de001c38387050f05001e9db89c7136e25e4003843a848708d41ff840128b2428432f8667088a1bd420084050c36090a112c65f0cce111411a83ff0802516485086f50cda10140c185410b9a17ec3a090a30486)) (q (ReplayFast.packedGroup 6 0x2a40f443498152154c2b78033000e036606c84e903d1036663680d9168504f615381aa8067154c0038033027a13745a1413d8066001c0dc813d09ba31b209ec0330bfe133495c40338aa602a45888007081a158c01984cd088615d409e862f13da24a40d481550692318c63a84e90b0904f60548b110c1618343048ca101b604f22c2c1a90a6205541a48a908aeb06e4206810718da322430584e90c5e07f455644438066154c0548b1116b22d245b3860b00ce0ef45b040338ac6154c01980210aea110c5a78349078605a2221c4430aeb154c13144438152110c588456f81522c442a984431571158e1de84cd0a2a154c05485598c0a4ae2083c10719b5154e26681b7836e4ae22a4cc5f28de336a29cc60b0c1a2e52058c9eb13da4a4494d8ea912be02c466d4521962200a444f834711a5133e560895f1659131e2ff8742893717f4a27444388860ef4576444388862b040148b1f02422c6430685e30c5e11fc75b89f705e20c0c07a88f315aa2b2400480d515c9110e22180290c4e1fdc2fd822509f5110e0148b1f14de509c3fb85ff0bf62bec221863103fb50d44f6415d87a24ada014c0330052126c312815d116e229c73d8f4e82bb2bb40fe84c709361fdc2ed86250c4e133c00385210a5e14e420885fd0a9227b494d815d164d152609b8609161114e6313849b099e001c29081e88a5f0f240f44521806600a40e684e9021e01bc9be88ab1cf5133e24d84cf039a00cc014849b098e11342c4863113da4a6c4f884cf0a5e39ec44e862508220d1c4fb88f311de1d3429083070f0a4e743f18be70e422fe2297d4f109351486546832b1559133e24d86250c4e00cc0148263115639ec0e5813903d107f651488ab04c6048424d81fd0b56189c3128411039a1412263c121163112e608681e8893700cc01484b9098e126c0c984cf15822bb45728add16120dd4a1694168937126ca3b44d787362832071c40307fe038c30084bf0e264dfa24dc0330052135c0ca88130936145c433836c8a3313a42d84517800e13ee2748af289af22ac40984b90242189c20084050c3a07f42c3858902ea0794208842d27b62b04306902b0c1a18cc0e283db17c513560dc8ab8898f048426388ab16322b04593860d037218840338ab908222bea263c4b9024200cc01484c7073e0e540c984cf16322bb45608ae515922c2418188db2789133e20084050c3a20442c344c794524b9c0148033032a540425c8121006600a40ca8b1915da2b045848ae515aa05fc178915c8973126c1de8b270372076455c449f8bb64ae224dcac10c424e5c45b8a29093e126c537449fa72e22dc9738ad48937183431380fb07b6071c94a89eb03c610441a392b9085a17f4315804325e9124645b81e688ff178c0274479860e013c2ed898e88e71784027446d915651da234c1b916b1117e2f0860d11d6178444483c500d11136079884f28a5048609088b30c421132225c3e103c90fd64e689f08243112c1f1844b02420ed63108410824310b44c7812108bd089622283f48243112c31381210c42139c95c8c6b0bfa0fd2090c44b0c4e10042018405024218943fb85fd0ece136c2738ed5039216dc003857f18da0894602412182420ed420084030c421d9c26d80f51d6d04861da84010052100c0178b910c421d9c26d84ef09ce3b540908b7b16e64e742ce846187021edc3f8954888bf1734226ca09080200a4201802f0899115625583e888a33b54481444f9fc627b2226c76709b613bc9d4812088970ed41f08627089313bc0f4444796b606e466844438b322c02207c40f16610ed627783b488774a54a0b43b5880200a4201802f0c421d9c26d84e727c613846228c49000e177c2c4843b02422de4973860d116622b476a862918b6317c60183b513d910ee310876727c6139c62280070b12138462485df275222cc4568ed518b6317c6018431807a278a216c5e10bbe3222209d1b3243e09248f044118c024ae2207c1b9172110362f185df1691101e20390bc8813555c29c852687eb16dc00343e38c420d1a1ebc76905b50e3e95592b086cf0f4c1b3438d87fe101423443878bf615221b3cb571ce10d7e468810886930ffc20285fb0a850d1e30192b8868325540d441b1a4b6148c0d8915085032d245b08b37007a1cc213bc1b9191209dc5ea427b95f603445664277a50a4b6c318427584c62ae495c85ff0bea162457d8b110c6227b44949285078e2b32139c3dd0a7d098e55c824383722c9a118cc9f03722d3a117c1750fe2160a112c5e1044a318c116c9ed25361aa209bc1370c590896634950f1f35060e3f8822c82e31fc4a76410783722d9a058cc8f0e622f62054c4e500f7001c579406f98da06e45a1406980d2320c3958bcc80d31c843918bbc807f2d040dc8c5e800f001c0a08021088a00a40538006801f04ec15a4007888a199c32f840107fe001c037800f02e21be2007c3ff0802001c0378171001d00f66828a54801f01a41ff8401000e01bc32f8667088a1bd4415818301520894058884d045e224401f88ab04ea091c0fe800f07fe00f42a3833d16022b745938b090bce1aa430488ea807f003c003840107fe041c933926523a21e8c03d834b0d6a00fa083c44b24a649448e686b30f4601ec1a5803f93c2253a01ec8910152003c003803300520ffc01f844b24a6) (q (ReplayFast.packedGroup 6 0x455c4033860e5232000c27b006609ec59682b104c60004415862704ba2c9c58c8ac1060e11ca158c27b0c4e001c0dd8603165a1fdc0f3427b8002015c59383470c46189c0dd800703cd098e0038a6e8243187c0f3400183762bb400080e30c4e001c1318b5b154e335412e8121171a11e4662426380522cb2000c00714de0f4c0008acd05f6098a000c27b05de0c043188ad5159200044eb83d313ee23cc57283e906ea0efc56e427b87a6098e2dd8630845f0f4c30585e1262908962f181c1a7da12ac0af40e38c4e06ec003941a81534a549488633045e1b2a003c0e30376035c0f28b110792038c00381bb0c4e02a40f28621290d038e31182b0815302a42c48516815306ec271842d15da13bc29c80a916322cb413d8b26815313bc29c8627037607945c880e31711001e2778007044a07040544225800e06ec0008b1100520894085826311a603cc0f2800101e62bcc5938ac109ea117a131c0070376098c1f1800684c7079431282b0800f035c13181bb000e07941a3861b0a32145a003c4fb088a001c2d8861f056300042008403021e136a13bc1bb15d9098e13b81cd04c509de58881bb03ca09dc58c42819032135a13dc3d10a7e4c543bf803a84ef14e459380e380ce038c57d42758c32228212ecb110002048412e80f284cb06ec5768b1f07022b7212ec1bb11a62344312834684ab0bcc1ee84668487182c33e423187ba0152107d11b06aa48720ddc1bb077a090a0ddc3bb157101ee2c4807a83730e441b641b78fe6413203fd15900fe09741308249238901fe03f824b04c905b646586ed10e500be4758888800300bc58884eb000102c68b9917d04a6412a03fd1b5049e47a201fc10d279900ce0908b2c805f0004090840107fe1e4c01f802f18c21dac27384ef17f631bc55982ef006500fe1db803e805f1d34017800100fe28641ee876b15a9026e15290ce80ff10b41e4840c80df46248d5825522f500fe000802f02421d3401f8afb165a177ca37403f800200bc090874d007e10b45938aed165a182c03784cf039e1352037cadd07fe2974530929b139e1aa4443862916021ebc2c4807f0a8d01a61ec8a18807f00bc00083c9081a04843a6876b165a51ec56a403382da026a017c4e1000100863d4895e800301bc01981c1037602c400081b700de00cc2c4874d162200a431889f711e601a40108bcd176e2cdc5e88b6d0bc611fc0048eb705e20c0c5d880f5175203545cc40218c6227dc47989ed253606e401f89290042100c1ff802f041e0d242ff875d097d083e20183ff16820e1c2f18277035500fe01f8281081e2f540d8c3d12abd01a6019800100de09ec05881b70e9a0ed41e48b110b1201a44c783c90052197c33883ff0bfa1fa494181b1192e31341188bc0837709ec00081b700de00cc2c4874d0fee4ebc1588b11005209d431889ed25361fdc10785ff0372090c5b041b988d206e40dd420f8fee176c107427b800206dc03780330b121d3444f92b90bb618dc58885210052234c2ff820f8c6227b4494838704f6083c9428afa84f72cdc13d81aa869318c44f68929041e4a1464182fd0691083e5ac820f04610e1e5a08bb7250a31221a4cb4908fe2dfa118c2fd020d02c603781b70692263a000c06f006602c41188b11005200042d9861d257100060378231162200a400080b1077600cc2e685b7077a13d42ac43498cda197c26387448463077c000c2b109e201bc5888029006602c40009005275d083e5ac87251691070630c8639257100061dd806f11620a0403781b7077602c444f88bd1162156445b865f0ce21fa433687431622227401985890e9a0d24118863113da24a400081c1070e1c8c107438797aa4ff45b04001800218c422389f111de1e0c41a882d07e648d21a4c06f117a02c445b803309ea16da140cb5903723322107c1b9166d01a60348cc917aa1c9464440b1850200cc10780b0856318fc01940b1836e0eec0198589056217c42fc80b116210ac695c82818c4201ba0dbc3c5036d09d62fe9004836f06dc274828100de2c4401480330b6a187413a428189da06de019863f036e07a213bc0bd25a106de0378033036e2c440148621048622c445281e3041e40120dbcb11005216245ad81e9077a2d842f0863113da4a6c4f183bf167d041ea96863081b30ef40f240b184ee0a02037c0330c7e02c4266803300de111428281b708222c442c4874d0802100c202863113d64a44083860b1dd222641ec840f1e9e00142d8819109aa30fa037c0b1099a0364282841100de06de2ff92b881b302c42668033036e0362107c40307fe101429682b1070d06de26e8b110b1218c44f6929b036e0eec2ba8b5916920cac5b041b7868e2bec2c48b110c6227b44948ab90a6229ba06cc0b1099a03641a381e881b306dc06c40b189a21334019874d09c613a42768b110b12083c0e98631077a0ee4058420f893e1624588863113ee23cc4f6929b12520d246668c61191e110c107832b19b5083eaaf8bd9068e4ae42fd8ca1077e083a221cc610b122c4431889ed25360f441e6832b172a310c2a493cd0b6217ec95c43498b122c4431889eb0802100c1ff84050c1628641ec8ee907a62de462c8c49184e019c9e685b518be16c43ec852d070d00ce3a6800701522c442a980330692110c27484e318de3114206946e8887) (ReplayFast.packedGroup 6 0xa8e55a864916460c9c1518b0c864f077c53542a383ea192c53b8327243e3aec15191b28c97028c0e98aef163615d455e859d0c1a2932324cb23012a180c0e98b0d00762af231bc1f703ea19245624407880e0bac562863703ee07d4324c3ef050918de091801f004e029400f8123004e0fbca6c8f62880f19bc33084070e8613843a4440787e2486a193caa315521edc54042c595b2056c55a423583ee009c018823483af0bec1838bca81d707dc1b54095812a29ac075837303ae101c19386492562267c94d84eb058a2c52193c40703ae03ac1b9863707da267c4948531064d18de1b981f505f60c045658ac507360d4c5704407880e2c8a0ebc0eb07de2ba2075c0eb03ae101c00f803116462ba40b4864b034a18dc3248b1507a20fac4cf929b058b0cac19341d7803e00c40ee816881d72b6404a80eb03ae29ac16283050c9e0bdc1dc8aca860b07dc0138031060a1652327c1f515c20ddc1dc917d0c9b07ec56540eb880e2c8c0758ae90c9702545358301058918ee1ba835387aa554a162c603158903ae56c8095080e18ec16281bd03a2192453580eb16290b161628a730c922e140d280eb81d60c9e26f8af6858b2ba41e882c5064e0fac4ce929526d62ca2193c1f5116a4b9c92c8326858b0f441a988b506264b9c1f5899d07a2067c43b81f715c20c341ba892523920b14568435387a20fac4ce8b2925224a540fb9537275a05d43f8836f0c860d4a193d11d21f20c8c88240eb8cde198400f802d09321c8406480eb0e82438c85f83271d7518ee5748637812a29ac56c86370c76192655e81d1156918ee46481f707a218ec59486132a1a267494a92912a6e225c0ba87f106de0d4e570837506a6472231dc3d111920c4c570837507ca267494a941703362c1231bc8c915b207d431d88c9165218641898a090c6e19161e683cf17b518eea86899f0c7324a494d95472ab518de46483130c6e24a44cf83e506ea2b8231bc53109ee2bda31ac1bd03c1180e0fb801f004e07d47de8f628bb722d451445cd87a20f4c5c9450383ee064440c8370812b076c2e68031003e076c0b481d503be101c2ed8afd15d22af42d684ff07a22c14308809506262b842cf817f0a81025628180948bb707540ef81db080e22d4464809583ee2b645918ab515d22af45948b1507a2184c7c0895f0cfa1d3404a8ad089ff17c433786690cc219cc285854309f213fc1da45cd880e2b645918f831569101e31f83c915b2007c01881690b9a2ad457e85cd09da176c0ad8a6b0cc2007c26f84e508562bdc57780c9080d173646086030b9918ae55e862983aa29aa2e6c8c10cc2007c3ec85cd0a8e13f4213460392d61f6425985468bb7007c01683c701d117463778f628b9b19bc330896b078e1d122ddc7d92a09168630e8e988b3f2b641ba8ae88b2b07dc1b4458f983e1c8c60d458d979e16165d587b717a515d658d8ad90f6e2c8a29ac81f27390c1629a836a85d70bdc0fb82eb060a2e949988bca8adf2ad40638aca865f0dd4197456384260a122acc7691151154e11b836a80cb01946888d150e42345a2a4c28700fe2e5a284c58f0a11150699f81c48a7317b406485608a5b0f3c1718eb88a4f0f44177948328ad14861e88a5d14c2298c494893b11e606ac9b5812707d514762c886308a33177c02745178e5617da27dc2e3265513d696c883e8803182420044d78f76149a26ac51303161602267c81d10360992266c52b251a057a263c4c90b05127e30694568937031ca3381aa88f3182c234c5dd11d61aa2233c43d22210d061a0815e88bf24a494d87a688bb055469944478a8a1d1c2a0444385f654321fac3f5094510b630e88a080bb17d430a896b0fb24a7c09284a500ba1172208c92925364abc95a8886881317a40ad8408881f1dcc3b68264881b2e845e181fb18211016310931086870beca32878e8627204c00540938d161474049414982920d0c189891f03090a564bc829488070c0c80144018bba18b21ffca5d14c224a449d83e3838e4abc88b93a280e701cc2ad89b08003000439943b5800240221d5c0010fa50e3600087ce831300040c4423b800208ea0c6c00103190e1e000876e86ab000440743498002538a08ac00102290d1e0009474856300041d5427b80021b6a13bc00124310586000816084cb000433a4035800200d2131c61d10222282017c5e10c1600ba02ac3dd0bc2015212ec1dd03be03ba0f6c8f31ffd06eea53899e8307216c3f541378bc643c40d541258a16168c2a04121a8924a5c168410b860e4b5a071cd7d1b160e046bd40d7a6ce37ca054c37f05ea0fb203dc30107d500a60f6868b00961b72003c2fb07d5000600080d7162100060718ab904ee189c00085890152126c085807b000e50fc1318029165a0f4c305862f13d627dc94888f30d964b5c1f487f1060e0dcc58c86ed10e1036e1838788800f001c0dd9063068d02a600085890152036c08581650719036e3d782770002162401487db0fc22c9c596943f0c16221c5258a552522273c3658183026d02a63d7865f0ce202a4090834701b61fba090c0a90f5e000431380070376036c580858b02422c22054c0010cbe19c409287eb04ca0d1c303861f0c3a09dc000858908022cb456092b10152267206dc0010b1200a406d8b2d164e182c2f092e9110d00060dd8aed01c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1664577948915f908963d782250a6e2ca43f8888b275d06be0d785f304ae29ac0ea8b0c84af0aa41e182570902026c1d2856f0552194c31385f309020dcc04d83c903d20c741e5865f0cb2191408793cc8cb3178c2ee85df16662ce45b18b4b168a0b8c4d386588cbf0f241e583770c8a178c55a4645a4022c121e5c9f711e60fa41e78ad086ef07dc0c88996855317cc0d782a9039a29aa154c09b079617cc04d862703d20c74329856f04ae12041b983930c8a0fa44cf89a52536273c1548b3316ba0ddc39885e1168a480432cd39116a10aa604d8acb07d2178c2b0899f12520aa40458b228553178c31381f5027a0aa48c488d31daa2332329c257163519361e883cd16e917ce2b78257035e12041b9809b157a29ac958899f253617cc326864303c917ce55e92b1133e4a6c2f9864d83b60f245868b230bc2221c1e085748be72b2c55e92b1133e24a41e8809b03ea079455a940715ee17cc3268b230bde022c9d1813d05524622326c09b003e00c40fa888f0e720f0c58a816915b2104c31bd141243e0ca48c444ff8b4613fa2cfc5e10c59163e957858d82aa4a7a1bbcb4b1ea62d7212bc09b04ae2ba218ec1f706ed095e240839f012a0e6c1b9809b004e00c412b819303ca2c3456c8ae1157a0f34aa8860d133a267c2a0929b02fe2c1418e8afd0d520f24591431d8a16169c2d095131651095e0d9831d0902163c1cf809507360dcc0fb81f504ae1634586458f83ee009c01881f5115639ec9d7937d10aa04d4144458d9f823d9c1f4899d25222b4458a824316510c76240839f0366073404d83ca84af1bbc101c141051106ce53581af81362ba40918481063a026c1cf809503ce07a41cd882b06e6091c0fb801f004e07d40d781b310b6212c42f88610512029c1e486610ce61fbc2fe93af08ea45d42c683d304060fa417d899d175e53945e14203a282484490a922123fa1a9c99d41b3835e048c240831d01360e7c04a81e907360dcc2cf864d03662c341018bfd1756307c1e682fb285e49fc60384e10b1d080e570866f0cc207d41e6830d15960bec101899d04ae52dc3a1425784ae18dc194901f203a431c51091848b1b1634620464d89020c741cf8095161a2ca42cf864c8c9f09fc570464d9646182c1e9848106e60fa44d289cf0c971784317459f8246120418e809b073e025429741af8246120418e809b073e02540d781e88b1b0f345eb8cc119ae0bec2f0942f2a86322c2708cca8a6f210c29b83ec863b0c74a8584eb02460c742c684e52a151636334866103ee007c01381f5014e1bd414445858bc23d7a18ec31d0902026c1d2431d863a15be04d8ae8863b12041c9812306e6026c58d85850b1a2b2c1f6899f25360c742b781e907964d8c4578c15275d15be1e481b30add095e12b92168adf198433987eb03ea15d412b888516450c76240837307262c6c2c2858d0b3e2b2c1f6899f0cde19840fa856f0c96462418e83c903661d0c87082a924350c7681281f52312408c091801f006200b4074816921c245040638b63167a2ce41e9831d294d192e2408393163615bc04d9374858b0b1457e4637a25642ec154913c8adf1614091809b0ade180c0e888c50795180e0f483c9119915be2c2858d0246026c33086730ade07a41e487eb0aea487a2b7c123003e00b40e880e90ade43822cfc48107262c6c4b685848b1b048c04d900725e2075a2c2c12301361614803850103ad16161b98acb0136048c0f083c90cc219cc3f5858503662b641e881f516461edc12b92ac8b0b0f240fa8b6b16e22e3c3db83ed133e4a6c0d98257110914060fb9330890314047f68f6309022bba2a4c3e90a6e2112280cfed003e009c2228ede88272ba417e8aca83af104c0eb8a7705fa2a72209ca8718aa0bfc5d944078b3e2b82030c1f703ea462403091f0860b4a4449282bd11310b061d08602854b1d3410782c305824422151c60b0099026e1de809a84a3007c01380ab0a02029204dc3ef013506fe0fb81f50825026e12882a301362f4c1528bcb0e422ee45e983bb166617bc1db8bab03ea0fc40df8bcf012a2f1c7c18639177e27b49c88bc305d7182431741bf97a60edc3308673105616143f581be854b0bac1db8bd30cc219cc15287eb0b1a06fa152c6ef0dda0a92175c1f703ea15220dfc3b717560eec59981f507e2524c91e91b302aa06fa152c01f004e02aa04dc3f10776094415182a503ea0bac04d90e105d707d415482a72311095e12b82a9054e461a152c01f005a04ec0744257a19a0a9486f425185460fc41f78fed076e07dc0fa8251172e2eac1828a7705d653ba128c3b71fda0eec00f802d158a095c12880e9060a2b6212bc1f703ea0aa4153825684a307dc0fa824d054a02c412890c4849b07dc0fa90d1205e09348634383864e333c60f87bb19350c9e1938c0d0f6a3072151c40705450dde08682d680df07dc0fa806e85470edc15183ef07e22b641c18141048e007c0fa8a77284607ec2ca8a8506ee465a1c1c3b705460fbc56c81f503ee01fc337866120a61d0c3c582d9060a29dc53e81fb05c2095e82480b104ae45c2182c3ef03ee07d40e98637060a0e0c0588649a0d609348da438387062c6a182c3050c9d18de0fb81f50c9a02c41288269208d0c9e3db87c119310a8e31b8ac507760edc330867307de0fc415186490fd5) (ReplayFast.packedGroup 6 0xf8433081f7003e009c0188f631fda0efc203816901aa03ac1b483c701d204c402c81950ada151c28582b50af20d749eb402d803e009c018802d0ac209242f18c7c864f0f14352832703ea0d0c5b192b1078e267c1ea8cd686870dfc1df8c2085530aa4958432783ee4a4a130d36b0586257a124c5ed0ac101be0fb806f0492470412792148493092413091d880f319a4330807884bf07dc0fa80b10492097c82d42eb8772026a165c3d12872505a12ac60b04a908d62eb84d30af908962f1928a83d71b4c2a441d78bda06a20d9c7bf0f66195a0c1c37b07d105ae0b58095089505ae56c8ab50a0605ac0c181b30fe22ca41e98f8129d906ce0fb836b06e6057c59441838bc626944e782eb160905ae018801f02d2140c0748ab50cc207dc339881303664ebc1b588b310ce0dcc0c1854702d6295c4fb8b15160a0cac9e98af70b221054577416b91e60fb458a8303158903a655a8b2301d22b62092c4d928a503a67c18afc812b007c01880e9012a168c0b581d7058a16a42d183830cc219cc3f4864122a502560748ab5024a02545918225046a07dc0fa81eb08d60b2c1b5881f16510b2e0fa82cb175e03b41268c2909ee30da165c3cd2aa20b2c1e541eb8c9a07dc0fa836906d6207c1f181eb0902117211acb23012a03a455a8661003e00c4339836e844b2c8c04a80e9156a198400f80310ce60efc1b74095812a075e1df8ab5164617bc56580ed15ee13dc58a8225102e0f44315412581d22ad40eb8095072a2c8c57083cd06e60f2c3d7812483af03a455a8661003e00c433982350fd605a494f81d7164508d655a80e906e60c9c5918abd16360f449588f530796267c57e87af04690c9e55a8373164617bc1a141258bb602541ca8327119204921f1c3cd07a617340c88c40876b1ebc2c641258bde0dcc330801f064e13dc092842b077e0ed41e9834107960f8c291851f24a90f8e63880ed177d0ed664580ed17ad0c9e2f78ae1079a0c9a1b7c7eb02d24a7c0eb41258cde19a433086730be2049427e83b4846b24a42c741eb8bde0fac1658f5e81d303a455a8b230bde08d40f58b1b06de0e0456c83bf15960f8c58a88170c510f8e29b8ad1251618a21b7cb2301d22ad411a81eb0ade07ac2f78b1506de15d41a1c3bf159607541a18a6a86df4a9452b88f307da07541838a6a83d700c4013819503d62c6c5328b05157a0f4430884cd06de4ac47a98541062a26744cf817902fa4a5449483e2899b2c6c1b9837d0b2a2b821b7c5ef06de295c2ba888686df23cc9588abc864f0efc112424d85fa346c4f241d7864e0b14a4940e987c203a40eb42259596550c58a41d789da0782074c235296e08d41f08095077e22d430c885d156a2c8c2f7801f004e00b40ea80e903ae0dbc1128553014a0f342668b9f018e09322a9c3e103ae007c2f78027044a029424d84cd83ee07d4a778b9686df0f840eb8a9d150a29dc39183cd0bed0cf61c98552846b2c8c594836f012a08d41b983bf156a07d419e81af08bb2b2c17a8ac4867b17bc9b2950d05971ebc4cf845d067908d61b78095156a19a40fb8027006219cc11a87f110520e541df8369032a0b2c66b8bd70bde07541a18aae859700c40138195012a0efc55a81f508d632b43078bd303ea2ad404a846b07a60efc0fb801f005a13340ea80e91552434c9ff81c9133a42d4948889b0e9a0b2c16f8bf4899b031c0ea8aa888d70f4c2f7846a846b0dbc04a83bf06de025411a8ab5160a13340ea85cd16520fa44ce92910c9d13362668b2307a617bc1f4899d252209fc5d7849b1509133666b8c4117ae2abc1e69531280511ae1e5846b068108d60fb839504690dbe55a85f3163619cc334882103ee13341b98235846a0dba266cb2907a619142668cac8c8b2ca41e986730cd220840fb85ef0c8a0f2c3db8c11077e286c5e1834303aa2a4a322c3d3099917ce55a85f319ae32cc6208cd30c8a0f3400483cb133a267c3db929512523084a0b8b93077e2f5ca0181d5155d17ce1e9864d02be26744cf929112524a6c2f9852b195a4e8c95f8c1109be0efc63b80d11785193658d837306fa0e142408b9e8c8b31041be8cd28be732ac13f8c3c8adf22e49d445378c32282a154c99d252a4a441544509942e1d6a27fc37509f350ec44344138bc20e3e1c0838f13c50cce96c9200865f219c4318f6284af215c42d8f62836707dc9ee41af89020dcc0d787af036608940e681db065e0e6c1e48b0d0ade193412b432f844a0cbc0d786610ce60f243f5432f89020ccc0d7425787d2267c94d8d07164508961128b1b013606bc3d78481073e0e6c12b87d915d22b645708ab5065e2bf212bc1af0f5e12041b9809b15d2095c330867307260e6c3f543cba9f60fa2112c1af0f5e12041b9809b0cc219cc41582250fd60e4c574825796462b8455a94fb2aa108961128abd0ade12041e5839304ae089404d81e503660dcc1e88acb156a2c1456c8367165222bc4818b150826502c27c8af68797095c2b78225035e120404d864d07961f9455e8ae1160a2bf40bf8508879720ac1d24257844a20ac0d981af0902026c0f2833304ad0aa69b5952712bd095e330801f006219cc3f6816909fd089604d8ae903660c740ea81af09020dcc5658ab5161a2b442f183cf05c614b41f4838915ee26940aa85ff139e480458282250b3a)) (q (ReplayFast.packedGroup 6 0x11e00782f5005900c60078bdf05c200b2012c00f048e011c07293cb01ca0184023800f048e19a433081f7003e00c40fa807300de53bc012885f10d21be423d816902de17f419d4073801e01bc023800f048e07dc01381f50dda4faca774061801e01840448073001e091c1d340e580c2003a044c00f01120182049c00f09aa2ba2044c09300e70224023800f048e07dc013803103ea0cfc072882b032a4704037806129de457442f885527d611bc0df9221088a481c35a87a300e5039600782470cd219840fb81f500de53bc12886f68113003c0448060815f003c0fb81f522fe46e412591e48113011c00782472796011c0578089001e07dc1b8885500dd02be023800f048e07dc00f803103ea024c1ca8365032205a48c4806f29de48841e28869015e10349088551240d024e0238089801e091c1d1802586720c544158373001e091c0fb802703ea46248e0806f29de00940df868910d24fac23d846f2442484422291fd240e146c0444047801e091c0fb801f004e07d48a0918900de0184a778047012620ac42f885510d206fc91092110652147c34487a30f9228c44ee80ab088a11ec9c991fc8127003c0fb81f529de018403791c12312091c3348661004e00c437d93b5088a120c23791fd2422481c04980750d6e26ac993853d08724e9c8ae854d279e4882007cac5035e0ee456281af078e15d400780e501d245042c081f52312198433987eb02762b62074c01f158a16540d78031077e05a2007c5790b2a07a4072801f0062163c46980e9001e0cc40b440e98af216540f281e901ca15d456281af0cc2007c33981f511a623342b080eb084e0efc3f5800f074a0ddc9d28547058a0e0c89f400f958a06bc0fb81f5050e0a143cb800e81cb16542bc8575158a06bc337866103ee007c013803103ea0b0417581e501ca0efc15a8169078e2b641018287050a174437981350e820cbc12b884d119e03a49ee937d085212eca828198865f07d48f887c72281080e56281af077e165416081f515b2007c018816903ee168c10140e9958a06bc1df8595078e007c0188169065e095c2a380e88b4715d40fa886510be18da09dc329243d039616085950aea2b140d7866103ee007c01881f5027603941428289073e1bcc432886910be05a42138547058a4502160c5950af22b1416081e88b2b2b141e281ae8af315e42c7cac5078e06ba2c0cac5077e06ba2bccac5035e0bac1e28095812a2ba22bacac5035e0a5c016456f9022514a2b0c1f703ea1bc495145539daa4ea22a4c28f29d114a6390808a8a1b2334a9783a68a0717ac2fb45018e464a7227ec3e11da513561bd8ae089a7183429344cd8f6e3d7a25ec2c92a5112de0ba8ebc887f17842fb425f8a16168c2c040b183ee07d4058825f0c9104761c684b080b7016c2a341178ed60b6c0888116811f142c2d3861b087e023a08bc4eb0a02045c08e84b725e2078a25bc50b0b4e186c2fe84b102c215dc25e8543092a15f404789fe896317f40b09504895b4b7c916448182260624a0040518dde0a2c028828688d701ac05988dc88cf1f6445f953d0e6a1cbc43586e1269e099222ec50d0009004600887dc832f1cac0cb400390de000c43a43ff8bc21edc52089e2803b109c21484b1095a14a42ec4019803a00640cc42d385fa346c4444017878a0b6c1df874d078e03541dc801703aa0b4c6c78d3b1b1a35f46bd8d8707170f4c3058fcc85a74bcc00bc3b901aa35f416983c701aa0ffc6c686a5078a035469d82db077e1d3406a845d07a20cfca50895f020629847c08927133a24ec5cd8b9d27464abc0af936b01660514020838b00d6005a22ec0d51b1d0ffe06a8d5885a70f141df83c701aa0b4c1ff8ea31c8a3a7c3db838107960f4c3528ea487ff0f1416d83bf0e9a0f1c06a83d10d4a11742338ee317362e7472786131132528408185ef14c2249c52581a912760cdc0a2936b00d60ffa233c3d10f6e0e0495883cb133a040c72b445d9dc23c2c7018e7085a70ee41e283bf078e03547508ef11dae394416986a51de511560c493f08897187440888ab114910ae1c0813084770e5411d436f85c60dba11ac5d50469101e2fd85ba8627187c26a4229916a0c4a0dac13f036a12dc07741ef83de08a218bc2e7062d0b3643c82cc87c70dd4935436f879e1b221b4c2fd12dd0d7606590ac8687142c2d28466864f0f440034325939e10da18ec62705730ef40f3416b916e28a2098c4550c5903ae072873c805b2b2c1dc802c80b30a9489382bf23bd00b602c8acb03ea03ac15a83bf078e0f145748ad9017a2ad404a813105de0f3c0b580e5005a2c8c0ce80bd03ee07d443b93a3124e24c452b92a506360c9449282b9057604cc880416b812a2ad40fa8aa9153218ec2f78a850ac205ac1c08aa28263025455a81f517ea2fb431d85ef27462f6c498816b14ae278c5f940eb80b22b2c57480eb15a20bc458a40eb95a21cec1e28b23079e2ad40ce871303ee07d443b93410116292c52a9289077e4abc56c83190646249415c82bd22f61e348bc405995960ee45748acb078e03ac0d2805907c202540f440eb878a2ad202cc3c5156a07d402c80eb02624ac44cf83d5078e2c8a098c31d16d20f1c0fa831d171e0d4c7428b7481d70c7418183270a022e1202cc31d00b22b141938abc80b30dcc0fa83c5063a) (q (ReplayFast.packedGroup 6 0x1036408861d0ab222cc9d78b6e85571cc417182aa88130ff41fd83b5833e183432342638eca098a1d5c631137e27ba19dc60d06750e1e9d7856d0af649a21a6c46115050cee0cf83fb07fa21dc2f0899113da167a103c5e7040d060630483f707fa177441f82eb068e27b441889d2801b002c5878ab7001a178400a4083839e2baa006c00b161e0fe41fe800d0fe2020a006c00b161e0fe41fe800d010715744ed89ef1f350036006801587922c92006c00d15c6002c587860907fa0fe4041855f02fe0d3455f81cf070e2baa006c3b510ee002c587860907fa0fec19f833b0756002c5878655002a003432881bd0302073c491862d15d628f44f68387100a4a6c41888868107002c0418b0e8677002c19d8b0e876b2004571800b161e18241fe83f9076a2bac316838713d627642af817506e60db21dac00b161e21dc30483fd07f6073c1d5cabf033e191a1c3c5e1068d0cce2f0833313c501ce0398004868f0ff41fd8131075e0ec432340738a1e01ca19dc3f907fa1824a7a4339919e0422194c1cf03b229d2175c3fd07f2157496e840084f722bc9734215839e2e0a005c21500162baa10ac1dd04f62adc0ef85ed14da0fdc1fd821485b34a6c49492af076a4a9212fc61504bd0b262aa93ac854317c428583c300ba1f64223400b801609ea105c5ef0671081e1fb83fd0d521f04528400b801613ac58b41a3954a2a3c1588aaa82bb0f2455b405380a64e0a005c38d164a0f2400540ab8786304a005c0ab037a126400540ab86762afc0d181d514d9002e0ae8af9001602ac9fd812305d502ae59280ab07a20b042768ab110f2184c10540ab8bda0f441fb83fb115e068c27680ab25ce1c4c53f84a305e250844e8400b8542184c1038b250c22184c3038b2b0bea13941fb83f9115e002c0d1924909da2a5426084c927822282103c4e507ee0fe45af8b65115e13b4973800b14e22cec103924885430a8455b83d1033e13941fb83fd07f20fec2f68b25115e002c8149249132626544d289c907d60ca4264925c85430a8466c8b5f10f2082a150c19f07ee0ff41fd82a1169a2d942f28879132a27242518725078e2cd2160c30728610a8610588791655082e2f683d1033e0ff41fd8993132a29844d289c907d60ca44af8b2a840f132c105415d85820b241fb83fb02ba0d1c5a3415d87a2067c103872102ba0a84646415d82ba0f44aa182070e422eec0cf887707fa0fec178814f1ebe26744cf87af132a24a494d8611035231e40aa929f18e61aa41df8c0882bb0f441038721033e21dc1fe83fb17ca0b6435288b515163214183815d1ebe26744cf87af0f6a265449483870c2206a42c68c78840f0f440cf83fd07f619ec2fb8613060e0bc41038a8b191a0ea63528be4840f0fdc1fd820685830fdc1fd8b7d05822cba1d3d2bf0702346a1c6c5eb06910e1e0d18c728707064440f81fe86ef0fdc1fc843d092e09d491f841700610d963dd840886ab24a4a3c432f865e2be21a4c3f707f60d1e390856706550cee55f81d1156d0ce61e98341076a0f2a198c5ef07ee0ff429287b516390cbe1fb83fb0581068e1fb83fb0a6217b40d1432987ee0fec3bf84a285d72adc0ed8a6c85c34a145e242dd82ca4a7a09ac30702690b6626f92e717c90a8630982a0859317bc2f58b46858b1c849a042c18e42081a158c3f707fa1ed42f38a51066d0a8643b83fd07f6172c4c9867b11e62984a86877f113109ee26f8af884ef0f44aa742758c3e1292132c621295901be03781ca84c306f412bc1a525a9094618183ec81c71d2c071424ba52a4a44130423b83fa0632106c5eb24c107de04785fd03ed080e047861b0bfa169c285857d03ef11042bb8495092e003a0fac37d06f237120dfcdd306ea37da04ec09d26c5002e2fa81bf00161ee4211400b8bea06fc44783c30d3a209c00541bf89663f3a00fc04b003d015e1e980570bc20fa441b883d059253b20d7c3ad05420a6ca4281aa832b0bbc96b418d8bbe49820c4c0cb051e0b9447893e682df26944e781698c16192a0b0c10d05b9050e3bf937e827722d413a41358e42140a08ec32929620832007c00f0239045600784b081d7003c24040e9801e119a072c00f08a902c6007840e815f003c2674001801e0002055c00f07550296007838c8137003c0c44095801e08ea049c00f03190226007838680f3003c1aa4075801e0d22039c00f022901be0078346808f003c1584035801e09ea018c00f04ed00b60078160804f003c1324025801e00d200fc9490d16050a007c01f004e003c1238047014a009401681f5006207dc29d879d00f1011e01682eb004a003c123804700f221943c883a900de01cc0f283c3021e1432039c02d001e091c1758025008e21941e083a880df011c0ed802d004a003c1238079118a0bac04a4047801e07d401881f7028214ea018c2eb008e2ba2016c025001e07dc0fa807f00621e441758073012601bc016804705f23152039c1f700e60daa018c07303ee0b641b5803100de0bac049406f83ee003c0fa807f004a01bc42b886300e6091c00f80270162479c8be91b523de02ac23d846f0d2211148f180af129201d49cf93a680e707dc00781f500fe0094426806e806300b40188297013501be007824703ee07d403f86690cc253740124031808e00c2030c10f03d100961758ae9004a) (ReplayFast.packedGroup 6 0x207c612815d08a230041bc83fe82bb109c0308609040e02ac62780330846000406c800d034a002c1fc88d3070e0eba055c42702ba0186019800d084e178c0ce83fd07f610a43234033884603644978b170756108c21380610302068c63c860901560c1c0198a8a83470eac030842301b2109ca9583c703460fdc05541a385e20bf45d3418180c2003421384990c6227b449492850756003421385e307860f1c1708bad0c120e041a3406180c2099457f81a315e101861d58427030218c44fb88f3001201820d1c0d90bf6068a0aec60902ba01860308b0682bb109ca9f800880c32b8c06c8207001a069400580612799000600084228157003421385e3033a0ff41fd864707624c52000c32f01b2000451488b31022514c455834d06620eaa000c001040e109c1c682150fe205740558c4b05d6313a0aec427185e0bac61940ab82ba08543f88001065e109caa8837501560bac60783c319390bae2c582ea815705740558cae82bb000421383f7001a21dc0ae4215865e036400684270bc606741fe83fb275e514c45588b3069a21dc10a8207084e18246278ca70ef210121c6c427071a0fde3048b06871b003419780d911ce204ca2994cb11660d3443b800102bb109c2f1819d07fa0fec0ae8646869b331c1038c5d0ef2053c5fb4001871a000451488ab164900061c68427160e2c9430488ab12d60004389834c80030cbc06c820711ce00041e18c2b188e3ffc604438d871a0fda202c14f17d50fde0068877084e178c0ce83fd07f62c1c3048214871b0cbc06c8207145222cc5758331962e0e340a78af92a562b4a197c00d084e178c0ce83fd07f62674198832f164a21dc4ca8609160e52dc58b9391071a2be2197c99f12520034213928702aa0cc44d289cf082e101c2c4832e8757081c575433195fe109c00689a5139e0cc451488ab164a267c94d92a512524abc28f86308663109c006815d065f4f4c58342b1903e0dda132c42707ee0fe436983ab08b5081e00683bd164a21dc21385e3033a099419782070561036606c8abe865f108c1978427001a178c1fe83fb077a2c9443b819d0c8e182457f8b0702d618c4a0a8330865f109c00685e307fa0fec1de8b2510ee06743238207884e18241de8b25080a00341038b0727220cba214c87716490366214887701b22c92214c00d033a109c2f1860d04c9108e2028b2a8563101421382b105a5105e3ec85fb001a109c2f188ab12d606a40aa85470a8a1a642e988a5114e1c3402340d9837a00340d2800b01b10d261a48426880b109c305800d0bc60ff41fd91db216d0b8600682e118f10046310840500f20044452440d81d21cd43978409902a202c01343f58a16544a1d7c06126f901d640f855880e7106c20e80b100e601d4a6d945287530f3c7c343778c42105a0e5c61f0062072a006c00b001a2c3a092c12526f900360068ab682bb057457f401581be039c012400d801a00521a6c3f707f6177c1fa94108693164c583433b82ea1292169caff0b322c72158cb2b15fe05ac0aec58b160d020e39182d2801b057400682b10bc221dc1fe83fb16562afc0e781cd15d629b404185930c122c7431789eb13ee265447983af2892042c56993d1162d020e583808315fe165c2cc8af1163a066c58b838d09ba2be2041cb070bc24e4457c8349162e52dc9d48ed529762c7456d808315c60ca63db84f88563183443b85e1033e09961fd83fd042b26549834207965653dc58b415d801a182c2f088770b120ff41fd862f13d627b44fb9291132a4a6c47983af033e221c44b8abf105e073c0e68b1d15d629b4085950d00da2c5c18086ef158d003655b800d084e057410385e107fa0fec43c860b0c8e0ebc31689f711e610245368abf039e2baca24810b15a64bc458b42078bc221e40e68409157d00ce17883a8801b003455b8207006605760ae8b2483470ddc2bb408387022b6a019c00b0066328c0418c4f06760852041c00b19460cec2068cb50016108c65140339656109c19d84270bc221fc0198083039a2a941948a8903464e44545838d153e0994228834c810729d404184ef170d020e5c582b117020e349c88b7c806700cc0418abe86ef16941bb403380662c721dac81f297d00ce21383b500660dcc1be8ae3103e0db40c88abe806700cca9f83e10c3a21fc0048429103e30e42288bfe8853002c20bc8a511521d9c46943b58bc210c2103cab7001a002c1e48b2b040e105c1da8ca302d631421dac8770bc20ed4627840904290ed60b583b50336315a1dac16b0bc221dc1fe83fb08520ed45bb44299022514c3a6816b039a4e745448be105e6041c39183c51769105e657816b18b9081e5928207082e109e0058b0e882f0cec20b838d081a204421393af1166073454f442783362e1a20bc33b081a105c53a84e316f9105e40893af1166073454f8417078a29e220bc5e12a860f3c9ce8a7e881b2e0c0e68a94840f1034103841708470cec5c1863113ee23cca2492f317d5105e4088417275e514c459939d2a7e51245f8830707d60f34a388bdc882f048c1f0800b03cd081e0058c7f1946002ca858c17040e4e44649440f831e1b0c0528493022910361c6800b081a328c653833b116618c45c189f7293a23cca248bea881b0e34005840d033632ea206c38d067618c44fb88f3289210345c392f317e1)))) (q (q (ReplayFast.packedGroup 6 0x344a152c2a5143118de6da8dab1b8211e46df412b9af6360c6c78d8d2a3a11e2093d4e7024e40f409590b88253130c2ec4127a9ce04a4093903684a74844855825323ad18ae6da85971b6118a66ae8619846235ba30ace3d1c86019c70c46079aea182c2f9cd6f1ae6019c6b345f18bc2177c7ba45878b0e213c2bf45e590e21a7ca70887085334b94431884d0d7e0a642c145d5a9e64f322e9c0f3275e206c058402394ba008c53045d18c3a28221d0c39f0741173e1e983cd1d6517062e0883e8b9b0c1ca5945cb9d36167473f45bb85aa166401e40758c3a01d209bc5e3026d10262d381ff0b4e205420445b3903e04922d2d1390a4647d22d1c6950de9165617793148b1f1ceca9e458da9e203ca2c0c3c51da500ae01584d128a515e69c08cf08aeb0f44734456b8c1a4e5208ec7a30239159e2b381bf1bca0e046e14567837e37622b0c3d313d6526c4fb455f86ea339a2aec3952981156630587f1277115466948d2d0d52349229ec5cf263d07d629e8cf0837f07d40df453d8b3233e213ac5a704e914ee1ee95228a6f02ec01845258bc2177c70b45219bd20dd46eb451b8d52389227ac4f51bad143637186e7004d102628580a50812106cabe450385de0c1c6dd44c1898209566f68dc504aa37e227bc6270a09135628581f7222109de2ee84d4802709dc94893ad252a18cc683888925621e8c3409535002513067a58f711eba13047b444f59b8238946f48e4305de1bf226ac5df1ff9133e17794b289831aa496c926089770dd43e084f889631da4a3544698f6e1f0471042559bde09546fa860b08d2139ca9244ab8c1638ba240c3f708d70ef40b743f787ee13ac25843f78962137c1fb43f99076367a1fbccf302de12c46f883f707920fe425d92e71c5d0fe61e9848087ef38a47078cf302de12c46f884ab07f20f1c679846b07ed0fe645783f90582353225dc8af1c5d011e02388a289670f4c2f1849a896312ac0f443ad8bbe032c39284b12822170c25489d111e6259c1d644b193da27dc4b088f3075b0abc1d6955e89570f240b742af81961c9415744a584b616cc90844938c160b82241c5df046112067148d4d0582383a23dc6d10e3e1e2211cc7510e2e1e1201ac2390ed21bbc45994331146202401a446f8bde14849d6420d8a624b6c106446b88d63dac1838f7c88d70bbc1798fe888cf0f4ca184465893e4a544f584618c1a504222ec713293d0fe61e983f8886310c49e340738c4a0014287845d00e511569af92b284ab1c8412a43f799e603bc1fb90e088a322ec5044405aa6e257c3d186ad01f205142028422889f178431792d90e610fde1fb80cb0192397a1fbcf3f018e3a0a1d7c60d11ea127a0b7ce2d19e60de41d7816f09be383a0b7c44f1ad60f442f58b0328c6367c2288db7026a38a429b8e2f0c2611541808d85104a377ca2f816f111238ac38988c9077e1bbc6e6879f06ea0fda22ac61307a204d42f585f71ebe0fac3938719133a4a44365895f0d5a1e8c2214451889e35ac1e885eb05de17dc39084eb1c51113e2278db703a23534aa692f11c51113e1d481d11a99110e3ad93ef084d10e634087c9145e101a218ca11084d0006000846a836700040d94029800200a204cc001013110a600087b082b300040ac41ef800207ba009c0010025109e00089c2884700044e3441780024eda203c0011389101600088e287ff000446c43af86f233cc6f883ff09ee38a40ee83af1a990ffe6f883791c1e07746a683b901da367a1fec2e5051e4f9a05cc0b926d50eae321863f24a90e4e45a92e686f30de4713431fa53621dc444831f11090e361e783e5133e21dcaa18723051e245418fc5bf063d0de61c9838d19e60eac7168df106f238a41fe92f11b6d0ff61bc8e290bc20f3c17783fd296638ba1fec5e1296e114471584cd1b990de618380611c5e0de49798db686f317841e7954306f10fee183806087f30f3c7bf41a78e56032c5298a55139a273c0d384a887ef1d343ef43b185f652ca1d5c39303d10e8637784648727389c1c683ab25e638b41c68cf31c5e0e4c71483af07410eae716838d075633cc0e78d4d29ee38a41d7c8170772367a1d5ce2d071a17846798db71c5e0e4c1188e2887270e4c1d0c1cf1a990e4e11d84e11c1d0e3627881e6870f00042f083d105f6110c2fb8f5f133a1a0438d929129da257c3d186ad13f50e0e00083df0bc218bc50c89eb13da4a4494d93ad110e22243d186ad0d021c6c4fd4137826e11fc0938eb686f30f146cf434d878a078a1a4c77713d606321a3c8cb07421bbc3cf886d0e261ebc99443318daa1e2203cc62100f10cbe75c872505d7034494283ad14bd01e6452880900f10b861e982f1251e19f2169c4f5066d09e617883cf25ad015e255805684cb03f410ac9292536081e00085ef255e06ac1958145008215aa0d1c3df10f2067c94a92912a3e24920c0c393291d05be13c928d001105763bb899c827b17bc4938a4b027a4d0206cc3df02de0faa055c9eb282101860b7950c8067113ca08400d8bda0f7c12493f50355002e1788a468003002c019834901b200042119391001616241c1842700661674103800d15d62b8c5788af906fa0f3429c84e914d90006213800b00020b4a005c00b0067000458e400b884600041038427001600cc1bb87f100c218240558c5d189e) (ReplayFast.packedGroup 6 0x34f2123c1cd0bc60f1c1238231296613bc225c2e31b45091e1238e18803f007c03f844b057d128e6c88d3f1b6636ec6d682fd1f21112e08793cd089636f46d68009134a273c318859d09d236c200fc07f057e0f1c087937d279a07341e7892f089612ec28a8577090e125c01884c11a9234f46a18d531aa2177c14782e304aa1c9413c899f134617142e389611396256c47782ad09460c347e887890daa007a260c5fb0a1624bc2258475098205544d289cf0c6216242a185450842222c2e944bb897613044d289cf0c6226e42748d990a5a37f2260c3cf04aa0fa46ca837d1b4912ee6a18d531a9600242cc953e88eb0f3c943838912520bc44cf84419bc610360048e38857f36bc20682bf1bda37ec6cb85df0c1618bc4f689f11252244c9428d45039a33ac02282e501961752206c2bf0b0237b46fd85df074708c42778df4857f0afc6d742e983223d3ca5742bf925e37b46fa83c70557365c41d808c8037027c00d4291839a3a1a145c60b089d0a1e171872b087d09f66df8db51b5612ec6d6427585c60182139cd3f1b7e09be1628dba836b06d46aa426b99ca3b6ca594255879e095212ccd91250a34fa12ac2e307d5091e6d4852d1aad04ce13c8e3c81c334b42278d0e81bb038406e8133039509169d780f526fa15b48eb82bf242103a639280e8847f169c206953c84131c949d941b5833615bc6a8874d001504ae3228cf919ca33a46718cef19f60df415540e985ce1e12053d56b1bb21fd46fb40458c8a01146cb86270a5e0472046c3c91a8901160158645014e011404680e90786049e2b38290823736941388d9481d3149407494b302363862074cda700c236a2022c0450056189ca2340a7808a066c7b38645014e3b6c0cd80e90bbe52cca1883c91aad03a60cd8e1929660fac2ee899d134a4a444e794ed0c621fc42c480e91c19029e3228edb008a066c09385df2966066c053811ba8c6390a053c19b010319146d440458c4e14bc022407f8c4e14ba022c07f0c8a011408d802b0c4e3b1c05381e903ce04ac040853b2ad628643fa8f6f0eaa3fba095d3af01e61634261856d29863c24908407f8c4e14bc3138645005601145148ec7014e020403485050a7655ac3a6843d0b561fc49ea8583128e525a022c6450056189c03f80450a5e196c292921b0256049e70c80611c2d0116313852f0c8a01fc01586270cb6486c0f385050b1a4ebc0798a39088a10f44a38573098647049038209269206d44db812721c24b8423a804523f904ae09583ad28c652cc808412b8bbe52cc7ab87211eb504766f68daf133637e208dc11b1eda0bfc788411b85e60b9479c40a79e563f147e1899b1ec102367b382fb05de3c6478e8f131e1e1fd42ef956a81033fc47b98f3b13363f9203fc307259e0bec78b40538786234a024cd1f1db6365c1728dae80570124313802b09ce14bc46940498c4e079c27b88c709ee1e74024802b0c4e180c08d83a50ace19143138a39050e07a426282e9015a530c12c85b704de479a024c627005601249be8602809313dc46384f70c4e00ac30183a50ace063c30d86450ece28e4454856d0f3a0a1c17480ad04d6479a015d38f0c4e07a41e4862703ce014c32280a70b56139c4678811024a00ac30d85ab299a11140f381e9105615340cd88110ade28e409280b10cb6080c9a88773031e19dc373811d0bca21c403f8e490d3a0ba48c1864b0a96153c046812b009247fc90491bb0102483a095d1b723ee4e2c8fd408da36a47a404691e4823b1b9c1d1885b023a11d413e86a2823b017c3428484814f189c0f381bd03d20694029864509ee066c3ce80a7128e046c13a8f4b023a04ac1238244814f014c27b879d0f2a066c31381e7037a07a40d2861b0c8a136c7768497092a029c2c3818f001e3d2c095823f048f162431889ed13ee4a6c479824719ca33f42a883dd29660b8c1f4855f1a19091e13982550981047642888670b05029e428886727a9014e2658441087a4b94322862703ce13242b78505117e1e74029828705d2193a029c62703d207dc21e8505117e3d2c3cd81e7099215bc415837310a2219c42d80532812339467e863107ba182c4f681310c99014e1d183730c4e079c0de81e9034a10f42208645051609cc02981b513be540a029c2470c8a40d49ae8053014e09f401b811d04ab18dc76d8254823b48349059181241e44e42d2868102390a2e7a595251ece0fa44d289cf0c5e182c27a412b850e02b412c812a850f0a1ca07828a801f023c007464f8c4e079c0de81e9034a10f40fb8f4b0c9e130632884c125a919467a594b309e9193ea048ce519fa182c31689ed13ee4a6c47987e30aa1193694d855084e713d496a420f8eaa09ca02cc059041d192e8879115222619e4219436386c646b22b1c627235a15f40ba85891f6914de2b185368aef17ec2bb46498462387a2d1ce411b7a08c471c45638b323e141d78db48a6f3e141d78dbc85ab34ec6c682d51b0513669f081cb092e14da1a6c62706990a266ab8e431bae4afc72042858c3652bc40f84d88037006c9b88285039501de9728076850b28e42b1407780ee0a2c2d1828480bf0a2402f92fc8c8b0ee42c046419c3e38ec6e88f831aa10f566a883d51c75153e89b9131011a44ea122d2e526a6160a11fc61f048a53142be423da5ca25dc2a7823d047e)) (q (ReplayFast.packedGroup 6 0xd6669e82c51b4d0d4e6d187311c750ca63c483118e421c946d3430f8c6227b494d827284a74844129897323ad0bb670585971c490ba6313957e857f0f0c6e842bd83a60af4705859d0b450af612c85890c1618bc4f583f50c510abe1df8dd085230f6c2b1428b8da63f441618782850f3abc9428e4c84fb4a4494a861b1dd254dc9d685d7096d09d61d78d6e84d7177c305862f13da24a413582311d4e00cc723426b9d5a4a14725426383a61862059c12323ae1344264813f0282448c934921121de094c05986b7254d09664dc8e070b3237fa128c3bd0015092e6a58e1f10763672007c5fd0492530c3e8818f092e003a124c5a709a9091e17f82ae848b06442d9423985ce152210bc58b0801038e1f080e283070e14128405d91820172098c3d10b9d027e091864480e30f442a04065879a060a02ec5ad00b9017e229807080b7178409840138e62365a005c00b0a9a027c02f806500b617c400940e18e422222009cdbf1b8235741e9860b28de054475b862f13d627b44fb9295253623cc0e2806b0025017e04f800b00be03842f185df042714940a4c3c91a9103862a680e10c1a052431789eb13ee23cc12a802b1c86369c125847f037f0f146aa40e181c235d2095c2311c25038630582310c5e35bc4fb88f304aa04ac6ad409f80ca027c02d80e107a218342f8862f13d64a540e2817513ee23cc4f6929b1b6636fc227888725620cac6c887af06e636ec0df8dbd102216844598263262610b4436827d0ec61b943d68026837f104c25d40e180b6027c032854d01c214940a48e1681c3016c032809f0bbe038430685df0a9a05240cd81be82930f44306862f13d64a540e289f711e627b494d8eb701fe067c43b8473110e4ac415d89990f4a0c6c0a441bf84f238ea0dac3bf1ba904ae277858081c3019404f860d075e016c07094bb09de04aa070c62f13ee23cc31388d3262603840a78de281c3053c20640c3828a000204fc00b1ace002c6ae80650016027c0618d730312356c0cd80e083130f3c14340e19ae6177c31382b11ac20efc6b881bf0652357a06ec9f711e60952061c3cf1ae635bc17880a78e4210fa04fc06500160f1c04f8767115a24da04fc61d013e52bc3a68d5b1ade0954a3980e8813f0f3c2ef8d611ab635bc147825504f2267c2e285c712b60c341e18d5e80cb36bc02fc05b1d8e002c02f86451a0218341d780e11a4d017e02d805f1bda13bc3068df900ce37d202fc00b1ac5016e005802b879250a200fc4e9099246b200dc3c903c9002e00f80a70016191400d85f11b7e00ac022826b1eee518c78e40459a1634741458d228057187c174801b0016130200dc00b0c8a029c00d802b008a0bbca248061133e36a470c896107f9011667e827519c500ae30f82e90036029c1e7800b0c8a007c015804527524b3c032843e8037002c32280a7003e149467d8edb1b4e385c02294b3075a390ca5d8e3a8017029c00f800b003636fc6d98dc10c16019c2778dba8037043c9e681cd09de128c08781cd1b7e13bc9be93cd01ba136469f8db31b5a36ec1e6872101160dcc1bd801b1af1002e00580a7003e073427780379d0e00dc02d83cf05e2550c21f87211b35016e7098da30a5a354201bcda71c2e14b46aa400b8016007c14880a7021e4f3401b805b09de21dc1e78627119e38f46f1860b28de0544030862f057a0b0c4f589f7203623cc492834507d1016e1e782f1046210fc3908e18806f390c11884ef1c75002e08780dd09b2073400f8291014e0f3c9e68037001635246ee805f033620442b78e130e9a0bc40a78f5f0712268c4d287af11de273c3c386310d9a162428f887109d238341b9805b06a5017e08793cd1bba07346a4937d079e189c1bb8e150ada16ec1be84ef1c1a0f2c46984750f5e174c0aa84210a8d002e0538037021e037426c93cd1472073400f805f036a066c408856f0e9a1db43b9800b1bc6027c28585a7014a4da402d80c30c763742061c5a70f5a48dc21080b080b720cc02d409f8c4e190410b809f0c6213a4abf409f87aa27b202fc10f26fa189c1bb856d09de234c07982450e9a002c71c859d09d2381201bc10f01ba136401b937d031e029c1e793cd003e189c70b80c3033615bc71d874d05e20fac4d188ef0f0e1b342748e090dae3634109809f00bd030e08793cd1bce07346aa937d02ea0f3c1bb8e3f0fe200241be84ef133a268c1248e3b130223bc06182f106b60d6423d823906220c3c0f740a7814e36ba0a6c44f0e621cac2e1814c814f007c0538188843337b46fc844f1b2d029e053801f1d8e0e8c6fd40a7814e007c0cd856f021e4df40c7874d039a4f346f68df91a8a37d407687210656291c6cb8a5305da03744778d7d09b21e0c109809f0d9a017a053c01f014e06263228219279a03d46f68df919d606246cb4219808a33aa053c01f1d8e043c9e682191bf60f740534219803e0862122c2452245086631384ef039a37b46fc8d451bee08642dd8dee8433043c6fc81cd1a8a03b46cb80dd09b24df41bb856d11a637d42e9832b0432108452a82b525121a5c84192ae803f091c00f82bf0c4e096429744c1808a339212cc10f039a4f346e0860b1a7e36cc6d685e30c5e27b44fb892911e609647ff84bb877e36aa123c07f003e0afc0e682471aae352430585df0c5e27dc47983c704aa) (q (ReplayFast.packedGroup 6 0x98e0b581e684a7032c39282ff095204b43c2848701ea1d34a4b41398272141202cc4e900b1028e1cd82370146220a128c3cd2abd092645685d0847b0be419842218c3a114200fc01f1b51086e94280d114bd084e3958877250a0344493892d1d7624944b18220803f4a140ec8d568017007c6d9801f0016081e2f1821284070ef474340ff9d0e08fc740400b81fe191400f800b19de366c1018e13075e359c10d8817040d080e00f80ff0c8a366c677800b29ee38640958d49075e073c6b3412b8c1643ea01ec03d012d03fe00f8db301fe002c1de820281ff002c0e9801f1ace04ac005801f1c3205ac70a80ff0b3a13a46fe40ff8016007c07f8207877a385a07fc60d0c5a27b494d89291d6a03fc07e91bd003e002c2778e1315ea048c04b820702d904ae095800b077a1492095c4ef003e04aa10dc1cf1a91080e0ec8e8683eb16746fe41a787322064a45886e82db07646a44045873205b200fc251008a069c00f80cb023636fa0a6c74d0952121ca4b411b8bbe053200fc1a7008a007c128800b023634820d3c045003e064e3228d90808b002c128801f008a064c0d381f50bbe0ebc0e7826283eb002c128801f008a064c0d3899b1c7620ec6aa41a7832619146d385df075e069c0e78d5a834f34f4aa68da2832702cc67d811b81da113c3068cdf039e3372059c64519c5011600f864504a2177c005811b008a02cc0b581931f1a086c0d38f1c83732734185419384a2007c322811b031a27b494d81928167046c00581b901650116a7b80448373046c00f864504a2177c00588910c1618bc4f589ed253601140fa81b9089e36fa0dcd29104e23c6c0dc8f0f135a3c341c88103039e3a9a0facf8b0e623c620dcce59041a3c6a022c0451a41046e00f864504a2002c08d816b037207d41018da91336390a101c5df04a2007c08d800b02d606e40fa83af0c8a06344f689290406073c13942038a62177c11e8d3c83eb33f432285df0c160f74317956b13da1fc449484e72812080c6719285089e33fa0dcc00b023605ac00f864504a2177c31889ed125209240dc81f5039e09ba0fac63113da24a40e785df03ea08f63c7899b1aa907d63228d3d041a369a0dcc16b04a5046e00f864504a2177c00594f7047a0a0c13581f50236139c81d411b8bbe0f740c6956b13d627b44f887f1252224a448984e7039e06e408d878f1336172a0fac61b201e07d467e843d0a160f742ac857c84d70a0c00594f7003e09441354283847a002ca7b801f0bbe09241418537075e142c02c8d7526d20f742ac4283a01e07d466f8ac319f9092600594f7003e191412885df04920ebc139c2631ab508f600594f7003e09442c4823d04d7073c31889ed125219142ef825304d609be733878f13363a72135c63113e2244c4f689290bbe47cc3f881b904d61e3c4cd8e7522d23a6a0dcc191279a06e407a826f05ca5102137c26f04763992137d29b125214c473189ad1cb509ae2ef826b041a3cbc8b48f5884d7398c8b48e5c84a71914a2a423d84a608f2131c99b1ae5094e1dd800a8493007c322825128a908f600f942484373e343988f1c832736fc3988d90827310f413e401f89d2007a059d4f71b81007e00580b30326002c128801f016604e46df81d90bbe183431789ed253609bc69f41398272064e0e98d5c827305ac6e085df0c1a18bc4f689eb252a0f7cab595370fe205d409c85890c5614f46df845f032504e6465860d0c5e27ac074929526d654dc03583df14321d34ab587f113da4a6c3be816b07c236fc1a381390b4e0edc31b419383b234fa09cc1232972050412940e98732040a059c00b003e05ac12885df016613bc0748263027103a62ef860d07b618bc4f589ed252a4a6c0e2817501d20bb41248e3d1aae0b1472140e98c1a18bc4f5858904620fd417440b3816613bc005801f04a205ac0e98606816713bc059800b003e05ac128860d0c2a177c1ed856b237a067c11891f301d20d446f1413983a635d2059c00b04a2007c40c81d3016503a631889eb10f214fc163892481670e6431889ed2536177c1dc836d02ea46f403bcd730e62356a02ccd710b3a359200fc4ef0bbe002c1ad81d30272007c2c48259057a086c285861d114e05d4264857e803f007c074800a803f04e403b862700160d6c0e982510bbe0764059830f07b646f42b5817501ea186c11e80590ad2007a09cc00b0bbe0d6c98982bd0c6227b494d80770c4e074c12883b703b202cc13983db237a15ac0ba80f50c3604e40c982a50511064e141836282730edc31889ed253627ac081828880ef002c1ad81d30bbe01dc2c48259057a187445393130436132419d4077801601dc074c61d06b6229c3a681d904a218c44f888ef13da4a6c1dc827306a603a41958da680ef0d6c135800b04a2189c0ec81d300ee16dc28580b30bbe094431889ed253609cc8de81750c1a0d6c09c87f123e6185209cc61b07b615ac07a86270522007c9728058816718c44f6929b0bbe18a47268ec1058a3afa03bc00b06b609ac12883ef0282186c0e981d90c4e01dc18781390ad202cc2be91ad0a2602140c9426b8c6227b449489eb0016094498983bb072e0ee40e9826b0c1a040c30a426b84d60a1a09cd21124f204e416191228437086c2ce8d6502c6376a10dcd7102c637920b3c7e702ce086a1adc3f10015) (ReplayFast.packedGroup 6 0x15c70a85a70a1605ac6cd800b007237741e9860b027a4a44a7688990fe21d340d38d670c3e07fc0b08175044e12b448e83a11b91069e1e9813d28be068c0d79340827b267409e83ea82d7007c70b81eb1c1a05ac1e28d4882d7007c0d34039803e01046f68e170a4a0f4c3058af500160adc01c864519de366c085838729f2359a01cc01f1c2e01046f6800b0072384c03083031d0a360201cc01f008237b42928e1700ae385440c800b02d6366c0f58e0d007235240e683c11ace372423c80d90b2e0bd40facdfd0146360201cc01f008237b41e9860b001600e47c183eb1b920bd419e8d8083d7007c00580411bda149470b8057022e38520b5c01f1c2e14940208ded078a352402b8e1502d638340d3cf83029905ae005801f008237b428585a724fa359c3bb88251b0226740af837f029b0efc6e441398bc2550a07fd31300ea234a02cd429008303fc00f8e13008205ac70c860b00b204e43228d9b009a0f2470b413983b2016600f804102d638643058d4900b2191467790fb1b35016600f800b03a6359c020820302d64f0c70c404181fe007c709800b0c4e010470c80590c8a366c1de8e17009a1834012c0251acd010600f8e1501fe189c30580410c8a33bc6cd90fb1a92073c6b3813913d605340fa86308083007c0b6801f0016074c6b383df0246182c57a82b70bc618bc2b589eb13da4a5449481a9035654dc02080c2829b182c00f8ac3107e383207fc3bb029a232c00583b70442007c07f8e191a92372443c860b033a18bc4f68929253606acaab81a91c1a08fc2d38e1726824a940d383211bba0ee41ec8e611b35053602c86450016088400f814d039e07ac30580ae83d7007c70c414d8776509402cc01f03a638541de8058815f366c67790fb1a91016600f8d670c1a385c292862f13da4a6c4d683b71b91007e057801f0016189c02c92f100490166005801f29f202bc0de81eb043208f402c81a5029a38f40c592d4829b007c0058059039e086405794f903d608f4065811f0bbe189c1d8818d1bea37640a689ec80b30864005801f015e53e40f5823d0196177c1288e3d1aae1c9487d80592509094610c800b003e02bca7c81eb047a032c08f85df0c4e182c0c690fb13da35446a1814d93961c940a68068847b177c67e860b0c5e00cc4fb8cdd11e6073c0dc8cea843307ac00f800b29f202bc3228ce31b4636546d483d90c1606344f6929b0432073c6cb81350792369a10cc6450c4e07a41de826e84030f246fc41eb80164bc400f41b999d2094467b418b85f60eb20bdc3c919f502be00f800b021a540c0ba81cd03a64f342ef84ef015e4bcc2ef817b031606e4317860b1aae058c71e41b993da27dc49488f305124a1415e83d31aad062e6ca8da9261601a20bdcdfb1a8a365c3058032815f1a9416d80af0e9a37ec0348dd882c71c9417e8150815f0b6c16b874d077e089ca378dd7123a37a2050c3cd0269009630f93f10a6a4e743bc811f292e062c0c7857b0ada15cc2828495092e009405780a1095a290a050c41901421bac242411b85fa3ae204cc1910501019694280ed125240447e9899f04a101660dc892c803f007c04c8d630bbe002c02c864519be356c17d946329660eb46b98d75049235ba02cc06500162894032811b003e35bc04c8d63001635c402c8535273a13a46b087f11aca0f341be81ea82a30bac75c411b80ca007c00584b11ae202646b180751ac20df41e685d1115a35cc139927f0e56356a032c01f001602640328d750c16177c31789ed12520f1c6ad9285079234e2032cd750c1635cc032844f1ab50196305806500ce35ba032cd630bbe153408d882b0efa0a5c30581231576177c15b815128de018431786ad13da27dc94d88f3110e22243d187270e32105c4ba8a3706120194403411b9ac635c402bc60b00ae18ba04cc01f0132191466f8d5b02360ef46b9411b8196046a04cc00b0d4a007c6ba860b0132191466f8d5b21f634e422780c1879235ca04cc01f1aea02641e3801f1ab6007c305803303b234e204cc01f1aea182c6b9844f25ed007e143862703ce0864143801f077a05ac2ef860d0c5e27c4477891313da4a6c4e589610c8a002c1a9826f062214d418580c10402113c11e8cfb1642379c06582ff02c605ec0bb82b30952129c0978fd10916012c04c42018c1a18bc4f888ef13da4a6c3228ce31b4e365425a932902c635dc3d787b502ea0e741358d9c81830c442ef860d0c5e27c4477891313da2584187844f047a33ec5908de71baa032c17f816302f605dc159812f1fa203041008098861f019c6d3430b9c7e01346d242f981ea1a82143c01f0d4a002a10cc01f0016174445684b100ea088430682730bbe18bc10c89f711e60a1c2278e3f0012379a143cda500123652139c00b0442189c1e281e4803f007c139860d0bbe0a1c6fd82e99c7a50444f689f7253623cc07081b11c860b1e1e38da8857b4a14aaf8d44854b3624148c0d51bc50a266d192851aa1094e4448e3a803f09cc30685df0c4e007c322862f051227b44f88e3d19fa36a44e5891311de094a144c273003e18342ef86270c5e04e44f5401f8c1a0a1ca0889ed12520ee400f428788c227ac3bb800a84df09bc1ac428385f61462139cf2d0c4e09c627784f084df177c317844f13da3f8c6aa426b8a1617f40b2834320b1))))) (q (q (q (ReplayFast.packedGroup 6 0x224c6c6408b99f653546df83d3104a36340ae867f036900a66fc802900eb07446b9402999f60c1c70b8de707a6184c1e28da70622032c1938463017226744cf87530e9e03e407b9295252225844e59537275a0acc25381770ff600a200bc065001a005c03a8df31bda06944f4808b14960caa045cceb29aa1ddc6d74075802e019400680751c2233bc183950d133a4a440458ddd04fe120406183072a1a2674948861707a621e40cf8613253204840d1895f0c7a09f407b87091c2a07dc2d48e0d2826179c2839543052a2652045c08b018707446b3408b867e33bc183950d133a4a4494a8af5033e184c94c9537275a257c07c80f702ea1fc4356874f0116383412f8e0f2a52155470a85ad078a366c32d87232415022e2f393650f7a54344ce887926ca1e8c211892312f226542ab814b030901d61e980c3026a33a467a807503a2337a00bc00d002e076c6f9401780ca003400b81db1c21005e0e683d30bd6550c1958a4b0e4217dc178830314ae23cc1f48373002e076c6b680751bc1005e00b810303b635b2032c00d1c2637d471d8e3103b633dca3183c51b4501460e88d6e801b00340288e371bf638646ab8e3d1c860b14aa68a5719fa23cc0a78dc103aa35d42018e851b1d0146006805100ca385c6fc8d551c6a0f4c1608cfb011607546b9408b87a6184c1708dbf0eee20944ce8d8d06060faa032c08b019e01946f640cf90f20f4c0618af51a9233bc0ce85ef102e0c1c6cd950d26ca17dc4ce899f0e3a1c549488969125206a40d580bf019e359c0708db329f2383c307807d11321ab43d183bf084e37244ab8b5481c31d54a6388951c1e1fc40c893cd01ea0b3c1138370819f17bc183950d133e24a40d580bf018a06a44ce9291252a0f4c2fb87150e3a4d94309846f080a4a62061c3d30bd61c8409a85f705e20c0c6728ce1104a035408f8cde8117022c6f98ded1a8a0b1452580c303aa358a061d2910eee25c46d7408b8116384406181d51acd030e30982e11b661ddc412899d08063602045c3d30bd61c8419595430bee292c52a8a5705e20c0c94488f307d20dcc00b808b1a7234fc4128d3a811717ac9d081a9019e022a00bc0c303aa043400b8da0818707546dc408ba52a048c04581031d0a3562045cd5d159e54dc061936a80a300347098df51c6235441e984ed19ee14c41d494310a72249c6dd830106e6362408180d5023e35ba006c00d00a238447098e171bda38646a48ddd0bde0f4caa18d9b03aa33bc183950d26ca17dc4ce899f0e264a44494827f035206ac70780bd05b2383428f8523056a08cc1d54051801a014471b8dfb1bd238f472183cd026a075467e405180a203840458df919f635541e982c08117019439085eb07a604d4aa18cdd19d2338c04580eb877e157a070cdf519ee38ec6a88de307a6518c29c8da300b30dd41574051801a01440ea8e3480a30144006805903aa353a02cc05903aa378202cc2c514ae23cc02c80ed03aa3aaa02cc05903aa37ca02ccfff03aa373a028c00d03aa38c2006c05101d601640068dfb1aae33f471e8131058100361ef800d1c7637e467d82c11aa900360068de319d255346a1400d801a01d4032cceb2a9a3512006cdf519ee3544064800c80b303ac091806501d601640708e2d02c2390a070c0e10222350a070c1491c5e355c71e941712660b1202cc0eb00b203847168161a9ae379a070c5eb0292377c6f18adf1a86376439080e12742292ca0280cf252a54dc9b5817900010526a6b8df100ea38a2075cd6f1ac635d469c8d730e420f4c076808b1ab60efc9aa406581d601946a18de7022303b41df8d9480cb01947218df91aaa003406883bf1b4d01960888dfb1aae01940a1c3bf1b510446091861302221c8403a8ae71a8a0b149d08a4b1d26033c94a953726d605dc00041118c2617ac43b819f1bea38c46a880ed001a517c4438da3017a094c389849d042219740af8341041626740b98e1e81d7016407584ed1bc103ae07584ed1c6903ae2768e311be601d62f5945f01c101a6718832b1c6901666fd8d571c7a390c09885210a5101467088e171bda38646a48ddd1ace17bc0d394d71b36383c0a68f8306ea082c706403990f20f748f989990ff21ff401c404185fa013a01ac8b30ed200d44b284ae807f044411b8a42807325642034025873608dc02880eb01a9007e439836d06d61bbc37082408017007c103801f008237b401f86451b3633bc17d80390016189c02c804f0049016600f80411bda00fc3228d9b19de0bec01c861d001612c403a8249141238546ee8e17079a133476a8dc8807f002c3528039803e386401c803f0c8a366c67780411bda0f4c17d83eb133e24a489a8148807f007c70c8039007e178c0a4403f803e386401c83c90016007c70c8059007e377409e8068807f002c01f80588073007c0208ded1c2e00e43228cef1b36036617d80608073007c01c8ddd008237b470b85250c1603647098061028601a206cc01f008237b429280391bba182c06c8d49039a359c2b0862e81b3007c06c8e0d02d6366c00580391bba01046f68e170a4a0f4c3058023034e22646b3813d8e9a087206cc01f02d6366c0208ded0a4a385c02b8e15007237741e98879027a35240e68e911ace37240cf945f01b23ffc1868889133a0a6c492413d803e01046f685251c2e) (ReplayFast.packedGroup 6 0x23040258d911b260bc41e783c91a7a017c1148d9506ea0f944cf892903ae555c0aa824b0fb225ac2d6809d0a8d017e69e8da905c20ea4309807519c5012e04388c100d21c9417e83c9011608a4276805901de43740f080f314724f7c03c90d1111a436c34d869921be1aac86390d7049e012c31f805f21b1022e1e482fd010e2304034808b00b2545a045c1d505fa0cbc050808b1a7e184c104408780d2021c6c883c91a7a0ea42768ce2810f01a439282fd07920cbc69f8d5304aa268c4778fd109ca351a03ac1d5011501a60348ded1b2e1c942768ceb01960bfc1e48d45250a24b448989cd11de04bc25384e51bd6115c3c4406980ea2304034808725ce3862043c0691b3601d42768cef0792352446083c30bea0f4caaf849b133a16e42f481e109ca047c9488e0d27e222643ec896b0b5a0a84223874d01a6021c776406989da02e41e4807500d234f467182c107a60f3405082291b2901a6276807511820f2407780b900b218fc877806925ce0282034c0b9065e3374392805911220f4caaf89a309ca244c4778069025e116406d4075879209ec03a8d9b1c2a352470c82fd07a60fac4ce899f252224a42958e0f09da33bc3c785b90c6a1b2c6b387f529f2377203ac4ed017213b405083d300ea18d404593f107d605d41e98059133a267c94889811252258429583f7032202fc69e8cdd1a86091c3fa837d255102fe2f681aa81730bf41838ce2814336a41978d56811735d469c8d5b07a6046a028c1db19ee0b4402840759bee354ca188cf880d337ac6a38e0b19da119c6f5830719d901966a28def02b63712014c3c7001100360068daf0a063392006c2f105e633aa004c009001a38c47088e350e420194014865b1b4203b43988d4f14a6258c0ec83f319ea542c06582ff1b9e437415991eb035a0c8c89e4065801a042467a8e111c6a00240148da100c703b40ec8d4e80530ee4004400d801200341dc80631c26366c39181df19de4e6c014406380120ee432d800d0c86018a02cc0590196032469e406380c6368c07681dd1aa1018e39081dd03be03bc87980590196553469e405999ba0344671402983ba3522006c64303be33ec70b83b91b4e032c71d83110cb609748794009801a002470b8e3b1bf238d402c82291c7e13b467d8307005235cc0318da7062205440e88d5480c707441df8d551baa14c41c09464805338ec2768cfb060e385c1148e3f0052369c18880cb064e0dbc4d18dbf122623bc3bc812d096a03d45228d8c805313b467d8e171c760c1c1e8802880b338ec6fc84ed19f60c1c70b8de7079a01646d383110196557c1b7899d133e268c6df898112c2244c3bc939d0726091c09687f11c7e0ecc07a837d05be089c1ab40599bce0f3470b8cfb060e00a6a1881be8013003401480091c6238440348a5711e6053c6dc93db0bd637841e68fff2a863aac6e7401785c60f3c28b4009801a00a427680091c2633bc18380170452385402c8db3029e0f3c4ce899f252a4a6c19b8e0d00ca359c031822900e9019607d94370386383c0ba881f04bd01660048017045238547098cef00b2366c40b8d4901860f441b483c11b9101661148e15060e01640328d6680b314d4707861105f24a6200bc0091c2633bc00b8d6700c6384c67780171ace0c1c02c80759c2a01960e88d49074e053202cce1319de005c6b380591b660c1c6ee83cd07d6267c94d8929116a4ebc3f881d11a9217bc0d481ab26824a9406280bf0e3a1c541df8dc907c6055c3d981ee80c7366c40b81d11a91016600b92f31acd005e1838ddd079a0fac4cf929b133a4a54a0b8e0f00b236cc07d8527038616e40ba8f5f0f5e005c70a8337099a38346e4929f02ca0b646a440178b522044263801680b34a6c6ee83cd0726385419b8e0d05b235241e28d9b0e460da44428dc90f5e0b72004c06319ee518c6d180091bc608a471c80591ade07441df8d511ba24b342984059a8c6368c2f5838f055d00260048d6f079a518c6d181d11aa2016429c4009879a002471c83931b76512407d8527133a184494a8e29038616a4408801702ea131a004c3cd0bd60df40048f5309f2267470f87af0f6e4a546e894171c524a7c29c81651aa1018e1958a5514ae4a24479814f00c6019404580751aba339429881d11a7d022e1958a552512022c66f8ce3250a074466e408b86562954944853128c634f40e88d5a80eb08a4031807525e6337a03ac32b14ae23cc1838a4707da1d344eb83bf01c501961958a5711e60194045807519c602846ca408ba8c606e203ac32b14ae23cc52a92890e4217ac0e880750bee0f3467485311a8501d61838ce901d65542032ccdf01423582031c32b14ae23cc1e881b1256204d4671806319d208a41df8cf90702339a031ca5711e6292c94a9417001233cc2ed8cf8805300346f98df5005235146f6954d09da33aa014c1db1bea00a41e28d96805337b467587210bd6224408e80cb05fe1cc44cd8393032e4d84511929d14a637dc38486cf0daa1b4c3b08913143e04b4097890100c64e1a00bc8110275003600680171c6e37ec70c8e3d1c8600a41e881d11ae900a609a81db19f9005e0068065002e385c6fc8e3503b600a403a8cfb060e0f4ca6a8dbf0116369c18880cb2abe26744cf89a3252a4a444b0891311de54dc9d682b3025e0ca40ba87f104ce)) (q (ReplayFast.packedGroup 6 0x42c4d285dd139e388c318947f0fc201cc14640b5816a053c9c889a51b3a273c318859709ba366205ac255133e2694494929b139e44d404b86311aaa13747488e090b2e388a04dce43027236a203ec07d013601fe1f0807e813733ec6ea8dbf079e0f046aa83bf0bc6126c6d340818bc64c5203ec08110fe189c03e8dd119ee36ec2ae8503079e026a03ec5c900fa36ac6728dc102d227dc479950d077e3b6a03ec0b519ce01f44fb88f30fc60efc061407d8c4e21fc2ae8379072a172467e85e127da085c2c493bb19e21bb43f08871077e1fc4061807c816b0f3c2e485e105de02d4a598dd6816b21fc313855d01374c141bc40818102026c67b8dbb0bc219146d1928b07823542040d4b7010217846d68ce9099e37a2040d4b70bc202046728dc10c1618bc1e689f711e60fac3228eda8143182c1e685e124fe554427c87df0d022674381929129da1e8c3ff844281030f34050837306f6020432280c30b0a08bc3d78589016a02fa061c2ef289902fe6718d7728921bbc4ce8871252205c205ac373079a21fc43b862704aa0b8c147899d252209fca7683790fe20d2c1a2887110de249414c902081431784aa889a5139e4984040c08119fa266c2708e188137026c32285e11bae339c04ec3b11b25026ea5b8dd08133234c093408b861a267c045897d0659022e43b899d133e249494d829e81130c5c4cf4087863e267a03cc0f501364df2034c85926b5011e455873f008e01a40449539004d01a645587cd2231011e3318775008d018e271800880bf0a3c12a93390559017624487510e2e0a4c385405183e207cc492404b8f6e12f2010c755004100a6014844b1be900a617882e71b2d002601484eb001100a601483b9001200a402592f104e1012e0288d6d1b4236e414780291c22012c71a872b039e353c10d82e503a633d2028cda11b7200a4708800900ba01441db8dce80a30f6c0cf828f077a38d443b82131a9e017c6f0830d00a2257202fc19f07b60a3c1de8e350426353ca5e81d91c6e33d4168893907f901766dc8da100523844719804b1c6a01746e7950b00c633d202ecda107b6067c14787b704261cdc6a78a5300a3258c1fe8e9480970ef4014ce11001237cc025805f00a2378401483c7006a38d471b805d25e235b202ec5eb052e2c2ca2f8889110e1c6404382b706ea3ffc154899d044e4a540d183e326d602d43ff88df036500a60288de100be012c6f98e110012368402e8069005238d439892ab1ffd00a61ba83cd00f233d417d940b005101e6186837527a238dc43c83cd039a353c942940b124e07e49488e1d047e08740c38e2680a3017c00492f10012012c02f86df1c6e37cc6b68051077e373c41287771b0e26741bf92b080a335b4004804b00be1b7c71b8df31c22368403c8e35078601446e7407987a217ac39587310bee292c17a81030736361a028cda11be635b402f804b1c2200241e886df1c6e0f246a79285124e4a549b580f500f24af4028407986fe014202fce11001236e402f80791c69021e1df8dce80f337cc00b8da109de33d41d483c51a9d01a66e7950b00d101d61e78375061a06ec27d406989de33d200bc5eb002d017e00483c90891012e6f98e11001238cc2778cf52a16373c0258e350bd6278ca318a551b424a241e285311a9d012e0258df31c6600242778cf52a16373c1c0805d0f9638dc1e983671ce2389c4ce898129f2378418687f529d5017678a8008809737cc71980091c2213bc67a950b1b9e0e046dc83cf05de0f944cf929b0096528c71a404b9be638cc708800909de33d4a858dcf1b720f3c1c082ef07ca267c494853100530f246a7401b8fe211da004c009077a012c00d852f0011006e014804b1be638447188da105fa006c0e6832f1a9d006e004804b0035014606a8d86809700241de80090052012c7098df51b460144457805d078608a46e88de3079a0dd41e48d510512502c49382fb252a33dc0ea8a291ade505c714405d9b46384c71c827b1b760b8c1e783c91aa2502c1c082be80a3012c6d18df51c2638f443c83d300a20f0c6e883c91aa20a2483285ed124e24a44cf805d1b760a3c17181a109f501769489295078637441e9805d19ee4ffc1b9837506fe378c6c4823700be35bc04c8e290c1e35bc1e9811f05be1d3444d87f106d5017e37f953680bb0f0c6e883d310f207546b7953726d605d407a805f05ea362414883c31ba2505c1ba830d1c5207e402e8e1e80bf502c1ba837f054901460258df51c7a0f4c6d18e131c7201446a885ed0a5a3ae4a03849b1b760bd41c0837d19ee36246e88de303aa06046b74051809637d471e8da300be36ec12a899d252a014202fc04b1bea38e41e98da31c2607446b7805f252a4a44a9b93ad02ea1fc43fa8de3112636241c282f507ca076c4d18cf712260d742728e0480bf38e41e98da3133a0fac2208e7105ea37440c08d88809701a40258ded055636ba025c0690096366c6d9828f079e017c1e18dc900ea38641148ddd06ea0c3427d899d133e24a41e48d49033a24942de878f09da33ba03ac28f05fa0b843aa82550c26183c4ce8d671c1e25a416682392a32377202fc069009636cc1e78d9b05fa385412a899d0792352402f8e19115e13b43eb8cee80bf25a4948828f0eaa0b3429589710472377470795191acd012e03480870786) (q (ReplayFast.packedGroup 6 0x74c0e681210c1204343138589027a03541e188cf0a4a196c31689eb13da4a44494929b01b601f407082fd004e03c209ec58901ca04440e981cd0242182431383c3119e149432d862d13da24a494d80e1012603c41889239243609a40a090ae8253189c1de852e8243002c7078e291be2353408fc1631b3d021608884ef010902560a48d4c810b0c540978111021a039400580190c4e087416b86c5039a4fc431181d30ee2021404a80d503320f0c0a986050251025697993f105ae54841b092ff012a0f0c467886d10de11f42d840f19b36385c4f28d4881cb138c08840db9b2a09fc6d4407d80fa37ea068c3c10455006618a812f25e20062049cd3b1b024a146bb4019862a04bc08f83c1062a04bc00c93f080a737b417e8d9a804f0c4490d401980a60f0c18a812f024215340138627076e07a406a8d03003205cc06880db077e03c404940db8c12164c06d40938cb64844877927720ca0a9c04940d18242153431384e90b69024e1888d9a804f0f041db8315025e189c25c8315025e4fc409e83c3062a04bc0b980d105ae0b6c97f80850d8a546c1b0877101264d3c013816701ca04fc33240db9c7e38e40338e1481271f9c3ea809281a314941db80530242153431384a502c227b41df89292536038406d830301a105ce271813d876e3b4a029c627076e014a090c3b7062a04bc9c7812102ee002c70781731be238bc2ef813d28dd05de270812082e704341eb412182e604840bb8e0f1be235347148163077e367a0bbc4e3271d0486090938e82e707349c741718b1638320b5d201282238520b4c5e10bc635520b2c609086e18bc2f08e3e82c3085c304854d04b618b42f08e2282bb18849fb41578bbe00da0a8c2791add05366fa8d97009a37e20a5cddd29ae38620a4ce0f1b3e03b4716414780ce38b20a1c4dd04b104ee14782e708aa025a010c723004104e62f183db0c1a3ed4816862d00d603f44f6929b13ca085209ac5e111d6025a098cdab025f0edc00b862707820792093c5e10bba3de2011ce6f1cd639641518e6c802f008c00b83b71b55005e01180171b5d008e09381d30046005c6e2412b8bc62442093c023002e049c1dc8dc4824f008c0978127002e3714a7b83bd025504be0118017039e3712093c023024e04bc1e38dd71ba201546ea412f8046005c6e283bd0046005c6e28127039e04ae6738dd11b26375440b8d40824f005c0118dc5077a008c00b8dc5039e13846e48dd519ce375c1068d40823b27b410b40238046005c08883bf02390486271800a823b074c2a98df5039a35146cb883b09c637b208dc5e126fe18bc38989ed06aa527a088c3b7271d03e626e8e0881ef4e8c9a080bd08b903ae6ce88171c3d03861448e1281bb03d40e540db9bf237bc19a8df68047005c01180db03a607346a240db802e0f0c1db8dfb1bf201546fa8ceb09c204741df8d9681a7177411840d185aa362a011c023002e00e40e984ef0c1637d41218a61139e138ca088dec80fb09fc6ec403983a637ea011c017004600e41e1807c81030ee46f6407d80fa0edc675407d80fa08341db8dec80730edc6fd4023802e1384011803901020f0c0b793d313da24a494d81431c8644d404b8d3681030f0c0b7859109ba382a01cc03907860f742f1816f010214fc3aa83b71be900e601c83c30a2a0f7430588790bc606740b780d10a7e47cc31687570eb21d543f987f913da4a6c069802f110e040421c40d3877e3d52068c16f0bc61644118809b89ba3812040c58b0c9100e61e183dd0c16178c0b780810a7e00e489287551a69020609584dd2775008e9c883c30c8a008c6d480231c8638f440b8cfc804719142f1860b0102026c06880230486368a068c2311e8d026e1ee860b0bc6026c892853f0eaa33da04dc12b09ba5022040c5e3046238ea03ec3b71bf1015e2c58e2480730f7443c828f0bc606749e9853f23e600bc4f589ed13ee1d5c4008729124a24a40808039028e06a200bc0171b56034c02b809b079e005c03e800b1ba2373417886090b26020202bc4ef00ad026e00b80d100fa002c1e78dd31b9237342ef8609296e026c6e840d3802e015c0e68d4081a3005c02b8dd70c160b842778dd0802f005c02b807d01a2073469f40d1801636cc6db860900660efc6c840cf81ba10da065d2851b3d00de295860b0b26453a00bc057002e0f0c1df8036817f02fc6a840c98b2e18c201bc55309c6073401b40178786005a05ac3cf001638647178e3d0bbe182404dc2f125ad02666d2852d1c2901fe2f192d6802f0efc00b407d89c6015a00bc057039a015c03e84e31a92355400b8d3c80fb13bc27185e3079e0f8401483eb133e24a40d590650926026a02bc05700fe36aa02bc05700fe339a02bc07f00ae0f2432280b480af01fc673807d00fe374c1f09449134a273c177862700ae03241fb82b1018a0262064c6090b26167c6ea40c589c2002a02bcdd51bae178402b40b59a8208946c9407f878213f203ec07f00f902ce4d289cf09ba0bb4318407d80fa02d46728cfb079e1784aa180b2816b01f43be83e1001a02d46df81930efa0f8400680611b821784aa1804d01060f3430483731b5a0ed41fb40b5879e02d46ea85e12a8619146c940b58c8a189c05a800b0a4a0de405fc60904f102d61e7849301360f8431380b506f218249828da704aa) (ReplayFast.packedGroup 6 0x6b40258085006627ac94880411bae390c1998e40809706b46e48e191c2e012c70a404f877a00aa020d4d3090638e2019c5df1b8206dc6de402b803218340158ded09de37d40338df9078e365c019808c805700ac35280190c1a0104277804f035a000c09882791ba1013e2778041003218340f5860d035a09e40278e3a80830064306800b008236dc0d985df09de09e47144041800600ac00c83c709de014c6e48dd11b26177c02040538c1a01c40298db31bba366c23680cf1c29014e306807107a2177c0c3805300d60f2405f406b8c1a07bc296846d1b29014e2ef8e3904f236f2015c0190c1a014c0158e191bf6177c51382e8805700ac00c8ded0692014a015c05300060064306800b005606b40358dc91c1e032c1b38e1500ee26744f592b10c5a0dfc2c881f480ef059c0818373038100ae00c81bd005501ae02983490031014e00c860d00a638646e08dfb0bbe13bc0994053803205dc30684ef03ba014c6d982e11c25014e00c85df028a177c0ed80190c1a048c0988acf1b765044020856b25ae2864ab589eb13da27c43bf874f0ea61e0494a81670c6601ac0e04019803207640298d391ace006403b8d7301da4bda03bc3bd0031014e0e98018807f002c7148147036500660058019007e359c6b5860900a635bc03380c080a700fc0298d5d0006357c0058d6b003201dc6ba83c91ae60ccca218d7080ef00fc0298d5d0006357c6b1800b1ad6359c00c814106ce35846b883c50792356c03b8d7314ae065c4798d650152028c6ac4053807e358c0058d6b0c12359c2ef84ef02a100fe0e68018805337bc0c08df88033189c0f28003001613bc01480191b8a35046e88dc91b9a058c3048d9300ce0f1c6ea4019803237b40da8df51a8a182403380331bf20f1c6cb40198016026400c8d4d1c52047c0d940198132029c05a80d51c26014c6cd80191c2e03c4199824d026a295470a837506fe37f49448ddd0146024a00cc0d5021a4df40ba801925ce4e7445587f101c6279c01f8ddc81ab029c30480d500ce504401989ed13ee369c49488f31ffe36544738da5030600fc04940d5814e00646d180e101da24a471d899f13da3ffc04288e71bc502d604c80a7021a006405a8e191c26014ca5940b58c1250444f589ed13ee4a4449488f301c24a146d480db07a6035433f8d76814f182400c8d491a7a354417e8067130a4b5ca598d551aa60f346ab88e71a850266979821d0e9a0064005809928de38ba04cc099043a1d3400c8609078e0754a378e3d00ce390a04cc00b1a9235346a8860900ce0f1c6aa402989de070c05380291bda365c6d78df510763512014c0a7001602fc0148db71c520fe40d94029816a02fc05380190c1207bc01483cf037202641f5899f134a24a494d89cf021e4f84070941102ea03c447388ab275e1fc44f38120816b02fc05380b503c2182c01481ef9b6600cc6c840e380060214071948083c30064a5980b4814f029c6f681b51bea182403383c71bf1029e00c800b017e07846db8e2903660f3c17880a7078e38b20f0c609078e078205fc0190016353405f8d3e83c307840f5c1df1b65078631783cf04f206ec71d41df9b76019c6df41dd9bda36bc2418df483b7002c6db8e29090606ca05ac0b51b81075e6a48d3f1aae120c6a841d59c320e2c70b40f38c4a03cc80688d283a3164c6a940b5816a37ea0e1c12f002e357a0dfc19d037e04144938a4b2a8a4a1a0dfc3190636524a0ddc9ed1ef627da0dcc3cf030d05e673492ab135904161ee88790609013e2f0887707a218340cf8eb7009e18bc15d89ed13ee256c94d88f3110e0c6c958406b90f201ac0cf855702f21fe44c8848b020a242c48b841707fe256c205820506361a320cbc609032d017e171805e836b002c6f8400d8efa00320d9c00b1c1d06c612c859a82ef0f440bb41afa94a00220d6c525001104be18a812e834f184c1c141a385e20e3200ec4710039068631789ed033324a494d80f70821000604b81990001004645b8010826b182409a419982ce292a0cbc59113e5064e1ef902d0aaa10d20c3c6090b2610aa0b9c1730e61061636f93da830308b410b417fa7220fda0bbc3df07b63dca0b0ca5d126a27b40b0862c82e71cac5258167005d05ae43c8591027d051675b804f058651ba066c28b0da6128422d855b085e10a442040018c1a178c316820f13d64a54a9b89ed1252178c94381ab019a051494a819f10f20f7c028800082cf4a549488161859254da038c37500e101be2fc85450a8e143c20e806e82a707f4317414b8bc6173209ac59102690526aab892913da16642e08364828309fc9468ffe827f00bc39480b6800354dc000936a80e305fc0384013802637b209ece0f1c5a1cc46cf41219bba350c9428d94822313cc70540e59ad616446b2405780ae38ba05bc19f0c5a27ac94a89ed07be14fc136936b2a6e040438186ad0ff2155c2138647016e1232065c00b0296383a001c3c10006189c1db81e480ef01dc6b340858c1205aa013c00b1c1e032c6a64003877e0c5409792f1000500662f185df1a91000e18a812f25e60c54097801900060e541cf952080070c5409793f1010a04440e680e50032074c08687e10c4e009c09083c3119e000ca548dfd1a8e366470281631bd504863f083c3119e21bc97f82d6804f0c5409780e50222)))) (q (q (ReplayFast.packedGroup 6 0x5bc9c8860d003602dc011860d07be049c08583bb1b5d02de87d8d908077029c43c804300ea1264306831d1b7e178401d862f0e3a27ac0b380b6816b36d40c08dbe814f01e4021c0550086535405385e1063a38ea053c3af00a90236a61848080870154021808c812b006c6ab408fa7221202046c01b0c4e0ae4721405599ca01dc0478cfb00aa0232047ccf70c1a19f453188f3078e338c12a83bd19d501de00d8cfc80eb18340cf800b00ea01dc098808f10ee21fc2f0816f0c5e27ac4f6929b110e22243df87b3012a0f7cab58a1902ce04043568703016e105c0338508812b006c7bb80671f11023e03c8db30476006c6df83c903ad01e600d8dc080ef119403b94d51c2501de232801b1c3101d66728071803633f467b848319dd006e008801b00e2189ca36401b8022006c00b80768037006c047404993da10540cc401b8022006ca5b80770c4a006c03880950bfa01241fb88110016142c88185a10b4e15bc387840f0af9012603b86450092024c03c80750c12029c6d194631c2602d4a958dba816b0f3c98240a780ee191402480750bc2019c02682791b3654ac6c8409580ee1914024809300ea178400d8071012a0fdc2b7874d014e02d470f87c109fe3d7c6f183cf03224fc46dd40b58bc21402053c5e11b3a1f0427f8f5f1b2a0f3c0c893f11b21025630481811b3a013470f407980ea19141e480490bc201c43138ce319ee020caa18375079e33a49ed8ce480eb05ec32283c9009201c46d38e3b0316385c04a817f02f601dc3228049079238ec6d3818b1c2e1824053817b00ee19140248093079238ec04a8da70316385ca248279134616f42df891311de01cc247807500f2379a04ac077079201243228da70316385c7118095014f54ac6df4095a89226944e784dd01923822024c011014e002c3008645003601dc2b7819b00e2003c26e8a2502ba54940248511016233ac6fa874d0c62041c4f8871312260254a4f84d1083e4ddc0e540a780e2006ca5b8df500e20fdc30483c5014e01346cb40a780e2080203cc60100e2189c079874d0f0a1c4c25f80e700f102966f680671bf1028e494811c80f302f406f80790259006e00880710c4e006c0f440999aa2052470f4095817a039c06f80dd0259024e05c8cf705f6368a00dc3c9003500ae2ee8d4a8037006c1e2808e8037004400d807100ee00ac6fb8cf91b4a518c70a80932a5636f2049c0711bee518c70a85e1079e550c2708e388057006c2f080710c4e0ccc3db89ad0902295c479802b070205e427f83ed079e024c07f8d9505f633a2049cedb19c900ae00d89ad066612040058a4b00ee21dc18a80710c4e365ca95939109ba0ac40158f090b6e0e942b3902680ef01c49cb401b811e01dc0e6807700e237e471f83811b4e33ec17d83ed133e269494d89cf003636fca95800b035a480409e401b80e237e471f83811b4e33ec17d83ed133e4a6c1e7801b001606b40c3813c803701c46fc8e3f070233ec17d83ed134223b4313809309024e4426e83771c46096400d409380e237e40678e3e80ef369c6b98e3f00e237e42ba899d252a01dc0388df90c4e0a0c24f8e171b7e4b9c27088d2811f00440388ed2805736bc0158dd880e3004404792f300e1023e1dd942480e30ef41dc8070811b178413a8cf6810b147407c405d80ba339a03bc01119f501c603881cf00e253dc03b80851b7634fc6c8881703a63392042c07103a601c400b8077010a18940468d3d19c63e0caa68d9d1b3601cc9c8800502de182408d408d80e2005c03b808510ee05a43918097051e0b9c09d8a4b00b202349cd804d0a02171c304874d04463534a0f881f1a85023643b862519ba33bc0ce8f83091e088c678910319d205bca83805c810b53dc6d18d51010a074c67b4085833a0a3c43b94f7292244d43db89271c72088c45b94cb1bc501de038801729ee38ec6d38dbf1aaa01dc0e98cfa80ef0674147812b21f644d407a85c50c12249c9be8e2d044606446f3407187760044a12406b9aaa38fc0a48e2280bb33ec1998cf880a735541998d52809f000c67340418c1212aa019c78f2aae3d22015c28f044500862fc87d1011e142c2d38409014a111a00cc5e110ee182409f401189c6002c00c860d009e00440d98e2d0042019c7144011805600cc0b68033000637240278e1706663854000802b002210946d94011800200ac01980031b92013c70b83331c2a22dc0c08e0d0042384c57a8019024604e42c4862128ee00449878ddd06e60d3a019c0210006013c00c860d006637540338dd0806700cc352800080670084000804f005600643068033116e010403394771bc6505c94a80aa80831834a08947713d610ec6f3403380321834010804f03be00ac02081d90065010603383331c7100ce00c83db0c1a008402781ad010a27ac94a81c701fa07140be89ef11da27c447789c113da24a45908d551c7e38ec0d581a90b2601740ac80cd09d23822010c00129ee00aa000c02b0002013c0ec800b07720252000c4ef009e006430686150056008427781d90056013c00c81230692385c7098d49000255d2010c4ef009e00643068615005613bc00c804f006618340f5802103b2075a010c01929ae013c0d6802b0246010457a8e171c261d544b88021294229740be82650325010630684831bc603a405540338006) (ReplayFast.packedGroup 6 0x8e00d8257003f00340918627037a0eec0f34019800600a46e2401789c238f2006c011001a005c0e78cde802f00341de8cfb0bc2000400d93c319f9003600d8cfd19d60f4c1e48cfb0bc2005c3228ce32a86003467b4017802e0f2467d85e1003633f467583d30c16013c000854d028233a41e28ce32a8633dc00c8cdf004a33841bf805b24fe4eec39584f319dd00661e48cfb19d6178400d8cfd07a60f14671954319ee1534022929b0e6233bc05b8018802f00441e4801b000633f467c8cfb00ba182c67982d3016a33c2006c0c519e50006006802b002e138400f800100e9007e00f81cd0002006c6e08ce5039e36bc1e483c51b7e03646c8400d802e182c00f8001001a00e40e980230c8a364487d8d3e8047007c0e980228073003400b8001005600e41e38dbb1b5e05a42e640399b2234fc2598dae80570044011c00119c9003600b8001003e36ec0e78001003e07346d7800d07a652cc1f585df0bba26946d98db5139e123c04684dd0a3a36c200bc0790003015c0008023007200ac00b80510476138446581230772366c07780c705ca4382028c02300020ef400b80391aaa01442708d4880a3182c2279308806f43ec6d3401780ae048c00080230072182c00f8017006e02d41de816902de08c45898d511c7608ec31789ed28d2014201bc0370bc608c470f8f831d9500de6a880d31a9500ae02b81230002008c01c83dd003e005c015806b016a014c11d846b0bc600dc2708e1480a735341de805280d7048c0388645077a01ac2348f8329223672038cd4b1aa6177401b80c51a9900ae02b802300720f7400f8017005601c42f1823b0462384c71c9391006e38a2038c01f002e00e4011802b003635446a981d704864e4453083251a9900ae03882310bc600aa03fcd552aae388a038c0991c71015e00080230072007c0e9953b19ba015c118807080af33bc1de8cfb01da0ee467140018046189ca5a800080a30f744f589ed25224a6c44c8897110e22243ac87570ff21efc2184001804600e400f801700a2015c2f083dd0c16006c0008cef19ba33ac055807f033a06fc082834106420f2a028c0230072007c00b805100af015c27180390c160b84038c4e119ed015e2718cea80a30f7400d8001001633bc0388cdd19d633ec679852d00ae029c671858f19e1008e00f81cf0146014409180390c16008c240939101360b84a2489a5139e13742708e1f2596381204dcdef09c217741188df48047028c02880390c16008c1709449134a273c28e84e10135008e2708df509ba090c6f5802314c1028e02880390c16028c2f083c5016637b44cd8d96814700e4028860b079206b40598df880a3014400f80a30072182c0e68ceb05c233dc05c84810c8a002c9c880c309ce502411740b9803e073401c860b01460b8467b854d078a338c0618189045e33bc05bc4f32775028e008817a80a3073c00f4039803e005c00d8051016e028c6ab8f831c4a02fc00d80511aae02e401c8cfd0c12030487d8da88183006c05c83b91bf50076311801c8073006c01c801e817f4e4471740b98146006c00f8017016e01446ab8f831c4a17e42f083cf02f206ec72080b9008218ba05cc01f002e0c5400d850b08be169c4cf927d0a420fa205bc0510036390c6ab85e3016e37ec1e783c71b52126c0088cfc816f02e400d80510146355c00f80bf1b5202dc00d90fb2722010205fc01f03a6191205cc01b00a2355c721801f002e3894aab8929133e0ef46fd8255058d02de0e98cfc8147014402a40578146555a02ac055003600040058d571c3233f4020815280ab006c2f185df1d11014600f8057003602dc0e68cfd091e015404684dd00a2512205bc01b003e000400584810c12386467e85df04c202ce1e7819480af015c00f801b039a015467e80b32891015e00d8001001612043048277003e01541e7801b19fa015c2ca4055834a06f400d92d4803f004400f4051934a382c011c9cf0a39007e00f8d5d00465092025c23b1acd008e0288023003e012c32284e11ace266c6ad4051803e0302025c01f19bd01163068160803f0c7402a8023003e191405b860d0efa01e4022849909e636fc2f08db102d63642022c3df026217c46d98dbf031a00ee43c860d033e27ac4f6929102ce014494d8899112e00bc44387fd0ff21c0c3df8442803f015405b831d00aa008c1a6804b0172127c07d929513d6147401d84350fe2011427980fb086a1fc4a6b849f252a27ac28e899d08ca0f6c6cc8ddb1c120b941f580191bd616244658399003d011624f89352536119400d80cb1bfa385c2d784d3008a004a01dc01b022200ea05cc34d0a9a0c7401180b9093213cc9dd807719f6006467140b9807633ec677817319c5012e097831d004602e423284e10036012a05cc12f063a017205bc481016b4e4400540a799f2055c677405580460c7405384e1001605bc02a80b502610156005805502dd029e18e802309c2002c0b7812f19e2339c0c08cfa811f006c2f185dd1d1d01d66d9823b1a7d01560d7846502e2525201dc01b1c3237042328cfc8047008c6b7807500aa023c01d40758076008c03a8d5d0a9a090c53089cf0c62137407240758046010a02ac0230086357411885dd1ad1010e00d8d748077006c0118d751aba120c6b34023808636ec053804300aa01d401d8645063a)) (q (ReplayFast.packedGroup 6 0x38d200bc0011c65004e0008cf480130004004401180023c9c7a886a91e89002e000947c800f0f341f3866b0b7e022a001c2ef079e516ca1b400180060044005860b000e0004322804f21f6364a003c001000e3502005c01b1bae0006008800b09c2007400b80210026002c00c80270002008c0b786450bc6182c01285f908be42da012cf8301d5008e7c184e10b22182c2c48029004a008c6cc88171c0900a62c8860b0b1200a40118e0502960ee46f540238bf2178c01140298a9a189c70f814b0772035a000c019002e007401080130016009c7c1860b005219140b7802b0002045c678402b99c6013467b40298bc616242a693bb005233c2013c60b19f6191401b40198016004c305801d002e00cc01380190c8a05bc06280071a7a01346a84019800e16446a3801909e6354200cc5e10c16001c02685cd003234f2005c0130042007400b85890002002c0b78591005600bc01c823b1bfa00ec376803d1b3612cc9cd8ded0e261dac465879e807b0204000813725e2012a01dc23b0c16001c70980af02960ee40524039803a004c00b85890042002c0b78591005600bc305800119de02ac033816719ee4bc466f402f9c2e08ec67d402b8c16001c6aa8d491a8e113c0338d3d1aa21bb4036801987723512009c01d0026006401d80770c8a138400d8da9102e38f2014c5f9004710540d04021803a005c2c480230bc600843058029005600bc0b781430bf2142c71f8411216d00be2f185890a9a096c43e8e3f0bf201240b2402b80460084014860b0b3a191401584dd0f6e403ca488d98805700dc67d4029801600a40b74023800e354c00381d10046167497640298a66164c11d8e14803b0ef400e40258b16367487d8cf08047002c6a64021803640ec26e8012803b004401240178022008c094801d0042182c01485e30c5a27ac4f6929112524a6c015864513c600bc0b780170bf2117c0228cf8805f006c13f80db226a33a2015c60b19f6449401e40298042182c01181290066178431689ed125200a40b79391002d00a6094801d004200cc2f0860b0c5a27ac9488007005100860118129000e00642f1803b00821914015816f0016142c2d385f9082227b4316860d0042010a00ec1290046001c31380250072178c01f839900a2182c31689ed12524a6c0d581a9017a05540298645005e551c93a92a500b21c4c3d78055224a366ca998685083610748c7801d03c5015694d92a50f5e24a42f181ab000e01640d48155017a338c67780972a6633dc34288cb0c71014e3058cfb224a0ee46d34051804604a40128039007e178c01d8645005605bc005850b0b4e17e493e8411265a010a01fc5e3007e0104305862d13da4a6c4f18cf9077201168928da48083191400d8cfd1c82552c6d4403f8bc600ec305862d13da24a40d58cfb018e00f63228da68077006c7214039804a00e400c83b90c16001c69e844f007a35242708d50807304a4019c0071aa900ae00d860919fa44946d44023800e04a474680230c1618b44f689f7125223cc01581a92aae01fc2bc95472806057c6ce83b900c900ae00381290046352c0038e8d0c1618b44f6892908f201fa011c1290032008c4988a570036146c721402984fe350a013c00719b900960038ed280471914003808f003600cc67e4019800e025200bc0070c8a009a009c00700a9003624793be800f003400180170792001c6ea85e1002637141e2809c8027005c0038003000200a41e28d930792375456b877d056e069c0114007802e00340038013003217841e2860b0c5e0ec44fb81ed1b2900660098017000e0f246f3800d024605040b7800b09c200a2009c0390bc200a41e480170c160034091862f002603140b7401393d64a4401c85e1000e00a43be801700020adc00d827f00fa073c6b083df0075001e00b800d078a004c00385e107a6000450c802b0e9a275a003c01707a60f240068da7000e26944e783c9001a005c0c68e170c16048c028862e80270eec1e28d9715ce003409183c9002605bc01c85e100521df400b860b00020adc31781a713da358c94d93cd135a221c3548119022637dc3d781151bdd004e1dd83c500720ccc2f080170c1618bc4f6929b002600a43be83c9000600340918001056e2b9c6cb80191bee069c2798d631bd600946be821f015a07ec17b80912091004e1dd801280730f241dd8df880530f2400b860b001a048c00082b7005200e4022804102820dd4322803f0126014c71d8b13014101066f383fb1bc500a61e48017001a048c01480390082024c02980611c75014e00b83d307d626944e783c90c160034091810b00c201469629391010a1202022c0031baa0fec6e84041813e003201cc0170c160f241e283bb029900a61e480170c16003400081ad0c5e27dc479803928de1d344eb8028807300041e481ad002e182c31789eb00721ddc0e785f2807302946fa402b876252cc1808d7680530f4c2e6807b1b11008e0e78d5e803f13740d84017803600ac00b802300360f2472185e1003e35d4001800d02460004014864502de36a404194f90a4100a600d83c91c86182402680288057006c00f8d7504c2006c70c85df001a048c00580410c5e27dc4798481003e35d40018dd700023ffc6f4802b1c7a0f146d482fb015226146c780251c8100ae00d8e19001a062c014c3c51b51) (q (ReplayFast.packedGroup 5 0x138c00f804d00760eec00183bd0031000e0148012800301340028015001600f4012800f0076005c01c80010026001c00d802f01a2000c00894fd0019006e01e80390002004ca7b8006802f00ec000842500260024023800b004a00f401780d105f600ac16581850045003e00a8005001e00d400b80130922010a00bc6a5001f00242718039007a004ca5b80078016009430880430a4e22dc0174005802a00243128007078e52dc979804d0002006401c8013003a010c45b802f029e542c4cf802b12524a6c3548033078a01cc00280f70035001e003804d0075001e02694b70002004c007801901a200ac00e804305fe1c8c45b802f000e1de401c814f00a20f3c0444007801200040098043116e00bc0078019003a0bfc01480d100561894226900d28a6008c003800d0fe2211c0d189e707c600e40ba822705be044c08c802d00dd005600484df00410046172804e80170134005800104c5003e00f88ab0085001e006802b007600cc01182fd0f82001a006c02306ea00aa005c00909c2005c00681cf00b20114024856f0016002424786010aca3d3a005c017001a073c02c8045009215bc408861f024a08d400585710bb21804004400b802e00340e78059008a01244088125031e0154512800f048a00e4017803f0ade08d4189874d0016187ca66857d01620f14020801503920fac05d899f134600c494d88ef083e0044a4f8027051e1c4c18f8785006d010602c81230a0a00340e78059008a012400b856f0eda2894017800b001e204441580550c3e1534222843d0b5613749c494cd03225174058850d007e00e433b83c507d6196c020899f2426480c8df929b08660044127805e808b0f24006401f89c2002200bc0092722137400681cf00aa007c1d2804b00b216dc0d88017005e1384a95800b23cd007e00681cf00b24f340c893910b6e0a1400bc4e100890036004800d002e007c9c88032803f3e0c00d401780aa00aa006c01b001a0f1c00c400d8076002402b80190efa17fc006850700aa01640219391005600cc2f493fd02b624ac4ea80531186005c00f84d680b3000400940578012138400e405580020342029c00103d101461e7828f010e13ea014c01d102e006a013cdd1004e5144014404f87b603ec0349436809b137c004404b800200bc00b80130702542c01540018002018a024c00106710116000835e8087000408440418002400201fc00128c100f60008d6c807700046d04039800236e201bc001201500ce0008e1c805f00046f9402b8002373a014c0011f61009e0008fbe804b0004713402380023782010c0011c6d00760008e30803700046a740198002) (ReplayFast.packedGroup 0 0x268059003e000c017804307c20a7446788d311220002001c3b90012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35847 : (runProg 6 (evenMask 217) (s35847,get4 s35847 0) p35847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h88 h94 h103 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3018,Z5809,(R u1 Z3 1)⟩,⟨Z900,Z3773,(R Z7654 u88 88),Z900⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4427,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2364 109),(R (R Z5015 u12 12) u76 76),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z126 65),Z3175,Z6833,(R u65 Z126 65)⟩,⟨Z1031,Z3998,Z7846,Z1031⟩,⟨(R u104 Z1863 104),Z4604,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2527 49),Z5158,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z321,Z3359,Z7082,Z321⟩,⟨Z1218,(R (R Z4096 u12 12) u76 76),Z1218,Z1218⟩,⟨(R u104 Z2075 104),Z4773,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2681,Z5386,Z2681,Z2681⟩⟩,⟨⟨(R Z533 u12 12),Z3572,(R Z7505 u88 88),(R Z533 u12 12)⟩,⟨Z1426,Z4227,Z1426,Z1426⟩,⟨Z2238,(R (R Z4943 u12 12) u76 76),Z2238,Z2238⟩,⟨Z2847,Z5577,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3046,(R Z6401 u88 88),(R u65 Z23 65)⟩,⟨Z932,Z3826,(R (R Z7687 u64 64) u88 88),Z932⟩,⟨Z1758,Z4466,Z1758,Z1758⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5039 u12 12) u76 76),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z183,(R Z3258 u125 125),Z6863,Z183⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,⟨Z1943,Z4672,Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z5197,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z347,Z3427,(R Z7144 u64 64),Z347⟩,⟨Z1317,(R (R Z4113 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2153,Z4824,Z2153,Z2153⟩,⟨Z2748,Z5433,Z2748,Z2748⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3616,Z7532,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1457,Z4290,Z1457,Z1457⟩,⟨(R Z2266 u12 12),(R (R Z4961 u12 12) u76 76),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2893,Z5610,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3073 u64 64),(R Z6763 u64 64),(R u1 Z40 1)⟩,⟨Z985,Z3860,Z7735,Z985⟩,⟨(R u103 Z1809 103),Z4510,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u80 Z2480 80),(R (R Z5055 u12 12) u76 76),(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z250,Z3302,(R Z6916 u64 64),Z250⟩,⟨Z1155,(R (R Z4056 u12 12) u76 76),Z1155,Z1155⟩,⟨(R u104 (R u103 Z2004 103) 104),Z4706,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u113 Z2612 113),Z5312,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3491,(R (R Z7237 u64 64) u88 88),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1362,Z4148,Z1362,Z1362⟩,⟨Z2183,(R (R Z4908 u12 12) u76 76),Z2183,Z2183⟩,⟨Z2781,Z5476,Z2781,Z2781⟩⟩,⟨⟨Z742,Z3656,(R (R Z7577 u64 64) u88 88),Z742⟩,⟨(R u94 (R u93 Z1532 93) 94),Z4344,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u45 Z2302 45),(R (R Z4978 u12 12) u76 76),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2965,Z5646,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z88,Z3094,Z6811,Z88⟩,⟨Z1002,Z3885,Z7776,Z1002⟩,⟨Z1847,Z4552,Z1847,Z1847⟩,⟨(R u113 Z2510 113),Z5097,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3324,(R (R Z6981 u64 64) u88 88),Z285⟩,⟨Z1202,(R (R Z4074 u12 12) u76 76),Z1202,Z1202⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z4735 u12 12) u76 76),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2659,Z5350,Z2659,Z2659⟩⟩,⟨⟨Z492,Z3528,Z7355,Z492⟩,⟨Z1394,Z4184,Z1394,Z1394⟩,⟨Z2212,(R (R Z4925 u12 12) u76 76),Z2212,Z2212⟩,⟨(R Z2813 u39 39),Z5521,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z3733,(R Z7631 u64 64),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1606,Z4379,Z1606,Z1606⟩,⟨(R u45 Z2332 45),(R (R Z4997 u12 12) u76 76),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2988,Z5721,Z2988,Z2988⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3026,Z5863,(R u1 Z9 1)⟩,⟨Z905,Z3794,(R Z7667 u88 88),Z905⟩,⟨Z1727,Z4435,Z1727,Z1727⟩,⟨(R u45 Z2383 45),(R (R Z5019 u12 12) u76 76),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z3182 u30 30) u64 64),Z6839,(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),Z4007,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1879 45),Z4616,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2531 49),Z5164,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3382,(R Z7106 u64 64),(R Z325 u39 39)⟩,⟨Z1224,(R (R Z4100 u12 12) u76 76),Z1224,Z1224⟩,⟨(R u45 Z2084 45),Z4794,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2694 49),Z5410,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z550,Z3582,(R (R Z7511 u64 64) u88 88),Z550⟩,⟨(R Z1436 u12 12),Z4240,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2242,(R (R Z4948 u12 12) u76 76),Z2242,Z2242⟩,⟨(R (R Z2866 u40 40) u64 64),Z5583,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3051,(R Z6567 u64 64),(R u65 Z27 65)⟩,⟨Z953,Z3837,(R Z7696 u64 64),Z953⟩,⟨Z1762,Z4478,Z1762,Z1762⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5043 u12 12) u76 76),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z190,(R (R Z3263 u95 95) u125 125),Z6867,Z190⟩,⟨Z1114,Z4042,Z1114,Z1114⟩,⟨(R Z1948 u40 40),Z4680,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2578 49),Z5211,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z359,Z3452,(R Z7171 u64 64),Z359⟩,⟨Z1327,(R (R Z4118 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2164,Z4852,Z2164,Z2164⟩,⟨Z2752,Z5441,Z2752,Z2752⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z3620,(R Z7551 u64 64),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1465 u76 76),Z4316,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2274,(R (R Z4965 u12 12) u76 76),Z2274,Z2274⟩,⟨(R u113 Z2921 113),Z5616,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3080,(R Z6794 u88 88),(R u1 Z44 1)⟩,⟨Z990,Z3868,(R Z7740 u64 64),Z990⟩,⟨Z1821,Z4520,Z1821,Z1821⟩,⟨(R u49 Z2492 49),Z5068,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z262,Z3307,Z6948,Z262⟩,⟨Z1165,(R (R Z4060 u12 12) u76 76),Z1165,Z1165⟩,⟨(R u104 (R u103 Z2009 103) 104),Z4716,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2616 113),Z5317,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3498,Z7258,(R u1 Z420 1)⟩,⟨Z1368,Z4156,Z1368,Z1368⟩,⟨Z2187,(R (R Z4912 u12 12) u76 76),Z2187,Z2187⟩,⟨Z2785,Z5493,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z755 80),Z3671,(R Z7587 u64 64),(R u80 Z755 80)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z4352,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨(R u45 Z2308 45),(R (R Z4982 u12 12) u76 76),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2970,Z5689,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3098,(R Z6817 u64 64),(R u1 Z92 1)⟩,⟨Z1006,Z3950,(R Z7781 u64 64),Z1006⟩,⟨(R u104 Z1851 104),Z4568,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2514 113),Z5110,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z294,Z3328,Z6996,Z294⟩,⟨Z1206,(R (R Z4078 u12 12) u76 76),Z1206,Z1206⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z4739 u12 12) u76 76),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2669,Z5360,Z2669,Z2669⟩⟩,⟨⟨(R Z506 u76 76),Z3536,Z7390,(R Z506 u76 76)⟩,⟨(R (R Z1407 u89 89) u95 95),Z4190,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨Z2222,(R (R Z4930 u12 12) u76 76),Z2222,Z2222⟩,⟨Z2822,Z5535,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z3756,(R Z7637 u88 88),(R u80 (R Z829 u76 76) 80)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z4396,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R (R Z5001 u12 12) u76 76),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2993,Z5739,Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3031,Z5871,(R u1 Z13 1)⟩,⟨Z920,Z3813,(R (R Z7672 u64 64) u88 88),Z920⟩,⟨Z1736,Z4446,Z1736,Z1736⟩,⟨(R u45 Z2395 45),(R (R Z5024 u12 12) u76 76),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z160,Z3211,Z6845,Z160⟩,⟨(R u29 Z1050 29),Z4024,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1905 109),Z4652,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2550 113),Z5178,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3393,(R Z7111 u88 88),(R u103 Z336 103)⟩,⟨(R u29 Z1267 29),(R (R Z4104 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z4804,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2731 u85 85) u125 125),Z5420,(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z557,Z3591,Z7516,Z557⟩,⟨Z1440,Z4248,Z1440,Z1440⟩,⟨Z2247,(R (R Z4952 u12 12) u76 76),Z2247,Z2247⟩,⟨Z2871,Z5593,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3056,Z6721,(R u65 Z31 65)⟩,⟨Z959,Z3848,Z7713,Z959⟩,⟨Z1774,Z4488,Z1774,Z1774⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5047 u12 12) u76 76),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z194,Z3294,(R Z6880 u64 64),Z194⟩,⟨(R Z1120 u30 30),Z4047,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨(R u104 Z1961 104),Z4688,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2588 49),Z5242,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z380,Z3458,(R Z7215 u88 88),Z380⟩,⟨(R u94 Z1345 94),Z4124,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2173,Z4874,Z2173,Z2173⟩,⟨Z2764,Z5454,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z710 80),Z3639,(R Z7563 u64 64),(R u80 Z710 80)⟩,⟨(R u29 Z1476 29),Z4324,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2290 u76 76),(R (R Z4969 u12 12) u76 76),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2950,Z5633,Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3085,Z6799,(R u65 Z64 65)⟩,⟨Z994,Z3876,Z7751,Z994⟩,⟨Z1828,Z4535,Z1828,Z1828⟩,⟨(R u49 Z2497 49),Z5077,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,Z3315,(R Z6959 u88 88),Z267⟩,⟨Z1172,(R (R Z4066 u12 12) u76 76),Z1172,Z1172⟩,⟨(R u104 (R u103 Z2013 103) 104),Z4724,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2639,Z5323,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3505,(R Z7286 u64 64),(R u65 Z441 65)⟩,⟨Z1376,Z4166,Z1376,Z1376⟩,⟨Z2197,(R (R Z4917 u12 12) u76 76),Z2197,Z2197⟩,⟨Z2791,Z5501,Z2791,Z2791⟩⟩,⟨⟨(R u80 Z807 80),Z3679,Z7598,(R u80 Z807 80)⟩,⟨(R u29 Z1556 29),Z4360,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),(R (R Z4987 u12 12) u76 76),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2976,Z5701,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3102,(R Z6822 u88 88),(R u1 Z102 1)⟩,⟨Z1017,Z3979,(R Z7795 u64 64),Z1017⟩,⟨(R u104 Z1855 104),Z4594,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2518 113),Z5122,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z298,Z3337,Z7029,Z298⟩,⟨Z1210,(R (R Z4083 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u104 Z2067 104),(R (R Z4744 u12 12) u76 76),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2673,Z5371,Z2673,Z2673⟩⟩,⟨⟨Z510,Z3542,(R Z7489 u88 88),Z510⟩,⟨(R (R Z1412 u89 89) u95 95),Z4202,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨Z2230,(R (R Z4934 u12 12) u76 76),Z2230,Z2230⟩,⟨(R u103 Z2829 103),Z5540,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3761,(R (R Z7642 u64 64) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u94 (R u80 Z1648 80) 94),Z4407,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨(R u109 Z2356 109),(R (R Z5006 u12 12) u76 76),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2999,Z5752,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3035,(R Z6027 u64 64),(R u65 Z19 65)⟩,⟨Z928,Z3821,(R Z7680 u88 88),Z928⟩,⟨Z1754,Z4452,Z1754,Z1754⟩,⟨(R u109 Z2411 109),(R (R Z5028 u12 12) u76 76),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z165 u12 12),(R Z3235 u64 64),Z6850,(R Z165 u12 12)⟩,⟨Z1096,Z4030,Z1096,Z1096⟩,⟨Z1924,Z4662,Z1924,Z1924⟩,⟨(R u113 Z2554 113),Z5186,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z3413,(R Z7116 u88 88),Z343⟩,⟨Z1310,(R (R Z4108 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2146,Z4814,Z2146,Z2146⟩,⟨Z2742,Z5428,Z2742,Z2742⟩⟩,⟨⟨(R Z562 u76 76),Z3596,Z7522,(R Z562 u76 76)⟩,⟨Z1446,Z4256,Z1446,Z1446⟩,⟨Z2254,(R (R Z4956 u12 12) u76 76),Z2254,Z2254⟩,⟨(R u104 Z2878 104),Z5601,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3066,Z6738,(R u1 Z36 1)⟩,⟨Z969,Z3854,(R Z7726 u64 64),Z969⟩,⟨Z1789,Z4499,Z1789,Z1789⟩,⟨(R u80 Z2474 80),(R (R Z5051 u12 12) u76 76),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3298,(R Z6900 u64 64),(R u65 Z221 65)⟩,⟨Z1149,(R (R Z4052 u12 12) u76 76),Z1149,Z1149⟩,⟨(R u104 Z1966 104),Z4694,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2602 113),Z5303,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3464,(R Z7231 u88 88),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1349,Z4134,Z1349,Z1349⟩,⟨Z2177,(R (R Z4904 u12 12) u76 76),Z2177,Z2177⟩,⟨Z2774,Z5460,Z2774,Z2774⟩⟩,⟨⟨(R u94 Z714 94),Z3645,(R Z7569 u88 88),(R u94 Z714 94)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z4334,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u45 Z2297 45),(R (R Z4974 u12 12) u76 76),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2961,Z5641,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3090,(R Z6806 u88 88),(R u65 Z68 65)⟩,⟨Z998,Z3880,Z7761,Z998⟩,⟨Z1838,Z4540,Z1838,Z1838⟩,⟨(R u113 Z2506 113),Z5088,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z272,Z3319,(R Z6975 u88 88),Z272⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R Z4070 u12 12) u76 76),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨(R u103 Z2022 103),Z4731,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2650,Z5342,Z2650,Z2650⟩⟩,⟨⟨Z476,Z3521,(R Z7334 u88 88),Z476⟩,⟨Z1383,Z4176,Z1383,Z1383⟩,⟨Z2206,(R (R Z4921 u12 12) u76 76),Z2206,Z2206⟩,⟨Z2805,Z5506,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z817 80),Z3716,(R Z7622 u64 64),(R u80 Z817 80)⟩,⟨(R u29 Z1566 29),Z4368,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z4991 u12 12) u76 76),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z2984,Z5713,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 (R u29 Z3121 29) 45),(R (R Z6828 u64 64) u88 88),(R u65 Z116 65)⟩,⟨Z1024,Z3991,(R Z7829 u64 64),Z1024⟩,⟨Z1859,Z4599,Z1859,Z1859⟩,⟨(R u49 Z2523 49),Z5141,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z3352,(R Z7052 u64 64),Z305⟩,⟨Z1214,(R (R Z4087 u12 12) u76 76),Z1214,Z1214⟩,⟨(R u104 Z2071 104),(R (R Z4748 u12 12) u76 76),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2677,Z5376,Z2677,Z2677⟩⟩,⟨⟨Z525,Z3555,Z7497,Z525⟩,⟨Z1417,Z4212,Z1417,Z1417⟩,⟨Z2234,(R (R Z4938 u12 12) u76 76),Z2234,Z2234⟩,⟨(R u103 Z2833 103),Z5570,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z883,Z3765,(R Z7647 u88 88),Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4416,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z5010 u12 12) u76 76),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3011,Z5798,Z3011,Z3011⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3020,Z5843,(R u1 Z4 1)⟩,⟨Z901,Z3774,(R Z7655 u88 88),Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4428,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2365 109),(R (R Z5016 u12 12) u76 76),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z127 65),(R Z3179 u64 64),Z6834,(R u65 Z127 65)⟩,⟨Z1035,Z3999,(R Z7847 u64 64),Z1035⟩,⟨Z1864,Z4608,Z1864,Z1864⟩,⟨(R u49 Z2528 49),Z5159,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3372,(R Z7083 u88 88),(R Z322 u39 39)⟩,⟨Z1219,(R (R Z4097 u12 12) u76 76),Z1219,Z1219⟩,⟨(R u104 Z2076 104),Z4784,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2682 49),Z5399,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z535 u12 12),Z3574,(R Z7506 u88 88),(R Z535 u12 12)⟩,⟨Z1428,Z4231,Z1428,Z1428⟩,⟨Z2239,(R (R Z4945 u12 12) u76 76),Z2239,Z2239⟩,⟨(R (R Z2861 u40 40) u64 64),Z5578,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3047,(R (R Z6489 u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z933,Z3827,Z7688,Z933⟩,⟨Z1759,Z4468,Z1759,Z1759⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5040 u12 12) u76 76),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z186,(R (R Z3259 u95 95) u125 125),Z6864,Z186⟩,⟨Z1107,Z4038,Z1107,Z1107⟩,⟨(R Z1945 u40 40),Z4675,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2574,Z5206,Z2574,Z2574⟩⟩,⟨⟨Z353,Z3428,(R Z7157 u64 64),Z353⟩,⟨Z1321,(R (R Z4114 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2156,Z4825,Z2156,Z2156⟩,⟨Z2749,Z5434,Z2749,Z2749⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3617,Z7536,(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1460 u76 76),Z4296,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2269,(R (R Z4962 u12 12) u76 76),Z2269,Z2269⟩,⟨(R u49 Z2895 49),Z5611,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3075 u64 64),Z6769,(R u1 Z41 1)⟩,⟨Z986,Z3861,Z7736,Z986⟩,⟨Z1815,Z4512,Z1815,Z1815⟩,⟨(R u104 (R u80 Z2481 80) 104),(R (R Z5056 u12 12) u76 76),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩⟩,⟨⟨Z256,Z3303,(R Z6931 u64 64),Z256⟩,⟨Z1158,(R (R Z4057 u12 12) u76 76),Z1158,Z1158⟩,⟨(R u104 (R u103 Z2006 103) 104),Z4708,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u113 Z2613 113),Z5313,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z3493,(R Z7247 u64 64),Z406⟩,⟨Z1363,Z4152,Z1363,Z1363⟩,⟨Z2184,(R (R Z4909 u12 12) u76 76),Z2184,Z2184⟩,⟨Z2782,Z5477,Z2782,Z2782⟩⟩,⟨⟨(R Z745 u16 16),Z3661,Z7578,(R Z745 u16 16)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z4346,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u45 Z2303 45),(R (R Z4979 u12 12) u76 76),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2967,Z5654,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3095,Z6812,(R u1 Z89 1)⟩,⟨Z1003,Z3886,Z7777,Z1003⟩,⟨Z1848,Z4564,Z1848,Z1848⟩,⟨(R u113 Z2511 113),Z5099,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z288,Z3325,Z6987,Z288⟩,⟨Z1203,(R (R Z4075 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z4736 u12 12) u76 76),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2662,Z5351,Z2662,Z2662⟩⟩,⟨⟨Z503,Z3531,(R Z7361 u64 64),Z503⟩,⟨Z1395,Z4186,Z1395,Z1395⟩,⟨Z2217,(R (R Z4926 u12 12) u76 76),Z2217,Z2217⟩,⟨Z2815,Z5527,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z3735,(R Z7633 u88 88),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1611,Z4380,Z1611,Z1611⟩,⟨(R u45 Z2333 45),(R (R Z4998 u12 12) u76 76),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2989,Z5723,Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3028,Z5864,(R u1 Z10 1)⟩,⟨Z906,Z3799,(R Z7668 u88 88),Z906⟩,⟨Z1731,Z4436,Z1731,Z1731⟩,⟨(R u45 Z2385 45),(R (R Z5020 u12 12) u76 76),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z141,(R u94 Z3197 94),Z6841,Z141⟩,⟨(R Z1040 u88 88),Z4015,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1880 45),Z4618,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2532 49),Z5174,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3384,(R Z7107 u88 88),(R Z326 u39 39)⟩,⟨Z1226,(R (R Z4101 u12 12) u76 76),Z1226,Z1226⟩,⟨(R u109 Z2110 109),Z4799,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2705,Z5417,Z2705,Z2705⟩⟩,⟨⟨Z551,Z3585,Z7512,Z551⟩,⟨(R Z1437 u12 12),Z4243,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2243,(R (R Z4949 u12 12) u76 76),Z2243,Z2243⟩,⟨Z2867,Z5584,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3052,Z6681,(R u65 Z28 65)⟩,⟨Z954,Z3842,Z7698,Z954⟩,⟨Z1763,Z4479,Z1763,Z1763⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5044 u12 12) u76 76),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z191 u76 76),Z3291,(R Z6868 u64 64),(R Z191 u76 76)⟩,⟨(R Z1116 u30 30),Z4043,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R Z1950 u40 40),Z4682,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2579 49),Z5217,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z3454,(R Z7203 u88 88),Z365⟩,⟨(R Z1328 u30 30),(R (R Z4119 u12 12) u76 76),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2165,Z4855,Z2165,Z2165⟩,⟨Z2754,Z5443,Z2754,Z2754⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z3632,(R Z7556 u64 64),(R (R Z695 u16 16) u30 30)⟩,⟨(R u29 Z1473 29),Z4318,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2276,(R (R Z4966 u12 12) u76 76),Z2276,Z2276⟩,⟨(R u113 Z2933 113),Z5618,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3082,Z6795,(R u1 Z45 1)⟩,⟨Z991,Z3873,Z7748,Z991⟩,⟨Z1822,Z4527,Z1822,Z1822⟩,⟨(R u49 Z2494 49),Z5069,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z263,Z3308,Z6954,Z263⟩,⟨Z1167,(R (R Z4062 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2010 103) 104),Z4718,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2617 113),Z5320,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3500,(R Z7264 u64 64),(R u1 Z421 1)⟩,⟨Z1369,Z4162,Z1369,Z1369⟩,⟨Z2188,(R (R Z4914 u12 12) u76 76),Z2188,Z2188⟩,⟨Z2786,Z5494,Z2786,Z2786⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z3672,Z7588,(R (R Z776 u77 77) u95 95)⟩,⟨(R u94 Z1552 94),Z4354,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u45 Z2312 45),(R (R Z4984 u12 12) u76 76),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2972,Z5698,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3099,(R Z6818 u88 88),(R u1 Z99 1)⟩,⟨Z1007,(R (R Z3974 u12 12) u76 76),Z7789,Z1007⟩,⟨Z1852,Z4580,Z1852,Z1852⟩,⟨(R u113 Z2515 113),Z5111,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z295,Z3331,Z7003,Z295⟩,⟨Z1207,(R (R Z4079 u12 12) u76 76),Z1207,Z1207⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z4740 u12 12) u76 76),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2670,Z5363,Z2670,Z2670⟩⟩,⟨⟨(R Z507 u76 76),Z3538,(R Z7391 u64 64),(R Z507 u76 76)⟩,⟨(R (R Z1408 u89 89) u95 95),Z4194,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨Z2224,(R (R Z4931 u12 12) u76 76),Z2224,Z2224⟩,⟨(R u103 Z2823 103),Z5536,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z830,Z3758,(R Z7638 u88 88),Z830⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z4399,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z5002 u12 12) u76 76),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2994,Z5743,Z2994,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3032,Z6001,(R u1 Z15 1)⟩,⟨Z921,Z3816,(R Z7673 u88 88),Z921⟩,⟨Z1737,Z4447,Z1737,Z1737⟩,⟨(R u45 Z2398 45),(R (R Z5025 u12 12) u76 76),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z162 u12 12),(R Z3232 u64 64),Z6846,(R Z162 u12 12)⟩,⟨(R u29 Z1057 29),Z4026,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),Z4655,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2551 113),Z5183,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3395,(R Z7112 u88 88),Z340⟩,⟨Z1278,(R (R Z4105 u12 12) u76 76),Z1278,Z1278⟩,⟨(R u109 Z2122 109),Z4806,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2734,Z5422,Z2734,Z2734⟩⟩,⟨⟨(R Z559 u76 76),Z3593,Z7517,(R Z559 u76 76)⟩,⟨Z1441,Z4250,Z1441,Z1441⟩,⟨Z2248,(R (R Z4953 u12 12) u76 76),Z2248,Z2248⟩,⟨(R u104 Z2872 104),Z5596,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3060,Z6722,(R u65 Z32 65)⟩,⟨Z960,Z3849,(R Z7717 u64 64),Z960⟩,⟨(R Z1786 u39 39),Z4491,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z5048 u12 12) u76 76),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3295,(R Z6882 u64 64),(R u1 Z195 1)⟩,⟨(R Z1121 u30 30),Z4048,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u104 Z1962 104),Z4690,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u49 Z2589 49),Z5257,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3460,(R Z7226 u64 64),(R u80 Z381 80)⟩,⟨(R u94 Z1346 94),Z4130,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2174,Z4894,Z2174,Z2174⟩,⟨Z2768,Z5455,Z2768,Z2768⟩⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z3641,(R Z7565 u64 64),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u29 Z1477 29),Z4326,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2291 u76 76),(R (R Z4970 u12 12) u76 76),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2953,Z5634,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3086,Z6801,(R u65 Z65 65)⟩,⟨Z995,Z3877,Z7752,Z995⟩,⟨Z1832,Z4536,Z1832,Z1832⟩,⟨(R u49 Z2499 49),Z5078,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z268,Z3316,Z6960,Z268⟩,⟨Z1173,(R (R Z4067 u12 12) u76 76),Z1173,Z1173⟩,⟨(R u103 Z2015 103),Z4726,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2645,Z5329,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z447 65),Z3506,(R Z7291 u64 64),(R u65 Z447 65)⟩,⟨Z1380,Z4168,Z1380,Z1380⟩,⟨Z2198,(R (R Z4918 u12 12) u76 76),Z2198,Z2198⟩,⟨Z2792,Z5502,Z2792,Z2792⟩⟩,⟨⟨(R u80 Z811 80),Z3708,Z7602,(R u80 Z811 80)⟩,⟨(R u29 Z1557 29),Z4362,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2318 109),(R (R Z4988 u12 12) u76 76),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2978,Z5707,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3103,(R Z6823 u88 88),(R u1 Z103 1)⟩,⟨Z1018,Z3982,Z7824,Z1018⟩,⟨(R u104 Z1856 104),Z4595,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2519 113),Z5133,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z299,Z3339,(R Z7030 u64 64),Z299⟩,⟨Z1211,(R (R Z4084 u12 12) u76 76),Z1211,Z1211⟩,⟨(R u104 Z2068 104),(R (R Z4745 u12 12) u76 76),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2674,Z5372,Z2674,Z2674⟩⟩,⟨⟨(R Z511 u76 76),Z3545,Z7490,(R Z511 u76 76)⟩,⟨Z1413,Z4204,Z1413,Z1413⟩,⟨Z2231,(R (R Z4935 u12 12) u76 76),Z2231,Z2231⟩,⟨(R u103 Z2830 103),Z5541,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3762,(R Z7643 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1651 80),Z4410,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2357 109),(R (R Z5007 u12 12) u76 76),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3005,Z5757,Z3005,Z3005⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3037,(R Z6165 u64 64),(R u65 Z20 65)⟩,⟨Z929,Z3823,(R (R Z7681 u64 64) u88 88),Z929⟩,⟨Z1755,Z4454,Z1755,Z1755⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5036 u12 12) u76 76),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3237,Z6851,(R Z166 u12 12)⟩,⟨Z1099,Z4032,Z1099,Z1099⟩,⟨Z1931,Z4666,Z1931,Z1931⟩,⟨(R u113 Z2555 113),Z5190,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3417,(R (R Z7117 u64 64) u88 88),(R u103 Z344 103)⟩,⟨Z1311,(R (R Z4110 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2150,Z4815,Z2150,Z2150⟩,⟨Z2743,Z5429,Z2743,Z2743⟩⟩,⟨⟨(R Z563 u76 76),Z3613,Z7524,(R Z563 u76 76)⟩,⟨Z1448,Z4261,Z1448,Z1448⟩,⟨Z2256,(R (R Z4957 u12 12) u76 76),Z2256,Z2256⟩,⟨(R u104 Z2880 104),Z5603,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3067,Z6741,(R u1 Z37 1)⟩,⟨Z980,Z3855,(R Z7729 u64 64),Z980⟩,⟨(R Z1791 u39 39),Z4500,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z5052 u12 12) u76 76),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3299,(R Z6905 u88 88),(R (R Z244 u77 77) u85 85)⟩,⟨Z1151,(R (R Z4053 u12 12) u76 76),Z1151,Z1151⟩,⟨Z1967,Z4695,Z1967,Z1967⟩,⟨(R u113 Z2603 113),Z5305,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3465,(R Z7232 u88 88),(R u80 Z390 80)⟩,⟨Z1353,Z4135,Z1353,Z1353⟩,⟨Z2178,(R (R Z4905 u12 12) u76 76),Z2178,Z2178⟩,⟨Z2775,Z5463,Z2775,Z2775⟩⟩,⟨⟨Z715,Z3649,(R Z7571 u88 88),Z715⟩,⟨(R u94 (R u93 Z1529 93) 94),Z4335,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u45 Z2299 45),(R (R Z4975 u12 12) u76 76),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,Z5643,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3091,Z6807,(R u65 Z69 65)⟩,⟨Z999,Z3881,(R Z7762 u64 64),Z999⟩,⟨(R Z1839 u40 40),Z4544,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2507 113),Z5089,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z273,Z3320,(R Z6976 u88 88),Z273⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R Z4071 u12 12) u76 76),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨(R u103 Z2029 103),Z4732,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2651,Z5347,Z2651,Z2651⟩⟩,⟨⟨Z478,Z3524,(R Z7338 u88 88),Z478⟩,⟨Z1384,Z4180,Z1384,Z1384⟩,⟨Z2209,(R (R Z4922 u12 12) u76 76),Z2209,Z2209⟩,⟨(R Z2810 u39 39),Z5508,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 Z818 80),Z3719,Z7625,(R u80 Z818 80)⟩,⟨(R u29 Z1567 29),Z4374,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,(R (R Z4992 u12 12) u76 76),Z2329,Z2329⟩,⟨Z2985,Z5715,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 (R u29 Z3124 29) 45),Z6829,(R u65 Z117 65)⟩,⟨Z1025,Z3992,(R Z7831 u64 64),Z1025⟩,⟨Z1860,Z4600,Z1860,Z1860⟩,⟨(R u49 Z2524 49),Z5143,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z308,Z3353,Z7055,Z308⟩,⟨Z1215,(R (R Z4088 u12 12) u76 76),Z1215,Z1215⟩,⟨(R u104 Z2072 104),(R (R Z4749 u12 12) u76 76),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2678,Z5378,Z2678,Z2678⟩⟩,⟨⟨Z529,Z3559,(R Z7500 u64 64),Z529⟩,⟨Z1418,Z4216,Z1418,Z1418⟩,⟨Z2235,(R (R Z4939 u12 12) u76 76),Z2235,Z2235⟩,⟨Z2835,Z5572,Z2835,Z2835⟩⟩,⟨⟨Z894,Z3767,(R Z7650 u88 88),Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4420,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2361 109),(R (R Z5011 u12 12) u76 76),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3012,Z5800,Z3012,Z3012⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3021,Z5853,(R u1 Z5 1)⟩,⟨Z903,Z3780,(R Z7657 u88 88),Z903⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4432,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2381,(R (R Z5017 u12 12) u76 76),Z2381,Z2381⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z3180 u30 30) u64 64),Z6836,(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),Z4002,(R Z7848 u64 64),(R Z1036 u88 88)⟩,⟨Z1868,Z4611,Z1868,Z1868⟩,⟨(R u49 Z2529 49),Z5160,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3373,(R Z7094 u64 64),(R Z323 u39 39)⟩,⟨Z1220,(R (R Z4098 u12 12) u76 76),Z1220,Z1220⟩,⟨(R u104 Z2082 104),Z4785,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u49 Z2687 49),Z5404,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z536 u12 12),Z3575,(R Z7507 u88 88),(R Z536 u12 12)⟩,⟨Z1431,Z4238,Z1431,Z1431⟩,⟨Z2240,(R (R Z4946 u12 12) u76 76),Z2240,Z2240⟩,⟨(R (R Z2864 u40 40) u64 64),Z5579,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3048,(R (R Z6491 u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z934,Z3829,Z7690,Z934⟩,⟨Z1760,Z4471,Z1760,Z1760⟩,⟨(R u109 Z2424 109),(R (R Z5041 u12 12) u76 76),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z3260 u95 95) u125 125),Z6865,(R Z188 u76 76)⟩,⟨Z1108,Z4039,Z1108,Z1108⟩,⟨(R Z1946 u40 40),Z4676,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2576 49),Z5207,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z3430,Z7165,Z354⟩,⟨Z1322,(R (R Z4115 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2157,Z4827,Z2157,Z2157⟩,⟨Z2750,Z5436,Z2750,Z2750⟩⟩,⟨⟨Z671,Z3618,(R Z7538 u64 64),Z671⟩,⟨(R Z1462 u76 76),Z4314,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2270,(R (R Z4963 u12 12) u76 76),Z2270,Z2270⟩,⟨(R u49 Z2902 49),Z5613,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3077 u64 64),(R Z6778 u64 64),(R u1 Z42 1)⟩,⟨Z988,Z3864,Z7738,Z988⟩,⟨Z1818,Z4516,Z1818,Z1818⟩,⟨(R u49 Z2490 49),Z5057,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z258,Z3304,Z6946,Z258⟩,⟨Z1160,(R (R Z4058 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u104 (R u103 Z2007 103) 104),Z4712,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2614 113),Z5314,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3495,Z7250,(R u1 Z408 1)⟩,⟨Z1364,Z4154,Z1364,Z1364⟩,⟨Z2185,(R (R Z4910 u12 12) u76 76),Z2185,Z2185⟩,⟨Z2783,Z5489,Z2783,Z2783⟩⟩,⟨⟨(R Z747 u16 16),Z3665,Z7582,(R Z747 u16 16)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z4347,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u45 Z2304 45),(R (R Z4980 u12 12) u76 76),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2968,Z5661,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3096,Z6813,(R u1 Z90 1)⟩,⟨Z1004,(R (R Z3899 u12 12) u76 76),Z7779,Z1004⟩,⟨(R u104 Z1849 104),Z4565,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2512 113),Z5100,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3326,(R Z6991 u64 64),Z289⟩,⟨Z1204,(R (R Z4076 u12 12) u76 76),Z1204,Z1204⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z4737 u12 12) u76 76),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2665,Z5352,Z2665,Z2665⟩⟩,⟨⟨Z504,Z3533,(R Z7369 u64 64),Z504⟩,⟨Z1396,Z4187,Z1396,Z1396⟩,⟨Z2219,(R (R Z4927 u12 12) u76 76),Z2219,Z2219⟩,⟨Z2818,Z5528,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3739,(R Z7634 u88 88),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1627 u16 16) u30 30),Z4387,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u45 Z2334 45),(R (R Z4999 u12 12) u76 76),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2991,Z5724,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3029,Z5865,(R u1 Z11 1)⟩,⟨Z907,Z3800,(R Z7670 u88 88),Z907⟩,⟨Z1734,Z4442,Z1734,Z1734⟩,⟨(R u45 Z2386 45),(R (R Z5022 u12 12) u76 76),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z147,(R u94 Z3202 94),Z6842,Z147⟩,⟨(R Z1041 u88 88),Z4016,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1894 u39 39),Z4619,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2548,Z5176,Z2548,Z2548⟩⟩,⟨⟨Z334,Z3385,(R Z7108 u88 88),Z334⟩,⟨(R u29 Z1255 29),(R (R Z4102 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z4801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2708 113),Z5418,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z555,Z3587,Z7513,Z555⟩,⟨(R Z1438 u12 12),Z4244,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2244,(R (R Z4950 u12 12) u76 76),Z2244,Z2244⟩,⟨Z2868,Z5586,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3054,Z6683,(R u65 Z29 65)⟩,⟨Z957,Z3843,Z7699,Z957⟩,⟨Z1765,Z4480,Z1765,Z1765⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5045 u12 12) u76 76),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z192 u76 76),Z3292,Z6876,(R Z192 u76 76)⟩,⟨(R Z1117 u30 30),Z4044,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u104 Z1951 104),Z4686,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2586 49),Z5218,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3455,Z7204,(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1329 u30 30),(R (R Z4120 u12 12) u76 76),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2166,Z4857,Z2166,Z2166⟩,⟨Z2757,Z5449,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z708 80),Z3633,Z7559,(R u80 Z708 80)⟩,⟨(R u29 Z1474 29),Z4319,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2280,(R (R Z4967 u12 12) u76 76),Z2280,Z2280⟩,⟨(R (R Z2942 u89 89) u125 125),Z5620,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3083,Z6796,(R u65 Z62 65)⟩,⟨Z992,Z3874,Z7749,Z992⟩,⟨Z1826,Z4528,Z1826,Z1826⟩,⟨(R u49 Z2495 49),Z5072,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z264,Z3313,Z6956,Z264⟩,⟨Z1170,(R (R Z4064 u12 12) u76 76),Z1170,Z1170⟩,⟨(R u104 (R u103 Z2011 103) 104),Z4720,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2628,Z5321,Z2628,Z2628⟩⟩,⟨⟨Z429,Z3501,(R Z7277 u64 64),Z429⟩,⟨Z1370,Z4163,Z1370,Z1370⟩,⟨Z2189,(R (R Z4915 u12 12) u76 76),Z2189,Z2189⟩,⟨Z2787,Z5499,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z805 80),Z3675,Z7590,(R u80 Z805 80)⟩,⟨(R u29 Z1554 29),Z4356,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),(R (R Z4985 u12 12) u76 76),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2973,Z5699,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3100,(R Z6819 u88 88),(R u1 Z100 1)⟩,⟨Z1008,(R (R Z3975 u12 12) u76 76),(R Z7790 u64 64),Z1008⟩,⟨Z1853,Z4584,Z1853,Z1853⟩,⟨(R u113 Z2516 113),Z5113,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,Z3333,(R Z7008 u64 64),Z296⟩,⟨Z1208,(R (R Z4080 u12 12) u76 76),Z1208,Z1208⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z4741 u12 12) u76 76),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2671,Z5368,Z2671,Z2671⟩⟩,⟨⟨(R Z508 u76 76),Z3539,(R Z7394 u64 64),(R Z508 u76 76)⟩,⟨(R (R Z1409 u89 89) u95 95),Z4196,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨Z2225,(R (R Z4932 u12 12) u76 76),Z2225,Z2225⟩,⟨(R u103 Z2827 103),Z5538,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3759,(R Z7640 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z4402,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),(R (R Z5003 u12 12) u76 76),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2996,Z5745,Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3033,Z6003,(R u1 Z16 1)⟩,⟨Z923,Z3818,(R (R Z7677 u64 64) u88 88),Z923⟩,⟨Z1749,Z4449,Z1749,Z1749⟩,⟨(R u109 Z2409 109),(R (R Z5026 u12 12) u76 76),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z163 u12 12),(R Z3233 u64 64),(R Z6847 u64 64),(R Z163 u12 12)⟩,⟨Z1065,Z4027,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1911 103) 109),Z4656,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2552 113),Z5184,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3397,(R Z7113 u88 88),(R u103 Z341 103)⟩,⟨Z1307,(R (R Z4106 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2136,Z4809,Z2136,Z2136⟩,⟨Z2736,Z5426,Z2736,Z2736⟩⟩,⟨⟨(R Z560 u76 76),Z3594,Z7519,(R Z560 u76 76)⟩,⟨Z1443,Z4252,Z1443,Z1443⟩,⟨Z2250,(R (R Z4954 u12 12) u76 76),Z2250,Z2250⟩,⟨(R u104 Z2874 104),Z5598,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3061,Z6724,(R u65 Z34 65)⟩,⟨Z962,Z3850,Z7724,Z962⟩,⟨(R Z1787 u39 39),Z4496,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z5049 u12 12) u76 76),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨(R u1 Z206 1),Z3296,Z6890,(R u1 Z206 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z4050 u12 12) u76 76),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u104 Z1963 104),Z4691,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u49 Z2590 49),Z5259,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3462,(R Z7227 u88 88),(R u80 Z384 80)⟩,⟨Z1347,Z4131,Z1347,Z1347⟩,⟨Z2175,Z4899,Z2175,Z2175⟩,⟨Z2771,Z5457,Z2771,Z2771⟩⟩,⟨⟨(R u80 Z712 80),Z3642,(R Z7567 u88 88),(R u80 Z712 80)⟩,⟨(R (R u29 Z1483 29) u30 30),Z4327,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R Z2293 u76 76),(R (R Z4972 u12 12) u76 76),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2958,Z5638,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3087,Z6803,(R u65 Z66 65)⟩,⟨Z996,Z3878,(R Z7753 u64 64),Z996⟩,⟨Z1833,Z4538,Z1833,Z1833⟩,⟨(R u49 Z2502 49),Z5084,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z269,Z3317,(R Z6970 u64 64),Z269⟩,⟨Z1193,(R (R Z4068 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z4728,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2646,Z5335,Z2646,Z2646⟩⟩,⟨⟨Z459,Z3517,(R Z7319 u64 64),Z459⟩,⟨Z1381,Z4169,Z1381,Z1381⟩,⟨Z2199,(R (R Z4919 u12 12) u76 76),Z2199,Z2199⟩,⟨Z2796,Z5504,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z812 80),Z3710,(R Z7604 u64 64),(R u80 Z812 80)⟩,⟨(R u29 Z1564 29),Z4364,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),(R (R Z4989 u12 12) u76 76),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2982,Z5708,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3104,(R Z6824 u88 88),(R u1 Z104 1)⟩,⟨Z1019,Z3983,Z7825,Z1019⟩,⟨(R u104 Z1857 104),Z4596,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2521 113),Z5136,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3341,(R Z7035 u64 64),Z300⟩,⟨Z1212,(R (R Z4085 u12 12) u76 76),Z1212,Z1212⟩,⟨(R u104 Z2069 104),(R (R Z4746 u12 12) u76 76),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2675,Z5373,Z2675,Z2675⟩⟩,⟨⟨Z512,Z3546,Z7495,Z512⟩,⟨Z1414,Z4206,Z1414,Z1414⟩,⟨Z2232,(R (R Z4936 u12 12) u76 76),Z2232,Z2232⟩,⟨Z2831,Z5557,Z2831,Z2831⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3763,(R Z7645 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z4414,Z1659,Z1659⟩,⟨(R u109 Z2358 109),(R (R Z5008 u12 12) u76 76),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3006,Z5770,Z3006,Z3006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3042,(R Z6353 u88 88),(R u65 Z21 65)⟩,⟨Z930,Z3824,(R (R Z7684 u64 64) u88 88),Z930⟩,⟨Z1756,Z4458,Z1756,Z1756⟩,⟨(R u109 Z2420 109),(R (R Z5037 u12 12) u76 76),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z167 u12 12),Z3242,Z6853,(R Z167 u12 12)⟩,⟨Z1101,Z4034,Z1101,Z1101⟩,⟨Z1934,Z4667,Z1934,Z1934⟩,⟨(R u113 Z2556 113),Z5192,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3422,(R Z7127 u64 64),(R u103 Z345 103)⟩,⟨Z1315,(R (R Z4111 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2151,Z4817,Z2151,Z2151⟩,⟨Z2745,Z5430,Z2745,Z2745⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3614,Z7526,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,Z4263,Z1450,Z1450⟩,⟨Z2259,(R (R Z4959 u12 12) u76 76),Z2259,Z2259⟩,⟨(R u104 Z2883 104),Z5604,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3068,(R Z6747 u64 64),(R u1 Z38 1)⟩,⟨Z983,Z3856,(R Z7731 u64 64),Z983⟩,⟨(R u103 Z1796 103),Z4502,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u104 Z2478 104),(R (R Z5053 u12 12) u76 76),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z247,Z3300,Z6907,Z247⟩,⟨Z1152,(R (R Z4054 u12 12) u76 76),Z1152,Z1152⟩,⟨Z1968,Z4696,Z1968,Z1968⟩,⟨(R u113 Z2604 113),Z5306,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3488,(R Z7233 u88 88),(R u104 Z392 104)⟩,⟨(R Z1357 u89 89),Z4138,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2180,(R (R Z4906 u12 12) u76 76),Z2180,Z2180⟩,⟨Z2776,Z5469,Z2776,Z2776⟩⟩,⟨⟨Z724,Z3651,(R Z7572 u88 88),Z724⟩,⟨(R u94 (R u93 Z1530 93) 94),Z4336,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u45 Z2300 45),(R (R Z4976 u12 12) u76 76),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2963,Z5644,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3092,Z6808,(R u65 Z70 65)⟩,⟨Z1000,Z3882,(R Z7765 u64 64),Z1000⟩,⟨(R u104 Z1845 104),Z4547,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2508 113),Z5090,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z3321,(R Z6977 u88 88),Z276⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R Z4072 u12 12) u76 76),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z4733 u12 12) u76 76),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2652,Z5348,Z2652,Z2652⟩⟩,⟨⟨(R Z481 u12 12),Z3525,(R (R Z7342 u64 64) u88 88),(R Z481 u12 12)⟩,⟨Z1385,Z4182,Z1385,Z1385⟩,⟨Z2210,(R (R Z4923 u12 12) u76 76),Z2210,Z2210⟩,⟨(R Z2811 u39 39),Z5510,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u80 Z819 80),Z3726,(R Z7626 u64 64),(R u80 Z819 80)⟩,⟨(R u29 Z1568 29),Z4375,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2330 45),(R (R Z4993 u12 12) u76 76),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2986,Z5718,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 (R u29 Z3125 29) 45),Z6830,(R u65 Z118 65)⟩,⟨Z1029,Z3994,Z7835,Z1029⟩,⟨(R u104 Z1861 104),Z4602,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2525 49),Z5153,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z314,Z3355,(R Z7056 u88 88),Z314⟩,⟨Z1216,(R (R Z4094 u12 12) u76 76),Z1216,Z1216⟩,⟨(R u104 Z2073 104),(R (R Z4750 u12 12) u76 76),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2679,Z5380,Z2679,Z2679⟩⟩,⟨⟨Z530,Z3564,(R Z7501 u88 88),Z530⟩,⟨Z1420,Z4219,Z1420,Z1420⟩,⟨Z2236,(R (R Z4941 u12 12) u76 76),Z2236,Z2236⟩,⟨Z2840,Z5573,Z2840,Z2840⟩⟩,⟨⟨Z895,Z3769,(R (R Z7651 u64 64) u88 88),Z895⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2362 109),(R (R Z5012 u12 12) u76 76),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3016,Z5801,Z3016,Z3016⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3023,Z5855,(R u1 Z8 1)⟩,⟨Z904,Z3793,(R (R Z7659 u64 64) u88 88),Z904⟩,⟨Z1723,Z4434,Z1723,Z1723⟩,⟨Z2382,(R (R Z5018 u12 12) u76 76),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z3181 u30 30) u64 64),(R Z6838 u64 64),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),Z4006,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,Z4612,Z1871,Z1871⟩,⟨(R u49 Z2530 49),Z5163,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3375,(R Z7095 u88 88),(R Z324 u39 39)⟩,⟨Z1221,(R (R Z4099 u12 12) u76 76),Z1221,Z1221⟩,⟨Z2083,Z4788,Z2083,Z2083⟩,⟨(R u49 Z2693 49),Z5408,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z537 u12 12),Z3581,(R Z7509 u88 88),(R Z537 u12 12)⟩,⟨Z1435,Z4239,Z1435,Z1435⟩,⟨Z2241,(R (R Z4947 u12 12) u76 76),Z2241,Z2241⟩,⟨(R (R Z2865 u40 40) u64 64),Z5580,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3050,Z6505,(R u65 Z26 65)⟩,⟨Z936,Z3830,Z7691,Z936⟩,⟨Z1761,Z4472,Z1761,Z1761⟩,⟨Z2435,(R (R Z5042 u12 12) u76 76),Z2435,Z2435⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z3261 u95 95) u125 125),Z6866,(R Z189 u76 76)⟩,⟨Z1111,Z4040,Z1111,Z1111⟩,⟨(R Z1947 u40 40),Z4679,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2577 49),Z5208,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z356,Z3451,(R Z7169 u64 64),Z356⟩,⟨Z1323,(R (R Z4116 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2159,Z4850,Z2159,Z2159⟩,⟨Z2751,Z5438,Z2751,Z2751⟩⟩,⟨⟨(R Z693 u16 16),Z3619,Z7547,(R Z693 u16 16)⟩,⟨(R Z1464 u76 76),Z4315,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2271,(R (R Z4964 u12 12) u76 76),Z2271,Z2271⟩,⟨Z2916,Z5615,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3079,Z6793,(R u1 Z43 1)⟩,⟨Z989,Z3866,Z7739,Z989⟩,⟨Z1820,Z4519,Z1820,Z1820⟩,⟨(R u49 Z2491 49),Z5059,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z261,Z3305,(R Z6947 u88 88),Z261⟩,⟨Z1164,(R (R Z4059 u12 12) u76 76),Z1164,Z1164⟩,⟨(R u104 (R u103 Z2008 103) 104),Z4715,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2615 113),Z5316,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3496,(R Z7256 u64 64),(R u1 Z414 1)⟩,⟨Z1365,Z4155,Z1365,Z1365⟩,⟨Z2186,(R (R Z4911 u12 12) u76 76),Z2186,Z2186⟩,⟨Z2784,Z5490,Z2784,Z2784⟩⟩,⟨⟨(R Z748 u16 16),Z3668,Z7583,(R Z748 u16 16)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z4350,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R u45 Z2305 45),(R (R Z4981 u12 12) u76 76),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2969,Z5668,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3097,Z6815,(R u1 Z91 1)⟩,⟨Z1005,Z3946,Z7780,Z1005⟩,⟨(R u104 Z1850 104),Z4567,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2513 113),Z5101,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3327,Z6994,Z291⟩,⟨Z1205,(R (R Z4077 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z4738 u12 12) u76 76),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2668,Z5353,Z2668,Z2668⟩⟩,⟨⟨Z505,Z3534,(R Z7382 u64 64),Z505⟩,⟨Z1406,Z4188,Z1406,Z1406⟩,⟨Z2220,(R (R Z4928 u12 12) u76 76),Z2220,Z2220⟩,⟨(R u103 Z2821 103),Z5531,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3741,(R Z7636 u88 88),(R u80 (R Z828 u76 76) 80)⟩,⟨(R (R Z1628 u30 30) u64 64),Z4388,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u45 Z2335 45),(R (R Z5000 u12 12) u76 76),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2992,Z5734,Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3030,Z5866,(R u1 Z12 1)⟩,⟨Z908,Z3801,(R Z7671 u88 88),Z908⟩,⟨Z1735,Z4443,Z1735,Z1735⟩,⟨(R u45 Z2394 45),(R (R Z5023 u12 12) u76 76),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z148,(R Z3205 u125 125),Z6843,Z148⟩,⟨(R u29 Z1044 29),Z4023,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z4620,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2549 113),Z5177,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3390,(R Z7109 u88 88),(R u103 Z335 103)⟩,⟨(R u29 Z1266 29),(R (R Z4103 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),Z4802,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2719 113),Z5419,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z556,Z3589,Z7515,Z556⟩,⟨(R Z1439 u12 12),Z4246,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2245,(R (R Z4951 u12 12) u76 76),Z2245,Z2245⟩,⟨(R u104 Z2869 104),Z5588,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3055,(R Z6719 u88 88),(R u65 Z30 65)⟩,⟨Z958,Z3847,(R Z7704 u64 64),Z958⟩,⟨Z1773,Z4487,Z1773,Z1773⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5046 u12 12) u76 76),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z193 u76 76),Z3293,(R Z6877 u64 64),(R Z193 u76 76)⟩,⟨(R Z1119 u30 30),Z4046,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1956,Z4687,Z1956,Z1956⟩,⟨(R u49 Z2587 49),Z5221,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3456,Z7210,(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1330 u30 30),Z4123,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2171,Z4872,Z2171,Z2171⟩,⟨Z2762,Z5452,Z2762,Z2762⟩⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z3637,(R Z7560 u64 64),(R u94 (R u80 Z709 80) 94)⟩,⟨(R u29 Z1475 29),Z4322,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2282,(R (R Z4968 u12 12) u76 76),Z2282,Z2282⟩,⟨Z2946,Z5621,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3084,Z6797,(R u65 Z63 65)⟩,⟨Z993,Z3875,Z7750,Z993⟩,⟨Z1827,Z4531,Z1827,Z1827⟩,⟨(R u49 Z2496 49),Z5075,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z265,Z3314,(R Z6958 u64 64),Z265⟩,⟨Z1171,(R (R Z4065 u12 12) u76 76),Z1171,Z1171⟩,⟨(R u104 (R u103 Z2012 103) 104),Z4722,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2633,Z5322,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z434 65),Z3503,Z7285,(R u65 Z434 65)⟩,⟨Z1375,Z4164,Z1375,Z1375⟩,⟨Z2191,(R (R Z4916 u12 12) u76 76),Z2191,Z2191⟩,⟨Z2789,Z5500,Z2789,Z2789⟩⟩,⟨⟨(R u80 Z806 80),Z3677,(R Z7596 u64 64),(R u80 Z806 80)⟩,⟨(R u29 Z1555 29),Z4358,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),(R (R Z4986 u12 12) u76 76),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2975,Z5700,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3101,(R Z6820 u88 88),(R u1 Z101 1)⟩,⟨Z1009,(R (R Z3976 u12 12) u76 76),(R Z7793 u64 64),Z1009⟩,⟨Z1854,Z4588,Z1854,Z1854⟩,⟨(R u113 Z2517 113),Z5114,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z297,Z3335,(R Z7021 u64 64),Z297⟩,⟨Z1209,(R (R Z4082 u12 12) u76 76),Z1209,Z1209⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z4742 u12 12) u76 76),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2672,Z5369,Z2672,Z2672⟩⟩,⟨⟨(R Z509 u76 76),Z3540,(R Z7396 u64 64),(R Z509 u76 76)⟩,⟨(R Z1410 u89 89),Z4199,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2229,(R (R Z4933 u12 12) u76 76),Z2229,Z2229⟩,⟨Z2828,Z5539,Z2828,Z2828⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3760,(R Z7641 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 (R u80 Z1644 80) 94),Z4404,(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u45 Z2339 45),(R (R Z5005 u12 12) u76 76),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2997,Z5747,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3034,(R Z6025 u64 64),(R u1 Z18 1)⟩,⟨Z926,Z3820,(R Z7679 u88 88),Z926⟩,⟨Z1753,Z4451,Z1753,Z1753⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5027 u12 12) u76 76),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z164,(R Z3234 u64 64),Z6849,Z164⟩,⟨Z1095,Z4028,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z4660,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2553 113),Z5185,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3405,(R Z7115 u88 88),(R u103 Z342 103)⟩,⟨Z1309,(R (R Z4107 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2144,Z4811,Z2144,Z2144⟩,⟨Z2737,Z5427,Z2737,Z2737⟩⟩,⟨⟨(R Z561 u76 76),Z3595,(R Z7521 u64 64),(R Z561 u76 76)⟩,⟨Z1444,Z4254,Z1444,Z1444⟩,⟨Z2253,(R (R Z4955 u12 12) u76 76),Z2253,Z2253⟩,⟨Z2877,Z5599,Z2877,Z2877⟩⟩⟩,⟨⟨⟨Z35,Z3062,(R Z6730 u64 64),Z35⟩,⟨Z967,Z3852,Z7725,Z967⟩,⟨(R Z1788 u39 39),Z4498,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2473,(R (R Z5050 u12 12) u76 76),Z2473,Z2473⟩⟩,⟨⟨(R u1 Z207 1),Z3297,Z6894,(R u1 Z207 1)⟩,⟨Z1148,(R (R Z4051 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u104 Z1965 104),Z4692,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u49 Z2591 49),Z5266,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3463,(R Z7229 u88 88),(R u104 Z386 104)⟩,⟨Z1348,Z4132,Z1348,Z1348⟩,⟨Z2176,Z4900,Z2176,Z2176⟩,⟨Z2773,Z5459,Z2773,Z2773⟩⟩,⟨⟨(R u94 (R u80 Z713 80) 94),Z3644,(R Z7568 u88 88),(R u94 (R u80 Z713 80) 94)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z4328,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R Z2294 u76 76),(R (R Z4973 u12 12) u76 76),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2959,Z5639,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3089,(R Z6805 u64 64),(R u65 Z67 65)⟩,⟨Z997,Z3879,(R Z7758 u64 64),Z997⟩,⟨Z1834,Z4539,Z1834,Z1834⟩,⟨(R u49 Z2505 49),Z5087,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3318,(R Z6972 u88 88),Z270⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R Z4069 u12 12) u76 76),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨(R u103 Z2021 103),Z4730,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2647,Z5341,Z2647,Z2647⟩⟩,⟨⟨Z465,Z3519,(R Z7331 u64 64),Z465⟩,⟨Z1382,Z4171,Z1382,Z1382⟩,⟨Z2205,(R (R Z4920 u12 12) u76 76),Z2205,Z2205⟩,⟨Z2802,Z5505,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z813 80),Z3715,(R Z7617 u64 64),(R u80 Z813 80)⟩,⟨(R u29 Z1565 29),Z4366,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),(R (R Z4990 u12 12) u76 76),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2983,Z5710,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 (R u29 Z3115 29) 45),(R Z6826 u88 88),(R u65 Z115 65)⟩,⟨Z1023,Z3990,(R Z7826 u64 64),Z1023⟩,⟨Z1858,Z4598,Z1858,Z1858⟩,⟨Z2522,Z5138,Z2522,Z2522⟩⟩,⟨⟨Z302,Z3351,(R Z7041 u88 88),Z302⟩,⟨Z1213,(R (R Z4086 u12 12) u76 76),Z1213,Z1213⟩,⟨(R u104 Z2070 104),(R (R Z4747 u12 12) u76 76),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2676,Z5375,Z2676,Z2676⟩⟩,⟨⟨Z524,Z3547,Z7496,Z524⟩,⟨Z1415,Z4211,Z1415,Z1415⟩,⟨Z2233,(R (R Z4937 u12 12) u76 76),Z2233,Z2233⟩,⟨(R u103 Z2832 103),Z5558,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3764,(R Z7646 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4415,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2359 109),(R (R Z5009 u12 12) u76 76),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3009,Z5775,Z3009,Z3009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3044,(R Z6355 u88 88),(R u65 Z22 65)⟩,⟨Z931,Z3825,(R (R Z7686 u64 64) u88 88),Z931⟩,⟨Z1757,Z4462,Z1757,Z1757⟩,⟨(R u109 Z2421 109),(R (R Z5038 u12 12) u76 76),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z179,Z3245,(R Z6855 u64 64),Z179⟩,⟨Z1102,Z4035,Z1102,Z1102⟩,⟨Z1942,Z4668,Z1942,Z1942⟩,⟨(R u113 Z2557 113),Z5195,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3424,(R Z7136 u64 64),(R u103 Z346 103)⟩,⟨Z1316,(R (R Z4112 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2152,Z4822,Z2152,Z2152⟩,⟨Z2746,Z5432,Z2746,Z2746⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3615,(R Z7530 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1454,Z4266,Z1454,Z1454⟩,⟨(R Z2265 u12 12),(R (R Z4960 u12 12) u76 76),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z2888 u88 88),Z5608,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3072,Z6757,(R u1 Z39 1)⟩,⟨Z984,Z3857,Z7734,Z984⟩,⟨(R u103 Z1808 103),Z4508,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R Z5054 u12 12) u76 76),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩⟩,⟨⟨Z249,Z3301,Z6912,Z249⟩,⟨Z1154,(R (R Z4055 u12 12) u76 76),Z1154,Z1154⟩,⟨Z1975,Z4704,Z1975,Z1975⟩,⟨(R u113 Z2605 113),Z5309,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3489,(R Z7235 u88 88),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1360,Z4140,Z1360,Z1360⟩,⟨Z2182,(R (R Z4907 u12 12) u76 76),Z2182,Z2182⟩,⟨Z2777,Z5475,Z2777,Z2777⟩⟩,⟨⟨Z741,Z3654,(R Z7573 u88 88),Z741⟩,⟨(R u94 (R u93 Z1531 93) 94),Z4342,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u45 Z2301 45),(R (R Z4977 u12 12) u76 76),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2964,Z5645,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3093,Z6809,(R u65 Z71 65)⟩,⟨Z1001,Z3884,(R Z7767 u64 64),Z1001⟩,⟨Z1846,Z4548,Z1846,Z1846⟩,⟨(R u113 Z2509 113),Z5096,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z282,Z3323,(R Z6979 u88 88),Z282⟩,⟨(R (R Z1200 u85 85) u95 95),(R (R Z4073 u12 12) u76 76),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z4734 u12 12) u76 76),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2653,Z5349,Z2653,Z2653⟩⟩,⟨⟨(R Z483 u12 12),Z3527,(R Z7352 u64 64),(R Z483 u12 12)⟩,⟨Z1386,Z4183,Z1386,Z1386⟩,⟨Z2211,(R (R Z4924 u12 12) u76 76),Z2211,Z2211⟩,⟨(R Z2812 u39 39),Z5516,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u80 Z823 80),Z3729,(R Z7629 u64 64),(R u80 Z823 80)⟩,⟨(R u29 Z1569 29),Z4378,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2331 45),(R (R Z4996 u12 12) u76 76),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2987,Z5720,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3158,Z6832,(R u65 Z125 65)⟩,⟨Z1030,Z3995,Z7844,Z1030⟩,⟨(R u104 Z1862 104),Z4603,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2526 49),Z5155,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z317,Z3357,(R Z7067 u64 64),Z317⟩,⟨Z1217,(R (R Z4095 u12 12) u76 76),Z1217,Z1217⟩,⟨(R u104 Z2074 104),Z4766,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2680,Z5381,Z2680,Z2680⟩⟩,⟨⟨Z531,Z3566,(R Z7503 u88 88),Z531⟩,⟨Z1424,Z4220,Z1424,Z1424⟩,⟨Z2237,(R (R Z4942 u12 12) u76 76),Z2237,Z2237⟩,⟨Z2844,Z5576,Z2844,Z2844⟩⟩,⟨⟨Z896,Z3771,(R Z7653 u88 88),Z896⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4423,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2363 109),(R (R Z5014 u12 12) u76 76),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3017,Z5807,Z3017,Z3017⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35847 ok35847)
