import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s38897 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8523620417) (lf 1062963871671484496) (lf 90117)) (node (lf 8486322024707295297670) (lf 810742501865848876) (lf 9076770943156391444500) (lf 8486322024707295297670)) (node (lf 1630279) (lf 123158993305676) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 1144046255204073550) (lf 942147) (lf 942147))) (node (node (lf 1122313) (lf 3424565) (lf 7674593206973476683784) (lf 1122313)) (node (lf 96218744414351) (lf 1080976068271767619) (lf 1107975676205858852) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 1144001175227056158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145189) (lf 882790748511567884) (lf 16175145189) (lf 16175145189))) (node (node (lf 29138736029715) (lf 3539291) (lf 828739301008605196) (lf 29138736029715)) (node (lf 93694038668630720082395158) (lf 6715389545532692463640) (lf 9076734924254977064998) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 9298023799943902789678) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946257) (lf 747682760361295894) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416393367) (lf 954870333587488792) (lf 7674674275065304383502) (lf 12416393367)) (node (lf 2056363) (lf 98966650126366) (lf 7969930296323065118788) (lf 2056363)) (node (lf 1810635) (lf 963870381587415094) (lf 1810635) (lf 1810635)) (node (lf 13798700558169410289718) (lf 107762541953072) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1062977065811017832) (lf 1204363)) (node (lf 7046733833) (lf 918829992434565166) (lf 7969741119849947774998) (lf 7046733833)) (node (lf 14564335815) (lf 131955757547606) (lf 14564335815) (lf 14564335815)) (node (lf 1990819) (lf 9372081028500401651824) (lf 1990819) (lf 1990819))) (node (node (lf 1207006482449645572) (lf 3375425) (lf 9076626821371245559816) (lf 1207006482449645572)) (node (lf 62126769446959) (lf 1080980471888609364) (lf 7674737337554715590692) (lf 62126769446959)) (node (lf 53331750412365) (lf 8264925065921484406828) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 1130538755796418572) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 30238247673875) (lf 3309929) (lf 8781541968785162420236) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 8855220865286147522584) (lf 1044942872669356080) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 9298122879135705120814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129454063665) (lf 1130537656955863062) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269907) (lf 12080930868) (lf 9002947934765865107470) (lf 1269907)) (node (lf 1135012671898681516) (lf 11543363628) (lf 9076843028238220197958) (lf 1135012671898681516)) (node (lf 8389402717) (lf 7896125303430559924288) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323383) (lf 138005084799024) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 1130538762373087342) (lf 9463472261)) (node (lf 24741897609229) (lf 864791194952532022) (lf 8707691947592964833302) (lf 24741897609229)) (node (lf 1044953874766020804) (lf 7895990176750040891422) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16443613413) (lf 1130504670667014152) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879698046982) (lf 3293511) (lf 7305550241306580729868) (lf 9961448981879698046982)) (node (lf 33538661720085) (lf 1144046255204073507) (lf 8707908128071660404772) (lf 33538661720085)) (node (lf 1843409) (lf 8265006130714777223212) (lf 1843409) (lf 1843409)) (node (lf 130307497500845) (lf 1130517865209397262) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488019) (lf 3252619) (lf 6051207674188580175886) (lf 100615985488019)) (node (lf 4362543129) (lf 7822284261949826400280) (lf 1044953867785797680) (lf 4362543129)) (node (lf 1777753) (lf 8855301945472603127860) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 1062939682415673380) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843353) (lf 14227767363) (lf 7305649324896429572116) (lf 1843353)) (node (lf 12819292335) (lf 138550143057966) (lf 8781713156148537688168) (lf 12819292335)) (node (lf 6376054863) (lf 9298122889031309770816) (lf 6376054863) (lf 6376054863)) (node (lf 135256306548920) (lf 1130534360702631992) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 7305586267904576503816) (lf 1543626759)) (node (lf 1062952877763674276) (lf 963877535526600768) (lf 6789149506826970382372) (lf 1062952877763674276)) (node (lf 59929625501773) (lf 7527136360068471586846) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040927463) (lf 1130537656016338952) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026924169) (lf 3490133) (lf 6789140486433576091660) (lf 14026924169)) (node (lf 103915996881045) (lf 131951596797976) (lf 7674674288259443916838) (lf 103915996881045)) (node (lf 48933972254741) (lf 8855446056262632734764) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735787) (lf 828747553519894548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 48929945346069) (lf 13086867491) (lf 9002749776382260445198) (lf 48929945346069)) (node (lf 417835) (lf 1143997876692172824) (lf 8707800052675719594040) (lf 417835)) (node (lf 14564384921) (lf 9371954894725486215220) (lf 14564384921) (lf 14564384921)) (node (lf 16980549861) (lf 936839992360697894) (lf 16980549861) (lf 16980549861))) (node (node (lf 810742502000967812) (lf 17046986878) (lf 1071938082557001748) (lf 810742502000967812)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 9298122895628379537484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 1130538759554515012) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 286727) (lf 7584096321) (lf 1098992668690514000) (lf 286727)) (node (lf 7046750245) (lf 918841537910636588) (lf 6789140491931134230550) (lf 7046750245)) (node (lf 12027664488512300269574) (lf 14227767374) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925349) (lf 9371909876321398472788) (lf 1925349) (lf 1925349))) (node (node (lf 10268778631) (lf 3408183) (lf 882780298319101960) (lf 10268778631)) (node (lf 131403384938639) (lf 1144026466477916236) (lf 7969822192339821985828) (lf 131403384938639)) (node (lf 44535523139655) (lf 9298113863140357341214) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 936833944040112140) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122309) (lf 3440993) (lf 1044912086343614476) (lf 46732801122309)) (node (lf 93696104730989123407757334) (lf 7895981166252251250712) (lf 9076861025044543668262) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 7896125293534955274286) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 882790749182656534) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876937) (lf 1134990677303123992) (lf 7674728318260832927758) (lf 10268876937)) (node (lf 4362575925) (lf 10603839518) (lf 8560262135479863541828) (lf 4362575925)) (node (lf 1827019) (lf 7896161326730020814902) (lf 1827019) (lf 1827019)) (node (lf 16577880279) (lf 114359611818032) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597587) (lf 3211529) (lf 1099005862830047336) (lf 1597587)) (node (lf 7046897673) (lf 954870335063883822) (lf 882787994900496406) (lf 7046897673)) (node (lf 14564253833) (lf 138553498501216) (lf 14564253833) (lf 14564253833)) (node (lf 7852597349) (lf 698136016694919176) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988683) (lf 3522881) (lf 7969885227341442498568) (lf 11610988683)) (node (lf 7583834161) (lf 1080981569252753494) (lf 8781541981979301953572) (lf 7583834161)) (node (lf 1513262256791076940) (lf 7896017206044386557996) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 132507057873069) (lf 1130493675953225742) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650327059) (lf 3244397) (lf 8781587004781436207116) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 810731501045317656) (lf 936857579513495600) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 9372026949020989390894) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074449) (lf 90170355744804) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960965571011592206) (lf 12214362166) (lf 8781695092272004923406) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 131952938975276) (lf 8781623070961850581072) (lf 4362592287)) (node (lf 15101305045) (lf 9371864829330008408128) (lf 15101305045) (lf 15101305045)) (node (lf 16577896681) (lf 1130511270958104632) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10000375941) (lf 3277079) (lf 6124958618387998687240) (lf 10000375941)) (node (lf 59926403915789) (lf 1080963977066709046) (lf 7674728322658879438870) (lf 59926403915789)) (node (lf 1044953874766020744) (lf 7084360459103108497438) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16443547813) (lf 1130512367248523272) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105864873598982) (lf 3457357) (lf 8781289767206029213708) (lf 9961593105864873598982)) (node (lf 93091568025198314593337364) (lf 1144052856904466556) (lf 9076861023945032040484) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 7822338316140471222316) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 1062934733740933134) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118208171532423) (lf 3449251) (lf 7231799294908138962958) (lf 118208171532423)) (node (lf 12953526455) (lf 9298023787849274884120) (lf 1071984262045827120) (lf 12953526455)) (node (lf 53332287332377) (lf 8855355988668131672116) (lf 53332287332377) (lf 53332287332377)) (node (lf 68727329415221) (lf 1098968479434702884) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 303139) (lf 14362894422) (lf 747678905225494548) (lf 303139)) (node (lf 17114325167) (lf 112162266251316) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 9371954901322555981888) (lf 6375989279) (lf 6375989279)) (node (lf 1024123) (lf 891820488761327684) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 6125057697579801018376) (lf 4765048839)) (node (lf 1433647) (lf 1080971125838446656) (lf 7969741127546529169444) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 8265006123018195828766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 1130481581190922252) (lf 16577847527) (lf 16577847527))) (node (node (lf 1712269) (lf 3424599) (lf 7969732107153134878732) (lf 1712269)) (node (lf 9002857885867424759972) (lf 6420178589958019465240) (lf 7969876236634862157862) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 8264952088618760306734) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 936833944576983060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759285257) (lf 13087473688) (lf 7674593210272011567118) (lf 31337759285257)) (node (lf 1548467) (lf 9371900836136794882072) (lf 8560262128882793775160) (lf 1548467)) (node (lf 1777877) (lf 7527136373262611120182) (lf 1777877) (lf 1777877)) (node (lf 16443547829) (lf 1044926383417786406) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113556504708) (lf 878296495940796446) (lf 7969822183543728963604) (lf 8412526040113556504708)) (node (lf 1613893) (lf 139650191573046) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 9298239989218691383372) (lf 15101305041) (lf 15101305041)) (node (lf 8523800687) (lf 1044943975603830854) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1130531064315183192) (lf 1138821)) (node (lf 3825524745) (lf 1008900885470511148) (lf 7969732112650693017622) (lf 3825524745)) (node (lf 15503909063) (lf 16912449614) (lf 15503909063) (lf 15503909063)) (node (lf 1925351) (lf 8855446079352376918102) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3522871) (lf 1062924286098276360) (lf 1006739467)) (node (lf 1071952929991475342) (lf 131948912164899) (lf 9076626836764408348708) (lf 1071952929991475342)) (node (lf 43435743043599) (lf 9371909846634584522782) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 1044920335097200652) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 3162467) (lf 7674674273965792755724) (lf 117110136283269)) (node (lf 105015777091751) (lf 9371720692151699734552) (lf 1044936275599491120) (lf 105015777091751)) (node (lf 65426915254355) (lf 963865983540903982) (lf 65426915254355) (lf 65426915254355)) (node (lf 7584194665) (lf 1130517865746268182) (lf 7584194665) (lf 7584194665))) (node (node (lf 119307280490633) (lf 10940039198) (lf 8781532962685419290638) (lf 119307280490633)) (node (lf 8389107765) (lf 131951999451166) (lf 9076861041537218084932) (lf 8389107765)) (node (lf 2056403) (lf 9298122883533751631926) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 138003205521456) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 1071986464089030764) (lf 1409359877)) (node (lf 7181017131) (lf 864790095440904244) (lf 1044917583901753366) (lf 7181017131)) (node (lf 14027366537) (lf 139654889193596) (lf 14027366537) (lf 14027366537)) (node (lf 7315693637) (lf 698140414741495816) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758472325) (lf 3227973) (lf 9002947931467330224136) (lf 13758472325)) (node (lf 12282405043) (lf 1080987066810892384) (lf 8560226089090658467876) (lf 12282405043)) (node (lf 1513271053890756684) (lf 9371756731943835041836) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 139104396091621) (lf 137998239137806) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 8781695091172493295628) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 9371756720948718764056) (lf 1071965570347876400) (lf 3825655861)) (node (lf 122609976533143) (lf 8264961099116549947444) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587536) (lf 1130511269615927332) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546511) (lf 13087801408) (lf 6789077440436839301140) (lf 10671546511)) (node (lf 8523341879) (lf 100067235512366) (lf 9003056057440805912656) (lf 8523341879)) (node (lf 16980353237) (lf 1080969471202017344) (lf 16980353237) (lf 16980353237)) (node (lf 16577798329) (lf 1130517868027969592) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 666607514862911496) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 1144021519950659638) (lf 8560226081394077073430) (lf 90673421238059478307602444)) (node (lf 15772262603) (lf 9297969747952281223198) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 1130522262853320712) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3178833) (lf 6789068428839538032652) (lf 11745222791)) (node (lf 134702591025331) (lf 98966247473176) (lf 891803990382477350) (lf 134702591025331)) (node (lf 14295916691) (lf 9371864818334892130348) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 1130537656418992142) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 738668407435853838) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 7896125281440327368728) (lf 8560172056890246201400) (lf 12953526425)) (node (lf 1549291054346960920) (lf 1008905279020580916) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 13724936101522781798484) (lf 91269867372582) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1400995) (lf 15033983072) (lf 8560036929110215540756) (lf 1400995)) (node (lf 11806208975238779568176) (lf 123157382692916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321375) (lf 1080976068271784012) (lf 15101321375) (lf 15101321375)) (node (lf 2089211) (lf 1130522266879852612) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 7674584199774221926408) (lf 13355786375)) (node (lf 61026184060967) (lf 1144021520621748288) (lf 882795691481890852) (lf 61026184060967)) (node (lf 130305886871693) (lf 918821190637289502) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 738675560435449868) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3211609) (lf 9076536751577721241612) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7526983234382605828120) (lf 9002893904764476096550) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 8264961095818015064110) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762366017710) (lf 1130531059751780372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330428896601853558792) (lf 819738699561877528) (lf 882783596853985294) (lf 10330428896601853558792)) (node (lf 1564851) (lf 8855446045267516456984) (lf 8707908139066776682552) (lf 1564851)) (node (lf 761939) (lf 8265006136212335362102) (lf 761939) (lf 761939)) (node (lf 134705544077493) (lf 1071947981182058534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88859811120685952352403462) (lf 107212987547678) (lf 7305793440084505690132) (lf 88859811120685952352403462)) (node (lf 11953940565910645915652) (lf 117660629778496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876645) (lf 1080980466318344270) (lf 876645) (lf 876645)) (node (lf 1148555360443547838) (lf 1071965573368102982) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1071975466825269336) (lf 1138823)) (node (lf 3288637449) (lf 1135014320024813612) (lf 747680004737122326) (lf 3288637449)) (node (lf 14027382981) (lf 131955623329876) (lf 14027382981) (lf 14027382981)) (node (lf 1990891) (lf 9372081014206750490710) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 7969822176946659196936) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 139651063988302) (lf 8560172045895129923620) (lf 35737416622125)) (node (lf 100948774286038799349235726) (lf 6715398563727063498796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 1071941932861472780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822230218758660702340) (lf 3178857) (lf 7674728317161321299980) (lf 7822230218758660702340)) (node (lf 135802102669463) (lf 783709903281045528) (lf 1107986671322202160) (lf 135802102669463)) (node (lf 65426781003847) (lf 8265096203806836424750) (lf 65426781003847) (lf 65426781003847)) (node (lf 7584194609) (lf 1130531059885998102) (lf 7584194609) (lf 7584194609))) (node (node (lf 119309428007049) (lf 11543273516) (lf 8560181040999756775438) (lf 119309428007049)) (node (lf 16980123837) (lf 98967589650476) (lf 9002947965552190685254) (lf 16980123837)) (node (lf 9224371956932425629850) (lf 9372026953419035902006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421719) (lf 138004547862576) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483134469) (lf 3211535) (lf 1108015261108060268) (lf 2483134469)) (node (lf 11745452171) (lf 1080962877555081268) (lf 7305739397988488773654) (lf 11745452171)) (node (lf 15638143185) (lf 8264916051025648255006) (lf 15638143185) (lf 15638143185)) (node (lf 15906709733) (lf 1130494775062216712) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3162439) (lf 9076861008551869251592) (lf 1171471)) (node (lf 16308953267) (lf 1144037461594194016) (lf 9076734923155465437220) (lf 16308953267)) (node (lf 132506252353741) (lf 7527136367765052981292) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091565) (lf 1130511268139532302) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118207768879251) (lf 3277173) (lf 6789068429939049660430) (lf 118207768879251)) (node (lf 3825655833) (lf 8264961083723387158552) (lf 1062963868517138480) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 7527136372163099492404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1990771) (lf 1130517866685792292) (lf 1990771) (lf 1990771))) (node (node (lf 1302681) (lf 1335374) (lf 6125057704176870785044) (lf 1302681)) (node (lf 12953575607) (lf 116559910174766) (lf 9076870055333542608976) (lf 12953575607)) (node (lf 6510338135) (lf 8855392024062220468288) (lf 6510338135) (lf 6510338135)) (node (lf 16443449529) (lf 1130531062167699512) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 8781316786604770230280) (lf 1006706695)) (node (lf 130304812884133) (lf 107215269249088) (lf 8560262110191096102934) (lf 130304812884133)) (node (lf 1679437) (lf 8264961087021922041886) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 1130533257969762312) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 3342673) (lf 675616913140924428) (lf 783713206178758790)) (node (lf 103916265447573) (lf 10201186328) (lf 1062940778772693030) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 9371900847131911159852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856700463) (lf 1130494775867523092) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7674584203072756809742) (lf 7896026205551422750854)) (node (lf 516147) (lf 963853888912998424) (lf 7969885253729721565240) (lf 516147)) (node (lf 15101272279) (lf 8855392017465150701620) (lf 15101272279) (lf 15101272279)) (node (lf 16443662549) (lf 882796796832153638) (lf 16443662549) (lf 16443662549))) (node (node (lf 88255274414894044026257412) (lf 16912769148) (lf 936830091722620948) (lf 88255274414894044026257412)) (node (lf 565315) (lf 105565330604086) (lf 565315) (lf 565315)) (node (lf 1144037465621446814) (lf 8855392030659290234956) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8389566573) (lf 1130533261996294212) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 9076536749378697986056) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 954875284275494988) (lf 1044925280483147812) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 9371864810638310735902) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621357445551800420) (lf 85221546786828) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 12013723795) (lf 3359067) (lf 7674593209172499939340) (lf 12013723795)) (node (lf 65424767508519) (lf 9297870665461944008728) (lf 8560181054193896308774) (lf 65424767508519)) (node (lf 119311307415701) (lf 7822284274044454305838) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144045712696983726) (lf 1130534358286712852) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893333) (lf 918817891968114712) (lf 1044913185855242254) (lf 10268893333)) (node (lf 1466539) (lf 9372026936926361485336) (lf 7969885260326791331908) (lf 1466539)) (node (lf 679963) (lf 7896125297933001785398) (lf 679963) (lf 679963)) (node (lf 69826975162423) (lf 1107976778201088038) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 819750800901554310) (lf 1135014319085289502) (lf 8560226080294565445652) (lf 819750800901554310)) (node (lf 15369674949) (lf 139650862661696) (lf 15369674949) (lf 15369674949)) (node (lf 942183) (lf 1144031961552699470) (lf 942183) (lf 942183)) (node (lf 8523849825) (lf 1130538759688732742) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 155653) (lf 8389533793) (lf 1130533262801600592) (lf 155653)) (node (lf 3288653861) (lf 864785697394393132) (lf 9076861015148939018260) (lf 3288653861)) (node (lf 56630687948871) (lf 131955086458956) (lf 56630687948871) (lf 56630687948871)) (node (lf 942115) (lf 1144052852273938510) (lf 942115) (lf 942115))) (node (node (lf 1677795333) (lf 3506485) (lf 7969741112153366380552) (lf 1677795333)) (node (lf 131403384971431) (lf 1080976073842098252) (lf 7231952429390097743908) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 7896161313535881281566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145189) (lf 1130511268005314572) (lf 16175145189) (lf 16175145189))) (node (node (lf 46730922074131) (lf 3318163) (lf 882782497342357516) (lf 46730922074131)) (node (lf 93696104730989123407855654) (lf 7084324427007554584600) (lf 8560262118987189125158) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 9371810776238875213870) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946225) (lf 85222217875478) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14563877015) (lf 963853888912646168) (lf 7969822180245194080270) (lf 14563877015)) (node (lf 2056347) (lf 100066161770526) (lf 8560226106682844512324) (lf 2056347)) (node (lf 2056413) (lf 1008906378532208694) (lf 2056413) (lf 2056413)) (node (lf 13798732086115580952630) (lf 138001863180336) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1130533264412213352) (lf 1335435)) (node (lf 3825606665) (lf 918841538044854318) (lf 8560036930209727168534) (lf 3825606665)) (node (lf 15638077639) (lf 138552827412566) (lf 15638077639) (lf 15638077639)) (node (lf 8929278100447367282850) (lf 85221278965768) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121270128132100) (lf 3408193) (lf 7969876220142187741192) (lf 9887797121270128132100)) (node (lf 4362477613) (lf 1135023667417153620) (lf 7969885242734605287460) (lf 4362477613)) (node (lf 62127843434573) (lf 8855220876281263800364) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016382146554406048989228) (lf 698140415144149006) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 30238650343447) (lf 3391851) (lf 7969930265536739541004) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9297942723055982067736) (lf 1062957271447273520) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 9371909855430677545006) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7583965233) (lf 1130538756467507222) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269899) (lf 12080144436) (lf 9076734911060837531662) (lf 1269899)) (node (lf 1564735) (lf 116559775957036) (lf 9076861042636729712710) (lf 1564735)) (node (lf 6241820749) (lf 8265060184905422045248) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 135250333057072) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 1130538762775740532) (lf 10000343173)) (node (lf 26941055082509) (lf 878307492667850806) (lf 8781478923887937257494) (lf 26941055082509)) (node (lf 972891882010476680) (lf 8855220868584682405918) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906676933) (lf 882790748243132424) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593097067773902854) (lf 3342663) (lf 7674485122781442850828) (lf 9961593097067773902854)) (node (lf 64324987297813) (lf 1144046257687216240) (lf 8781695104366632828964) (lf 64324987297813)) (node (lf 1974481) (lf 9298023798844391161900) (lf 1974481) (lf 1974481)) (node (lf 139104127393965) (lf 972855593092710414) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532435) (lf 3277175) (lf 6124994650483552600078) (lf 118208171532435)) (node (lf 11511056563710617616408) (lf 7896071238244798824472) (lf 1071975465952673840) (lf 11511056563710617616408)) (node (lf 53332287348821) (lf 9298023803242437673012) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056519836713138) (lf 1130533259848810532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15101075609) (lf 14228676692) (lf 7674584206371291693076) (lf 15101075609)) (node (lf 12819292319) (lf 139649654702126) (lf 9076861061328427384936) (lf 12819292319)) (node (lf 8523604055) (lf 9371909865326282195008) (lf 8523604055) (lf 8523604055)) (node (lf 1108019664322756792) (lf 1130537659237564472) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 7674521149379438624776) (lf 2617368583)) (node (lf 1062944631225090188) (lf 1008911880586788928) (lf 7231871364596804927524) (lf 1062944631225090188)) (node (lf 51132727140365) (lf 864777995108745246) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577798375) (lf 1107970729612066824) (lf 16577798375) (lf 16577798375))) (node (node (lf 1712271) (lf 3539285) (lf 7231862344203410636812) (lf 1712271)) (node (lf 134702859460757) (lf 138548666662936) (lf 8560118003799113007142) (lf 134702859460757)) (node (lf 64327403610133) (lf 9298167914032467279916) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192090799) (lf 882790749048438804) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301641) (lf 131954482479139) (lf 9076536752677232869390) (lf 31337759301641)) (node (lf 417819) (lf 7896161310237346398232) (lf 8781587028970692018232) (lf 417819)) (node (lf 15101272277) (lf 9298239976024551850036) (lf 15101272277) (lf 15101272277)) (node (lf 16980549845) (lf 1130517866820010022) (lf 16980549845) (lf 16980549845))) (node (node (lf 1026919682631049378) (lf 17046683715) (lf 1107966880112836628) (lf 1026919682631049378)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 15101321433) (lf 9371909871923351961676) (lf 15101321433) (lf 15101321433)) (node (lf 1139548160517701820) (lf 936857584546742342) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 155659) (lf 1729451533659799616) (lf 1130537660848177232) (lf 155659)) (node (lf 3825606695) (lf 94568939372588) (lf 7231862349700968775702) (lf 3825606695)) (node (lf 12027736546106338197510) (lf 14362001486) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990885) (lf 9298239993616737894484) (lf 1990885) (lf 1990885))) (node (node (lf 1122437) (lf 3424567) (lf 936823494652854280) (lf 1122437)) (node (lf 131404458745999) (lf 1144026468625399884) (lf 8560118002699601379364) (lf 131404458745999)) (node (lf 61028331806791) (lf 8265105202209998159902) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 1130517865075179532) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 3490145) (lf 1071933684510490636) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 8264916047727113371672) (lf 882806686598234160) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 8855355985369596788782) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211025) (lf 1130511268676403222) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416393365) (lf 1135014318682636312) (lf 7969876223440722624526) (lf 12416393365)) (node (lf 4362575917) (lf 116558836432926) (lf 8781623064364780814404) (lf 4362575917)) (node (lf 2056415) (lf 9298113876334496874550) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 138002668585008) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 1130537662458789992) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1080959579020197934) (lf 891795194289455126) (lf 1400875)) (node (lf 15637995657) (lf 139653010145376) (lf 15637995657) (lf 15637995657)) (node (lf 7047258181) (lf 1130481580922486792) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472331) (lf 3547567) (lf 8560181037701221892104) (lf 13758472331)) (node (lf 11216124835161333678124) (lf 1080981571400237142) (lf 9002902910864219226148) (lf 11216124835161333678124)) (node (lf 1513271052884099148) (lf 8264952087519248678956) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 139104127639757) (lf 747682759824424974) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47830836371475) (lf 3309933) (lf 9002947933666353479692) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 8264952076524132401176) (lf 972886377069330480) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 9372080992216517935150) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856721) (lf 137999715532836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613777399830) (lf 13087719478) (lf 9076861011850404134926) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 138550008840236) (lf 9076770976141740277840) (lf 8523358271)) (node (lf 15101305037) (lf 954868679756595264) (lf 15101305037) (lf 15101305037)) (node (lf 16577896665) (lf 891813891691561016) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 11074117765) (lf 3326231) (lf 8559928836122088685576) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 1135007172595253302) (lf 7674737329858134196246) (lf 90671650296583557193433100)) (node (lf 1044953874766004360) (lf 7896017198347805163550) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15369543845) (lf 936833943771676680) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 3359055) (lf 6051198665889813790732) (lf 10671480971)) (node (lf 93091568025198314593222676) (lf 86871619387416) (lf 9076870031144286797860) (lf 93091568025198314593222676)) (node (lf 5839151123) (lf 7896125292435443646508) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368015970476) (lf 1130533258372415502) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782210711) (lf 3187075) (lf 7674521152677973508110) (lf 118209782210711)) (node (lf 12416639129) (lf 9371810764144247308312) (lf 1108015258624950320) (lf 12416639129)) (node (lf 1549291054346977364) (lf 9298077846437966217268) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727329300565) (lf 1107975678689460260) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 319523) (lf 15033172003) (lf 6789149498030877360148) (lf 319523)) (node (lf 17114325151) (lf 12080234548) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 9298239982621621616704) (lf 8523603999) (lf 8523603999)) (node (lf 1040507) (lf 1130512371275055172) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 738665108900970504) (lf 9597689991)) (node (lf 26941189349415) (lf 1135012670153392192) (lf 8560036937906308562980) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 8855301933377975222302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 698139315498287116) (lf 16040911047) (lf 16040911047))) (node (node (lf 1712265) (lf 3490135) (lf 8560027917512914272268) (lf 1712265)) (node (lf 9002857885867424759956) (lf 6641539518842936737816) (lf 8560172046994641551398) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 7084369475098456277038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485231) (lf 1130517865612050452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48929945329673) (lf 783709902542848024) (lf 8560036925811680657422) (lf 48929945329673)) (node (lf 1548459) (lf 8265105198911463276568) (lf 8707836081472738623544) (lf 1548459)) (node (lf 14564368537) (lf 864791189248278582) (lf 14564368537) (lf 14564368537)) (node (lf 16443416757) (lf 1130531060959739942) (lf 16443416757) (lf 16443416757))) (node (node (lf 1368103) (lf 810737553727979550) (lf 8560117993903508357140) (lf 1368103)) (node (lf 11953940565911115702338) (lf 112163071557696) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15101272273) (lf 9372026965513663807564) (lf 15101272273) (lf 15101272273)) (node (lf 115457101795695841518534718) (lf 1130531063107223622) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1062968269717995608) (lf 1204357)) (node (lf 7046897703) (lf 1080958479508570156) (lf 8560027923010472411158) (lf 7046897703)) (node (lf 14430036103) (lf 17046683726) (lf 14430036103) (lf 14430036103)) (node (lf 1990887) (lf 9371954913417183887446) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3277113) (lf 7231952413996934955016) (lf 9597722763)) (node (lf 1071961176664260750) (lf 131954482479182) (lf 7305793448880598712356) (lf 1071961176664260750)) (node (lf 52232104501263) (lf 9298239963929923944478) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023324234301610) (lf 1130531059214909452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810731505810817156) (lf 3195235) (lf 8560117989505461846028) (lf 810731505810817156)) (node (lf 105015777091735) (lf 6715398552731947221016) (lf 1062950674377408560) (lf 105015777091735)) (node (lf 65426915254343) (lf 1008901980485697582) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695761) (lf 972859991139221526) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119309428007061) (lf 10603749406) (lf 9076680867865308987406) (lf 119309428007061)) (node (lf 8389107757) (lf 138549069316126) (lf 7969930297422576746566) (lf 8389107757)) (node (lf 1728667) (lf 9371909859828724056118) (lf 1728667) (lf 1728667)) (node (lf 16577781975) (lf 127553751547952) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 1130534364192292972) (lf 2483101701)) (node (lf 11745468587) (lf 878307492533633076) (lf 1062931982679670806) (lf 11745468587)) (node (lf 15638143173) (lf 6420241643651337650206) (lf 15638143173) (lf 15638143173)) (node (lf 7852564549) (lf 738675560167014408) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758734477) (lf 3260741) (lf 9076734907762302648328) (lf 13758734477)) (node (lf 12148170899) (lf 1080987068958376032) (lf 8707800041680603316260) (lf 12148170899)) (node (lf 15101206733) (lf 7084369473998944649260) (lf 15101206733) (lf 15101206733)) (node (lf 132507057823949) (lf 828747553117241358) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 84023517546404981246148614) (lf 3309935) (lf 9076861010750892507148) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 7084369463003828371480) (lf 1107994367903711280) (lf 31339772813337)) (node (lf 135804116066455) (lf 8855256909476329340980) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124990160) (lf 891802896575283236) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12819095703) (lf 13691543628) (lf 7231799298206673846292) (lf 12819095703)) (node (lf 4228243487) (lf 105564793733166) (lf 9076843033735778336848) (lf 4228243487)) (node (lf 16980353229) (lf 1135012667535769664) (lf 16980353229) (lf 16980353229)) (node (lf 16577667257) (lf 972878684984377400) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 13221798021) (lf 3408159) (lf 6789068426640514777096) (lf 13221798021)) (node (lf 95119232770189) (lf 918839888039215168) (lf 8707800033984021921814) (lf 95119232770189)) (node (lf 13758980235) (lf 9371756724247253647390) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 1044920334828765192) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745353871) (lf 3211601) (lf 7674512144379207122956) (lf 11745353871)) (node (lf 99517816152213) (lf 100065759117336) (lf 936839987327270950) (lf 99517816152213)) (node (lf 16309215443) (lf 963864884029276204) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574827) (lf 1130538755930636302) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7896026205551489900690) (lf 3416479) (lf 6789140487533087719438) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 8855355973274968883224) (lf 8707746009480191049784) (lf 864792845495992472)) (node (lf 123709622509781) (lf 1080962874132250676) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724936101522781798452) (lf 137999849750566) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1466531) (lf 16107462768) (lf 828743699055116308) (lf 1466531)) (node (lf 12953575609) (lf 131953475846196) (lf 12953575609) (lf 12953575609)) (node (lf 17114587351) (lf 1135019264605536332) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 1044942876092203076) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134610055) (lf 3506479) (lf 7969732104954111623176) (lf 10134610055)) (node (lf 61026184060943) (lf 112161125417036) (lf 891802890870849572) (lf 61026184060943)) (node (lf 130306155323589) (lf 7896125284738862252062) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 1130493675819008012) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3277145) (lf 747674507178983436) (lf 10134659219)) (node (lf 1499191) (lf 7895918115857467949080) (lf 9076680881059448520742) (lf 1499191)) (node (lf 117112149942421) (lf 9297978763947629002798) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317913796782) (lf 1062934734143586324) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10330573028832560988180) (lf 864780748853870616) (lf 891790796242944014) (lf 10330573028832560988180)) (node (lf 1564843) (lf 9298167903037351002136) (lf 8781695115361749106744) (lf 1564843)) (node (lf 761931) (lf 8855301946572114755638) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 1130534359494672422) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059360903) (lf 1008895937332641822) (lf 7674728321559367811092) (lf 100617059360903)) (node (lf 14295867589) (lf 123158187999296) (lf 14295867589) (lf 14295867589)) (node (lf 942181) (lf 1144030862041055310) (lf 942181) (lf 942181)) (node (lf 1148555359906676926) (lf 1130534361642156102) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1130534362850115672) (lf 1204359)) (node (lf 7046832165) (lf 1144008874291871788) (lf 6789149499130388987926) (lf 7046832165)) (node (lf 14564253893) (lf 138552693194836) (lf 14564253893) (lf 14564253893)) (node (lf 1925315) (lf 9298240000213807661152) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3473723) (lf 8560117987306438590472) (lf 1155085)) (node (lf 62125695688749) (lf 963886881576763476) (lf 8781532974780047196196) (lf 62125695688749)) (node (lf 100949364644900102929465358) (lf 7527055302971760164908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 1130534357749841932) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954862087250813060) (lf 3211625) (lf 8560172032700990390284) (lf 954862087250813060)) (node (lf 100617327796375) (lf 7822203197156533583896) (lf 891820483057057840) (lf 100617327796375)) (node (lf 47834326425623) (lf 8855392014166615818286) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129722499121) (lf 1062934734277804054) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269787) (lf 11677319203) (lf 7969930266636251168782) (lf 1269787)) (node (lf 12685058221) (lf 100067101294636) (lf 9076734941847163109446) (lf 12685058221)) (node (lf 1810525) (lf 9372080996614564446262) (lf 1810525) (lf 1810525)) (node (lf 140204310421687) (lf 130852286480432) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 1130538762238869612) (lf 4630618117)) (node (lf 15772016811) (lf 1135006073083625524) (lf 7674674279463350894614) (lf 15772016811)) (node (lf 14564335753) (lf 9297933719155262193694) (lf 14564335753) (lf 14564335753)) (node (lf 16443580645) (lf 85221278351368) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794827) (lf 3211591) (lf 5534662810227242549260) (lf 43432789794827)) (node (lf 16308920467) (lf 1144037463741677664) (lf 8560262117887677497380) (lf 16308920467)) (node (lf 15101206733) (lf 864785691690139692) (lf 15101206733) (lf 15101206733)) (node (lf 132507057627309) (lf 891797947900542990) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615582834823) (lf 3309941) (lf 7231790287708884205582) (lf 100615582834823)) (node (lf 4362543157) (lf 9297978751853001097240) (lf 1071971067906097200) (lf 4362543157)) (node (lf 9076770979996205891734) (lf 864790089736650804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 972867689868099620) (lf 7986913395) (lf 7986913395))) (node (node (lf 1581215) (lf 639043) (lf 738671705970737172) (lf 1581215)) (node (lf 12953575599) (lf 117659421818926) (lf 8781695132953935151192) (lf 12953575599)) (node (lf 6510338127) (lf 9298113881832055013440) (lf 6510338127) (lf 6510338127)) (node (lf 15638143161) (lf 1062950677531951160) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 6051207670890045292552) (lf 1543577607)) (node (lf 130303739076749) (lf 954868679756505152) (lf 9076843001849941131286) (lf 130303739076749)) (node (lf 44535388921925) (lf 8855256897381701435422) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798663) (lf 1071941932593037320) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722761) (lf 3375445) (lf 7674521151578461880332) (lf 9597722761)) (node (lf 101716973625493) (lf 116558433779736) (lf 1107976775717486630) (lf 101716973625493)) (node (lf 1744981) (lf 8855401020266358947884) (lf 1744981) (lf 1744981)) (node (lf 69826438094895) (lf 85222083657748) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 3441023) (lf 7969732108252646506510) (lf 1253401)) (node (lf 516139) (lf 1008889885857792024) (lf 9076689898154307928120) (lf 516139)) (node (lf 15101272279) (lf 9371900851529957670964) (lf 15101272279) (lf 15101272279)) (node (lf 16443662517) (lf 1130511269750145062) (lf 16443662517) (lf 16443662517))) (node (node (lf 99517413499013) (lf 16912449603) (lf 972858889278455828) (lf 99517413499013)) (node (lf 581699) (lf 112162400469046) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 9298113888429124780108) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 1071964473856475204) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3309873) (lf 747672308155727880) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 963882476215304259) (lf 1062939679261065252) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 963857187447881758) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145191) (lf 137998104920076) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 3391835) (lf 7969741114352389636108) (lf 14161207443)) (node (lf 65424767508503) (lf 9371657641756916432920) (lf 7969930279830390702118) (lf 65424767508503)) (node (lf 134704738771093) (lf 7896071250339426730030) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 1130537656821645332) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 83568118751256) (lf 1062927584633159694) (lf 84122774184073)) (node (lf 1466523) (lf 9372080980121890029592) (lf 8560181070686570725444) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 8855355989767643299894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 1130538757541249062) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1035927981531652258) (lf 1144021518340046878) (lf 8707800032884510294036) (lf 1035927981531652258)) (node (lf 14295801989) (lf 13690847308) (lf 14295801989) (lf 14295801989)) (node (lf 843843) (lf 1135030259721961550) (lf 843843) (lf 843843)) (node (lf 8523849793) (lf 1130522267685158992) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 286725) (lf 8389533761) (lf 1071971070926241872) (lf 286725)) (node (lf 3825524773) (lf 918828887084204067) (lf 6125057705276382412822) (lf 3825524773)) (node (lf 47834057990151) (lf 138552156323916) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 8855401042256591503444) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1188963496369373188) (lf 3522869) (lf 8560036922513145774088) (lf 1188963496369373188)) (node (lf 131403384971407) (lf 1135019267223158860) (lf 7305739405685070168100) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 8265096195010743402526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908965) (lf 891797947766325260) (lf 1908965) (lf 1908965))) (node (node (lf 29138736029701) (lf 3375457) (lf 936825693676109836) (lf 29138736029701)) (node (lf 93696104730989123407855638) (lf 7527046284777389129752) (lf 8781623047872106397734) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 918829986730311726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211049) (lf 828747553654112278) (lf 7584211049) (lf 7584211049))) (node (node (lf 101715094462601) (lf 963853888912908312) (lf 8560117990604973473806) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 105563719991326) (lf 8707800059272789360708) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1080963973643878454) (lf 1810587) (lf 1810587)) (node (lf 113039213249465437307715638) (lf 108862053597232) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1071984265065775208) (lf 1597579)) (node (lf 7046897713) (lf 107214061289518) (lf 8781397859094644441110) (lf 7046897713)) (node (lf 14027382921) (lf 139652339056726) (lf 14027382921) (lf 14027382921)) (node (lf 1876069) (lf 698134917183275016) (lf 1876069) (lf 1876069))) (node (node (lf 1207006484530044938) (lf 3440961) (lf 8560172030501967134728) (lf 1207006484530044938)) (node (lf 7583703085) (lf 1144030866671910996) (lf 8560181053094384680996) (lf 7583703085)) (node (lf 62128917192783) (lf 7084360466799689891884) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091627) (lf 1130485979371716622) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 47830836387863) (lf 3178861) (lf 8560226075896518934540) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 9371729699350954491928) (lf 1071964470836232240) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 9371954891426951331886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 747687708499165220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 13087703092) (lf 8560262105793049591822) (lf 1302559)) (node (lf 4362592311) (lf 117659287601196) (lf 8560262142076933308496) (lf 4362592311)) (node (lf 8389369941) (lf 8855355995265201438784) (lf 8389369941) (lf 8389369941)) (node (lf 135805189939383) (lf 138005219033136) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074084997) (lf 3162391) (lf 630578717843881992) (lf 11074084997)) (node (lf 59926672416805) (lf 1008906383028650038) (lf 9076626829067826954262) (lf 59926672416805)) (node (lf 1044949476048404616) (lf 9297942726354516951070) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906676901) (lf 1130511267736879112) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593105863866925062) (lf 3375437) (lf 7969633027961332547596) (lf 9961593105863866925062)) (node (lf 93089501971846011145191444) (lf 1144046259834699888) (lf 9003056033251550101540) (lf 93089501971846011145191444)) (node (lf 16175079633) (lf 9371810775139363586092) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167116) (lf 1044920335231418382) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782145171) (lf 3309943) (lf 675618012652552206) (lf 118209782145171)) (node (lf 106115288719541) (lf 8265006119719660945432) (lf 1108004263508508720) (lf 106115288719541)) (node (lf 48934106603545) (lf 9371810779537410097204) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007157) (lf 1071946881670430756) (lf 2007157) (lf 2007157))) (node (node (lf 1843393) (lf 14362632278) (lf 7969732111551181389844) (lf 1843393)) (node (lf 17114325175) (lf 100067638165556) (lf 9076870070726705397868) (lf 17114325175)) (node (lf 6376054815) (lf 8855446067257749012544) (lf 6376054815) (lf 6376054815)) (node (lf 135255501242552) (lf 1107986673805738040) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 7969669054559328321544) (lf 4764852231)) (node (lf 1062952877763674252) (lf 1008913531800387648) (lf 7305658340891777351716) (lf 1062952877763674252)) (node (lf 59928820162573) (lf 7822284265248361283614) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 1130538755527983112) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155209) (lf 3359063) (lf 7305649320498383061004) (lf 1155209)) (node (lf 134702322458773) (lf 139648178307096) (lf 7305793449980110340134) (lf 134702322458773)) (node (lf 64327135043605) (lf 9371954890327439704108) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735783) (lf 891797948303196180) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48929945346057) (lf 10939990040) (lf 747675606690611214) (lf 48929945346057)) (node (lf 94905178124558540946620442) (lf 8265096191712208519192) (lf 9002947957855609290808) (lf 94905178124558540946620442)) (node (lf 15101272277) (lf 9372026952319524274228) (lf 15101272277) (lf 15101272277)) (node (lf 16980549813) (lf 972868789379727398) (lf 16980549813) (lf 16980549813))) (node (node (lf 1026915284114751620) (lf 17047249022) (lf 7305739396888977145876) (lf 1026915284114751620)) (node (lf 1663171) (lf 131953610063926) (lf 1663171) (lf 1663171)) (node (lf 15101321425) (lf 8855446073854818779212) (lf 15101321425) (lf 15101321425)) (node (lf 9335178535360133824700) (lf 1130517868967493702) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1729450434148171840) (lf 1130538760359821392) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 107213927071788) (lf 7305649325995941199894) (lf 3288653833)) (node (lf 12027736550504384708614) (lf 15033172046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876163) (lf 9372026969911710318676) (lf 1876163) (lf 1876163))) (node (node (lf 1253513) (lf 3473719) (lf 972852292208689160) (lf 1253513)) (node (lf 855780147877691534) (lf 116561319460942) (lf 8707691955289546227748) (lf 855780147877691534)) (node (lf 44535523106831) (lf 8855401012569777553438) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133265261412394) (lf 972862741059141644) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117110136283283) (lf 3514795) (lf 1107962482066325516) (lf 117110136283283)) (node (lf 101717107957927) (lf 8855211858086892765208) (lf 936849882931986480) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 9298077843139431333934) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584210993) (lf 891797948437413910) (lf 7584210993) (lf 7584210993))) (node (node (lf 14563877013) (lf 1143997876692082712) (lf 8560172033800502018062) (lf 14563877013)) (node (lf 8389140541) (lf 117658348077086) (lf 8707908145663846449220) (lf 8389140541)) (node (lf 1826971) (lf 8265105215404137693238) (lf 1826971) (lf 1826971)) (node (lf 17114783975) (lf 118757658394672) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3260681) (lf 1108013062084804712) (lf 1089541)) (node (lf 3154485291) (lf 819754099167117364) (lf 936831191234248726) (lf 3154485291)) (node (lf 14564335813) (lf 138554572243056) (lf 14564335813) (lf 14564335813)) (node (lf 7047258149) (lf 698139315229851656) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3178821) (lf 7969930263337716285448) (lf 112711552835723)) (node (lf 1466419) (lf 1135024766928781398) (lf 9076689887159191650340) (lf 1466419)) (node (lf 12396716473473078771788) (lf 8855247897879028072492) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104127639725) (lf 1130494775464869902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650327047) (lf 3162479) (lf 9076734909961325903884) (lf 30238650327047)) (node (lf 1515577) (lf 8855247886883911794712) (lf 1044943972181000240) (lf 1515577)) (node (lf 135804250415255) (lf 7084369478396991160372) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587536) (lf 828752501791981604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777399822) (lf 12886237248) (lf 6051207677487115059220) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 139649520484396) (lf 8707908152260916215888) (lf 4228309039)) (node (lf 16980386013) (lf 963875879145553984) (lf 16980386013) (lf 16980386013)) (node (lf 16577896633) (lf 1130512370469748792) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 5534689829625983565832) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 1135014320695902262) (lf 8560181045397803286550) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 8264952079822667284510) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1130517864806744072) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3457359) (lf 6124985642184786214924) (lf 11745222795)) (node (lf 101716973740197) (lf 94568200896536) (lf 828753594659766310) (lf 101716973740197)) (node (lf 14430150867) (lf 8265060173910305767468) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 1071941932995690510) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145159) (lf 3219847) (lf 8781325797102559870990) (lf 118209782145159)) (node (lf 12953526453) (lf 918817892102406168) (lf 7305793459875714990136) (lf 12953526453)) (node (lf 1549287205854937112) (lf 9371864822732938641460) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 68727329300533) (lf 1130538757407031332) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351843) (lf 15033720928) (lf 7231871355800711905300) (lf 1351843)) (node (lf 1581121) (lf 116560312827956) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 9372026958916594040896) (lf 15101321431) (lf 15101321431)) (node (lf 1007723) (lf 936856485035114564) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 6789140484234552836104) (lf 10134560903)) (node (lf 26941189349391) (lf 1135014321366990912) (lf 8781397866791225835556) (lf 26941189349391)) (node (lf 130305886871749) (lf 9298023791147809767454) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 1130484879725854732) (lf 16040911015) (lf 16040911015))) (node (node (lf 114358739894408) (lf 3539287) (lf 8781388846397831544844) (lf 114358739894408)) (node (lf 9002839869819446395028) (lf 6715326495137909162008) (lf 8707745999584586399782) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 819750794927980590) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203773452463) (lf 1130522263658627092) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48932092846101) (lf 810737553325326360) (lf 8781397854696597929998) (lf 48932092846101)) (node (lf 1548443) (lf 8855401009271242670104) (lf 8781623057767711047736) (lf 1548443)) (node (lf 1843417) (lf 7822284278442500816950) (lf 1843417) (lf 1843417)) (node (lf 139104664461493) (lf 1062940781927301158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691372583) (lf 878300893987373086) (lf 8707691946493453205524) (lf 3691372583)) (node (lf 11953868503918561476612) (lf 12885540928) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013431976714764496) (lf 9372081008709192351820) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678942) (lf 1062958374113345606) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1062968267570511960) (lf 1335429)) (node (lf 7046750217) (lf 1080971124496269356) (lf 8781388851895389683734) (lf 7046750217)) (node (lf 15503777927) (lf 117661971955796) (lf 15503777927) (lf 15503777927)) (node (lf 1892547) (lf 9298239994716249522262) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3359035) (lf 7305739390291907379208) (lf 11476770955)) (node (lf 1071961176664227982) (lf 138551552344142) (lf 7674728330355460833316) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 9372026940224896368670) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 1062934733606715404) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 3309923) (lf 8707691942095406694412) (lf 954846693886673028)) (node (lf 101717107859607) (lf 7084333434206809341976) (lf 1071957873766367280) (lf 101717107859607)) (node (lf 48934106488855) (lf 1080959575597367342) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695729) (lf 1130522263792844822) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12416393353) (lf 13087522846) (lf 7674737325460087685134) (lf 12416393353)) (node (lf 12953559221) (lf 139648580960286) (lf 8560226107782356140102) (lf 12953559221)) (node (lf 2056395) (lf 9371954895824997842998) (lf 2056395) (lf 2056395)) (node (lf 16577781943) (lf 138004279394352) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 1099008061853302892) (lf 4630585349)) (node (lf 11611234443) (lf 963877534721294388) (lf 1071939182068629526) (lf 11611234443)) (node (lf 14564237449) (lf 7084324430306089467934) (lf 14564237449) (lf 14564237449)) (node (lf 7852564517) (lf 1130493675550572552) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3293509) (lf 8560262102494514708488) (lf 112711552835717)) (node (lf 16308936883) (lf 1135030262339436640) (lf 8781587017975575740452) (lf 16308936883)) (node (lf 16174948557) (lf 7896026213243641315372) (lf 16174948557) (lf 16174948557)) (node (lf 132507057823917) (lf 1130504671069667342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517546408279781031942) (lf 3482023) (lf 6051198666989325418510) (lf 84023517546408279781031942)) (node (lf 4362543159) (lf 7527091320773662916632) (lf 972891874627551280) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 9297978767246163886132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507124957392) (lf 1130512369127571492) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14966579351) (lf 13690830915) (lf 7674521155976508391444) (lf 14966579351)) (node (lf 8523341871) (lf 112161863598126) (lf 8781713142954398154832) (lf 8523341871)) (node (lf 1135030266232471756) (lf 1144019866924728384) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16443580633) (lf 1130522266074546232) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 7231862348606289805445) (lf 3440927) (lf 7674512142180183867400) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 918839882200670272) (lf 8781587010278994346006) (lf 130303739125925)) (node (lf 15772246155) (lf 7084369466302363254814) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 1130531058946473992) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 3244369) (lf 6051207673089068548108) (lf 96217938911371)) (node (lf 134702322573461) (lf 105563317338136) (lf 972868784883105830) (lf 134702322573461)) (node (lf 14430134419) (lf 1144008871808450604) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574799) (lf 738675560972320788) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7896026202252887867526) (lf 3441021) (lf 7231862345302922264590) (lf 7896026202252887867526)) (node (lf 499763) (lf 9298077831044803428376) (lf 8781532985775163473976) (lf 499763)) (node (lf 14564384981) (lf 1135006070466002996) (lf 14564384981) (lf 14564384981)) (node (lf 13724904574675183108148) (lf 828753601303609382) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1351717) (lf 16107044931) (lf 882786895388868628) (lf 1351717)) (node (lf 12953559225) (lf 138550545711156) (lf 12953559225) (lf 12953559225)) (node (lf 14967038111) (lf 1144026463994495052) (lf 14967038111) (lf 14967038111)) (node (lf 2056427) (lf 1130531062973005892) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208351879) (lf 3522863) (lf 8560027915313891016712) (lf 11208351879)) (node (lf 25841409253391) (lf 112163272900684) (lf 936838887815643172) (lf 25841409253391)) (node (lf 114912724033677) (lf 8855355976573503766558) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 747682759690207244) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3293529) (lf 6789149493632830849036) (lf 12013707411)) (node (lf 31339772796967) (lf 8264852997332330070040) (lf 7674737338654227218470) (lf 31339772796967)) (node (lf 134704470319253) (lf 9371765740242601426990) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144046262788374702) (lf 1130533258775068692) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10330573028832560988168) (lf 864774695835664408) (lf 936826793187737614) (lf 10330573028832560988168)) (node (lf 1564827) (lf 9371954879332323426328) (lf 9076861034940148318264) (lf 1564827)) (node (lf 1007711) (lf 9298023804341949300790) (lf 1007711) (lf 1007711)) (node (lf 2023543) (lf 1098969578946330662) (lf 2023543) (lf 2023543))) (node (node (lf 127005875364007) (lf 1080953531370700830) (lf 7674737328758622568468) (lf 127005875364007)) (node (lf 15369609413) (lf 131954281152576) (lf 15369609413) (lf 15369609413)) (node (lf 827459) (lf 1080981565829988430) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 1098987171132375110) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1130537661385048152) (lf 1335431)) (node (lf 3825508361) (lf 810743601377476654) (lf 7231871356900223533078) (lf 3825508361)) (node (lf 15637995717) (lf 139652204838996) (lf 15637995717) (lf 15637995717)) (node (lf 1925283) (lf 9372026976508780085344) (lf 1925283) (lf 1925283))) (node (node (lf 42334217674757) (lf 3506491) (lf 8707691939896383438856) (lf 42334217674757)) (node (lf 4362477615) (lf 1008922877850550356) (lf 9002893903664964468772) (lf 4362477615)) (node (lf 100949364644899552838074382) (lf 783720898397323308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 1098963530625744908) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 3228009) (lf 8781532961585907662860) (lf 1237015)) (node (lf 135801968418967) (lf 7895990173451506008088) (lf 936856480001851440) (lf 135801968418967)) (node (lf 65426781003799) (lf 9298113871936450363438) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584161873) (lf 1071941933532561430) (lf 7584161873) (lf 7584161873))) (node (node (lf 253979) (lf 11678277678) (lf 8560226076996030562318) (lf 253979)) (node (lf 16980091061) (lf 105564659515436) (lf 8560262136579375169606) (lf 16980091061)) (node (lf 6510321749) (lf 918839882334961728) (lf 6510321749) (lf 6510321749)) (node (lf 135805995245751) (lf 138004682096688) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630683653) (lf 3260687) (lf 1099009161364930670) (lf 4630683653)) (node (lf 1417261) (lf 1135014320561684532) (lf 7969822184643240591382) (lf 1417261)) (node (lf 15638077577) (lf 7084333437505344225310) (lf 15638077577) (lf 15638077577)) (node (lf 15638241477) (lf 137997836484616) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794823) (lf 3227975) (lf 6051171644292049518604) (lf 43432789794823)) (node (lf 8929043885775664726162) (lf 1135039058432458864) (lf 8781623046772594769956) (lf 8929043885775664726162)) (node (lf 16174948557) (lf 7822284272944942678060) (lf 16174948557) (lf 16174948557)) (node (lf 139104127590605) (lf 1130512367651176462) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118207768879239) (lf 3162487) (lf 7674512145478718750734) (lf 118207768879239)) (node (lf 35737953542169) (lf 7527136356769936703512) (lf 1098992666072973360) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 7896071253637961613364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896691) (lf 1044925283906158628) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843359) (lf 1597518) (lf 6789140490831622602772) (lf 1843359)) (node (lf 12953575583) (lf 123156980039726) (lf 9076843038133824847960) (lf 12953575583)) (node (lf 8523620447) (lf 8265105220901695832128) (lf 8523620447) (lf 8523620447)) (node (lf 135256306680024) (lf 1130533261190987832) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 675614714117668872) (lf 2617319431)) (node (lf 130304812884109) (lf 954870336271843392) (lf 9076861016248450646038) (lf 130304812884109)) (node (lf 59928820162629) (lf 9297978755151535980574) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 1130534357481406472) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171597) (lf 3391829) (lf 6125057699778824273932) (lf 1171597)) (node (lf 134702591025317) (lf 117657945423896) (lf 7231952430489609371686) (lf 134702591025317)) (node (lf 64327135158293) (lf 9298122878036193493036) (lf 64327135158293) (lf 64327135158293)) (node (lf 110621361578709332567834670) (lf 137998641790996) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13745439023113) (lf 3506559) (lf 8560027918612425900046) (lf 13745439023113)) (node (lf 516123) (lf 1080947480969461784) (lf 7969930289725995352120) (lf 516123)) (node (lf 1777879) (lf 9298122882434240004148) (lf 1777879) (lf 1777879)) (node (lf 139104664576213) (lf 891803996086911014) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229502117) (lf 16913031292) (lf 1044916484390125588) (lf 125906229502117)) (node (lf 614467) (lf 12214452278) (lf 614467) (lf 614467)) (node (lf 6510338137) (lf 9371900864724097204300) (lf 6510338137) (lf 6510338137)) (node (lf 1139548161054703836) (lf 1130534361507938372) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 6789149491433807593480) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 1008918479804039244) (lf 1071946878650023972) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 1080950779504345118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 828747552983023628) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 8560036924712169029644) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 6420241640352802766872) (lf 8560226090190170095654) (lf 65424633258023)) (node (lf 121510330671253) (lf 8265006131814288850990) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 1130538756333289492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462613) (lf 954852741401444376) (lf 1071934784022118414) (lf 101715094462613)) (node (lf 2056371) (lf 94568603549726) (lf 9002902928456405270596) (lf 2056371)) (node (lf 1827037) (lf 9298077847537477845046) (lf 1827037) (lf 1827037)) (node (lf 13798732086116386390102) (lf 101165472088112) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1035923583015338118) (lf 783720904101576748) (lf 9076734914359372414996) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 843811) (lf 1144037459110920270) (lf 843811) (lf 843811)) (node (lf 8523751521) (lf 1044949473161969744) (lf 8523751521) (lf 8523751521)))))) (node (node (node (node (node (lf 90119) (lf 8389402689) (lf 1130534362313244752) (lf 90119)) (node (lf 2617548809) (lf 918828892922937388) (lf 738672805482364950) (lf 2617548809)) (node (lf 12027736550504854511682) (lf 139651667968076) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892581) (lf 9298122900026426048596) (lf 1892581) (lf 1892581))) (node (node (lf 1122439) (lf 3359031) (lf 828737101985349640) (lf 1122439)) (node (lf 131404458746023) (lf 1135019269370642508) (lf 7674674287159932289060) (lf 131404458746023)) (node (lf 8707854109071898083468) (lf 8855392005370522796062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974505) (lf 1130512367516958732) (lf 1974505) (lf 1974505))) (node (node (lf 46732801155093) (lf 3408225) (lf 972854491231944716) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 774702704026288152) (lf 9076843010646034153510) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 7822338317239982850094) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 1130504671606538262) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280507017) (lf 1080971123154092056) (lf 7305793436785970806798) (lf 119307280507017)) (node (lf 1548349) (lf 112160789856286) (lf 8781587035567761784900) (lf 1548349)) (node (lf 1827027) (lf 1135007169977630774) (lf 1827027) (lf 1827027)) (node (lf 17114783987) (lf 138001997414448) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335443) (lf 3178761) (lf 1130534363923857512) (lf 1335443)) (node (lf 7046832137) (lf 954858784151855150) (lf 828744798566744086) (lf 7046832137)) (node (lf 15638143175) (lf 131956428636256) (lf 15638143175) (lf 15638143175)) (node (lf 7315726437) (lf 1130480481410842632) (lf 7315726437) (lf 7315726437))) (node (node (lf 1207006484530044932) (lf 3506497) (lf 7674737322161552801800) (lf 1207006484530044932)) (node (lf 62126769446957) (lf 1008923975214694486) (lf 8707755005684329529380) (lf 62126769446957)) (node (lf 62128917192781) (lf 7822230229749414133804) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873101) (lf 738675560569667598) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832447000599) (lf 3195245) (lf 8707800028486463782924) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7084360455804573614104) (lf 1107993268392067120) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 9298239972726016966702) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192107217) (lf 1130494776941264932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551816850382935736334) (lf 12215148598) (lf 8781623034677966864398) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 123156845821996) (lf 8707836094666878156880) (lf 4362592303)) (node (lf 8389369933) (lf 9298077853035035983936) (lf 8389369933) (lf 8389369933)) (node (lf 9372058511608756486326) (lf 882806692436803640) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221568645) (lf 3227927) (lf 6051171642093026263048) (lf 13221568645)) (node (lf 59926672416781) (lf 1080963973643681827) (lf 7305793441184017317910) (lf 59926672416781)) (node (lf 1044953874094915720) (lf 9371729702649489375262) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16443547845) (lf 891797947497889800) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105864873598986) (lf 3391821) (lf 8559928838321111941132) (lf 9961593105864873598986)) (node (lf 93091568025198314593337380) (lf 1144052854756982908) (lf 9076843009546522525732) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 918828887218683948) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 1130531059349127182) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615985488007) (lf 3342711) (lf 6789077437138304417806) (lf 100615985488007)) (node (lf 12416639157) (lf 8855301930079440338968) (lf 1062977062656868400) (lf 12416639157)) (node (lf 53332287348761) (lf 8265060178308352278580) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329415253) (lf 1130534359360454692) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 123158188507288) (lf 14362001475) (lf 9076536755975767752724) (lf 123158188507288)) (node (lf 12819226783) (lf 105565196386356) (lf 9076897092324469669996) (lf 12819226783)) (node (lf 8523604047) (lf 9298167925027583557696) (lf 8523604047) (lf 8523604047)) (node (lf 134155989614776) (lf 1130538758749208632) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 9076473698983914684424) (lf 4764917767)) (node (lf 1062952877763625100) (lf 1080969474624847936) (lf 7674593222366639472676) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 7896071241543333707806) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 698136016963354636) (lf 15638257831) (lf 15638257831))) (node (node (lf 14026907785) (lf 3408215) (lf 7674584201973245181964) (lf 14026907785)) (node (lf 6936804533563976614036) (lf 6346391613663047041048) (lf 7674728331454972461094) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 9372080991117006307372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058031) (lf 1130512368053829652) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48932092846103) (lf 10201096216) (lf 7305658328797149446158) (lf 48932092846103)) (node (lf 1564861) (lf 9298113859841822457880) (lf 9076734934150581715000) (lf 1564861)) (node (lf 123709622493337) (lf 9372080995515052818484) (lf 123709622493337) (lf 123709622493337)) (node (lf 16443547861) (lf 1130522264866586662) (lf 16443547861) (lf 16443547861))) (node (node (lf 1026919682161262724) (lf 774708756708950046) (lf 7674674278363839266836) (lf 1026919682161262724)) (node (lf 1728707) (lf 138550679928886) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 9298167931624653324364) (lf 15101305049) (lf 15101305049)) (node (lf 2089087) (lf 1130522267014070342) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1044953871208480856) (lf 1106053)) (node (lf 7046832167) (lf 963877534184423468) (lf 7674584207470803320854) (lf 7046832167)) (node (lf 98531217821735768159698950) (lf 16107044942) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 9372081013107238862932) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3506487) (lf 1044909887320358920) (lf 1138699)) (node (lf 1071961176664260774) (lf 117660831105102) (lf 8781478931584518651940) (lf 1071961176664260774)) (node (lf 61028331806735) (lf 9298122870339612098590) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 1130522263121756172) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3539297) (lf 7231952416195958210572) (lf 117110136316053)) (node (lf 101717107957911) (lf 9297933715856727310360) (lf 972878680487821360) (lf 101717107957911)) (node (lf 1761367) (lf 954858784151945262) (lf 1761367) (lf 1761367)) (node (lf 62129856716849) (lf 1130512368188047382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715094446217) (lf 1144021517937393688) (lf 8707745986390446866446) (lf 101715094446217)) (node (lf 4094074925) (lf 123155906297886) (lf 8781695121958818873412) (lf 4094074925)) (node (lf 1728715) (lf 8855401025763917086774) (lf 1728715) (lf 1728715)) (node (lf 17114783959) (lf 118755510911024) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 872488965) (lf 3326217) (lf 1130538761970434152) (lf 872488965)) (node (lf 3020251147) (lf 878301994975412276) (lf 972859988790083606) (lf 3020251147)) (node (lf 15638077637) (lf 139654083887216) (lf 15638077637) (lf 15638077637)) (node (lf 7852630117) (lf 1130484879457419272) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988677) (lf 3195205) (lf 8560226073697495678984) (lf 11610988677)) (node (lf 3691421747) (lf 1144031966183538774) (lf 7969930278730879074340) (lf 3691421747)) (node (lf 1513271053890756686) (lf 9297969755648862617644) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 130307900154029) (lf 85221681004558) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 3244399) (lf 8707908114877520871436) (lf 47832447049751)) (node (lf 35737953558581) (lf 9297969744653746339864) (lf 1062958370958917680) (lf 35737953558581)) (node (lf 118211661586583) (lf 7896026217641687826484) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990184) (lf 882795697320525860) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 86441664369572064459407374) (lf 12885450816) (lf 675621311187435540) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 98967723868206) (lf 8781695128555888640080) (lf 4228309023)) (node (lf 14832804045) (lf 1008911876090347584) (lf 14832804045) (lf 14832804045)) (node (lf 16577798361) (lf 936849887965347896) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 6051198663690790535176) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 1144014371850010678) (lf 7969930271034297679894) (lf 90673421184014633310388236)) (node (lf 5302231115) (lf 8855247890182446678046) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 972862740790706184) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3539279) (lf 666609713886167052) (lf 10671480967)) (node (lf 101716973740181) (lf 95667712540696) (lf 882796790993518630) (lf 101716973740181)) (node (lf 16309199059) (lf 8855355984270085161004) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007367613317292) (lf 1130534357884059662) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6715326495144419672198) (lf 3375485) (lf 6125057700878335901710) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 7822338305145354944536) (lf 7674728341350577111096) (lf 12416622745)) (node (lf 1549291054346977304) (lf 963869282075787316) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68727329169461) (lf 91262686642203) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368227) (lf 15033172035) (lf 7674593213570546450452) (lf 1368227)) (node (lf 4362543153) (lf 117659824472116) (lf 4362543153) (lf 4362543153)) (node (lf 17114603743) (lf 9372081002112122585152) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 1130517868833275972) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 7305649318299359805448) (lf 11208302727)) (node (lf 26941189316623) (lf 1144019869408149568) (lf 828752495148138532) (lf 26941189316623)) (node (lf 112713566560397) (lf 9371810767442782191646) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 698140415009931276) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 3178841) (lf 9002749775282748817420) (lf 1204243)) (node (lf 9002857884217955877012) (lf 7084261376612771282968) (lf 8781532975879558823974) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 7896026214343152943150) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144046262788374758) (lf 1044920335634071572) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 48932092846089) (lf 819744752580083736) (lf 828740400520232974) (lf 48932092846089)) (node (lf 2056381) (lf 9298122867041077215256) (lf 9076770962947600744504) (lf 2056381)) (node (lf 1777817) (lf 7896071254737473241142) (lf 1777817) (lf 1777817)) (node (lf 139104664330421) (lf 1130533259983028262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691307015) (lf 878307491057238046) (lf 8781478922788425629716) (lf 3691307015)) (node (lf 11953940561512599404548) (lf 116561118134336) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 843877) (lf 963886874261880910) (lf 843877) (lf 843877)) (node (lf 1148555360443678910) (lf 1130533262130511942) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1130533263338471512) (lf 1597573)) (node (lf 3825606693) (lf 1135001675037114412) (lf 9076536757075279380502) (lf 3825606693)) (node (lf 1035945575395639430) (lf 123159530176596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 9372026971011221946454) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3391803) (lf 7674674271766769500168) (lf 13624254603)) (node (lf 3288719405) (lf 139646433083459) (lf 7969876235535350530084) (lf 3288719405)) (node (lf 100949364644900102929465414) (lf 9372080983420424912926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 1130533258238197772) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087250813074) (lf 3342691) (lf 7305793435686459179020) (lf 954862087250813074)) (node (lf 135802102669479) (lf 7527055291976643887128) (lf 1098979471933243440) (lf 135802102669479)) (node (lf 65426915254295) (lf 7896161322331974303790) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584194641) (lf 1044920335768289302) (lf 7584194641) (lf 7584194641))) (node (node (lf 14564139161) (lf 11544059948) (lf 7969885230639977381902) (lf 14564139161)) (node (lf 12953559213) (lf 95669054717996) (lf 8707800060372300988486) (lf 12953559213)) (node (lf 1663131) (lf 9298239977124063477814) (lf 1663131) (lf 1663131)) (node (lf 16577650871) (lf 129752774836272) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3162383) (lf 1130537662727225452) (lf 1409392645)) (node (lf 15772000427) (lf 1008905283517022260) (lf 1107967979624464406) (lf 15772000427)) (node (lf 15637979273) (lf 7895981169550786134046) (lf 15637979273) (lf 15637979273)) (node (lf 6778560549) (lf 747682759421771784) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 3342661) (lf 8781623031379431981064) (lf 918828891447050372)) (node (lf 12282388627) (lf 1135030264486920288) (lf 9002947946860493013028) (lf 12282388627)) (node (lf 1712333) (lf 9297978762848117375020) (lf 1712333) (lf 1712333)) (node (lf 139104396091597) (lf 882790748645785614) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615582834835) (lf 3195253) (lf 666610813397794830) (lf 100615582834835)) (node (lf 35737953558553) (lf 7896026202248525037592) (lf 1044949469739221040) (lf 35737953558553)) (node (lf 8191327264458147414166) (lf 9371765743541136310324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506990739664) (lf 936838892849070116) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 8191210140077751713934) (lf 13691805772) (lf 7969669061156398088212) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 11677581358) (lf 9076861048134287851600) (lf 8523341855)) (node (lf 1826911) (lf 7896161332227578953792) (lf 1826911) (lf 1826911)) (node (lf 16443580601) (lf 1044936279022436408) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1105927) (lf 3473695) (lf 7969660047360073564168) (lf 1105927)) (node (lf 103915460010125) (lf 918841539252813888) (lf 9076734915458884042774) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 7527091324072197799966) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986864231) (lf 1062934733338279944) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 3260753) (lf 6124994649384040972300) (lf 96217938911367)) (node (lf 103916265447589) (lf 112160387203096) (lf 1044926379994775590) (lf 103916265447589)) (node (lf 16309182611) (lf 9298113870836938735660) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574767) (lf 747682760227078164) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026205551489900678) (lf 3359103) (lf 7305649321597894688782) (lf 7896026205551489900678)) (node (lf 499755) (lf 9371864807339775852568) (lf 7674737348549831868472) (lf 499755)) (node (lf 14564384981) (lf 1144013269854961716) (lf 14564384981) (lf 14564384981)) (node (lf 16980549875) (lf 1130504672680280102) (lf 16980549875) (lf 16980549875))) (node (node (lf 3557138469) (lf 16107724912) (lf 891794094777827348) (lf 3557138469)) (node (lf 106115624304824) (lf 139650057355316) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114587295) (lf 7896161338824648720460) (lf 17114587295) (lf 17114587295)) (node (lf 2072701) (lf 1062957274601717828) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 8707601867903835865096) (lf 13355835527)) (node (lf 61026049777679) (lf 954875276826345539) (lf 972867685371478052) (lf 61026049777679)) (node (lf 130306960629957) (lf 9298077834343338311710) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 1130494775330652172) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 3342681) (lf 7231871351402665394188) (lf 14161191059)) (node (lf 31339772698647) (lf 8855148807692109463576) (lf 7969885243834116915238) (lf 31339772698647)) (node (lf 121510599237781) (lf 864786791201767470) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788341934) (lf 1071941933398343700) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10330573028832560971784) (lf 878307490654584856) (lf 972855590743572494) (lf 10330573028832560971784)) (node (lf 2056383) (lf 9298239960631389061144) (lf 7674737355146901635140) (lf 2056383)) (node (lf 680011) (lf 9371810780636921724982) (lf 680011) (lf 680011)) (node (lf 69826975260759) (lf 1130537658029604902) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005338427527) (lf 1080971123556745246) (lf 7969930269934786052116) (lf 127005338427527)) (node (lf 13758931077) (lf 138551351017536) (lf 13758931077) (lf 13758931077)) (node (lf 827427) (lf 1135024762163740750) (lf 827427) (lf 827427)) (node (lf 8523849841) (lf 1130537660177088582) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1130538760896692312) (lf 1597575)) (node (lf 7046897701) (lf 864786796906020910) (lf 7674593214670058078230) (lf 7046897701)) (node (lf 13356277897) (lf 123159664394326) (lf 13356277897) (lf 13356277897)) (node (lf 1990851) (lf 9372081019704308629600) (lf 1990851) (lf 1990851))) (node (node (lf 1206988890263601156) (lf 3350935) (lf 8781478916191355863048) (lf 1206988890263601156)) (node (lf 7583703087) (lf 1080980466318344259) (lf 9076680879959936892964) (lf 7583703087)) (node (lf 1712209) (lf 7822203208151649861676) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 1130537656284774412) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17044108140563) (lf 3260777) (lf 7674737324360576057356) (lf 17044108140563)) (node (lf 135801968320663) (lf 8264925054926368129048) (lf 972885277557686320) (lf 135801968320663)) (node (lf 65426780905495) (lf 8855401021365870575662) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584161841) (lf 1130534358420930582) (lf 7584161841) (lf 7584161841))) (node (node (lf 1302683) (lf 11677491246) (lf 8781587005880947834894) (lf 1302683)) (node (lf 16980091053) (lf 112161729380396) (lf 8781623065464292442182) (lf 16980091053)) (node (lf 6510321741) (lf 7822338327135587500096) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323415) (lf 134150821412912) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 1130537662861443182) (lf 4630814725)) (node (lf 26941055131685) (lf 1144013272338382900) (lf 8560117995003019984918) (lf 26941055131685)) (node (lf 15638143113) (lf 783713201815928862) (lf 15638143113) (lf 15638143113)) (node (lf 15638241445) (lf 828747552714588168) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3260743) (lf 7231763265011608305676) (lf 43433863667727)) (node (lf 1482805) (lf 1135039060579942512) (lf 9076770951952484466724) (lf 1482805)) (node (lf 16175079633) (lf 7896071249239915102252) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590573) (lf 936833944174329870) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 3211639) (lf 8559955861018387841038) (lf 118209782161559)) (node (lf 3825639449) (lf 864774696573861912) (lf 1107999865461932080) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 8265006135112823734324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 1130531060825522212) (lf 16443662547) (lf 16443662547))) (node (node (lf 1581209) (lf 14228414548) (lf 7231862348601457147924) (lf 1581209)) (node (lf 17114341567) (lf 131953073193006) (lf 9076861052532334362712) (lf 17114341567)) (node (lf 6510338079) (lf 8855401031261475225664) (lf 6510338079) (lf 6510338079)) (node (lf 135256306679992) (lf 1071957876786708536) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 6789077433839769534472) (lf 4764803079)) (node (lf 846771849111306380) (lf 963875879145463872) (lf 747687701318516772) (lf 846771849111306380)) (node (lf 44535388872717) (lf 9371765731446508404766) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 1098963530357309448) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171593) (lf 3424597) (lf 738667307924226060) (lf 1171593)) (node (lf 134702591025301) (lf 123155503644696) (lf 7305739406784581795878) (lf 134702591025301)) (node (lf 64327403610181) (lf 9371909854331165917228) (lf 64327403610181) (lf 64327403610181)) (node (lf 110620845065368920025317422) (lf 828743699054944276) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31337759301653) (lf 3277185) (lf 8781388847497343172622) (lf 31337759301653)) (node (lf 1007679) (lf 1134990677303214104) (lf 8560226100085774745656) (lf 1007679)) (node (lf 14564384921) (lf 9298167918430513791028) (lf 14564384921) (lf 14564384921)) (node (lf 139104664576181) (lf 1130512369261789222) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229436549) (lf 17046683683) (lf 1062930883168043028) (lf 125906229436549)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 6510288977) (lf 8855401037858544992332) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703804) (lf 1130537660042870852) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 7231871349203642138632) (lf 7305658333200028598407)) (node (lf 91277957943849737030778894) (lf 1080976071694614604) (lf 1098968476816900132) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 1134993975838097438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908967) (lf 1130504670935449612) (lf 1908967) (lf 1908967))) (node (node (lf 1220629) (lf 3473755) (lf 9076545758776975998988) (lf 1220629)) (node (lf 65424633159703) (lf 6641602569237720039448) (lf 8781587019075087368230) (lf 65424633159703)) (node (lf 134705007206549) (lf 8855301942174068244526) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584211053) (lf 738675561106538518) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893321) (lf 954846689523949592) (lf 7231952417295469838350) (lf 10268893321)) (node (lf 1400987) (lf 95668115193886) (lf 9076689904751377694788) (lf 1400987)) (node (lf 1810643) (lf 9371864823832450269238) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386258998) (lf 138001057775664) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1035927981061849222) (lf 878297596391964716) (lf 8781623037976501747732) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 117661435084876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942187) (lf 1135039055815114830) (lf 942187) (lf 942187)) (node (lf 8523751489) (lf 1130531063778312272) (lf 8523751489) (lf 8523751489)))))))
set_option maxRecDepth 524288 in
private def p38897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x538495948f589c200f42a688f111ea253448188af128a0fc42f98780a8ef4a1ca3b94c3aa2e499aa3bd4c32542483c21f92af0a2a4a1c0b3867f0d0e073c0ff81fd2a422db4072927505520a945a194771611549e1cb825ea9874a84907843f255e14549438167086e4a54033952724ce0bdca615527a542483c21f92af0a2a4a1c0b38437252a19fc03381cf03fe0bcca61d4c32a4b03c4270952382661534425889f11ed54863cb853aaa3f534429e551d8816546e0629519a97222f2a8bc20b24e9545606f9158aa270dac1465511807a138407883f1026622b4a87c94b1089540646095010f01543618c8152859f0b641678384aa171a2c351550983160b7c08b550781e204caa82c6150c2e00aaa81c47908de1662a7dc6ef29e71e1c31154ef80be5352a3ed2b12a0653bc94394f50f6e4adc3dd92af2572073c33381ff289a0bcc90794f3254251f40b2805b29f553ce0b2865b29e5540e3d894f89227253448986048f0b196c1ed94bf0a3e23043c2950192062512a7fc1cf03fd22d601a84df0a7a1d4440ec81d116953f64a5893ca9f700d429e87838f060212a7cd4ef250d53de46086df120624caa7ad267041a49d2a79c05f07b6145420688b9117e252c4988827109253c60428003026553be1119274a9db1a3c36454eb84e21b7aa74c31703fd539e1ec803507e1539634786f2a87b05f4a1e54e38e4a198437954e18fce1fa495a87252851537e11d8384a8fb107494a4783a8fa22ba3bfc7830bf21dfaa6ec0350a79536e333944ca9b315ec47d8953120e1782a6bc179009251a2a6ac3db0cb6144c20654d3801e006c0c684f902295346a0188baa99f0b7c08c54c79182531c33c54cd8b1211f2a65c6690f4e532630c86f8a98f240c490453d87b218cc26f83f08a7714ec2c3853ca98b133429c54c38312470aa60c4e107e152fe32d851f08190ca60da949e864f0c9c1b88328a97b0304a5dc8652973250441d54b78026003c0a754b5801e0542178c93110910bb6178836905d9500603e9400a96718143be8913129a24fa0abc5830afa0f143f8415382ae006c0a954b18f225122a57c1cd00960782a56c33f06620cec59954ab81e6044a367d109220a1c1c88546cb8d9e182436554a9896616ac24354a7845a09f2a52c64b03d113ce2798598a9471a3c37854a187820c82a4fc0f302a1527632193f2a9371a3c3665499a6724cec37e9336840319c410054978776506aa4ac3e10b5216ac1ff5493860a256c445c949111552462678742a91f22eca46c94d126d522e1678112a913074411a802aa90f007431154858cbe102e1ed840a927324c449c548380a20452a40c1cf0cda188aa3fc66d00de07f2a3ec94d105121e64a08878a8f751cc468547984660a32a3bc397127525564aa88df9292237aa3ac3d907dd101e1ed8406a8e7252c45c54718b0a165c23f546b8fa651aaa37c3d90c560fbaa36c6f304660e12a35c73f0b311dbe3b787e0a8d303cc08a47f38bae0f2c3f954678b5e0fcc23f54658fa2174c3d187f0a8c706741d78123035551860ce83b3017e06b2a2fc687096a1cdaa2ec7d1077e1fcaa2dc5251c3f208442a4dc99c3e37246e287f71b8d387e70f8e1d0ff6386a70fc7ff100a387aa2ccb7116e620145a247e38b661f8aa2bc7cf0fc21f8c39e86410c45045e08b8013023551560e680450c920b740f34815801a205440954538d22115a20bc07b082d51463e887870fe2161c3a1484f9292213a20bc3e30a6619bc20b544f87921fd2a26c1cf062a07faa25c34b0f8951261e287eea88f199c0ff544585720e12a21c76b0f8551061588322a87f14ac20b48f38042054240cc81911e61532a1ec0f302a91fd63e887f4912724c4449543b87c20734029802aa873190c23b83fe927708cc12f492d929624b240ec81d12753b367678ecd0b3150de48188b4a86b1ffc588409983460262475c93111e521464758850a86719ac339828ea863073c0ff86670ce6111aa17c3bb07ad5076a0e885089331264a16c82310ad50ae3e887f2a8531a3c3775427900631b2a12c67103fd508e0e78200a84303e40a7541f81e6053aa0ec9591209506e1198292a83316bc282541796f2200c5bd54158cde504e1f18416a8230f8c3398416a81f073c3398200a81b16ac259847ea81722c441ac9411069232e4ac88ca908724c44214929928224a2a04c5ad180922162d5847e904b20944425407873a50163e787e2a807253445754018ce607fa9ffc929128222c2472c905119b2564472482390462332436c95310d923ae4ac894e91d324344754821904223a242fc8b51206217a9fec5b309094fee1cb93e6a7f315349fbc8af129a23c23f7c7d10fdd4fd6457894d12354fce34786c6a7e322044a48954a7df08cc14744f589ea16629f6c6130c321bba9f5c6070c121bba9f4c1d103a60e129f3c23304c94f961b5828e90c30e9443053e3914621fe4a9887ea7c30f941f38598a7bf132429253dd859a4f629edc2b127b308cc1cd8384922303fc0b94861855e0c1237bc94b10c11bd637a86110ded22a641288a890eb209443a4811902224443024871926a21c2437c95910dd4f5e079802a92a3254c4a853d591424f4e4ac8850a7a3257442cc90d10b1255e4ac8956a79f0da419153cd873609829e5c45108f94f26349837f0b31) (ReplayFast.packedGroup 6 0x22b24a2d53b22b124f62f886de915f032c01542d585aa0e121f8c2f3126d099e1f8953c84c7098c1b5826690771e5c3e143f1a0e20fc4957894520e20fc4957920f00ce10a495043f1a0e2483c1f880612a290fc6838954b031220ec0ad841f07e120eeaa59071039e01bc0c4867303fa5004188830d05e60f8c42492b9241e145c09886511e6e3ce441d841f252a0f6431595252386010c457915924ea0394a9190e710d20e14048803b256a08e4384802b0cf203bc40948af83120f8c838954b00de073c90781310512033493a92b500561c2407786792a7204ca41dd54b20e2073c0c4940105e6212495c920f0a2e04c40c791c310765302423c6fd0cf120ee1ec862b2a210fc609892950c560f640c481cf20e254f4a0082f324ce4abc90788492572145c32880e521ce037c01d915901220fc408f94f11027246c48c894d1296204c49e800d0c061e021f8d267255e483c838818900e254f40b091c301ca439c02180df22b2024401d81310c560f640e7867303fa09a4a0082f310924ae428b80c1107220ec4a68941115e211c1f8853d026a136c95b80ef299d530620f9294a50f54fc94354bb812203129edc03d2981499e83889458852062245cc68f0d891df6a68840a836706cc0a74189aa8a06220ffc3c127b50626933953d031223044818921128a07fc93a907102624a8442492b9255e144c329907100de073c098871f0efa19e495a85f30cda53d43c041ff83122304481892102624a8432981fe90d301bc0e7947f0cda0a0c143951683ff52eca784189a0e2212495c806f039e06240ad81312542194c1ed840d297e143c907831503fe07e433695432569212603794e88323227c4344189a0e221240c4954520e2499c03781312542064495788490086194ca9e94e92572144ca6a88c11172240c4a58921128a23bc2a684db28d214ecaa486792a8e49d2aa4d07100de53a495c85f30f020bccaa45547a0e201bc0e7813105521c245a192b5069219b40ff419190920644950552988a6120aa78c67929e249d2a8bc1ff29c30c341c24191a0e20644021952924ce545c94394e1241e01b4079855d0ad250f41a38118aa5352ec83881910262194c1ed806f2a7a53a4aa387b92572483c95b855d0ada147ca5f873b16d623044818921128a54a2a5dd071026218aca5d48499092552e9339545a4ea083c09854e18262194c1ed87b30f724ae495b873b0a3e5384a5f4849aa7a470c09892a10ca641c403794e925725514957851329aa230445f8903126224844a288492a920bcc18a92b3241d5526838806f29d24ae40e7813103fe19b495a877d8e0a1fa433c85f30ef95516a9e91c3254241c403794e92572073c098865307b6551c90780f10a3e52fc46088bf120624c4490884902660bcc0ff866d2a8a4ad2aa3d071033201bc0e781310ca60f6c18a81f903fe19b495a95430a1e10344608903124255163dc92b70c521c1433c554384d2054c0d280d322b2211424a88bd29720322aa0c5d3289d54fe1129274a84b073c18f9424aa7b4a1c93a8225026154ee06f9070aa73543c48c552385b2046c08984db01de548aa9bc7810be619e2a9ac16b010954ce45c894b104e0574042553184d2054c0d280c8aa5354a433c552f839e0c5c33881fa82370b6408d552d9172252c4138084a9d3073ca7448dd92a62372a60c3d90c565302a94c7fd0ef951ae1ed952889fb51ac2cc80fb09b113ce27e84f2a0e341c493a552b87b20fc2100c079039e0c7c1005071a0e2089c0985501839e5402a94c515081954860e783172801540618a9400a9f301dca0954e98ce253a2a7ac2f303fd53c638f8130a87f0f8c339943ea88f01f4a0852b381e2058409944f189e21662958c5af0a0d249e4a68926928f18cc2728754925f06940a84837929620da44ac941125d212e123863108ce542a0d8c1b102a10fbe4ac889506c904c695883ef00ae04c403e807b00e2499c907907125661eec3d887b7255e4ae495b816505fe197428b873b0f02250c4a38931113e20b442594f0a56701c403e944720e104c61f7805725624a84959813100da01bc90792670cbe1eec3d887b7255e4ae495b851529aa1ceca70c2ff2a0152ee21a929482634ac41f7907129ea41c495992a100ae01e403a920f026252ec95781650a2a1ec43db92b90a764adca77865b0e76230445c86871206252c5b6894511de1df43fe854ea9871254a8d8844a9771eec9594131a542483c8389159032e4abc28a815b0262062c8e14131806203c40988084a5674a1c959806f298551f631c94778d1e1c9436448458cb212542054131904e252c422882f113e230c414894d10260f6c2068131081217f405d800ca88f499c1089286a56753e483848f587b205b447a43efa8fa41c4958842b07dd24de0e794008a1b52ec06243278f2e0c9a1f7d47d20e24ac495083ef0f761ec43db92af25724adc32d85130e76143490794db24ce01a4a6a88bb118222e44a68903129624dc4a288ef0efa10dc94a863309be1d443fc854a8a1b196c1ed8067297e230448189450f020bcc17f9267039e511a1f7d2a128ee19fc21f8437255e4a541f792672a2e4a1a284c5090afe14321f7c3db039e07fc179831f2572196c28980e521ce00ec06f915900ca535445d88c1129a240c45789450efe1e042f983ef08ce)) (q (ReplayFast.packedGroup 6 0x481c936843f24ee145421b9271280222fc475956701ca500445d940321be00ec29e956b8f6e49faab3d20724de059cab3526d90ca04c4a0088bd29720194246926d04de031410780912aab0394875526d90ca04c4032848d24da49dc21a947f81ca54f2936c865026249e4200808d1e7255142a08441008e1454a009473123222fc475865f091a55a493d86430bbe55e42a5926588b255aa79cd4011176072c032848d07b601b4072947f21be0694048949f02a246ec0778f38922b245406448658262219492f9265085601c420f926d24d60394931872128c243742559525281d519631880910076091c497c0a3281651d2432c131011a021caaa9465086e4a4c1ec843f254649cc13780630396039487280910076117c432920d0e46177c25888d311a2500c40a88370dee51d406085ef025207c2432d0e508be00ec04883d910ca470427083ed115a20dc407892f01812196a4f80f3034a21940aa55558856107c07280712b0a083c13780632aaa4a6487580910076117c0628839106e20cc46880a3054a12aaac2c07124f249c486f865524f2503ca01891b0c5619e4383956324f9560e0d295758bb6071a48ac1a5122a07c28dfd40300ca0f6c8df90e301e20244aba8814ab031174a37555bab0210a4aad5581a546107c94b557f89c205842a6557d8aa255ee9fb83ecaaf34abca3d84a8a91700f4270855111e223bca019473291654aaabbc4e107d955d6a078037237d55ce47588beaacb53542899564aae34fb43d3556f8b5a1f72ab6c6270e26531aab5c4db07fd55a631387130cf1559e2ef854eaacb22fc475854eaac719aca09556185be140aaafc3d90122117caaf88ad07d9557e41b880f018624be077892eaabb16a4282555b886a4a4aaacc4db022d555e2d5847ca4db123ca09866b24d9555624794130cd64b0a79bc0c51e6e0fb2aa9d20d2416435424680650122117ca52d4a5018954f693c92712a7a437aaa8c10d01f9503e01d940eaa9f1ec4940554d8c6654aaaa5c0e521a9552693b85172501236641c80c48a1b197c137850c90830d9c19544ad818a12b442088d8aa8f147c95f5217a422144c90b5545a40a484c1079206aa87161c2f6493192624a2c930820f24dd54fe2f79474a9a300ec329940f29a21032a9ec03b281e194c3be553ba1aa484c906920b0ca61234032803b0efa503aa9cc5150a2e4ab2a92c8d51161548e86a851521d1545e48c8678aa2b123c24692a8aa23175c0db54f58b9e17b2a78c4530131536e7998f350b31533e178800ca9831234032947f297e499c33381fd04d2032441c94b9280622f420585ef0cb64a7c878845f28e952fe032848d21ba498ca3080910186529641c94b9280622f4a48d475291717bc2054865a4e6455c872809105e64994a45806304de0c6406092ad29721974432548ba4ca4a141059272a90b22c446a84ab0e4245424acc959250951fe0329401117a52e406180c9012209bc86f5465a54a4994107927290cb21940f85461a1ba117c93154538ca6102aa1cc6530e42102ca12d47b095d4f3e9e783d6a81f117ca3753c98f8e1cf43e250e7a54605b48e04f39806e20524afc7af0f6a1d0c3114941928249da4acd273044a4a924a9c22524ed2536330942892971234245915e92931c1c13b8943891e34524a0c513250124d62c38506926324c493c820b24d524c6109822524bd248e33681fc8a1b14340f84917a4e61c84952491585e6054a421c843001913f69f084fc921b01e4873478580ce1e12485c7d52791240e0bc8f3889ff05e427f411b8316046a425c70310950ca60bc832891570f6ca5f40f581ea522a3b7c7cf0edd069e0ce81a6835b06740d647db8f921f6a0ecc1c903b10fae1ec83ea87db0f641f64861865e21820d7c19d035d06ae0ce81aa835306740d441f1839607c2206c3db08191fae3e587ea88130f6c204440f87b6103a448c8ab1121216e455885a91c32434485489f921a238240fc89f103d210644f8840905f227c417481b9206206a460c903118120fe481883e919324d4464488192922202346c9530d19226e4a9889a902f254c40b48c792a6231a44ec9591139221e4ac8886920324c44af48ff9262250a46ac94111a920ce4a68832901f252c407468d92461a32302c9170c0923f648a86048af724042bd48fb91fa15ea47cc8ff0af5227647c857a913723ec2bd4365913a0d9244cc89906c9225e44d8364902f225c1b2400d902e0032407c80f0019206e40d800c903f207c00654098c321b1aa00c65f00d21234205484580ca211295cc1cd29494ade0e7947ea56b1f4ca4852af80d25212950c3e528a51f8e3e787e2a52b1724a30528787c250e293ac5ab281103f60d080fc8e871f4c3a147ed8fa21fb23f8c7d10fe107f60e781fc83f7073c0fd445787ca115a0f4c1cd03d1079e0e681e683c707340f141e5839a07920fcc1cf03f10ffe1f083fe8d271f5434947e18f9e1f823efc7cf0fbd1f763e787dc857b074c15e44d987ce13620f0c1cd03c106de0cf81b68fcb1f3c3f2526780f25092907c07929b5470e1e294648fe71f443f9515980fa503a4a2c06500d2453a0c4c37906e60c8a098c131254206240328944a1cf073c0a980d303f1099e26685348263099c098954b2a024a1a838c6fb0ddd3ce617194aa89ff13fca344f37906e) (q (ReplayFast.packedGroup 6 0x10d48ae91550186252c33694ff22a2031e18a822522a5030e07290bd08be5214a07400b8322030c03780e50cce07f41348437085610fc09885f1091a01940638501001643a4048845f00765292005c06f0cce07f413480e5091a140403294ff05e61dfca9190d5081222ec45e88bf280652e417880c50002002c29e8133065243ba3bfc065091a024401d80c52aa652e428a88bd08111406032850129765464204432982ce1edc87040c78be20194098848d0322030c037808d01ca199c0fe8269086e10fc9079267018e43a495f80910cb65472063c065091a0ca43bf949f034a031ca6094b9007622f4a6a90f08eff0194246877f21c2432c0b685df29151dfe032848d012200ec0628f372972138445e94d5238d0ca603290e3253e0244a8d94d4819301bc0e7804301e60ca4a4f819f052652ac1b5838104720ba401583e5019117ce01d84e11e6d17c60c880c300de0234072866729fe0bcc0fe8437085610fc33b8131128a4a4c872809108be00ec2f89515050649cca3292a70e4a1a3c37787e70f224ab42f9920d2a721dfc49f8833014117ce31c806f01ca439479a8f330cce07f4a7f83c1241e0c6c94283850be6010ca5581ff073a1b1a2f8c43708564a4c03780e521ca04c422f80910cce07f413485f1050649cc48b920d00c2031441b88d10e4612aa48bc06f01ca10ac872843725263cd47998677128a199c0fe94ff078210fc098920f24ce0c6c9428385011617cc48187c08be700ec22f91c121ce13842ef957c8be301bc07290e50262117c048866703fa09a495485f1241a0184062883711a212ac38792728be30394872803b08be499c956865724e61c3c25588d311a2500c496920528e9140694b85152415030e0c881310a02123403289531092039406192c721d6196c048840b117a52e40628269256e4b0c1399278818704c4280848d00ca194c2059473123222f444a94b91176254c0ca819100de03942009531018610d4a9d85f32a7a19e432980e5091a17c42fb86290c56559c94e8f311e5e46fc94d8869008613ec08d45f381ca245a061c131091a0194329840b117a2354a5c80e5109210042208917095611644a0804700ca194c2059473123222fc47f88bd112a52e4424806f0cf217c42f986252ace0ffc26d80c30cda4adca7f826905e6031404890f12a461e02061c065081622fc47f88eb117a52e496590ed257a485428980910f02153409180c292830194329840b28e6246445f88ff117a52e403789412502437c33c80910be603143c0826905e607e248bc721122e437c95b809104d2031279bc09108be3cda4c1c4590d89254e098850112a610d44c1929900ca123495594912aa9533e1dc83d6a92300ec22f947f8956234c468940328e65242955c1310a02254c21a89830e4649e24c1c065091a260a902c5f12acd260e329840b28e62464a3f87210cf218ac112928292a714040328131091a06440378953257649e407290eb01222564961866d03fa53fc13480c5297222f420494d50a2a4b1c18f921292b3019442282732a35254e2808065026212340c8806f0ca6102c45e94b912a6256433680e503fa09a4062809121be08948704959826212340328653081622f446a89171229254e4a99288922f1c84383927c907b19c40fe4501832204c428085410852556c4a2862b107a212407292ad21ca1944a0794031236245c33c483d8a0210a44ac4501832201bc098958f10920654072808b297e3ccc79a92a52546110448b92ad21ca1944048883d2a2a19b443494ff05e60c5490680612a72260c8e0811b0a024aac314873b123f19e43c088ff123d260e01b80f102c24acc4c18985299d20f60c880e521ca02449398131107a4aa41399205122920f642492ad0ca201bc33692b729fe09a41798315241a0184a9c80c5107a20dc47f89192a6d563ea5f8958a977482c8718061297556361418384ab1708ec31144ffa40a12aa27ac6410f8d032627f84f509f9031e0648007018d5456a089514ab13145c3c05587923619e2a98c3152a6207e2ac2d47b081555e6a63840aaacf09cc36f555f8a020ffaaa5c6110d8952fe0c8806f2821481632788d111aa24b448e86df0be219e279cd539241925164a292a5087e4a8a4a2c42908564aea432d3db0efb4fd433c41918322453c8a8886522b610fc3be48658322453c098886522ae25148a88723041e45742ef843722aa039485e803b08be12c446988d1280651cc29e94d522c21ea48b14865a2a210ac3bec20f22b917f607290bc832304c4432848d00ca064492f85fd24d210fc21a926b0ca6102c45d88bd106652e446a8f388bfb04c40c8925f10ca0194246808d0bfa481428a8409117622f441994b911aa1df421b8f3981ca3ce2a30c76b0a053ce693190dd28c2024401d84ab01460a6c062477d90ca04c40c8808d24be17f4902851524be12340328409117a23549358721122917f603680e50bfa10dc79c926a8bfb4374032848d24c6518401d94bf034a527c8dc84e12abe0fb42fe877c9e73019424686530e42102c45e88d5122b177c257419190ca019409894011186064432f8f3904de07c424688bd297203240468915025e048c5ac491590ca019409894011186064432f8f3904de123445e94b9018a024404689152a9549b607290de9e732194098808d1e72) (ReplayFast.packedGroup 6 0x1a7c2d387daa9171ba4a58446b889e11aaa42c7650fc151fe0f994a0a8d71ad43548622a76f0e7c9db5423815e508aa26c513092d508e054802aa8171e5c29c540185620baa9fcc58909054fc611980d8a7af163c24153c7873e16b43f053c5889e11a29e1c10f0a0d4efe4458854a76f16b495b53a38cda07ea9c8c6e907920a3c9bac07505254d2e48988baa613081c96b48e383e62096068828c8597238c41282caa597172405f81aea593097c963c64503cd4b0e0f68302a57f113c24d52bd80ea00aa94dc60b25352236438888ca56f1ae4a0252ad8d7602cc13252aba85a126a954c6692ae1225e15781ed112e21c413d52a7a7e20b22950c69f18594a7e069829290eb21d446748e991d2257294ec64903c54a6e30c86c4a52f013c0f052938c7e078a92ec1e303c2181c00781fca42f05eca4f520d82da138401e93f92a55480e31f91ab808a0792899c07327ad432e07b802aa1730f2c2eb87f09d53173c3f845fd89ca553212bd0cb0bfa064412b9308832301d40c8425784ae3aa485c50ed80622502865d34b128a4c2412b820d2171251612b90b92356016486593c3128a4dd4899920f0f6e49749e3920d240605743dd8085277e20a441684e3280623ac2a6853d0a2a43b2906d0cb278625149ba934b04ae42e490690f1809e43c290ac48d0811483610c92c8a1db43b49c8520b8c96014c48b520580f25132172c04f0c920b940f351c796ba12845b851c191ce14828dfc5312825458e325805307fd025e04b92a0a2c3062c08b515f809603b28adc23d0c4a07928abc0f305b604628a0c46b119223e289ac1330a1e504a899c257217200b401980312592480c878c63f21df0b6c0f350ed883a4e8a875c63728e943a62288692a0770ac419245fda78a095c85c85fd21d244cc025903aa1d3432c9e1802d001e095c85c934b041a088c10c930926ea4b24333920f00a6013ca7f925d2722480c179805b02ba03c40428829104e500ca87813321d24edc21193a30a2a1eec9df50e984ae42e485e93a308464edc213845f0be24efa873c079127d432e12b90cb2171439633981fca197089c9a544f7805e13da85ec65900be00bc245952d081513de02c84f68bfb095c85c85fd20774b2410c934a8bfb095c85c894526ea17f49848ea9841a4d2a4a2c2572172088c9a545fda78a4d2c12b90b9207640e411393c30c7e24fc90781e700ae01f403a925d05b64e8c8d592030062057427bd52d1089095e072894504ae10d489984f724ba4e4401d845f04ae4d2c214843f27464f0c0338721041e51fc984848b091a01bc9e28191235513de89985fd26ea095c9a5806d086a4e44214843b087e4e8c9db93c308be503c39088b111aa083c25593090916123418a93c509ee46aa497c50f081d17f69a585fd044a4f0a434c8df11f51dfe32481e68bfb10fc12bd03b207224bc96480451d5201c4865877f261224dc12b867303fa07fc0f286490f863aa412b877f26120d1c49b42578efe4c249a590cb27863aa421293b7083e4e44038892f2592011481d903903c208f485e8731032246ac112937510d2095c2fe9132a17b432c49792c9008a079c324877f261242f43e1477fa1961dfc9e150bd9d5201c449792c9008a079c3039413083e4e449df8649278e137c21281e1217a4d2c86593c3276e1c8481d90392a0224dc0fe830d062208cc1c282572266117c6ec84cd0a06438e2be8538a1ab0e6c9f350cb88563aa285ec0b309013cde022806f127d3cd63b592b49e6318fc0f24ea9928a4e8c7548087125e4b24022934b207640e424f8441127e18fc98481e71e62082c9ba4f319d524e4449792c9277e515416d93c7240618cc01e8941115a51cca0080df23553aa649792c9008a4d2c81d90390c9610dc21881e703ca4f0c9db839b01be46ac24680e522660894107809126ea4c244ac88692789254e072848292971234a1c492fa69624bc21b821b278524be9c8803f0c6e4d2c06f80eb01ca46ac9db91330486117c048892e928b03ac9db494189c254aa42fc85f2a5524fe333863f122f53fc0fe81e703fe079248ac64b03cd240e1b9826491ff192c0f24819903222fa457c04503c11dfe107934a8bfb00ec048845f281e502c051448791120c12240c4810b02121a2f8c03d2aed140635d873089ef0a24336942289e303cc457949e83230a24491411ba42e1454aa340c989ee13c2063c06728d5030e3ab86228017002c0c88131297e455c04680c32282019c063915b0a2a03244249163115622f445f88d505e223ac08d915f12964544387891482373aa4753806f0cda21a4a7f82f3256644d4021811a826b03bc089411b85b20f5408d84db0226152c07785db026a06940e340c9801652fc8ab80c32282031c8ad8515026202348a9816722a64544112915d0d0e2db43919150818f04c40c8800b297e455c061914100ce10fc21a915d22aa031c8a9884922c6147ca6885fc818f002c21f915d044a4542061c08d001652fc8ab8ea91d4e0644037813124ce03948b190bd0cb6030c8ad8513018e199c21b920f03fa53fc8aa915305e60f0418d803b01160ca48b088f5226a0324481958c86531cec29e878111fe22ca063c00b0322499c8b194bf22ae04c4061915b0a2601bc8ae91510e42031c4a587351be9031e8ae866d018e53fa061c06f087e)))) (q (q (ReplayFast.packedGroup 6 0x3841b6837f04ca165c0d085850b26068ca1d804f0c7e121411189e92b46142c1068f591dae3dd423384e5199127a61068f54924b088c4258661048e0db41bf82650342068c0c894ff124a50ec94983471d663e9c4f3c46728c9249633094ff06da0dfc132858d0b263cb490794e91dfe3d2c3dd8f3b0a72145c0b2834b1611242e1bd859329d256e2425c0e1002a005c1b6837f04ca165c2c683750b0a0dec2c9890b13fe0a3cad38219044e088c4f3884b1e8a40944928fbe93cf0dec2c98e711d2239f4492c63f0cce53a4add484b8b0a165c070858d0b26242c1bf837513fe0a3cad38219044e088cad484850e060a4c0168015002e0db41328247109624944f384671416108c7e449e78b1a164c4f38fa71f925404a7494110f7614e2492cfd308ce333c07187309097212c4f48fd2909719641ed82470d16199cadb8f2d1f4e18fc318884b08ce188c4928a050e722042adbc66706f6164c90794e92b6e18fcaddc6232b73568c3a155b78b1a10042c9853f1e5e3bfc7a584670a3e332aad4c015002e0dec2c980531e7a56dc79655a786fe0dd44ff828f0b0a16342cb85931216038400a801706f6569cad483e92a0e086c10b8e531c7e56de333863d29d2188c3db8742ab53569c712824706da0dfc13285970b0a12147218467173d569e1bf837513fe329e06f8292858713941618ca6aa0f541c02980471c65541e72180451e5d334618a94b6941306840cf815b02d205747968eff062a053a4ffc9ff14123344a1b4ed580a23b52a1bce332b5a089c0fe86671e79334650489ff2b5a086410d81fd0cce394a64dc05b02ba541a504c9ff141239c410d82031d22331c73a4a098b0a165c0708047090a0db41bf826513fe3344ad28047286e3cbc2338c9b04e228247925437808e086c1018b9f08ce3f4c6638f5899a33d1410d820319a140c6233947493ff038402289ff1cb608341138cd19ee24094663c66703f927fe2c2859703460684a1d848501c201141b6837f04ca27fc712820d1cea07f433382271d2127fe0d1819f048e27fc2338c9b14120364ada4a09993616341ba81fd0ce21fd466886db198d27fe721820d1eb207f433382271fa527a623389e78c6224ae425892b286e51d2070c36d06fe099450689e706da0dfc13281a106ea068cad495a72b4a281c4f48293051e073c01583e114120f8474a8f411fae117c80080e10432395a4f4d5a50342068c4ff89e9206209c47b681cf005618540fe49e993fe068c0cf80d90342068cada81cf00560f844f455a5ab6e569474a55a7ab52279c1b6837f04ca165c0d083750b0a068c24283e10056073c14795b32b6a27fcadb95a71d2956de12182471e8156d6ada827304de3dc2adac5970b1a16142c98eab04e23b32ad9c1a3033e0362ad4c9e706da0dfc132859703420dd42c281a3033e3e5c73c8f9b1e5256d4124848507c200ac0e7828f1ea227fc13b80d91d5d279e1b6837f04ca165c0d085850346279c7cb8e792b523ca4ada84832b661212adacf29049206840d18a0708ca119c7c48f812b670f8401581cf1ea210c4ad8c2071c7556a61b6837f04ca2832ad3ce751cce39c4137824513fd28360d081a31419279ead4836d06fe09940d081a313ce09141238e71141b07940e6860d0055279e1b6837f04ca569cad495b10b0a165c24289e7140e28260718a0a940f06840d18a07141200aa505ca0b08ca11747404a0b9d12119c7e649e786fe06841ba81a3033e0a344ff89e90056282c4f395b3140d27a60cf8a0d141227a4ad9c0bf1d6e119c73355b186da0dfc13295a70342068ca1d95afab5610dcad6d5ad0406086471b55ad9e4a083471955abab56086c1078f24ab573cf41018f68ab530db41bf82652b4e06840d18f6d2b5200ac0e695aaab530db41bf82652b4e3db4ad495ab84063d02ad4c60d03c9569e2cb81a10b0a068c0e7802b07c2183424295a71d2a56a40f28f40ab530f847eb82431412117c800821b2042086421e8e56ab4f16142cb83e1090a569c1228a092b5656a410d8e90ab5316142cb83e1090a091450495ab1d021174ad48e88ab5709141f0846708ca3f3410d8fd32b531ca438c8a14ab4f18341f095a7048e282423381e51e5d569e0f28e7093ff06840d189ff13fa00aaad2c2451ce106a609281a88edf16c41ce876e9033144c40c94d4ab470b740f155a18d4e1acc311559f87ce0f8c29b559d91162292acdc7d50d221662accc1d1039e0a32acbc1110ed61422acac143029200aaac9c239052556461f083e508f9563e2cf846aab1b1ac43528622aafb1d7c3b68622aaef16e42de8dc2aae3112c2218665282509462c785890a71093e1288357049d559e39394ec92ab16943a787db12aa13ae264854509d5116e2bb845b09d1556e1e482958f1e174c3f84291852a0dcc14855558f1e14e2aa9c6b708f9551e264889caa7b1ba4a98553b8eea1fc2a9cc189051d54de2e79531879250aaa96c67103f5548e1cc9404aa3715fc29c53d18b960edc3bd93d0aa3301d40fc487591020b1a24dc64503c909f605f827d10ea126a11fc23f0589545618a8079283d4f4609787eb27a206ba435c3ef10d60932a60c76505d1227e44f827ca97f19140f154bb8f221fc2a52c81711120c0244fc85910e5220e0f682788af30b2443e888307de227c2bc84eaa943) (q (ReplayFast.packedGroup 6 0x6840cf878302a2053c18a83191ea23e342c985410b1a14d41f181a1034600ac0e695068f0706640d081a31e061e0c4be83e12a6600ac0e78f5092fb15040d085850b26068c7c095611db614142708161130225f40155561834216142c981152ac2044aa99c2c31f2606840d1943b2a0f0824794478383320b0c7c987831ea23e3610482151e52011471d47838f063e1433985410b1a164ca748cd18a72504a492c2211e511e0e0168f031f26194c06380671176230ca01882f0f0638ec0b280848f07011c0218f8127b63b6a0ccc2c31f2639e40cf8f8d124a1e0c7c286532a0e38ec02380451f023ca410f820901d63df47a88f8903322124a078cd11f4622b4781947300ce147c2065507844208a410a8f291efa3d4402794e91db63e8c0cb805f005a067c6688f032a6622aa3c1c925005a3e341618f931cf2541c71d82210f063ca40278edaaa0f10a47c647838342068c1108229042a3ca47be8f5128765404a088f811e0605742108f890f06503aa82c62b0c5a3e040298f28a8ef076c12f541180be017402d8f851ea2540478149258342068ca08802b0c1a24924afc22904423df48778f28924b257c1618f9301d638ec45a8229044208547be8f291ea224940f3543f8342063408a5411858629f653e8f92951308a471d495f85863e4c0d081a312be00ac53ec1cd039e3ca41048f5092bf3e241618f931cf20f841f18f811f0a111438e940f1162235422f80df0956123475742c39cf203842cb81a10b0a068c161895f00560f841f18f811f0a50447c4847f08be29f47c6843f1c76017c5448725287e3e6a544cf8d0c3618e41b6858515121b1253ec5411f1216342c285ed0bbe29f2a08ce7903460684161895f005610e4a08546589be2062a08c3e31f0a10f471d805f07c23e047c6803b28ca28847be816f010928867c683e31f0a0f847c0858d0b0a164c3db87b11f3e140c7d1853509be144c54d495f81c218e41bf836d0b0a073430e825f12be3e34510872b0d8e2a263da87e09443257c7c6836d06fe073412f861d039e038431c8e790b2e16341ba85851f1210cc7c0847f08be1b243928f9b051e50ac5108a890db629ca682c7630fc1257e4af8e3b1a0a10ac7c24d0592be38ec73c81cd1e5200e40e78f511a0a22b41028f7d086e3e0429e87b71f3d34160e78f5100d2197c0e68f290342067ca3980c729aa10347818fa30a1e056418c82051ef9257e0e68f29039e081c7a848b58342068ca8242c381c218e473c837f06da005c00a802d0586022c71d895f1f1a341439584b7116a184433386650cc61b247a88f851f46097c02e94ef009e230c76d882f2a6922d671d8f811f1a12dc3958639084622d47c2868f01c65042a32c829104e500ca3994dd29de3e7c3d48fa2a823017c75780911d5e0dfc1ba8f9b0526530c0fe82771ea134161618f81011638ec4af8f8d002a005c07086391cf23e24a38845f1a0a5044392868f116b188c36287390fae1d5c7cf8633116950467cd86871f123e342c685850bda177c3858de49a0b022ca0880ec92bf022c71d82c31f02005400b8e7901c20dfc1ba84391f1251c422f84271f0a017c4af86610cce50447cd8f51051e3abc24582771a09257e31c837b0b2650fc7cd868f12bd50fe245870b292150461bf83750346067c3308667051e0362505c6110d990b0e0708e7906fe0db4029825f0866014476d80471c763e340b580471c7618e41fb842f083a3e247c290bd28ee3e6a070c37f06da099407082c31f2e39e45058f8100a6011c7948e3b2822088410e8f930f763df2a08c0471c763e340298f29049216342c98221043a081c7c98f7d1ea253a49078fa30a723c0c28b8ba494170b0c73c8f9701c200b41b6837f04ca165c2c2859307d218c42338485141609247948045009e38ec76d943f1f1a14140b590ed09c22d3c45b882f010a017c02e805b1f0a3d447819411082204fca7f543f809e3b6c1f485850b2650fc0f186491f3e142c2728bfca87f011471d802d28ea22dc4179465010a017c02e805b1f0a3d44a1f8f02a8cb013c76d80451c7606840cf815b02ba05a47818f7d296e05441a28559038d282e2c2859707d212141618e791f2e119c1b6837f04ca2e7a161c0e10586282c0458e5694170b0c1b6837f04ca282c74ec2272041282e10c8f410c7e083411181e31eda3eec3338925868e53fa161c0e101160b0a425c09101450b0e070884b06da0dfc13282c3124a282c2cb85851d3a0fa4233848528c93a76a838e43085e3a72a32c0e110960db41bf82650586091c5cf4a0b9c9e091c1b6837f04ca165c2c685850906392c23285ed0bbe3332492c36d06fe0994070884b0586165c2c2808b124a120c5058e4a9d3b086c7294a0b848e11945cf492590960db41bf826501c2022c161892501c6279c714492581c2212c045842d1c850b0e2cb85851c4a011c0228043090a5694738821b1d220b0c21e8a0b0f6a39ac74085850b263a3428284e119910b0e7358e711d020db42c2837b0b263a74177850b0585212e492884b044e3a443308e9106da0dfc132820d0432088c73a8e711cfa53fc31f834703c528160d1819f01b20a241068e74924b212c0708925140a089c76295b305123dd61068f68940b089c4f38fd300a627fe10c8f3c93d350ec22249258432249404095ad048e) (ReplayFast.packedGroup 6 0x3c721f8ce530342068c10c89e91e790d0e0ac82c30be2394c0d181a107c60d0c0e7802b005a19cc10c8f3d009e3bbc7ba8f1707e240a602d80f102ba0214413950f22693dd6a8086028be30d0c19480e11eea17c27dbc7570e853dd631c83e30d1e520439285970b0a0dec2c98937083a1e2c23f87430eae1b126e2c1cf19a117c61a183290b1a164c20e85f12a021eeca7485392ae117c63438159065217c421385970b0a107423f836d0b1a0dd41eb85ed1b8a088c7d78fbf1f4e3ecc22f870f0bbe3792744c15b038d37162c2858d0bda3a2474c8e7d1d1a1c3c1e785df1b8917c62cb83290b0a107423f81591c4a392c72d8e430e1e117c3438e3f06da0dd41eb83cf1b490d0e2f88e370652392c71283430cca03841f181590b2e0dfc0d083750b0a164c0d1820b2b5a38fc0e6943b21e21eec23f8e431c5a1414727845f09c233441478e5b04e2341a668c63906f6164c34786230f6e1ec43a145f186860ca40ac8597034216142c981a3041a088cad68e751ec23d54a1d802f21e21eec23f8f590a0a3b5c7b2845f02d613842f88b4f116e06044178f0100b6021247ac7570fc10d0e16181591eea394a194c34305860ca472981590b1a164c210820d044654cc7b48fb70ce65404668434385860ca41a18fe88c07088c7db434385860ca41a190251d2205644ac80e31d890ca61a1815901c20dfc1b6872b0c06097c8768e252052108c7238e5b0cb2068c0d0943b1c8600ec1bf836d06ea10e44ac8e4f1c5256cc14794ff05e60ca473192670f621e5c71883d71c7e145438683cf1b7d0ca628983291cbe1edc1728e3f11ea38b2814ce5b03460684a1d837f06ea199c3328663116a38dc147804f04e24acc3dd9028a56738b47318e471c8616342c285931c9e14d428284e10a26345a876c15901c60d0c95986670cca43b2959c15901c60dfc1a183750526108c0fe90ed841a3a0673a8f711eba25647554c9f805e00d47404603896e0384395836d0b0a1b2c3f080e30c05242e10c82231e59180e070872b0c721b24308842f0c060d0c0ac837f06ea0a4c106822303fa1edc7aa460382b20d0c070872b0c0612dc36546039c86396c395863906fe0dd42c285930c06242c71b828f04e243b4ad190f11cbe38b428584e5193e0a9468d50ed8e56242c71b8271205338fc1b6837507ae1c341e78cfe92170db41bd866725262834a7f8765009e0d1c175460386da161471982171c7e1edc3f0434381c21a3c39383431216180a019c033005e39c2807d4bb0ddd242e31c86c70cc20db42c683750b0a1bbc3f087a90fe1180e0708343058605643018e528f0b55f43f046038d1e083410c82231ed23cf47db81cf0cda1914506890b002e188a1a1c0e1058605641bf81a106da068c12f943b068643b47488fd3005e180c807820d044654cc7b48fb7205a19b40c894ff240a3b141798f1700b2059428b80851052209ca01950f0a7a4acc81482e51ddd180e0d181a128763f4c301866d1ee9180e2108fe900be0f6401787270d1e54cc816820d04463da47db819103fa53fc9028ec504d20bcc78b8091115622ec45e88c3297220bc37780c1010a1f9c08f87850c062052a99c20d04463da4a748fb6aa0b1c9ca7250eda1da541407055078cc21bbaa82c58d0cc21c9c34783752a0943b6070868f0e4e0db41bf825f0c8a16143d487e1112712dc362434382b20b0c070868f06da0dfc12f864503460684a1d81cd0b0a164c7218e530cc2108c21c8e4f068600ac311804f1c5a141427095071c6e43b47278e470b1a164c44955079c9e391c2c6859329fe1e2c449ce630a6a144c60a43438872393c2118e470cc2068c0d0943b1c861914393836d06ea16142c980172a0e38dca7f81e703220d1c15f8e291c7e01941a187a907ae140c72f83cf09be29721a1ce3f05e6393c72381a10b1a0dd41bd8593033e398c29a83250a2653540a88aab117e056c15488930685541e00b84391c9e391c32287270b1a164c0f390ed1cc614d42898aab0552082c530834d1c7d43b63d88f81841638fa161c159044e0b0a53ec64314f9186630c86cc8587541c0ac8f811c860b0c7278e25084243b4725550782b2541c72d8f811c4a19dc72389591c52038c2224959812212544ac550781c21a3c7128f811c860b0c727815921da392c393858d06ea083c1128e371c7e19b4a7495058fe21bba876c71f0c56503ca01891b0cf2193432886531cc6391c29494129f0305640d081a321d90b0e0ac81a103460b0c7c08e4321db50ec7c6c21b1c653e06113815895130144a554a7d88e6559a161c2c302b125f602f840c8587089c16147838342013c08a42c3844a18ac7128e3f0076086c1078e331c6e0b0c9ed853d1c5a0b9472f42c3a9d2398c32885410b1a164c456940328e6246c33c87091cb619b49028e310a72031ca098e4683331a3ca40415985863e4c0ac8f7d15120b0c7c981591efa06640e6878283330b0c7c9819902b23df44be85410342068c01583e107c62606075844092fb01143c1c21f1e5105661618783033205642a081a10346065453e802b07c20f8c22341598f0606641618f931f1a3d44a748fa302b23c0c28b897d032a38ea4bed5050342068c1108f292876013c7c08edb21da4fdcabf41598a8206842c68593033e0c540ac95010a691e0e0cc82c31f26))) (q (ReplayFast.packedGroup 6 0x73c0d081a307c6209a4aac0e10586165c2c28033039e0ca423f85f10cda53fc49e819102b222d41bf81a106da068c7e9845f12aa0f8c015804504be3cf41218b9e92ab3b140d081a31fd2123453a8826927b19b4347858d06ea24f245ac2c30be219b4070868f0b1a0dd4a7f88b51d2224f6392900e916b056416185f10322399c33694ff0066073c07081a10346067c45a8645008a079c01583e31d0a123403294390bb6089404681c7068a39f245ac21b1ce117c601982c306fe0dd449e8045116a17c249ec033058624f42cb8585039e0ca423f80e106fe0db412f808b0342068c015860d0c361cd4364493d80660b0c1bf83750cce17c665381fc800f117c0034343820e2552161c34306fe24f40ac80e106ea0a3416195b52b561a3ca7142c386ea0dfc146899d00660b0c194c1a103460f84023802a85870b0c2f880330b2e06842c281a308fe0ca4413c08b005517c649e81590be239d41018e708be30dd41bf8343051a165c2f8836d127a097c161803302b21614ad7847f104e117c04581a1034600ac5038a730486123475348279e5e3adc7ac8243091a09bc64e45f186860db41bf893d04be03842cb858507c211fc161815906ea0a342f888272b6a51f4ad5493d858600cc0ac80e10b2e0dfc0d083750b0a068c0e6943b008a11fc45a802b06520d0c14685f1104e56d4a7286fb0e4a24f47558f5913d312340329490927b09bc1078ec4904f288c512845f091a3ada2f8ce751cce0fc6246826f14490d0e06f803286530f8c01981591d0a3f2422f80df07c63d741bf8375051a3aec1378a2285873d840198159034216142c981a30586083c101820b1ffa04c47d781cd28760114878945500563f3477490090a161394514826f01be3afa161c37f06ea037c14641d581b203b2019c3290066392c0ac82c306860fc40d081a30432088c0988ee11f5d00ce2f8803303aa0564161832906860fc40708a05127a282422f8e85104e27a2504cfc9091612347ed8eb70d1e1c9433086f3051208347ac493d83aa17c40198a0502b20ca422c82c306860fc4070859706fe06841b6858d0b0a164c0d1943b04be51f449e821929b524f6245893c93d327a474240338342068c019943b193d28162f8834314123a140ac832905860fc450686591d3228140764a0d80be102c10682190446230c73a8e711cfa20bc878920f010a39ac0ae8e6e941317c40ea845902b20b0c194834307e2038422f8a091f922834a3e820d0432088c7ac8ccb1e5d28360ac82c306520d0c1f881d508be282450685f11f9203841bf836d04be303c392820d04463d64665cfa721e2483c7714a0d8e460562504c5f102b20ca40ea845905860d0c1f880e106fe06841b681a32876097ca3e8687181e1c3c49ec2191e8917c60ea845902b20b0c194834307e203841bf81a106da16341ba81a3033e3894723845f1c8650ec12f8e3328fa090c72d848b01da50ac06c8cd5051e1fa4731821729d238fa0eac0e102b20b0c194834307e2165c0d08585034617c471281d51c6650ec23f8e43141224f2003c03b0956524446980071066028a504c6610e4a1a3c0e68e470de628242468e29051238dc3918a8319a23e02504c7250e46374249ece470076068c0cf8e5b0e1e122c32c8959141a38a446988d101b2500c4968269127a51d20eac1590be238941a18e4705860ca41f880e106fe0db42c6859303aa090c12f82172b5a38fc0e78667241e53a4718853f1cc6147c5078cd119a6122c72d45f182b20ca4161834307e206840d185f10432088c7388ee11cf927a62458e98904f12345028e668be3056410c85f1005e056419482c306860fc42cb837f03420db42c685850b26068c413825f29b6017c11195ad12163ccc0e7920f29d2230c77f853f1e9620bc28f8085141e332c504802b1daa51c2413c15906520b0c1a183f1104e068c0d0943b044627a47d548278be200bc41388bb1066029a772cfdb1dca3ada413c3290be20564161834307e2088c4134ee583223d62413cee5104d3b8e7ed8ee31e12057485e4ee583460684770d43b13d31eec221482780be068c0d0943b005e3e9c1068f55104e20a4469808513d222c441a884b1d6606447df8a0d8e1e122c25549e982b6068c0d0943b1f4e067ca3a83ed0bde136c4be87830a1e3b840a8815d1e09209ea01883328ea212c2f78eb3081606442458fbe8be300bc0ac832901c20b0c1a183f10c72165c0d08585034608f412185f11052209c415940328e6235477b8f33287611fca3e81a3034250ec506804f13d21c3c255848b1f563f2477295a30bfa3fd24f4cfdb13d23efc2fe95a320793cce2cb858d0b0a164ca6d8f2d00be56b490794e91dfe22ac7a54ef7844605622f8c15906520b0c1a183f10be2017c02e805b1eba3c349078dc584463eaa2f8c159048600bc19482c306860fc4042820d044617c47ae8f331f56483c8788f0d02ba3b922f8c159054a0a8c14b8223041a090c19482c306860fc407081a103463bdc25588d128e6102c32686590be20f84a1d8f251e8a37147964ef782b20a9415182970446083412181a10346122c24685f128763c947a2943705123a9a2f8c159048608f4161832906860fc407085970b0a11fca3e85f113d33d147df90f11ded17c61bf836d06ea05745da8beb18061c941eb828f241e) (q (ReplayFast.packedGroup 6 0x21de3c28e95009621dc03a806f00fa01e47648e571fda12347cb892f0c7e079c4a28f1b1fda16342c2859321e20b743dd8ef3206a141c80985370a2a138c6f7494584463eea497ce9d1cad21de42181a3034207343c28e95009600ac1f1849f1fda3b24246943b1f2e039472b82231f7653a44a28877241e111243bc3e31fda16342c9853f1e36147c54748438f0a037474a47858136210c76488770f0a395c43dc20d1f2d21e62b4844890ef3db403a80328f0b210c764809b0f09210e04d88431cae21dc2468fed00e2038243bc8771eda02e41bf83751f2e0a341378bb690ef210c72b809b00de0382421c0b9093e026c04080ec907f483c333858d0b2601f4a749413084e14e2418c079062a07e2413c5cb03591e1603580e08be35494a3a452d8cf24fd4a07451b8d0e1cd227dc3752855126e7cd820d1ee1124e0c1848f091a3fc2194c07d21c90bc62b685ec8557228c1e8419ba9d214e20c1c5970b1a16142c98ebf1d9a122c75d412b82563d441138f688257083410a8f9282171ee43f0409f84463d52001c033001e38ec0018e2900ea042c1b6837f0256042c01980031c5201dc03a80731c6e38ec1bf8375041638fc0998e5b051e09c43d8809e8267007400f866119a1042e01980031c5201d471b88271c75027e7188e371c8e16341ba837b0b26398c195853f0a3e0bfc67740039c7600cc0018e4700fa38dc4138e3b0066000c723807d00f60dd405c837f051a38dc1378183039638c4712809100ae003c1b681330c72027c12f810b03cd060e7c08e3682170afc2c285930f7643c416e8e4f1c5a141c72f84e301e2058401b8a271086042a099ce3b0066000c723807d06fe003c1b6812b84ca027e79895ac801b11cc1324003817203b40c18e3b000609cc72d866d04d2126c7278e25085a390c09585f08007027c24d8e4f1c4a10b4721803b006638ec712849b1c9e060c03c8e31001a07cc1bf80b906ea0a4c04f8057000607dc00e800f003e12dc0958e43012210e44f38e531cae18ac3478133115a086c2968e3309b61914a1f86c503ce38b4abe85fd1cbd04ce32983db28e620dc407840d018204bc38f8a468257390c39383288007024402b800f000603c4716943f29a6063427d84db1c86397c319852d115a20dc060811f025204ac2aa8b36813f02e4076400d817203b424f8033030601e4718849b1c9e0f6c71280911c46015c0cd85eb013e056c0cb818d1c7e38b407880371336203c006881510620bc441c80c50926124424a8e5b055604cc2cf80a0826717840998904855738ec0df83cf19f904ce336889d0a3604cc17981fa813f126c72785eb0066060c03c8e311c4a024402b819f038e0f3404f80c5297222f41558e5b0cb22c6461f8125081d0aae01980571c4a0244062883f10f6060c71d866d0556539471d8e2506fe0db41328e57048e327204fc49b1c9e17ac0cf81c7079a00cc0c180791c6238940488e3b092a396c33687851c5a21e4155809f10ed21e67128e3b06fe0db40cf94e504ca395c1238c3315fa048c0af8c99069238fa3c2c00f287e534c27d84db1c86397c01d86330a5a22c441a88790556539472b824708ce212a155c6fb0e4e0aac1238e568a5b54ac72141838936393c2008e25012202e471d803300ae003c1bf8375033e38dc146807f0cbe09bc0c180ed0f0a125472d892f0dea14b40a982f303e2218ca01809f1c5a50fca6984fb09b6390c72f803b2a99027e4198037013e028411e82470486116472b8e330c8a559a49ec9050bc114b62c683750a5a1fc2497c729104f083c729478584de197c28680c505e652e40a988bd125d126e05c80ed006624f471b80791c6214542a0858d0b26100429b8e251c760dfc1b6819f093609a41398e5b0f0a099472b8247186e02fc66947858cda541224dc033127a38dc03c8e310a8216342c984010a6e209c0f9849b0a2a389471d837f06da067c1328e57048e32d461b8123161206fc65f82a90986336a24dc37f01720dd4149803300f2389471d8057001e1e144aa8243093638ca4aaca7d1c6214542a0840112aa51f4223478586fe02e41ba82930e4e1a3c01981f700f238c428a8e2500ae0074007801f06da161411e825f0c8a079c4aa87850d89255622c84731c8600ec4258831106a51cc458953f0819209e01980791c6214542a0858d0b26100429b88271cb612546884827806601e471885150a8216342c984010a6e38ec33688271ca6130c68f94e50e2a395a413c66d1c4a209c71d493d8a8202e471d8033001e0dfc1b683750b0a164c0f5826f051a56b4107820b1ca638fc798863f21e209940f38e2d05ba397c28384e301da1cac68d82a9069a33e245ac78f0a69209e21787291c8617c6a72832993ce395a161c515153500ce0ac80eb0065056607082c30be219b419481591ffa24f4a7f415980660b0c19485f10cda056407094ff104e191402281e7044a0d1c7d748278652056410d81308653209c4aa82c30be219b40fe8269116a1b4401981cf065207ac5028fc91dca194c0328091091a5472502c1a303420b0c0e78a0500561834413815912aa1c842f8866d03fa09a4a7f8191116a00cc1b6858d06ea164c0cf845f281e22c4046821b10f2235425885db038e0f341eb82ab29d248141a2823d0a7e07a40054a05811600ca413c2c30066) (ReplayFast.packedGroup 6 0x99243dc78f0f81211e36187e2907f0f2437487ee90571e34a7948298796175c3f987f10dca53ca23bc3cb2a210bd61b083a505ea0f42236c3a5053208b41e8836505eb0bd413c435988da11dc2cc43098c820662183c30906b20c1a36ec68b0db9180e028955e8b2f189c423417b80da03cc0bd81548a9b1a3c33586ee89ef15743e2449b88e61b121bdc07301b10b0e026844a82670f3c534412b892a3f8a051c01f290d027e06e80328113190c22240578112000e04f800302560dec32b803300fa00be04f800306f6191432b8033001e079411e813303ce0b7416d812b00ea01e402b837f0b1a0dd42c982c3044e3fa47778e911e2e3b14018815d014600bc41f8293204a14fc81682730a99028e0488fe90c8a0db42c28495091a40940518ffc8587027c001812b06f6195c01980750c8a003c0f2823d0266079c16e82db00f2015c1b685851f0a3abc1618edb1cf23c0c0488495091a00c40ae8f9b1f12028e042868f0e4e20a441987e11306028a1bdc37b124a3e4a1bdc22713fd000e04f887b000638ec72986571f1900be347809f06f6164c095866d02664814161822704323fa47628f171e7a017c322865700663a4400f800f005e0244a4081e705b60b74777874302ba54bc13480c5297220ac04242c3813e04cc7818f851f26504411086531e52102c3228657118600cc73c882f001e00bc042895f02ba3b6a099c1330452089c7be41338c063e4a04fc6390b2e073432b8033003e04cc331809f0d1e1c94a7d409f8b2e195c43d80030586027c7cd82231f7d027e43d85970cae000c1618033013e01f4485807509ee125424d490b9b8a3e1227bceb304463aba24dc65910f6165c32b8003058613dc017803300ae102c461882f0936021227bce79044639f224dc5970cae00cc43d80030586027c03a807d0266126c3d784f70446058c78142c38f6204ce24d85970cae00cc007863903ce21ec00182c31f46088c1068fc51ef204cc3338347125d126e43d85970cae000c019807900f601cc04f8133093600cc02b890b041a39e475782770122530c7c2490b9d023d423c1c347069e054a161c87b0b2e195c001803305863c0c7378223041a3c14780813300fa01d478e8f0d12b23a8a161c67f0b2e195c019800f1e6218e40f3801f10f6000c0e6858d06ea16141bd85930f0614e448590f102660b743f885070e86188c3579163068e0d3c497849b0fd2255403b82c3041a0bfc7c2851f1b252556019807f084603b2497c37f06ea01d414981fa921718e42cb86570066003c0f3801f10f6000c0e6837f06ea0dec2c98325013e01d40fd82930d1e188c3ad8742813f242c04f8f50921708341088f7c8f07165c32b8033001e18e40f387bb06da0dec3da82eb0ad215bc3c14657809624ba2cbc87b128e165c71d8e33042e38fc907887b042e38fc718858d06ea16142c987bb0f6e1ec429c8e4f1cbe398c3f885170cae1cac3928e4b0bda396c2ef87e91c25195e43d8e4f0a2e16342c2865712aa392a32bc423085e391c7218067115600fca8f459790f6251c2cb858d0b0a164c32b8f291216483c77f805b0f761edc3d885391e763d247a581650a2e1a1c4cd8423085e536ca328f2e93373cec2c68585026225562f687230bbe384232bc21d04323df44cd8657107f0dfc1ba952f26ea53a232bc3750b1a266ca158f9b241e3c0c0e48667039e18e41bd85931f4620fc3db86570fd23e1429f8f9f0e860f6c28f873b0c6a25524cdc667039e33443dd8a2092ab52cc55786890c45251ead68f512b623ca227bcf051d663eac7d98e7d02ca13da4a2c955128a394a40ec81d128d25564aa8f69040e3cf24aac21504423c924a2ce37041238ca497c64504b6079243dc08702b121de2728d0e90330454177415981d603940ac454d8a3e34421f8c6690de50b0e2c985850a0a163408e85371eca3d747ac8ed701c31454270816116c502261f8900101123d040708e57087a408410d8f9681c321dc044c089001e012c070408985860b94044902107e2400421c901308463fb421e8e5700be0b0c779816b125e3f5c27087a91032095a161c3f120020224810843d1cae108c7f6805f125e3f5c01a8439202640d4a6e88b7105e0b0ca9a8ef285870fc480084392026108c7f6843d1cae24bc7eb903529ba22b4a3994ef207222cc47584df0b26161428190f10f063eec0ad82110a9a3db428a8944811307344978fd707e240040d0858d0b0a164c0d1887b1cae10ec21290131fda255481a850309be266c3c1808902f600ac78d959f0585266e1f8900110f6395c21d901312aa24bc7eb84251fda194c31581cd03420db41bd81a3033e3bcc01e8941115a51cc0638f1b00da00ac30681e705d606141a3814e92ab0fc4800887b1cae10947f6843b202624bc7eb862b28aa3eec1728ef3241a084c28985151eda40e44a2d2671e3524be1f890010862395c217902110f7089c7cb478581d200ca1f8c3f10f0a039474a43f19cae0fc443bcf4104323e5a421c1a10346073c03e802a87e31e1474a88771eda3e5c1f880db12890fc63c28e950346012c0d088431f2e073401583e31fda21dc7b6837f06ea3b2414683f09087210c78d89551f2d210e43d8877023a210c4978ec892ab21dc7b6806d128b083472b492f8172021c03f487b80e2395c43b887b1ed9))))) (q (q (q (ReplayFast.packedGroup 6 0xe12a88c23327ce5416130804b145153ee15c94f38eb24ad2a71c04503cd3da634a8736864f1e5c09f832706523da2a6fc63f04c5534ea698860a9b71d9c3ac8dc4a9a756741e854c3a97e4c4a665c3af199552ee2b587c0a973014c48a54b3825e171418293bf03554f8e1e893e3058d34c6a598d31067635c2a59c331066a34faa50c7670c4552461328261290f012c3bf547f87ce0f842815471809601241735465871609326e2c6eb1b89516e33686eea87f1d947e4543b801e04527fad4691fe950e6175804f05d150de7f487dea823172c1db81aa904f0edc41353ff87fa0444a0c53f98b5e12142c7850aa7eb011c24053e58ade112a779cef31ae20ce45a253df8b0e06da9eece610fb239626f2c69f1bc94f662088448a7ab0e941e853c38c7e18ec17653758c821b32645c1270246322a984c84f10a94af61f99418a573051ca3f41df83be0bb2959c1d1039e0a3a90bd31324de092488051bfa77e0c027fac2e71fea07928b9d3eb03c93b5e2b78ed6a2df1dec3f54c9985621da43ad8c98a26b1f54a6f50eda10e057491350eb899a1554872c5af07e6140a83fc6110d8d40f60a38141005540e68128079051940d61ca942e9c9f1f4c727502d8092012c176502585260a34810c66d29fd404e1ce9484a01f16cc3f186ab1d91402626a8598a003215442781729e1b0f0c7864ffd878a52ea7fac2e70c920baa7f8c07b02a93fb61168fb29edb17142a28f6c86cb21641b24fe985d219145594fe390aa213c0b84fdb92ba1faa76dcedb0f7d010e02181149faf07ac1914fd38baa06da7e6c79106493f262b78fc58d0e1f1a7dfc5af08f93eee2ea814b036d3ece36c87a09f57087c96b4fa7877e0f5a7d1c6e50fdd3e7e2c885830a093e6e2eb93e09f2f13244cdc5c513353e367c692792612423a7c6cf8d042a088492f4f9392522472764c7cf21721fcc2eb86691d91388e3e7839b1c4609842c282dd0fc93d661cd82cd1eb13e36835820920f53e261ff9163009a097a7c2c6150c361bba7c0c017005204523b6c39b0eda1afc3ef4f798446089c10692e29eeb082c83f4f619ec221527b8c4d30f121d6c73e4f6d8992266a7b4c5610a753d9615883209ec3213c0ba4f5d891645ca7acc25507093d467a58e41044a39527a5ce3d1efe08a47ca4f4980da053a7a2cf7f1ea6084471e4f4186f2097a26cc4d90b312aee3fb8aba85a70b4c1c24f3d8ac23bfa79dc2b10f220c8a799c06d02a93cbe9d1952d0fdd20f6037883c9e4b0a4c146866d1e3b01bca7f484d910e213244fc3c9113d3c6e3c890b8986f1ad461b4f178a8a4f7a786c79702960c92784c12306093c0e2e594629e032044a8b4effaa5a45640fc80790a753bde093877b060d3bce1a0833516713bbe1ce8ec49dd30e2c5d34ee58d722492771c8ff05d9043e3b5810f05d93b8633487a69db71dd436887ea9daf1a1c224489f8dda1bac44f4ed58f22055c3f04ecd8d76098a414c7f30dc220a2764d3e128ad3b1635b87e29d7f074c7354ebb84660f24374883f1cbe19c49f74eb788ce4d3a759c57d27f13abe1cd81dd0ed20ba2755c805184d214642887da81af068415993d881ab035c06a4ea783da45bca8c92cc9d4712d42804e9d8e76207274cc07903f93a569ff86a29d230f1415886871cea52c43c88e670f8a470c37086e521720c8c192856f0146520401481509c4b16bc7124e8d86f20dac1bf8e5a9d0b2dac0978af49d030de41b582e881ab03540154473889211cc2234d8d967236340928c589cfb0ad43a1481d903a17f2559c2e905d6013c0f24ab195622acc3114e798d36333273ac2b50eb65142738c5a7180139be3c795409cd70acc0154e678ed21efa44fc39b27b24fa415a86228f434a541d9889e8f371e843cd4e639c62003c02394130891397e1478e530525396e9f4958b0709395e0258f309ca701d4a7f4e4f856a0e12725c3e107c61102723c12f034d390e1c293e9046e188a711c39b1c4538fe0ee82629c774f541e84e37809a0ffa719c02102a938c6225844100e2504a716c06f03f138a6119839b00ae4f7412f4e2587e611f21f8d0b907e21fca711c2611c270b341c24e118bae0f2c3fa4dc58dda188a3cdc79b0c45364e26785029a1f08dc8744c9d8ad23272677c6eb21d1334e45083d099a3216c2d14ccb825e17140d54cb5821e1422653c2332799327e47f81e5008a112a64ec3f30a113266311879503ea0c8a3a3c74712251e563c587950c4530de1cd81dd046609824acc6e30dce188a286c0690a1915ce1dd895888b715cc22d49558b7225522cbc64f0b2d124e24f849296c7017c205434387220d0a59bc4a12b1d06a62e281a8836301cc0d847cd807a2502346c7cd0d1924be2b5892e924b0e744924afd807e43aa54dc6492b4517f601e85fc94fb19ac8df417d82fa5452539c06d242d291e1c994a0945318fc0f34a2780ce22aa36fc4950e061964139868b0dbd180e323860290870f8c42148ff80a623fa512c0532571288e3c587952b4128862e783c50fe128362d584b90bd9282699a81652459281e3b58506940b1ba43f949ff9d1e3a342cc499ba8b606aa4c1c37306ce09824afc5c5024a06aa4acd3e507ad25562a193de8b47113c2d1857a925f15f42c3876b278524963b287de81270a3c14980932579242e1b983670d76) (ReplayFast.packedGroup 6 0x1c1c7ce5157809e455a24dc7d50f9e1bec39087151c9a126c72c567f8c56539ab3ecfa50e763e82aafc7d50fa60f8caaf567b81be3af2b3cc0df1d6959de7b180691fc959d63ea87d3039a0f843258622ace718bc26f845d07d559c631586291fbd59be25991628be3117431885f1096159b61a6942e84eb0ea41c482af07a209d4450566b8b960ed494a86db10b23f6ab34c4bd0d761cca7f6c0bf1fd9227e3e8889ea90b0e742d69484accf0efc3f856658246518c1999000a90f0b74a43566388a2120a495c467007624aab30c7172619597e01f81d8acbb0a8c1e8565b824e2182b2cc1d7067e49bab2bc58f0b02140ab2acd650e9e3832b29c5a92a86140ab28c223043a49eab27c0e5090159362d78502a877006ca1d564b872a0f5ab12c3952c4a0f5ab24c4bb2c8f16aca6685ecac8b0e643ef564386a23f22b20c6b71f75562e7dd90b90d56562ab1fc3991d8958f61e487eeabc315a433f8440a1d31aac8744fb3817e3eca814c1e103c6003c30394fe9e770d1c79d4e91868e3a424a5c065129539c61cf95e09c8f0ebc7234cef847633ba26bc5a11ce10aee15d84d694fb01ec53e437f86fe015c34a836d04c921ce018902888db21cc2364897875a225a049d2b3012513c603984f0ac770ec467555978436080c97e5083a106584aa3fc7970a69432e3b5947f2b2e51848658508ac730d9c192410f869e043a849d08b040e4b4a7bacf7525ba08348494f7584463dd2844d089259e08449854c918b7a16fc2dc8c90ac6f13e47df56358c8e0ffab19c3a912bd58c63398622ac5f34742a18d20ac5b36ec2a18dc09913323c2a18c889c6f11ec71b562ba4ce14d2b14c221040e4bf2b0dd61b26824234114930eac4f0e743f2562586e20d9c17440f781ee0452b11c20304324202b0fc1cd2c3d58862b78448aaa33e347098f951c7a3d4610a8f529e973d447a54f7989a2554279ac2b51e693d467a88223044e3ee27b2cf791ec9587e0e88260ac3b19143665127848a090c893561bac36088c11290b4ac3742641139368ac33422c10892d2ac2f18ec31f82e89b6f16842ce8dba968730742a48ae496832d0c5a085471b6d2d0e2a48543168558562cf859d17f933d61d98cf4ac2749dc96a820721193de67bc9613041e089483e56139ef24214105909a8c33182c30c56118d621adc1ff5083ac22420c1019072ac2308641069268ac1f02c4015555185665542b06c6452355282e3038a0aac1716842cf8c049c870e6c72156098b42167460d4eb79d6e4d82b03cd7519963702afec29d1f1938de3218e36986730ccafe560587160e345d55603a83a06aa709c2d71c254b5e96b9603041208848415603a0e6085493452d7a57642d41039302a11f0de41b582ee9ecb3d9496692d7045241ea7b2cf65211e084c8434f65842a0844988407580e601d47b25601a7a6518a735d3e91cd60e12affc27304de4c12afecc3d052e30d2181c3a506054b0e1d692c298670a741518c32abf738cc846816923b557e6917908d02ba476a504ca09211538ce987908702d6474a290c5b90a41006600c8e3284eb0ecc0ce8274a9431d64a50500f8796403a7ddc5b11f754a3e94787e9252157de0f69218abeb0ecc4af55f1852e57c218ec19f063a06daaf9c6410d910936436824cabe308b413d55ef83ae0a948dd55ed91fe52fcaf5d4af090155fe2c2957f00ad09d69e9888707de069c13a8300abd3075c90355e7a46652fc90355bf8c7219043df4d8d99163632742c3af2b7d0c7618e83849917322c74255db87963c6c14a8154863b0c74aed54d3874a534aaf2c1951f19578e0e98027003a054419555e18d7e577e3b087deabbb4a74a5f87dca01f067c3e893e9201d576e07c87410579576615794b3875e52caaebc19d171d57562d88502aa8319043b95309824655020b8c1712612069aa10c079284142be10490aea2df0ec48b755d3a53a52fc3ef55d18762172c0918fe39fc606aaae7c79702a157361cc95a38772568aae5c3991a09386e0838e1aa54f4a9c7eb55c58f125712ae4c7450f79571e3c4879328d557163c995a0ab8709ac18055c1820e13aaadfc85511163c22aded4c910a536561d783b71b295326116838f102d3c2615783331e113f5e1c887da9cf3184ca644e1b90a621fc1644de790a6215c40b8871055a3f5c13c4de59bca379c671869d1c3537966f286991cf137966f28ce091eb0e7c47a55bb865e38eaadcc39f0709534e19794d2ab6f097c34795b58c8a1b12ad9c6ad0d7e1e6a764c3cb0fa2067c9f48ec9280953163c794c49d573aac61455b186660c12764c6ad1d9156bea4887deab5b0ae419142c7855e0b1a26bc4d70e85524e1d8916f0ef6049ca49516f8b8645ba9f1c2af065e4f8aad4c107182d569e00783fe908f0e7c42355a58ac21e5c3e255a386920f5a682c5b11a0953162ab94c4ab3f1adc3ee559d874a0eac6ca558f824a05caac5d567105521d643a8898aacf16ccab354bb8ec652eaabfc6952a4555f61cc87e0aacf1af4ab0c7610fb9030e2d987e30fc21aac35e80c2aabf1994311554d86d20c927ddc7630fb90f0e1e18fba9103220444c53cf87721e449e75541875e221c9e98301034e07ac05c828caa7f1ffc6155535851a07ac18055338ad21f1aa8fc3a907a1547632294e2aa2f07cc1465515856e)) (q (ReplayFast.packedGroup 6 0x1c3c1388d1480d7028cb4887d50f9e01ac7ea863f14f201ac7ea80a31f9e1f543e886df0df61c04a838fdc8dbf028c7e78eb91fba122c75c8fdd0cb2028c36f806b1faa18fc7e796910faa1f4c0e68b671c8211944998e831182102c02f8e4a9d731b7c34a806b1faa18fc3ea83810fa60dbc0e686610c46005c0f2826503223d6c7c1820d1c97036c7224e4180d63f5431f81cd1f06390432686610cce3f747ad868b29d539063ea87d30c461a1c5494b679ba229d433e86228dbf01ac7ea863f01463f3c0e68eb9091a2d9c45e86df1f052d9e03287d50fa2102c422864d1fba225634386ee8dbf12343ea87d30f9e1f4446a8895095e1b7c7ee86610c46061e54a87f9153101ae0518fcf0ca601ac75c8a8f118224847c18225044e1c847d48e4528aa59c433c406b96ce194c0518fcf1f060894113820f0e423ea47228f5b00d65154a7496711fc219e448c9473080e289c28785131e163f440c38e1d862a24325b3c0a31f9e122c2468fdd1d720644560cf5b041e3e0a547c065091a514a53cc97d1fb127fe051873692fb1a1c36249618faa1f4c3e781cd0cae191474986230cfa1b12496c62b0c6640aa472c401088922ce0728264912700ec81847cd81ca3a5a3a8c45d08be3bd432b8e6c81cf1a1c72540a381ce1504051840101d6111a2cac2dd1f3e1dca21dce59044e3e620c9c5131ef5039e05180e7032610ec3a287c6887710ec07380a31e9514f64aa88e50bc1064e29e80a30326404481587ab205d064e07381930b2a3ed20c9c0e70326039c29e87510f563f1a3a8c22908761eac73241939f8608947d040e78a7a039c3dc81930f66410a0c9c0e70f7214f40518751205e3f84329967101d6399444986791236500c2fe94e71dfa136c0c991570f99224e38f8fa48f9b028c81786531e4603ac7328fe10f72160c3e787d10b2217ac3e68efd0a1613940ae8b6916ce1fe45b247cd81d639943dc96710eee0b6c32282570e223f8433c891b28065564a7347518f66039e29e80a30802404480f86530f5a40747e890110c56039c77685fd2806246c33c871f1f21039e3bb82db252e191407384468a7b130c29e46978c561cec33c891b28065234b3f952b07d61d4434b8e588e97531c5134595844a3e4229ec53d0146165480890271f2a028c3ea87d10e96516c7b5474b81461d2a3bec7d920551d2e106843b1ca9165629e8595203610ec72e82271f391d1e7658fd900ca18acabc45958faa1f44377866d0b2a083c10a8e3d08763e422cacf67087638e41138f528a7b16543828401014614f430387470eea160c3e787d10b221d2c3df87770a161fa47108e0d0ade15b45bc8e1d100e37341a68d652caa041c77d4777809e43ba3a5c40101461d2c3a3c775088e1ef436ed4550f891656051853d0c0e40443ea87cf0b2a40ac36e889320451b763f486ff0db916563f487b91f720dbc1bb87d11f2a0f5c38683cf1b9914f6051853d0b2a1d1c3a5c7b90eed1d1e0e687d30faa188c00b81e701461d1c3a5877788763d2a3a5c7d1057e0b6c3a587091dba3e0c74e8fa08e971fa45624747802e079c15f87751faa40ac39d881d1de20b6c3df45958c8a165437f80a30e0a408a2cac0a30c8a189432d8595204619e448c9473108a038c76545958c92189429e80a30b2a40ac3f486dd8f9e1f443ec8e208b2b1a2c32d83db0fa219e448c9473125a289c422859510221cec7908ed100e61d1c3bb86dd087609a473081fd042a3dda3a3c97d087639822cac7e9158114f632d8775014610041ed858b0b2240447e885350c5614f43228649202e407437e868b0e7619e448d8919122651cc0e58a271ece1f0c9028f148a7b18ac3ea85950fa6162c2c187cf0fa216440e686230a7a405c32b86c513fe3e4422c803b0e121df4a3a453d8dfa1a2c4b18ac515561ddc78040a38faa1f4c3e881cd0c7e22cc21c84c3096e1304b49867f0c461bbc0519017203614f480f86d38fd21bfc562453d8f9e1ea480e86ff0fb22afa051c1cd0fa61f5431f8623004a028c2c180171452432c3e886ef00be1f3c29e87cd14f22a3c32c83db0f9e390436a86d308162a54546896111761d2c3a34a798f9e3f7481984df14f22a8434c8aa28f9b1f3482087a9207d1f360e687d30faa18fc31187cf0fa21f343d490370dfe2a3e55f8ac50ff22ac23e6c25720863f841728efd09c21bfc550453d8802162c3e885910eea144c29a853d15562abc36a8a8e8a7b3f7480d9033208200d431894ef1176500c29e87cd207e0b9477c4e418f9e1f445458ac9154a1a647ec901709c2137c77a82e5206d22ce31f88b31c5f12dcb4948b3927222cc72c4939a406039e1c0836f01cd22ce72286311c823984722863f0faa1f4c2c187cf0b2207344598e650cc61ebc31185031ca24f7426f8aa291673984722873b116638bc8788938a41b19fc31149398eea10e43e048b39cc217f427288b312724f743a84e419c8a0b943da8e2f1ca21edc3d48e411cca144c90656938faa1f3c39586c4ad2316542c1847f0cae11f2b47c42d1ffd039e0738264ad1b0e041b781e103ce1914132568baabe073432596312d133dac1068f94ad0f58c47a946a38d161bf435156859c72083c71e555f839a18fcaaf5683806a5602b18c7d50fa60f8cb1846a1924e1d1c35046978d2e001448956818e42) (q (ReplayFast.packedGroup 6 0x108437ec2271ea110ee040843a82671f4c3e7864905ca04ca2cad4031236165a210c58b0b2219cc49b807d2a020c5ca0984210a7110ee33b8f4a884b09a413883291c71002600384251f963fbc3228f8708763fac2ca8e49008a079c15f86fd1fe61c241128fad28aa0b6c7fb80091dcd1bf62ca8e492c1a08f432b8e87007610ec7f58f870e4e12ac22c946f116220d44258ebd032217e61078f5e8b2b10ec7f584f1844e3e1a21dc6451c5d10960e6955f0876408c32296311f2a3dac10684251ca910ee0e684f12c621914212843a89e3063c7a9821501d638f20c7c20f044e03ac71c40a3800e07347f2955f1ffe028c80186452c62061e7c5820f1ec5028e0038fe52abe3ffc37e80071fca557c7ff80a320163f3c31581871ec624dca8082f3062e3c44806873b0ca23e2c38a8679123253f43c085171ff610a41138e4c830f001c7f2955f1ffe083c7c540a3800e3f94aaf8fff0fa61f3c0e6864905ca58c405181338f721652051cf6304263ec2035c7d50f9e5872004c62b0bfa2074a0185f92b0d001e051806b000e04cc7ff86530c56061c805818f200600242788e8b295e1bf416d8eeb0bfa500c48d8f8b0e2a19e2278c0a32d2201ac00381331ffe061c805818f0012400c32984f1252e0b6c37ecfb1044a3e2a278c62b1126500c48d84672016160c3e785911dd6142c2728cc91bb61a6c33c418f8cae19147c58227044a083c7268fb11ec6011442487772d1a40344b08eea801308f403580a3000e04cc7ff862b20061d2c803868b0dfa002474584671d2a224a004c0070146400c0998fff0e96401c37e868b00d6061c805862b0ca60f6c0e6804b1f161cc41138225041e39347d88f631092403439d859712362464a01891328e617f40048963081a289c4228eeb0a1e3c44760818f09e11d2e00380a3200601ac0998fff0c56194c7c58227044a083c38a8e4d1f623d8c424866d201a48143a58f10830f061c7c54747845239320c3c227044a3934a2a8fb08267028cb48863f02661f543e7897c826718fc003806b014610043ea83810fa60ddc2c18591039a400c0c390070cb21a2c09986230cc6199c8068f632cee1d1c7458f8b051e09c4106820b1c9a3ec406d945521e23b048058eeb0a16125443b4747839618c41ed8893115a51cc40894d50e763fec3da900a8267001c0519003030e401c7c58703002e3cc41c0836f04ca0ddc3a387331f620f5c09941878d0e061a3a3c00700d6028c2c187cf0b2243c4a438eeb0a16402c272852d8fb22a8a0c3c7d50cc21f4437740078faa1f4400381870cc222520c3c06b0a5a117422f81872046195c7494187800e01ac296845f0faa1f4c3e787d1116e1d1c32b86451cf61d447349481129612340c34747800e01ac296845f116e194c22e877d0df624b424687468efb028cb4884ab204622dc36f452d800e028cb4884010f9e14b425589ff20461b7c7ca81910e363dac6f4820b088a3ee4a2a877c93ff028cb48852d0956001c200838106de1f4436f88b701360994222804522e51b7e3ea838106ee1f4437786f50cda0a32296c00700d61bec29689ff0cae3a4c36f88b71cd124b63298ecb00de3ac43368227044a38ac75a8849240a3b4c752956d144d22de0c88751116e3d4c11380db1c7122de10a820f01b638f23a8ce7b041e39da36fc62b0ca6531c547452d81461cdc03586fb13d200ec00386450a5a3e5436f8ec703223daa36fc06b01465a442c187cf0fa21644106820b1caa3ee4a2a8777125a40ac2858ef128ea13944588ddd1bb623543fc84b080df3b1c758820f1d59001e035800700de1bec36f90330cae3a6c34390270a5b194c315852c8dbf001c035863108ba1b7c72e805f006a51d445b9403105e246c3a88f9d044608340428fc11ee643c49078ef902ba3c7a3a8d0270ca655a236fc06b08ba1a54037800701465a4439886fb0faa0e043e9836f039a18fc9018b67091a1b7c767406f800e028c03596910faa1f4c0e684ab2066117403790270c7e3e7438d8a83241901be035800701465a44255903308ba100433b87131ba212342228ecf008a01bc30381e507020dbc36fc0db04c901be33b80a308025a44222858b0b223e74112820f1f823dcc90288490a7e3c7c820851f1bbd001e051806b2d22122c53c8007126612ac81187071ba2028cb48806b080229e42458007126612ac8118707088a117c74b87510c0e0e041bb86df00de07f406d82928ea301ac22f80a32d2212ac74b85830b223e641128fbd0eee521c2858751206e13946f844ab8faa1f3cada400781465a44035840114f2122c3ea87d30b061f3c2c881cd0df6390432b86450d9a08f400384ab28d629d4222845f1cf6089473f877728aa142c3a88e9f09ca2a32255c06b0916195c05196910faa1f3c32286cd047a001c30a84ab08be39ec1128227041e39fc7138e770eee515402286710ea23a7c0f38ea112c30afc74e44ab80d6122c32b80a32d221f543e786450d9a08f4003862b12c251d4a0184aa800f001c74949618c8a195c01e803b1cda258473d8777044a39fa255c48b11a612aa720c0a32d2201ac3968a7989161f543e981cd0c7e29e43118a7508ba1a1c3ea87cf0d8a2a4c3878f9894f318fc24587d50f9e199c33d86c512661b7e1c08377051e1b7a499c45d0e02374236fcf6f1f32) (ReplayFast.packedGroup 6 0x19dcaaf86610cce066c21b837c870712342458ece86fb392471e8e5d1c721a2c245827129ee4aba099c76b0f8d001e34a8007000a59d433e8008800f001c040849f000a59d4099968b033611242c585910cc2198c3338535062e0df41068f911f0e3e9424585131be90df62c585910a6a3d7c7b3848b032637d218bcf9d041a3dca0cdc71b0e023e543308f9c826719dc0038081093e0014a5c864b039a1124b18806e80971ddc2834007800a001c02588ff0d2a0e041b7826501ba1b7a037c08107020e0c1bb8f4b044e5542025c00508661a54004c49f0e6d001e002841b093e10cc04086952cea193447f838106de099439880070e36089c1068f6b0ce23d2ca438feb2056409c81783db00be18bc245868b0e76102c548934a800f0014219849f0d2a1cc447f838106de099420d80812cea1934a5c838306ee3e1c7ce8f9507b6017c245868b0e02189c2058a911e96554445d94870ce259f44894005800e01bc49b82f300fa19ccaaf80050102002424f837706fa012ca09844b0a5614a42af85551e320c944398ef105b6045a025c1cd000e01bcb188625126e012caaf80050102002438981332d06500c48d82271e960c5c7d286510cf104ce21d800480df0014003955f0dfa5a22035c20d1ed5012e02580072abe00140e68f951f32085432296868097001caaf83e3000a002424f96910fa60734113820d20463dac255806b0ce651aa003c0050102002424f8445000a001c7e580350012127cb4881cd0c7e01bc7f7863108ba51d44588929009608f40cd8ff30e2e04ca0cdc7012a15012e0038fcb001201bc7f7845d000a00d43189475115a18fc1ec87d50fa607349498f31002e188c333877d1ebe3fdc10882dd1f590016004849f2d22001c3ea83810fa60dbc0e680050c7e557c7e58e492406012c0378fef04ca11740998ff316ce036c0c741338faa1f4c33086230d0e2a0a037c009093e5a4434384aa8097001c002955f1f0e002424f96910df61c6c2558fee800b001c0028e49000e3fac7c385f9000e00247e58feb00963fbc7c3806f1d0e127cb4881331fe61cc406d8933031f123c75e4133800e00247f5804b093e064439b86de80df18ac49589e70bf23fcc0c88ebc8097001c7e5862b0012127cb488657095601ac7438f870df608f401d845f281e22c4a0188351236212c75e85f903223fcc3278678800b0734002804b00de396432296312d09028e1078e3880df028c03787cd014604cc214806f0faa40cc335862b00121f44a079403123641c403886790caa063c7b7406f87c61f543e981cd0c8a58c4311866b00dd04ce1f187d50fa607347ec8fdd0c8a19ac31140a3839a028c7ec86452c622b02051c64f00121c1c31586791236500ca0781cd0f9a195c32296310ea1012e00283e30012127cb4887d507021f4c1bb85830b2207348118fd51caa195c3228e932c62188c7ca845f1ed619ac813828f04e210a4208808d041640446848b171f72151409985031a0d0016025800501463f5406f8ec701ca3e544f38e928147028c7ee8429158207343e987d507c619ac31186491fa23f7c00487130c4e01c449b82f303365404a748f0b1fc2194439d8517123d066e7c182251f51028e21480a300e2063e0e696310c9224dc33994131076162c2c895010335028e004845d0e261a541f1849f2d221f543e985830b220734037866b0c4619240518f7708523d9c28184df0e6e3762051c655041e3e8405184291f21028eb399403084101be7b9820f1f39001602583e300121f543e981cd1caa397472286270e2619ac1ec845d0c461924730806f2ad2246c48c940329fa5604b3983eb000a394435085ff2d0a19ac49b807d05e6504c28785290f023992037ce550caa194471c8e6500fa53a47a5404b814638f400480a31c8a11741ec8e550c9e189c38086d10d2a0f8c24f969107020ddc3e7837d0b22109449587311a16389c6f4806f051e012c7a580772a0253a4049813301fa399473082db0d2e1d3c6a440a380121c043688695093e5a440518627031e1cc42cb845d125610a403780db0a5a3a3c32485951d3d01be368838106ee0a4c1948d0b04e601ba2cbc7010da20e041bb859701b60a4c194820f1eb5165e34a838106de09947418465048e333a0c7c009093e5a442cb8649031d16562ca9672831f1c043688695093e160c2c88f830e623e8422e8429031e3e422cbc04500121c043688695093e5a441bb87d1039a58c40f28f830e624fbc22e8deb1a161b6c6e8452d808a079411e8627001214b474184650b2e3e4c351452d808a079411e864f0c4e002422e86a3124e108648d95688147002438086951faa11747ca8fd50da2002424f96910b06164439884292022028c324902b031f140c26f8dd88147002424f96910da20ddc0e69631193e3dac9f782711a15002600380a300121a540c784210a5a03ac72a452daabe24e47244421831e028c00480070faa1f4c2c187cf0b2207342108fcb1fd60f64318863f0e9643c40998ee70a163fdc2fe84e5115a1df429686228efb193433086630cce3fcc7fc8f5f0d161cec0e588108e97001c7d6800704463e1a210c0a3031e557c7ca80811e9608342108f6a8877089c7c1418f814610ec33b818f01d63d2a0c7c74b01d638f4210818e8e97001c0758e488877001c27880a30876)))) (q (q (ReplayFast.packedGroup 6 0xa41f084431ffa109479980e1152a2a1c53689f9149a2ab425182a9025e48b2070cf810c36183436289d70c3e03844028a5881c30f8c1f0869909464e5c9d3938523f6038492946498c92193c5648805038a29c2327c7f70ffe07145364649957e2b143fd81c514d118c63c284308c5f0f8c1f08981088d189e4eb87ff13c9187e52b8805150517fe2e685348bfb16b4a7a4595833e16522fcc21b04064c0a109c213265517a62e685368bcb1fe45364597877651e22cac5d10b31164607282628b17263c3fe89868abf13fc5348801158913fe40484fe8a031d8c280452d872e50ba295c61b0c2a183430f852915622aec55b45298a521ff43fc8abe8a532b144018ac88a030f841f395d489ff1ff453844f195422a743fe8aa4895729a453087fd14e210962e9842488630f941f3843089370f8c1f086870ade02342234475894a26f221dc5ab2b2110c62f485e50b3110b61ca966c884b0f8c1f388b48843108453a84a71525108625084a515050fae2f3837d8fa2173c9f043779eea422218bc58f1f7d0b0e2e78a0c808301041614213a68a147c917419ba24604c41219334832719440c3c62b10c904ce18894e08147181c30886c880df50c41e08cc680d70614799404b8436003410f930c801b4d7c10b9336800f16b4abe4005800e00340028fb11f1601ac1128ffe800b012c003800d1ff60014a5c82bf2cea192c47f85830b220b743bb900b0a0e3bac8b184e31f1601ac7ff862900de401c38485010f9e1f441a68e0d1c161fec6dc406f8cd619b43348fe52cee064c806406b800a19fcb3a400d800a23fc1c0836f00d6458c23a800c80d70014a5c876b0096001432585830b2201ac3bb8507096e458a035c005085e10c47a5404b800a10b4035800700963ffa035c4330009012e02580071f62001421a87468097001c002806b009610d472682271f1501ae216800480970014b3a804b0cce001cb47404b800e0014216804b0f763ffa025c007000a10b40c34007800a01ac21a80050096001c0378677026652e2025c00700d6001432585830b22515402540078b160014325806b083e10d42c89675000e19c429a88ff00de19dc8b187d507c21f4ca408ea32d02066c0518e0504263e7480d82251f8251543bb903f09c63be2109c00500d6107c0cd848b091e59ea051c58b0b2214d405182250426122c2478fad1fce3fe475e85171e1e0c540c2890c8337162c002864b00d6107c21a85912cea001c338853511fe01bc33b91630faa0f843e994811d465a046fa819b04273fcc82085132035066e03780050c9601ac20f843522c659d400386710faa0f843e994810b16164429a968111fe19dc7518df50146089422c94b9033609a427f419b9c5a345414e82731b620d14b3c40a39f0e3e942898f90800f00148b1864b00d610d420f806f0cee23fc00396811d46028c7c38f531f3a3e44109848b1efe37c4a2a87771f42138c76e40a3800a23fc037867722c6001c75196810c9601ac20f8435041e0ddc7af8f671ee651543bb848b1eee0df476c4007800a01ac21a806f000e3e441078f66800f0014325806b086a59d4334806f0cee001c0cd831705ca1ddc3e140078b160014035841f086a1644b3a86690a6a458c0378677000e1934a5c82bf11fe1b74051419b800a01ac21a806f0cee138c36e819a86ef083c1128f56862f3b741078ed883373e841078f768147066c81b8fa10d76028a0cdc62903361c8405186790d7624647f78f6f04ae51cc03494d483373e1c7a98fa500d2064e39d94d5291e1d52051c7211c0a083c0c98f5e80df01ac00380052cea192c47f83e10b0616440378437086a408c80880a328aa1ddc81585071de2458c27186bb03360c5c06f86de862f3dac7ca838106ee0a3c813870f04e2346a0cdd0111fd61f543e9858b0b2252043389027205e14d424585131bdd028e0358005086e3e5421a901100de3fac24f96752972192c47f83e10faa1f4c2c585911f72082c7b594810ce2409c81785350e1e122c2898df50a02510c8b1406f883e0012035c00500d601bc051968b000a59d47f586671f0e08347af40a380de01ac27881cd000a192cb18867707d601be002806b0c960734724955f014501ae037849f0faa00141f087d30c9601aca4096750ce2199c3e887350336089c813902f0e1e10920cdc49f0e6a1f447ca8f9d1f4a5a04212406f893e1f5400283e10fa6192c03594812cea19c43338e551cba3994b40848b0e6a1f44210406b800a59d4325819b00d638f424d870f1caa198472e406b833601bc390870f062e0014035967480df066c0029675297210ec0378f94887719843858f9c8337001c0029675033610ec2558f991f2a195c3308e7b1f3a42f47a290f11dba05ac2198f9089570014b3a819b087612ac035c66100d512ae0038005041a3dac7b78f730cae088c73b8f57217a43c476c816b08663d9a21dc38106ee38f471c8e550cc20a3c72e848b04e219f468a43eb80de52e20cdc677000a52e40379684800f001432581cd000e066c1f580a308763922051ce3d1caa58c4051443b800e066c1f58e551c7a028c0cd800707d6395438980050d2a127cb3a864b07c21f543e987d1290219c43988e5d1cca109624584218fd238021f5c00511fe1a541c0836f11650df62718df08337001400396750c9a) (q (ReplayFast.packedGroup 6 0x42421f3c3b712bd079e49881e7042e086c10192e283cf079c1028faa87c71a1c3e24383877e1fba00bc0170706275a00bc017038a11d44e8401787c607144e880170b6618ba00bc6fb0c3618341f183e107ca11f436383e701ca1854306801f002e079407395cd29fd0f9e1f283e108fe249c24043e38c1a005c21883e303ca04c21f1c3e30c3618341c186c9086200941f393b5275a1c144eb43e7870610c41f183e70e22275a1f3c025275e0f9c37f8a1487cf091499b43e38706071424981c513a210c41c1843b00520f841f18443240604c430d860d0d9200941f395cb2a462494b22857d0f5213c429a89810a864e9c9d486d3275514ae12482432671124e24989d088770e0c0e289d10876124e014852a8877186c30686c90f6a5912218c1c513a210841c1c687004a1cd20c7c38112c1060e0c18383200e12547604183804a0f8c7f9818f1fc904ae01283e30926060c095900487d702cc23f40e78262588c849402587d624a401280e713a212e421d85ab0d2a015c1be8431136227743fd89e489370864101821b2109009601283eb81ce258a012c9b101ce274407083eb0f5e126c012855b0aca21cc3e587fb13f22a1c4c58aa3155a1bf454a487395162abc552898f13f62b2454c87c90df91a8e07085e701ba1a8a3d7c0e7037a2742351c01f00664f841b78381000a097a012c0e713a203842f185e71252007c00b80250f9e4edc9f080b700650fae49480e713a2173c26280e107d60dd402b87f10d2a1ebc39b45e5a4c249bc106906c83cf4b34104931081cf079c40089b10376079c3fc89dd125217944bb81e70b7a224c24d8801136221cc1cc95cb2b463e040738969069a1a8a073c54101cd25a62f0890527a625a44ca8987138526564f69463145d261e08389952cca26aa24dc49b1251260651a81d7141d224e2f2889292fb38ecb1941e79252079c4f246df872a1b7a4bbc4c31251179649484bd12ee24a40f384310bca1a1c39b86bb12fa1fe44f2497d802e18340f281311432075c006834d147925de494849f0862079c4f287f913b917962f28ac9100e29c22f2c8010bc924a67c287cd0ada24a2493c61b0c1a249c3644963838a27424b0c00504c124e62de85bf13f524ce1cc83d6925303844e880291f09249e2d986c68f9b00a44e8453d824e14f2255c169236d00a625583cb052a12ac78d81e709560f2c2eb87cd0c361854014801f02aa06dc3f980d30de512ae3e69575077e22cc1df81e709560f5c1cc883b93ae18be40189dc89570efc3e68029003e0a540a88913002e044c31796670afa12ac4b48927132a27244d589a51386151c48f44ab87c20f9c25585048c5f1ecc3d8862e8f9b079c4eb81bf101226c23c2c12f1f2d1d2e2ce89c283cf126c1f18029003e0f8434384c3088a079c2eb83cb2bb6037c0db41e78936176c0f38631879a071a2cac547122e58ca280c3c90e95079e26181e6895700a400b83e107ce0d343dc87b302261e120f4c3cb0529079e25583bf052a06fc2ca86150c1a00a400f801703d20d241a6815529fe079c09885010f661eec85c95970c6248b20f4c4ab0b2a183400b8fa7072e0e540f481310d0e00323c2c50b0afa599a025c56908810036025800c89571e144f7819f107612ac85c87af0796175c1f183e10f9a06dc06f84448f9b00a400f81b92bb51e160738929034a1e1453085410f9a29642dd85951d221784521890527a6332a496c57d20251f362d0859f14da1f3452b49298b2a24a2495c917252924a60d280e70ad21e1424d8a6114ba28cc0d28029003e005c4bb81510232041c09291b48f0b15843c249278b7616fc4f8491f820e599248bd41d0bc1244e1e283490f225534ad1490d8b5e142a2cac8930b2a26c43e6849f07c60f841df89dd037e25a414a868728be272422086950ad20d0c4e14595936226941df8595112922de1ca88b5877e2252449c893136d22ce1ca8895869a0f5a449c4a1137921de94a844f017e128495548738b3e26da432c005122d21163b5856b196920ee3e88f9a906b0e7c35c87de903b0e7c95b481183ae0a8c93747cd897a10c62d984308f43522c75d478587c600a400f83e72386174c3c7814f0a7d1e06b19812520011df614c8751845a02fc3d0446b894611aa3a5c6e905251a8e351837107ad1d1e1df82948e0342e40e346fd8b9206742648cd12c651b7e1a294ce8dbb16cc80946a38eca1a861ce82ea8d2f0ac41e28fcc8d170f941f086c301664ff2327c3b90641192634387368c6325a44e48125132916561ca89a489ff0f1479d44ab8b3615f40708a650a0229a42ca8a6d0b6616c452b8a5d094e18c427f84ab1ffa16e42648a430bc224149e988cd199627bc85c87750a4a049c0dc89768c63038453285010b2a29b42d88a5d0a8612aa2cac50114d203844018a648a030f8c1f0868709861102070c62f0d0e0382218c3e507c2554a070c01f07ca0f841f380e10f9e16b42ca8501290a187c1be85990b6e173421881c5038255c404089e50c9218c455587ff14c119264fb87ff13dd18c61db89b112d2270c4d2833b024a041c7f14431803e03842d684310c3f16343c285ec8b2b16b43e783e507ce1652218c7cf086110962128495091645a2212d2ff091a45b2070c6490fa2007c31881bd0382071432485cf0bda16ac2d489d707c6) (ReplayFast.packedGroup 6 0x29ac53387f714dd29e60e781cd24de4b34103808d210d193e0e7801d004e074c1dc8a790c9d2a563bd94b29527073c0e6833f0bca474c10191ca8a3712fc28d464f839e074c3274a8d8ef629d250cc7ff1579283e1e486f289d71fec4028ac284d70704275826b06422592135c1c504d513ae0e081c5037a13ac135c26b137e26b44ec85a90aca1fec26094f513c116de2d485650bd913ae4b2860f0c4209ac26d8773134226b44c889d9075216943a784eb0ff620144e289e113a61e3c4db426b8ada09aa190c10713410b060ce85c9064109ae01380150382044c1358a8d13420b044df426b8b5a09aa160c965038a26b419e85ad020e0b0450785b70b9a286409289c48583151416089c4951b06f44c8426b8ec6141c1359542951712cc2f64a41897e17b208dc11b1e724a8a440c33106762902364c32d145a09041cc8a8c8643113c8a042c18b9a283a135c5ad0c3a183c3ee93c7098a12ec364424185d226845458027002a0ba4089832112ca09044d6826b27d21f443e789e113b21fe40e289cc84d70abc0e7801d004e07341d183bd07760efc0a78991133a27840ce81231e061f2c8d8921b2412214c160881704d6489a120c9651516009c00a82e902260c840e781d1003a074c5498385048227841e583c9029e26444ce82c9824607b490d4241874a0e241578015039a008c3e587ff0ff620044e989d9139a3b149db8d050b5a02dc4cb89bf0fc2041c3a28edf237a4344164824111012a4e3e887cf13c21fec4ec42ab902e0aaa548c5d329892a365468333065e25ca546c96d066e28c2545c33105d20ce44b6432185d20c84013801d033e053c4d3819f151625b44f5833902463c12545c1cf039a0cc47aa8f2d04063df2190c375033e073c00e802703a60c82174c015004e074c0e682e905ce1dac08a4a8983a60734a608a2c950f173ca9e4a838b7e172c2e48dfc86430c8453cd5cf064529d615795b094e31e343c387af1f7529b619795d894d31a94534942b0afa1624a02836b0d2529a61b38373280a16043494a658f365122530c4a3257d297637487f494b31994a7c4a5782f251a20d1c1a1034600ac04f959894a3176c52891c716a5294625284a71699293614981990519290e31189c30cc2110251ec2932566035251ac7c90b4a226a519c23b21d128be3c686ed2c79289e3fd8d988d471a8c3f849f78eea266a3cfc79f0f32188a275c4eb13ee257a095c2330255288e119941b02570a349f3812b04bd28862838a890a0528661d48a15a00206aa507c4c10bd927fe1ce87e093f7173c2d687f10d4650aa4fcc1251ed927de46f885493e3483ca80844084b30c54716425584aa09641c249ef8b52594c2f685871512141a17dc5cf0de90bde17d82f725b527b691b82f92431279e3f0857d0b0a1fc49f4882a93cb0e744eec765286d275e47f960d090127461cf88f51ce2501435686228d4719a4a02868f0d4527263c88a2093871a3c3358622937b289409849b78ada26c634387bc935734147dd836906ce51443f786e50f5d26963c8944a932b13242dc852284cf17341334137826e04ec0c1498f8b7e580c2f0498b809a38dc1ff86470fc9005e00b9132930f005cac54981802e390a4bbc0171d7d25a600b8e6a92c7005ca504961802e56ca4acc017207924e600b95c49263005cae340c3802e030a494c0171931249e00b8dc4922f005ca6d40d5802e035244fc017113d245600b8e5a9127005c7464829802e20a23cdc0170f35024e00b80929057005c4154873802e288a0ccc01703310c2600b83089077005ca3547cd802e25623cac0170f291ed600b95948f5f005cac6474b802e568237fc01728451b4e00b94888d9b005ca4046a3802e515a311c0170c4500ae00b802a8d17174c3c787ec8c5f509454746278c4e469c246939e8c4f122c24791968c370d1ca20461581e605e408944fb800a13ec7958e7b04923e62306c6671e3917ae02f95648bcf001410d820f1e4d178ea6488a28b17086c1018f6a8abf001471a82451cb113ee002855f09f63d0a2afc24504863a5a27dc2471ce511d610182191c710f960028f531e56081c71e43e187c20f9468f86d51a450f9636d86d91c2d0f866fc8d110dae37d203ac017078208cc15881ff01ae068c1bf9471005601d4a8b437d80a623fc86a8914849f075c1274183802e02acb07412b802e19140cc40e1802652d2014c72b0fbd007e39e95ac802f007c4e88029002e007c4e884750abd009606983c72835007e27d80250c3618341f283e101c2179c2f585e306fa007c9f087cf0256060c06e87330d4611fc3664183804a060a095c01714b2162c54c401f81c217ac00f809f025626f22c5c7fb15290df6012837c89f700942c5861501c2179c2f1837d89f60df230ac7cd0b17189c00b89b08a530f1c94f44218b9e1fb200bc1c513a200a400b81c513a211d441d868b0a521ff421081bb12722a2c4fd95cb037e57342cf8aa5131e29442a4891728c514a623a89d6884311d400b81c513a21084345883a89e30efc499449387764fba23ac0250877130c28d4017802e130c0e289d10876572c41d443b838a27440148017096e06ec30d860d0d9207144e8874b037e005c24f852909e2162c4928549127257344b44431886249ec946822320ed10c6218909d04324c4a218d651042e))) (q (ReplayFast.packedGroup 6 0x29142b28159072e587c34a805713c21a1c135843c954f0f4c0014aa38416085c8344a498d0e079a522c0e51f1926ce0b0816b20b90bde4d982f694731734a094a378d3e095a4cbc3c5132d27d60e881cd2a4e05624f9c3cd09d70bdc3a484ea937f0d3c4f249b3803a009c55181c6932f470c3c88f1b132d188640489f3148a2a9c3078a368c2f299c5548a39149227d4307c38913650bde30e86170c1e188417b8a6315721ffc558443d937e187430b860f0c422ae421e8ab48acb15944d64a5394ce298c2538a52941b17342ad8a0c9547576c23b49bf937e2b1c3fe8abc937f200c3fc8ac284d70d3413545e5839e07342f289bf1545344649b962a9a1f0e640614d09a74654b43f64d078e6a1a3c39b4a418b9a2902668c1db12ed333e03e893e9993192c3bb4cb58f160ae419249358bda062c49a4c9f8b621d8c7dd86b10d4a1f843de83690cf64ad43114c998b4e113c2bd463b8c7618e43ee418d831a045a5b3c2dd0efd004e009800f02a92b260d086ff06fd2b1640087f916912b06a5c8480801b00340984a23878208cc14681f30f9e0e7c51186ff03425452511c39f0f9e0f04119837f288a288a55fc76b1f912aee2b594b106961e4437086e512c61f024d5ca710ec626aa55bd1e902ba4262557c3c106f20ae4526452b8a56441253fc38914fd24a61a38928932b150c4ca4255800a095230fc5850c3d2ab614d8fec938b0014873493f800a24fa2afc39d1389154e2d4855e84cf154c1334a5d8792297230ac0490c291a5e1a38696954318dcb2f489386e6224a549c0051e6d2a2631f94e2831f0dbc0c74a858d5e343a453c0051e550b660c582d9022d11b6453846c85eb0d5417a4a7f874a4f8a494c3c1125129be1c494d294d700147ac4a4facea482a51dc0051c2528b61d78f08943b0d2cad24a17873e3b22500c349279d224e1c088928d47174c1cc83bf0d4527b615c87428d471a8ca2e499783a6073c4cb49a1873e26824f5c0b31d9927860e881d30fa20efc1c249d98f9e56e24e9c3c9070913ae2758a6a938b074c0e694c0937f073c0e689b98bca080c10c907c8007000c0ac49b3875256ec66549a78eea29b24d0c6b92c3d162e0e781d10b150bde17b8a6f0ffa299a440c88114620cd4516499dabca079a3a6c72705211d26a42826a864f0d2c193458b8792162a302c74d0e9218124cbd5e306960c8a4c8d51b0bd918be246862e92cb0bbc3dc82e6912b0cd471d4565933a27644d089d3132e13142b285ab0ff62784178c5cf05e1159626289b3037a15944c889650f92007401387fb112a27840a785cf0bda15fc2d489bf13721bf4aaa89c48acb26444b287c90aca156c4df89c50dfa26e24d0c80513b126764ec8807038227324cbc8071399225640387fb139a27244f0464f8b7e518a2f9c29907a1179e2d9959e8b171ba4147455f8b9a154c2f643d584ee09cc9694321839e07441e38aaa85ff1ecc85c42f79012200456141c383862592124d1bb219e09248ef41c3864226fa0acc1bf07aa0d340e1815906ce0ee412042e985d20bdc4f6922685ef0bfc17b92cc85d34c6417b9236838705641ea83b9077e293c15f8367069a2a2452587f9148a070c17444fb8e4a49f223aca4f0ff2291221ec7f715610f9636d80bf27a10f560ac83bb07720efc1de83a3132e27844d08991134e2674157819d0f96532442981bf1e0625920acc58b02b21f3c3e8826b07aa285c50d87f914210f560ac81cf039a0f5434a84fb01ca0f9423a855f041a3c9a1eac1590b1609ac2f383d50f6210f43e787d1039a193c5638ab514761ff43f481d70be62af2327c1590b1609ac2f383d50f6210f43e889e10c3a185c3078621039a1fe43fb87e9146e2ac40eb85f39e861c947a345e782b20dbc1eb458b82b20dbc44a443d839e07347d28f4d04063dea1eac1cf039a0b247ca8f2b04123d4a164c1cf039a179c2c58f3e82b300540e8801d03a6008c0ac8399070a015c01986950fc602da0acc43d0592074400e81d307aa056221ec2c90c9e10f42f98a13142e0e541358803142117ce34381cf039a079a21ec2c90be6073c0e681e70d2a039421b843d0d0e12044f58abd0d3a2a124f5c69f0d3629fa327c1d1003a074c0acc15907090b262f98aad07aa0e541648a9314010b261ca81cf03a200740138aa1155e03740dd81bf15260a34327896d145a27ac50e814f06720b22550c1cf039a09241238aa0955f073c0e68aaf048a179410590dc955f073c0e690f3208a081c86f4aad839e07440e981cd128e0e122f9c0570be64fa2555c0d305192a76934820f25751b1e9469313048644522f9c395039e07341ea81e70d8e2aac0df81bb01d6037c072843f086e10ac2f9833f0662193c4b745f3804e00540898a9d039e0734098915324de4a148de926121c24a0c944848d04de018c2f94aab872a0f5454986c6954341ac2f2821124bd2a4e1ea8395002a009c0df81bb02262a845494aa58bca2a8e843820725992a4e00e80270c9e053c5494aa1839e073454e85e50416088c8344a9d83ae265a549c965067e43b454946c7837e06ec0e681cf03ce27ac4b6861d0c1e0074013864f0d0e28b40a786c70672048c920400383a2074c1cb961f00060e1254cc6c3073e587a50cd2010fd247fa275c4eb14322b1a507c61d0c2e1fc450787ec94d7) (q (ReplayFast.packedGroup 6 0x13bc2b6875912b313042fe449987b60f742e4849903591d664f184c10ada13bc2d685ed0b9a172c1db89590eb2271c4af854512c125663ac856d038a13bc2d685ed0b9a16244ac83b712c62154410897512e638944d786b70ffe27524bac5cb07be0f6c53d8a5514ee04943ff852715021dd43a54973838a13bc52d87ff153e1a1c35b873692c7257c4e3495989de16b42b684c10bda17344ac87ff0b960edc1ed83dd13761b542518497119e216c0d58759024a071452f49598ada13bc26089bb0b5a17b42e68759038a172c1db87cb07be0f6c4ea89c7135e04944af86fd10aa2704410874b0eea149a3acc1c112cd13be26089db09de15b44b1875912b216a42f685cf13c525664e389c10b8a06741ef83dd0a8a28d44ac475992c613bc3ac8125138d1d662e583b70fce15b44ed87c912ea166c2d385a50bda161c2c4897f12f225ec4da897313aa38943b387590d0e2616311873492ff276c3e485cb076e25d42d285a707b20f6c4bf924713820fcc4da497f8ada276c3e485cb076e25d42cd85ed0b12161c2d38979136a0fcc95e946728c218524bcc9db0f92172c1db89750b4a27024b1c56d0b9a17b42cd857f0b9a276c3e484ef0ada06741ef83dd12f2258c2bd885b28c626a43cb8539023a50444f149798b9a276c3e4856d052a1e3c1d18539023a25d42e489ba92eb06741ef83dd0af625c642d81aa92df172c3f5496190aa20842b8495991ce15c2277c1c112c225bc4ba897112fe16a43e4856d033a25642e784ef10a6245c2d38a8b12f113be4ba83a909de06aa4acc95912dd25c61d4819d07be0f744b08a3510a606ac27787fb131913be4e484ef12e204bc4c24975838a07044ba497b8fee278a4b9c9b521ca27024b7c1c113111e8e3d1853a92db16ac545496b946a214a4b1c5c90b962a5a4b0c5c912f525664c681c512b113be2b68295079225ac277897a92b31fec4ba493987be0f6c097852311da216c665457187be0f6c092852289df13bc2e4819d07be0f743e4889b0b4e15c425989b48ae30f740ce84ef0b920f7c3e4889b0b3602fc1ed85ed0b9e4a5442b8823093a1b6c4f144ef90a64a52276c4ed0ae213ba498c39d0eca3b522fcc5f91539094e1298a3a81ab03540db42ab87561f2c116838b055524a62ad8a408d430ac435049278466524248bc3dd07be226a440c6ab005121ce34384b5089520ee5fa8bf70fee2fe2295d1270a5520ae35d93fa90531ae439948198f621fc23e6c5170a2648e23dac2390131013e0278a288f5f02cc759479f81a60a423cdd239248a144c91e47958e765622001c0031a1d1d2e0018c9e8e93000c4d5472b8006288a380c00315911a8e00186a28dff000c55d46c98006299209bc003026d188e00189c28c43000c3cf461d8006290a30bc00313a1179600189fa8b17000c5384075800601d20c1c0030305005e00180168acb000c4c3455f8006258a275c00312c111d60018958887b000c49c43d3800624c2061c00301850c86001892885ef000c49342d98006245a06ac00301a909ae00188288493000c3cd4241800620aa0e9c00310e50746001883a839f000c3e641cd80061e520e1c0030f69068e00187ae82b3000c3a5402b80061bfa014c0030c45008e001802a803b09540f2401580a62d9a001c003005209ac1a7855e800700540118159000627cc4cb826b0e9200a41e68881034606e453c801d0c41068e001802313e6265c1e68881002a056401481b914f2185c00ec7b10ba6283a00ac003004627cc135801503a200740e982a3053a0aa45158a130792068c4ec4159804609ac00189f30052073c0e881d3039a2674151829d055256ac5158a1307922762014c003004627cc1358749079a18740e3832107e1000e011826b0492000c01480df0e920bda014c159004609240018a6704d6073c0e687490052280c1528f8d09d61ec438041598492000c4b9826b0e9200a40e1400384d61f3c0ac89f5072e000c1dc83d301ca17942af86c904820cfc4b74249837e26b2014c26b0046073c0e881cd073e2a6412f8a5301d2039a013c6db0ea1008e13589a102b226b40e781cd1492008c0ca826b13421d24124802302b2009c1a9899700510926151843c8053268434384c3049200a40e688010bbe28fc50d80df03ae002c2ae927684931d244e6402784d6005401381d3039a1dbc3b2839d103100a60e781cd266e04c410492d2804711d413589a102b21d242c5802914c625cc0e18023052e287c19081c68387056413581d313ca179419f8a30805309ac4d087490b16073c0e682a30ac9008e0e681cf1f1a09ac4d084750e92162c00a80230f6e1eec4b685df01ce12f43958029016e3eec49282d9038609224b6c1cf039a584a2c5c1cf039a10f42b24475839a073c23a85658d0e3e3223ac26b1342070421e82a304d626840ac81d3039a26fc51881d708ea0834107868720e911d60e781cd20d2089c343926a887b05645018a11053a20044fe858b143509ae2b281bf04d50ba68dc82c984364742135c56502b20e5cb0f869500ae278417495a308ea10f413582410d0e0b2455342e9838a1592135c565038a09ac2b289f5003a06fc07285e502b20e5c1eb83bd004e0ee40a781cf039a079cb0f869500ae278423a82e906720cc43d4962512d911d623a8a4a84d715944fa81cf039a) (ReplayFast.packedGroup 6 0xaf6303860b0c120af4a364177810205da0a6c89f012505160a681450045298e4038de894c316fc6384a5f8c2653fa4b0c34712c129762bf90e294b71b043578028827b04f40114a5585de1eb41734a538f7a0b7c3e242d3800a0b4a525c3ab076a58ea524c67f0d0a00a206ac3c701a92916a5c877f0a0504f636994f0827304f409c4a438b3a167c6ee4a41855e28fe0f6830086af0d5c13d4a3598de1fe46364a318dd239ba09cc139004528ae57d87f915f1288e5118c951006325a511c7f90ffa324a510c8bb08190a3ea0b87f90ffa2dda099c13311fa073c1474a1f8eea20fa08cc01b001e046250ec2410dca0e0a50dce050ffa3822509c1cf0e65284625983f30ac6110a507d3d307120cf46694a03866e0cf469749fd873e34120aac1550519249e1cf86b9124e20d24fdc6e914d254f42be883f0f1a1e1c4f981a32ac127d6738824093e70904b1e49ed87122f3a4f2ce710c2e23d417b878d2c79278e3c382f693c3041c0b949db8d7e1ab401449d993b220244008e1693b336fc3fe8dc293ab1b6453049d1a7da0af24e7c77514dd27363059408938f56ec94a49c18b7e27024e1cc210ffa30924e0c5bb18f526fe5dd81ed17c126ee3ff8c2491fb1f4ca224605903e033e0678604903f033c40f480f819e203a40dc0cf11f92056067881a9027033c40a44bf819e204a178c4bf05e126d640287fb1c2d26be1d483a7188126b634a80570c720e5c2968233292e124c35486671ca600a43e98132935715b47e249a9872e568a4d1c5a50e9e3f5a0c7c4bf0c9102d61e3819f0d760e6c1198c3721aa393c0c780b5039e035c51e49a18b5612cc178499f888219bc7184999919236b2439c3f30ad221ca4c9c803100e36fa4c6c7f9184926263fc88071b85261e3fe8e1892ff38644018e1692f3048c4c749678ffa1fe470a49398f1a108248bc85310aa205c44595c29193172446448f983da0cd414e92cc91931b6405f9295285a2982434c5bd09421d9e2279295017e1b6c95547599d0a518a3a9c0b914c1055607c807902a91a8633494e512491a0e1f186870e6e4f2439a866903a1105e33784168c031dac87545fb8d061cda20bd413082e01dc23b45f58f7e1a044f680288bbb208c24e41578f223ff42c3858b02ae52c437286e103465584014458b85723eda293c687143914862b08f71124a1d941a781a30f261f02277c7cf202624941ce87650afe15f435886a513ce09041b887430fda1b940d14499869e50fa21ec34f157d0f7e7dd85570e961ac435283dd8f261e240144345868a40d21edc0a329c90d8e3708a68819f13bc06789ce86a317540e181b6819f033c2ee83630a820f7c4e3854313820f744ed87f9100e200c4f189af13aa0d44b2183e30ece0f6c135899287bf26ec06785df07be26bc400880913c627543c782950ba6297485c83a3133e12644c943df837e0d8a1eed5cb135e200440489e30e9227521edc3df07b61dd43c889a9025e332c70f852687b31a1c3e2843d28bd0ef61f9887286c7033c2a089670a92151c4e089c7099a0d8c4f18747152226bc1de880713b50ef62d88763202628821b1c967019e15244e088010ff218021aec6e50d15033e06784ef139e271c4dd835d135e201c400880913b6278c4ea85d32a7a1e3c14a899f21720d9c4c98ec5136a12844c4435d819e271c1ae874713c50d7627789cf0ff2276c3fe89d52c7e26d4ae5961513821f2c0df896706ba06744bf435d937613bc4e784a10b760f641ef83dd11f20d8c464810708d2268c34a8924819f033c4d781bf06b9033e27789cf0b72033c403893913b626a440089e310122754a5887910da21b9437489bb02ae267c30b877d1331033e4c981b906b9032e06780cb00450d8e1ec83df07ba1674434435d92ce14842fa835d024a049c4e0899313520d8c4d795cb13b63c6c3fc89e286c70d740928993024e26a42fa88011e36278a1aec5f50a421a844e0835d135e0d8c40089e286c70d744d7880713b6264c40490b90b1627521aec9930bf61d4c4f185d7077a0f6c1ef85b90a4623b444895cb1e36599c4ed89a90eea1f2448b835d06c629d418289a3065a592a3a9d5cb0ff2276a2fdc5a10bf51a861ed83df0b72148c476885b033a25e40d5835f0eb216844e08601935e17eeae589da8a4314842fac4ef139d148629085f51002261a2fac59d0b861f2c30083d907be17ec2fa83db131a1d6446d84e909ce041c0af815d0ff21ff43a9948d12361a8433c88e791ce106c20f841d2169239e47390a9086642aa473c435086e4e72350c3d90bf617d41ed86790d424de4851842b27111a861ec83db0d424d343dd937a8d4310a421390a48ae30d1c350452193c613bc4e7859d0b7215c44c983d907be0f6c85c87750a42239c41088dd121213a42f08107134626844ed839d201e26d425089ba934313bc4e78807037626ba4cec1ed060d15c627783df07ba06742e281250ae223b4410885b03560d7c47d859d139d265e465849c931b0f7c1ee87cb0b86227248bc3df07b6245a4c4c3b30931261e0ce89af12ff06ec4c9475987be0f6c3ac497b8e661d5c0e74917922e4702434c86909d125e62e285711c3e58ca24cc0bf093117961e485e489df13bc0de899292eb1adca2f4973824e29ba4b1c5ad0bd925861588f0c8eb3245c473852289df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29043b383571d162b941d995cb1cc22d0c4c74e6182463982745c4a1094e3802737c3570e8e0d5c54e8a409cc357345f44e3fa52a355a712cdeb100637b2520ca410ece0d5c3a38c0694830d5c3a38a410ece36166188b61900630ba520ca4106ae1d9c0dd8747172929061ab876714820d5c3b3874719322d82520c747148208f471f4b5d8aba39ba520c74716ba38fc520834d0986389264cce6110ed29061d985bf0e8e2fa4a31812310aa222c5eb833314822f5a5aec74713522eb243bc5bf10ed24f62a4891e8ecf1d9c3fe8c030fce0d5c54e893c95ef2f2448f8bda927b1fe43b38c0490d3247c5f247678aba0d5c64c8e8b037616f43fe85db10d22d748e3876690d31ff443484a1181d21a63f386f52b96573477f8869027a31f462d86db03da4c12434c5bd10d236146f893d30a9224f23b3c76715ed36164348f031b093a2e1ab8c990fce2a762ae8a9c9c7f130c71f4c9999321fe45c988691821267619c899c9d0f075c8dd4e839d06582a737c7971cdd3a0eae596149cf706ec63c4e6f86920f8a71fc6870c92282c6384e1f8b7616f46404abd957a2c62667c6b51c7d0f5666783d522ea09c48b447718cda3a620efc7710222077a6fcc6990d3a2c3a6f4c3990eca249477288b3069a0dc47f44201840214d26e4cc13252a2e5233ec67d0e692a76ae586870986192421d86b11cf218743118a9d07fd342e6078bbf0db630ba61fcc3f0daa311a667d33b25fe09bc8cf4c9983760d5a531c80914c531d63e48c98803b191400e4c639c3e3bfa4d8c4a11bf11c0e38d870285c30d744d842d385c20b4a50ec611143928f61d88a3c95732a9c6e4431b86365082546c38915712a2e1d48a8a924f3b94493458b8f16162a528c843199d09d6197827488db0e2c236461d8d1e187251ec127151916561e38a3c80eb0e6c03a43b58b8a16521abce831cde0d5c4008807101237a47438dec86af3a0c737880110120d5c6318dd486af39bc40083b51d0639ec1ab8e87180d0d5e404880114a231d46858deb252a1a2c8e1885727a61b446bd887111420cdc1ab4e839cde0ed425084a71d0620044038dff1c063a1e343855d0ba61e3c3f687bd0f8a470c1ae86e11d0b389c1a94e83876a129c2508e6f1002304c631c55d0f1e318c6074e7b9cf639bc0f48e7f9002301a73dc1e9076a12847378e779002304a72ace550d1539ce40f88c29cdf2fac1da8e6d89422fb2735c4a1094e36c2734cbf5094a2fb2732ce651b4a12846d84e65894a129c6ce4e618da210ea1abc3a7053a07b41ab83d09cbb4f4c72dd29515b1318e34387bd0ec2318a72ccdb50ff236ca72ac35d0dc226c21dac3b52ae905de07f817698c71d5c5544b4f8b7616fc63149618b3e16745a743b5876a201c400896103d230c2728c8011c9b201c6184e4b853a0f424b0c3b503d220045e183b5100207a460383b503d22582724c5e11576243a4b0c809100238cc609859f074e16ec5728c2f07be2d0c5d685e107160a6448788a907a20cdc19e8be912c22f5a719c809100238ca722c5bb182538ce71c8c2e876b0ed47194e4190063692719c1e90a7f2fe43fc8bf6876b2fac5d981e90b3e2b542ea8e4107be2fbc5f68bf90a9216ec22787cb076a1b6c2f08905120e24244ab88cb109e1fac6fc84970eea02e420083c317b238cc5e38117020e0ccc0b9811d1fa614fc29d8367098e15fc0858edf1135390e26186871ed139060f48e3d97ea38ee3fe8bf89443204c5104e398d72192626186489c6b1f243a78333055e041c2bc4e33924a3dc43b286b10d4a38be0d183dd0cf615743de4e2b8dae36c2713cf710ed200a26e7cdcf0e6d38962ae86829c430c9c79e49798a9225e270fc3292a5e0c5429d4e1382f204c2705c04707fd37f6208867f1bf938162af87c29bfb1e4c33a4df98b764afa6edc6d304bd05e6acb8178881f197c20747a38cd631c20bfd15122f208248b24179a5a6082499b413982f205fc02a8138827f0ca477f813f0f4537660b1924e9b9f18e4a6f4dcb8822198c29d4a678afa53323cecf6506521122379d4e514ce1bca29bc79d00510806100853680ff104c03f4dc584ca2b0c3624d9995c2152460c45f98bf249dc96a820926813526a8282648c131aa41e9855f0f79082e30496190446082a697cd1f0f8d348e6ff87f91c01347e22084491a1f011cb1a4ced84660e5c96493fa99a757ec719816f02da414264fc6072a95321e846816720b91c56a4c8703275a1c249da47038e061c549d74c718e6a341c37c420b841642024e8c3bb072e525c2cb89d127da4fac89a86cc93a30eec1199025292e006c4e84c41a3ee42b40ae924e95931ff457b4ac787ba1f12561c2650c8a097a55fc8fd14b52af6a318cec957722a41e84ab987222fda55acda70ff236a2558cd450ff2350a554c35d06c600a24d8c55f13612a9e55388091002201c7104aa7954e1fe43fe8dca954f37344018dce953f110454ec047089118862e986ad0d7e227c310944e95331da434087c6952f08dc0144a918cde198c22449b18aae1e3c4d84a8b87560e9462f4a818b422fda53dc59d17dd29e63b987bc94ef0e346184a7183424022537c36704bd04f657b8549190d02b609e80ad004529a622484430c7a0ffa533c23704c9274e3e8823313a529960c087c48c13425c970820d2619) (ReplayFast.packedGroup 6 0x1324083845b0af502f6ae681532b96045c5c695cb1d5a573405e85df0a9236242618123236902f6ae595cd182a2f3c48f8be0813b0d5c7668c91184a02741ca842d069a22cc36f837107462e542a3859f024a33d44c788530942254466a8c31148e19243a28fe8813b2e542a3859f024a3b24ad183b906d63b04092819d0a8e167c2f0898f120a241c1ad835f07664f4c46588c712a22f0c0d480b918622f5c5d689df18260a4c34f8a47089e02ec05e86d1166e22743468497013a132c20186049d9b1fe46488c231da61b7c7664ed38a8e167c3fc8ed30bc2127c76d8ed90d0e192468393749db72e4c5ea8be70ef61d6276cc5470b3e1fe476985e109420d2463f83b707ce21644ae86871db610ea769c90527a60f9c5c94ecb9c723b2a768c74f2b813b2e76581bb0a7d3b2e71c8ecb06ae176c61181c706ae32444d48c311d9b151c2cf8ecd085a3b4448285e109423042768d3d3110e0f9c62e8a3d18a13b362a3859f1d9a24142f084a118fe361c21d83e70da23b3e42c895d22dd3b369e9895707ce311462e8c7f0db645ba765c3570ff23b2c61249f993f23072765c7f90a7e26a45ca85470b3e0494764cec11d8f263c1d78be89d8312846094cf5a8c633d44af4ebf8ed654ca75ec2a117513aee5028f1b17613ae61e5815508ed1fb63ab87ed0dca00a2667c26b0d6a1a0439b80e9199d3ad61e695749d63303c4018c109d5b2f3c0838c149d3328043c894b1122619b441f8e989d4b24149e98b8d0c9e2f8274fc90527a63a7a730c4a11cc128fe1d68a3e9d470e6c3e88765124a39c435689e68a031f441e480d704660e6c2809391019a1c04015947712d13a8653a83ad17653a7e605929517193a761c5838919613a6e1c482a303ae51941b082c48ae31d942b84a3f867228fa6acd5cb1ab1124e0fa84929d2f151cac74e958da21e7a746d5cb1a2d390672084969cd7021c0764e418a322272700c58b0345377672781ce9a9b3eec3a58a618d621a940e646098c9219f468386b103460f743ab87bc8b7b16ec53043578c120d5caad8e7f0c1216f45f54bfb894a2fea5abce411b4d2d4e0eb82a50d3649ea2dece010c1216f45a987470ffa2d5a2dec1bb1c020d5c1dd86090e8e16f463c8e251166572cae68d4d1bba24f46bf4e458ff23012700c60915ae0d5c3048e011462301a700c1bb0b7b0d5c304842d0ff23014ae695cb0b7a2bde5c3886997fa152457b460990d2182472283572ab6129c2508e6b10023802722c3570c1221a42508a311cee2fb2673cce710121ff45a54ce796f220045a34cc583d22ae2434c3570c1221a4aad8cc5185e20245fc4cc590021ff45fa4609837618225aecb5d198a201c6734b5d90021fe466148698c120d5c518886915ca0d5c30488690376200456a4869878e034c7e9811d03760f0c518886916ba2fe44038c311c8a0e2c518859f17d20f7c19b83a5168617844878e4d915259725aeca310b3e20042de89db17b20f7c5f785490bc2242442789e1178e3dc449286b1039e10ea4f0c33313c1276e400853e90d30f1c0698fd302920f0c51889db10d22eb24edc3c701a63f4c0a481bb078620045ce886984664092304c3572ab6182457286090ffa2b84400860906ae21a456a89db146b128456c49db86ae10b456689db0732574c7468ad093b71fe4571486990d2249c56248698ff2388c57144d389a63eda3f2ce4d0a7d1e662a48d5a8cfb1b9c33e475f8dce10ea0fbc1f70521188606680d100451826304957483bb077440088091929077663587fd18dd053651a8801100e325a049c3c90ba654c43f887990dda1f3c119839f0126276cad74093873e0f2411980d7029a161402b837f0d2a02bc9e687e5012607743af82f6829b0f24119862121aa4f3405781dd029918261ab86090e8e2d744348b910ffa2e52434c3bb11661d1c2df8e932b96573443487fd16862fa45eb891f183921a62df8bd31b3221a460c4e9398621ff46164e8b854a59625aec357077622cc3048b5d17262e041cc89272b96574c5be81171d162e2a5aec357077622cc3a386090b7e2d746188bd72b9657345a18c1d1d1f247c5f44b5d86ae0eec45986090b3e0edc5ae8399124e572cae6942f2ba6045c1968e8f178a2f340918549131e12845e54e8f86ae249c1db8e8f1e06048c157885511160c040f5893d09861a1c70984a1181124f62df893c9d1f2e6c5ef8e8b83ae15240838e8a96bb16fc1dd88b317aa2d745f387590eea130c343855d0876341c3de86e70abe24f460d4e8d83ae130c0984e8b8aba4712714c90527a6518c5f24e23873250bc1dd8233106a1ae474594908d7f035c71186950d7e015c7148e4f005603445264e8b8d72388a304c7470c122d863fc8b608c130d5c3fc842d0e8e2e545eb85bf0c122eb45ae8be928c61d64429877512a2291c343855d2b9118263a3859f13522fa46098123075e12844c78541168610ec32486870dce1822741c3ad03da57c2737ca71004509f614d822d0766113c36c827c953b08b414b87c90d3e0eb40f682af03ae3d3c435476783ae21aa1abc3570e8e1d9c54e8bc30ffa2efa54ec357153a1d9c5e187670ff22f023b3c7671d060d5a520c69d25411d9e1ab874714821d9c6034dd5894a3752520c3570e8e2902730c4a7181d29063b38357148206ec5ca4a419cde)) (q (ReplayFast.packedGroup 6 0xed62cf83b50942291a1dac5470b720ed42f08b7f17022df448783a705320cf41c48aba8a7b0d8c40e88351ce227d42be87ec894f13bc3a489fb02ae0d8c1e68a032aea42e44fa897f0b3e302c5dd85bb174a11a445484a1121e17820bbc177094239dc00c417786ae006412b89110a8e16e4400859f0bc2243c454853d02ee02f45d68be907160cdc2534177803220041ab82570aee24442a3859f0b72178429e890f115217cc6098bd7067a0f1c2a3859f0b721784484884f120e231c0698177183a041c0b9811d024e06dc5f484c30c9219f42c38e0082ef167c2d88fbb0ec6341434a86b106d62cdc9e28293149a026c1f48727099e03b40bb850a8be717cc05e8bad17d214945e145f397ae2f0c2f98bac9223200461245778032200476085768be70cf4234457786ae0064400859f184a0ed45ca453d84ae38cc00c4525866e11a2253c3a52cb911a61c583a70be5095e00c88070b3e0d5c7288eb5217228143ba8c230b72151c78d826b04ae58145d58bc118222f9c14c83a709420cdc72442578d02151c2dc859f0d6a00242f0890517822f9c44381271339006612b804b06ae24b429e80190ffa129c2cf8bf921721dd45ce8bf11e361a742dc854717b217840938905120e242446688c7109e3c5c2928bef0aee131c3b785b10ec611a45e383e906662444285453d925a095c02583570032129c3fe839f0b3e2fe45f88f1b1a0a42e42dc854717b22fbc3ba853c8033095c00c8bf4925b095c00c889d97ea200c5fb42578376012e02580190bb6095c0e3859f06ae255444e8b91094e2e342dc85472b96259c2f08b8b1706241448484c9024e2334427852513c21dd45c0892d2ccd22761ab89550b3e06742df89930a8e04944e084a70bc2263c482835f075e572c4b38bdf17ba1324227889c9383264c1ab89551cc2151c2df859f0bc2259c714499386ae255461084a72b96259c2df859f1d4a17844bfc5491829259e1cc8ffd1daa52c42be876129da548a4aac3bf09e20cb44aa8b8d1722129c75185470b3e16e42f08909109e27f44d48b83024e05cc5c0810717152556278832d077e167c2df89550a8e04944b384a70bc2263c48483af109e3a5c4d48ea313fa2f140838bde92cf25542cf8e61024a151c2df85e1131e24141d983af27a606a405c8be50e562efa4aac3bf1d4627f44d48be1179e24f460a4571a84e31aa12bc0190096095caba445b9326370212bc45b0d960d5c2b880891cc2095a27fd4b109fe1dc434b4257824a151c2cf898f075e25544018bab17ce29043c894b104ae30443688abc92ab151c2cf85b90bc238a43c894b10da2151c0928c2d1d622ea455e8a3688b70d5c04489a908b615c65c888031725116e2a3859f024a39844c783af17ca200c5f3409d991a200c64740899842200c611404b86ae006402589671922270c04484a7185e129c5c884a7033a04941f3885310aa208404e95cb17e9027646e87cb094e167c60c84c912aa226c3bd845b17ca03fc083857117a502262cf809d17f22e541cc8125011102762cf809d024a0edc4c749678a8e15244ec95cb143502763fe8b9080970d5c04e804a87f330bc3fc8c2c813b288c09285470b3e0274250898f076e361204ecd230ffa200c7014089ab46263c1db8ec68097259c4bf40199382027400c81bb21721dd4502859f06ae3c6c277874916822fc42dc8bed09421784482888717b22f1c0938ea0803302744e087f30dc20d5c78d90b9082e06ec044801908ae047412087750bae067c3e8859f0bb62fc42dc854719aa1a0448288cd0a4a131c2cc85b509860fe40254089a1721fcc37082410d0211dc07180df01121cda0e8d0b90f0e1fcc37281d10c91320e1cb8fa698f7157c7664abd833a16e42cf844f094217844c7890506be232c72049c1813a176c4e088b7038d270667a809d0bb6071c1ab859f157a27ec4e085b90a8e572c52384a10bc224149e98ec8948f2e245ee8bcb127a30224e0d5cb1d5a27042a48e8d1bde326464149c19382167c52384a11b0231ecb328d4e957b0d5c6c481531cda151c2cf8abd09422e245db8125033a0ecc4af885311ba2f746088bcb0f923b441c88333055e302448b8569245d3b362b487bc957b151c2dc859f0bc224149e98abd1d933b245bf859f0a8e16e42f08b83024e24144438b811d970abc51f4ec98b72518c74fd29517612af648293d30b722e24afa8abc9b133624736c6e9087536266058b8d19322eea67ac09d06ae33d2495c4a1125533d62cf8e99169e1e44a58883f0da233d42a38cd5120a4f4c5c2895f07662eca67acc671b5a21dc67d4a4793822eec74f85e09113049c3bd8f16849b08b4157838f03ae28fc14b824d111115e6116857893bf0a5c0939206813b3b2c1ab809d037655dc29f89df148e1dbc05e85470b3e2fe45f78bd90ef6049c78b882112123352523cecb013a06ec5234cd59cda1782523ce6d178e2e740eb84c3026252fc949873693bf0d5c04e81bb17e11a360eb8403867e46f204ececb013a55d205ec39d0eca24941a382b11fd102761ab8c91013a02f4ae595cd1bd22e545f48bd7127a307205ed5cb06ae57346f480bd0a8e100c5c58b831702049c51e84cb909a2782201c5470b3e067409283b707ce263c429885510b62374445882108062f145e6877b12a9100e3e58a3d17be) (q (ReplayFast.packedGroup 6 0x27d204fc2f72a61024e0dc8b8f184e30ac60688c9177a0f2444a8093183e027c5f18ea313ca2f442be953b14d9027e119839f07921cac06e80d1013e2b0c9f388fd05ee13aca24489583722e3c61388c9177a2e9c15388952ab6307a44ac5dd17c62e9c1c581b9171e0ea44bf45dd9ffa1e44a58834b0b0e15f437686eb0b1600a43b095bf0fb91706565812f15a50f965af8b6f15f22c8c1f28b3a84fb1704aa3424f8946172413e41db95a61dec56e41d583aa071456f41d595be075412781db15aa22543fd85dc90b7047465a48258b52141a367cecf199515ee34086b50e6d118e1d3899283b72b5456f81d5049e076c9db846283b7131441286cf03b61ad42bd453590b631d20edc5350e661cdc3708681048200a4754837106ce0dcca7982611a92076c3ad8e7d01ee15fc17587bb29e9209644a838d07522b3c57289c9053a2b644128ad2912b4edc5714825912a4a522bdcae504d62b2a28ec56d0f8911b67c4844a849f2b7c0ea846d15ae2b5456685dd049e118e3fd8ae288c3511c148424f8bba06f42d6892915965214568833b15ba521456885cb033a0eac3e5838b098a179456983c10546075c1e888a1114622a49e98957119621b4a08882701722b6422788250da21fac28f851d092e15ec2318461049d209639982930d2a08aca3245e5855e2a522eeca8715c914d6372893888db075456f882508da2b543fd8ae488db06f43e48535167a2c1458b8af10bca272459a819d10b211b405f8b4c8a6b2b3c56a89c90b9e227c5738b0113162c24210855b0f1e24a43688b070afe113c2e49295017e14d442b84010bb9262e1c683a7053a25fe44a8cca913f2b2c5698e5b27a6228419a8468904b2b7c0de8adf03aa2b8c4128acb159e521444f8b31164e2bfc14c80271651227e56a829d07120ecc19d83d11cba2282412c5ad05e1178e1d3832f055e178c23442ab85320cbc15782aa8edb332c36b8ece8d431fcc85c819f0eda227c35041d583aa2b7a3fac2490fe907560e2897f03aa2092421c2990c1d20965708ad5159a20941538acf045a2b647d981bd1595209656a9485037a1ffc41282a715ce2bfc58889c92ab60f245808b09134e3aa2412c7ff037a52144128ae715fe2c444e4955b1602183c5844825837a2b2c1c587ff290a0ea441283d11086272447acad1065e2b4a421c7ff15c9209645093d315ca27244cd41d583aa2b82367c1bd15f507560ea8ad68bcb4a545a643758e02003c11983750e02210c41241d592fe17942d6839f1a0a50143f08641037a286c3678d0f13160ffc2608011001e0752367ca1b0b5a23d430b839f1a0a501435687e10c8213042b68a491406187468f80df01ca19cc4ec8a170d9e270422f83d4943716b447a8617073e3414a0286ad0fc219041198f89098219042b68a491406187468f80df0ce60a4250bcb150ffe2c92501c44b0cca110a4ecc29f05522c524e7c00f01b1270698e870b0e3a4c943309320933b4c2c986845f220117964bf839f0b5a285c2f28acf15b22324565497f95be07144bf8ad5100a2b824c9c3351c9525fea2c8993169225fca2c8b7716aa26743658b0f1bf20a9c4e48b5f034a2cec4648b232ab62dbc0a9812f246526765a4897f28b22ddc1548b5516ee26740d289c91676173c1e4955b2a6e1fc45af8b6f02a61e1c251812f0c1e48b459780e301d20e6c095499d964623245af499b95a6332caad8adc88431e3c2104993837a2be24bfc96716962de44028b7a92cf259c3fb87ff1691259e5a387fb16ed21a634080288b7b00242de886912ab2fac4048c02925b36844048dde91c3298c5ab48698b7a0064004835717fe2fac2dc8807180a13bc4fd87490a7a055c5e48bb510d22e7c5ed8b870532049c4e790b88b7b238400c800906ae06ecae585bd12122ffc2dc88b715ed24264d489668b7b572c27795cd0b7a2bda446c99d111a3a0a470c1bb00320efc4598357001200645ff85470b7223841798bc9180a2e1c434966510061d6407f8c030eea0e0cb3386e50dc2161c2be855f0ad2141a470c00917b6002400c8e991806200c60246c9824e049462b45bb8c0e16ea2f9cbc9020e2ff22ddc6e50d91006600480190b7637ac2f988091b5117ce2dd800900320d5c6f185f31afe389473d95cb1486049c2a38deb075e37544c745f3801216ec00c95cd1c4916ee00c80090ffa300a00cc019001239fa00cc019001206ec5f545258472008a00cc0090a4a00646308c791bd21fe463b40198a4a00642a38009024a16ec772876f017a37a46cf8d69099236a41d7877b133516ee292801900122ad421686df180e04941f387f910aa34346be888b0ef62672292c009170e0d5c64880090a4a2facae595cd10d114967228c0680330d5c5ff80098032002425388090a4a0f2c85c87750b7616e42f98f1b103a1dbc7518be5066e0e940938c1917523c5c1c58e4d11d9207640487ed900e30b22f9c5470b7242e43ba859f1e362f4c5f2812710c2223c4708e610bc116ee1ab8019001215de4048c208a4b3ad400c44a790120ed64008c2e84af1b9421d4177867a0e241e8400982ee095c00c859f06ae055c27789fb0e92129c2dc85470a7a0ed485c826b0eea1a04358852500121782292c905121e221c45485770b762ebc2928bc48b770cf4234965b1d7515de5cc965b1735) (ReplayFast.packedGroup 6 0xdea35fc1d718711ab673196348d4301ec0a846318022273a084c08b010e008a049c109108e024a2ebd39f26864eec8d3894b27510c7618e85d702da05bc82c45d7a3fe05a485b431da6da47bc0b5909e825b03cca414093825a06ec084812d01263b942e1831d17e5119e23388e922dd170e77286a0847f57e44d991af02ca4142096c09302120e7c3e7812d047e08cc81a83bb0d7d1396106905e847f024c0848ee5047d06963348028812713940d2810903765734275809318562f8c7118c01184e2e3c6068a831e0655fc36a885713a2208c3a944e5821206940dd8e39047d12660078112847f30046138bbd171e232460641a597e6042471c8109034a2e3c11f831d91fa30aa11fc39f0f9e0f2c2eb90b913ea1ab411b831d01ba09920d2c1a5025b3a24049c1091c72042442381d5037e024a084c12d02120e747628ba7021204b46f4823e88cf170c444423f89ca12645f98467025a04241ce8d05182e08fc49286b10d4a1d943188c1f1ee238ba318c3370b861dec0938f1711da2084454889112b611a477b916f177a07ac74a44e5821202f45f144999d12119e096810909320752155c34f1f9108fe096810909de30aa084cba7025a08fc0df82ab1a7e04242d1836319d235841518d51004e262a084c23f037e34fc0ad81091a8d0aae11f81b9071e04b411f81bf0c621f2c27285b30d6e168caeb87dd0e8a119c5258d31055635c467e82af045a075c43a42ab971e0aac5de446789ca04b435b823f037e2fcc1a584bd08ce204619d88108c6304b42728c2b06c716cc35b87dd0eae3b141b3956706c609047d1802889cb08fc0df8bf3047e06fc0ad81091801119e51295ea87630334ac9424b94e2060a11fcba717a204b412584e5037618c441395cb022e58fc0ea8c2b07621f2cae595a9055e0cccaeb8399171e048ca0888532ba608fc2334827ab96045cb1f81d507321d1cae98c8b02a62f44ad481d7235918c61258be289cb2e9c5e88bf3038e092c0968adf067a18c41ef87491a0a0dac5f182af183e30ac3bd949309ca1b4414c8529177918c61258adf06a618c2265ca3d024e15142654631867a045cad482a323a508fe1c7887f047e205a0d1c6a50d62068c1ee84d2849757345f9824b174d168e2d986b7097a559c4bd87dc88cf56a4743424b97a204b41258adf038e034c23381172b520a8c0eb91bb297e1922233c3c11f76341435286b1155e0dac0e694f31499092e1258bf2849f46f43dc91c484972e9c56f8341054604b40ab8bd108ce092c12744678b661adc25e96410fba1cdc08b95a90f6e474a127c17708d2209a125c8a310da0a8c09681d704963eec34a9465045a2ef2125c1d7114621fc4368ee9022e56a45de8c011d3608b4125846508ce130c4de91f2825b309c12781bb0259093e12781bf025915d625b848085f34c44949926e849f093c5d3427b869a0ac4318424f971e04b4452842d114a093c2d18d95025a15d41a68925202616cc05194a31856172c5f18f0310ae2164438895d177a0a6c11686d70fd609ec17c9314914b04b41cc8adf2b96574c08b8bd12b5257ba3d5c3bb126518c61cc89dc8b475734096424f825a0efc459824e8aeb1b740ea412d825a2fca127cba7049e15d45c7424f83aa04b45c78bd10b462fcc6008be3077e093c60685c90eb21dd41c187f10dd615f4a9195f32af9168e096890917e504b66138ba72a7e168c09684dd1801168ea9f88d90c62229446c85b30c62175c0cf85a302b60a9c3e781e90aca42e43f99567022e19a412094e508a21f743d684fd0f5611dc06f8cd291b304b460048a5873a403a318c5a302b618c2242ca25297e1212413c3ab1a49168e2d188269133559c682856b0ec63eec1b4836728a21aac12080290fde19843de482792ae2b7a2d1d53f079a024c2bac4dd177a2ab460644dd8792559c26e80c306d215d417b8a33005115d63ab945089bb184437689f2825b309c5d3812d2a7d0c1645085752c0104b61e68459012604b426e81e9079642e43f98775054e0e2c3e785a3124a0e743b787650d1e279c3228775183e2f8c60b8127074a0cdc2a283d111422294443884f060a05cc15680ff14a9168e15384e597a2307c4b98be289bb0f3422c8e89012504b678d893123862e3c15383a917a2307c507895e8213024c0ea8109113104a61bc82b5149904260ea8ba712ae139449c809302120cbc5f14109932627ecace826917c6272c0eb82a313360f7c60b82af0b961f2c0ce838914fe0f4445088a311524f4c1f7887f2822209c11782c5025a04a408484dd1026168c46c499b97c60afc60f877b025e2184447888b10b2256c723916f01721b441488c0d288e40a424a9272932727ec61544e5812607541a5897f017a2e9c60b8bd103ae0a8c19d926f252e23fc94e91d32616139498b493992722ef244cc49917a1225e15787cb112e22643f4888b25850aae0ce82ab17c5262e0dc8c4c9273075449c895783722e3a49cc1d5012624e44ab8ba692ff0d2c7dd8a612975255e6158299004e303249ccbbd174e055c49c84ef17a124e60dc8b8f17c60cbc23488a127a64a54606409398022fcc04988fd8ffe309a127cbbd174e093c606489f8a7629743119404912b02fc4ea409381262fca284c56b0a11024e7558bf301260752275c3c913ca15f4a9887f10dd6)))) (q (q (ReplayFast.packedGroup 6 0xd56b04843b28be1b4434a8fe90e8a0d544abcbe90ff22f9a1aac1250d9e30c43ed8355147d24b645a826d116e143c496812704da0d344968153067207b490d93a3087524b662f87f918b922d645b826d07f112ae25590648edb0e5445983732559180634387be8ae325f44f342fd8c0220242b8404b95ca2b843b68ad2801300240df804b05fa002445a88b711f3263461148e1852e57da45ad63f013b16f456e404b8d2e0f6c00482fd11c206fc02588b5009622dc47c404b813a0f34496845900962db44648b58925b211c2de8b5091c30f6c00482fd11c206fc22c83cd00962b72470c009037e238247cc803130d23861ed869700120bf404e88e1116a200c47c8cdc916b0e5470a87f9116a385a47ccaad100637da470c6dd04da2d4243dcc21174a2ab4605409d813a31cc0df887a813b1b7404e42fd85fa06fc00443f987f23a4a17ec00905fa0d5c3a38b6111c10fe640183f891c31b74749453f98222ab45d54521852e1d420eec1dd0db61b6464a41dd83ba320217ec357069a0f6213cc7330e6a19ec0ac41dd8dae31f2004c69707b6077413c82fd0a4214fc5c68009069e238440388011c320a7427f8df71b2202fc19a8ea691c313bc488400980122b7243dc00915e514fe1ed869703ba09e417e85210a7e201c6f0453f89de20046f1452198ce368464c8dac85fb09e40ee869706ae0d3c2b0852114660bf44038801064e366c71088f885fb0d5c2b08a330a4214fa13cc1dd0d2e21ec13c86dd05fa220e4038c2285fb1b746e08989076636b405f929510ae21c45118e91197e1cb46b7427990f6077434b82fd0fda255c13c42fd9dde238429f427f85fa09fa396c22d052e220a13cc801100e3dc477783b30fda2d74701822d053202fc94a875110ae1b44438827903d61a1c25a8dfd02b21cb22cec59d12f123867b8835d0d16056437089f3005121ee0ee83db1dde21ec6338807191d21ee777814d0fdb157451946f386e60d9c956445b8df2198439b41dd8d2e0f6c22d8c210fda0d5c0ee86f3154e238434586d110f6201c43b8dfe90f721dc6d846f38fda0d5c1a7876510f60ed61da8bf483bb0d3c0ee86f30c011fb636e87ed17e918062b888071925116e404860108b6319c36e89991259180640188090c020d5c4c5899511c223246d9499586ae0d3c3fe88090eca21ec5fc498b869e15c40ee86f38eca21ea300c8031012266c36e878f23860a5434585711aea0d9c1d186011b7636dc4c58b49069e15843e286611b662ab466180b30de5262e4bc84a51b6525ce7308c028d2f1a5c5d749338a8624ca34bc697037e25ca499c12f131d1a5e4b983db126616843e4880710061fe461e8cff1a0610f45218cf919f61a5c4c583af09fe33aa4c5c4c90a8616fc0ce81ab131e214c42a889b104228dc2914697823a04bc34b8cea926725cc4c5876f087a24ca4c5c97307b627744fb8d011a3a24cc4c58a431a4226547488cf2932b332c09788551042265420089a6912f1a1c44b4a43869e0d7443d868b0dc2389a4fbc34f0eca3f245d98809177d21ee2b0887a926724cc68049dd987a31144008c4709de2024621497392e62eba483c4c9024a15242ce85bf033a12942f0898f120a241c1af93d3119a226c4ee81a892e70f6c51e8395069a290c5748973164237a459187f91f4e2c924b9c8030ffa2c8c59290132b961d1c498857d163625cc58e8b132cce13241d7812f13ed290e51e8a43116e1fe45e14a4384da2f0251ec3db2ae928de2448cf694671e3c1ae868b0d0e1b8471387bc94471aec32445b5972e0a9c5df43db83760f6c2da8bc6943735943fc8d62915f079c4578f64942f1ff45eb49f597ae1fe45ea49d58aba2b1a1ecc55d07b10f6e0dc83da8fbf105cab18e1087b727542da81bb15aa16f41ed8ccf0fbd0f6e0dd83db13ea2272065c4771ef2032a507c0eb27e927d64ad85bc93e712d42fd49e79692200c5a349e59b62200c6d949d5837227524eec4911329276636d8e2a93372a9c2d9899a93ab16d40dd8ad500321b7429f49d18db236d24e7c54315b527060f5827e937b151c2a18b688b6b06e42da49b3979e150c5e649a78986269a2dac5b5136616f456849b3936616d44de880906c62f4a4dec9b30b6a2024403895b1ac526ce2da880117ad269e0468ed692672024499499ba0262a9a4b9c9730a8e152468b49939ef2043407d92b0931720044038d2a92e72c6c2a18b1c91e739845fd47df81660e6c85c87f30cd21bca2e1c299294d16d647989730b8625cc1edc4ef073a1d943ef87f3201e0f6a27ec5b509f925ce4b9881c92fb20244038b7692f70a6475e49738372201c4ad85bd15c5256e25e826b0d021acc39b48fd82823de2479ce5103720f3440088fd11e6339a47ec39d1d8a16f447e495787361aec25e92ad2cd21cdc11b867b0df124e62a185e09267201c693478b8f1653ea484c801100e359a47ec4ef15c923ce36e801884db404c2d985bc834f06740918917034e09bc13694a491db12f405986bb158227aa474d5bf27e523661d4897c914b3c6c55c4487855e0eb4a64848691470ecc965489789865882448c4bd2bd91cbea5f92930e5d222617c926f0cee22bc92e8f64890b52bc242486d842a453a420c12f237e391a413c2af03da332c09791be8ef70da44204753833a225a1bdc07311e6) (q (ReplayFast.packedGroup 6 0x20d61208c7a9053023405986bb0d0e225c076873100ee558c287800911d91ae61cf8ee50d7220a441a8e710e6e39e4a48867b152d25ce4ec89d092c336b42a18daa926b292c68183ad1aed24969e98e3e88b712f435d845b2cd10c5e3a4831690830ebc4204917878254e2052c5a9014923f62b894588e5b0eb439646b38d6627ca448c8ed112123ce39289ac8dbf02bc36f48b592c207523c4c5bd11f916ee30885ba89a71e2426948a58c0e2872439c69719d11f960ad80b080970afc0254009857e002200cc15b003116f60ad85bc82670f040994567875a245a053c3911c6902962b389348003029c00080a48d4732b46578ca90ffa1a8c658475b83ae356a340c1dd187d17ee1cc80032ace1f8c355867f13a916d660d8543184516762a18b8a89a3023426184d0858f0e3c0eb82c68a6b24dc7c644f98da21df2163c331058d1346343856f2c360d2c5154279897a1ba441f878704f111c61d99295055e56f21f8c29303ea224a1f2c1d717ad0ef64648cba84f7556c2ee827a873b145c9164395a45a4cd428a932886a3495c9d5851527350c5e3f983f10d1e3eea17fc56b011a0ef2171c1d7172d0b564bd85b4857723cc4b942b5aa02483c223427b97b2332c5f841f799b2150c66f41df8b7e387a0e9c2e305a906de1e48ea281971f441e480d7073602cc065837f13a5032e1cd82330166034436f82651586032c011412995f2201c57741118d0e3afa058c2bf009602c42169574821b16f44048ad481ab12dc73540d18472033422980ab0131032e068812881934f2c37740bd8c46111205ac3af0b3902c615f804b016210b405e8a05016a249c00c84f8817b02c415f804b116a0afc02580b1085a0f1c0e98ea30b7a15c2058c0b10ede0afc02580bd140a06ec27c8019097a09ec069876b078e032c1a380c902223de429281f7062e0fcc23840cb81621dbc15f804b017a28140dd84f9003209ec25e80d30ed60f1c0ef810d072a14940fb80cb036e0ad406a8278856b1dac30582b515660dac792887281ab1dac7708159147a1f02065c155134e40e205ec2bf009606ec06980b10ede1dac1e385db0ae233144528aa70b7a044406587f31cea0bdc1f2876f154e1a1405e82ff07f902f63428ebe81630afc02583c701a606ec058835701aa28142de84f9073a1d9405e87e1124a15f435881b70252263206ac1bb01a603520e9c01919cd03561ab83c70b7a15c4673839d124a3c6c23b87f3217239d417b89790c8a004ca348a5481630afc02587e5097a034c1e381d3068e02c479280d48163034c3f284bd06a2074c1a3875b078e17ec0db80b101a60f1c3f28351097a1d6c0e983470bf606dc2c384d1211e0454a1d82bb0f3e297c13c42bb8eb61b9c14185350d021ec415d45358e6e384c0ac85df1cfa1ecc2fc40b18b1215f405885348bf7004ca3484d1211d074e3ad83c713160a4c37189930c02074c2fd81cc93274094007943b09a20bb23adc7690eb6073c13c4351897a034c7b8835104f202c437380ed02b2283a3f2c6dd03760f1c2ed88a5133633143f98e7513ce0bdc34280d308ee004ca3483e5078e40e4509908e8a17276c3f244f9958a2d2c4038b7a89e7396440388011c0513460f2864513e511f62b490e4821b16bc268810d132613e428543178f661eec39b8f3502b103260cf83c70ed60d1c069827b022212f418b90390702423ca1e817b03ee03b40da80c908e211bc27944718b5e5934b2b89dd08f903263dd80c908e21cda51ec58914ce58dc77149dd899e056247ec59f15ad13e647f84f905d90ff61f984b708810c5e2d782cd05b6007447f83170a1504462d783fd0222004c9ef850a872b034c15888fd25720e5401149a786d6269a0efc5af07fa04440ef89dd147a142c2678a4c84f7155c13d8350934f2acc4d383551ccd28f61fe8111205a4fe24f3c76905ee1fca4cad16313292666a1994f886f3511c7b242bb8576073a06ac4bd01a603b40588351016a0f1c3438a3713320d1c06a844b089223fc23d89370e620a34ab1837906d6279a06ac3470d0e1ecc4c3945f057639f423d858701aa11124ccc0d3146e1a1c25e80ed01620d4405a83c713160a34a23844508f619224c5c37906d63a044cc8fe911fe262a51bc75b130d03567f880d494571124225893711fe420a511c57f27ad284e25b88ff088a27de07289d693cf50ec177435181a60f1c7e9814902860d441cac183072927761bc836b2871269eb0b8ab2933350e47fa499580a20bba4c6c01314ae0794177498b94ce06da4c4c3c7033e08cc61b839b1bba00924c3c4b50cfa05644f98a12808b01148af45258a4a409211dc23b052525f6927851f272507de37381f6925b511c496829092f30de41588eb882ab0de40aa492d851a4fb49f5866b112522d606983c7033e08cc1cd80250166393c09547dfa88e558c3cf476da97a07c236fc233073651da29ac0ed008e11fa1f2c07b0fbd0e5611c94f084f713349ff426d8a6a228a025c0090d2e0f6c51e826d072a1b7c0258de904f60a3e3fc8ae484f7143c1f28b7a80970a3c13d804b14562bec6f48ac8872b22dc51e43558c16181c3d3427b935209ea136ca3d0dbe002451e83db0d2e22d445983a3125a257c42a888b10a625441b8826d0b7a12f43b688b7069a0e541aa876b2c4a50e47f48f310e6d) (ReplayFast.packedGroup 6 0x16f44238b9d17da2ab45c28f1b217215945ec877517de049c1d689e1109a29d221ec31707a2007c21e880100962efc6178bd315c20e9c1c485bd067a211c16a817711b222845c888871e3642e45f287752cb50c5e18b801f094e11c218bc47107a2007c18b81b92962121e3688809177e303c5c8887712aa211c16a875117510c5e238880907a2007c243876f113227f47dd8d05062e028c1b394e50fde1dd424fcbe5172229b45e9448788e20f4400f81b9101216e45f28bbf181e30645c885431256255442386dd05aa183c5e94471976610f41e8801f17da06e45c288c9155a25544238b9c88b70da4b1c443d803e2fd21f2cbed112a50b445143d1803e076a155c33105c5076e40e889c82770e5c25e92ad01661aec48582371d661cdc1eb881908b5007e00f81bf016204ec71c801f027658fc2de95cd037606fc15581db0f560cb45728acb15a6179456842cb8b7a16e416585e083b7007c0df813b03765734155963f0b7a143c5728acb15a62b445678acd0b821f2c0ed819d090d0aae28781532c7e16f4ae58399114a27ec27881fb065a574c1558ad3075e04bc45a81ed05c6486414b8afe8277007c0df813b07ca23b41e843e5827627d400f843d06920f940dd8417024a16f42a381bf0a1e2244127833f24124a2407094ab237a041c23887f90ad2306a238c569183910f61f2813b003e06ec20b81250a8e06fc287815312ae193c42a884f0b7a2244127920724220ce490481750f76089c9094417972a1fe45c943e5803e06fc09d81f687a316f40fb42ff8d0e22ba147c159051d0aae5738aed15d20aac34081d715cd0b8e1d98826859724149e9898d159504ee00f8e99037e39b409d8c83037623b419685bd15a22b4c56c8acf15960abc05f81ed108104ee00f8e99114a06fc16581fb0bbe04ec25e83e4859722940df850f03f604ec0dd889102a60b2c17f812507a20b8c19f921b244e080c90443d1978a2e64470869685c704944e887bb2a8a0b8c1e881d710aa2e6c4458eca85ff2df45c08b8316fe0bfc4ef42cb95c61f2416543e5914a06fc0dd8e990b7207ec09d8891026228143e485a10596151c2f0890527a60f445e2864f17010f4617195f505ff075c5be42cb95a211c4565413b8b7a04ec568838f15990aae14b81ed24bd0a3e39987370dc221a2127c9930ff228120fbc28f15c504ee2de8ad715c62b445698acd153a2b3a00fc2ff003e1d9415580b0803f04ec40082ff003e07dcb2085bd15ca130c0fb82ff0b623eec3b186b10ad61d2c352808d1f922a4420b802883ef04ec40082ff003e07dc4de811717ae3074572833d020e16f42d988470d6e2eb43ee83e51122093a0fbc4c305fe25d400f82ff07a204ec400850f0d0e02349f2916309a2177c2a181f70eb604c209dc13b05fe0b2cb20843c859704ec17f801f14f6130c1e8843d0b663b1435b83870fba1d1456a8bc717de279cae081ad067e0b2a21ec5bd15a904ee17f813b0b62007c28787630ad625fc3a584c3011a3f2454887a7082f133c0c5850682770bfc00f84c302760f4649386b88607242455842ff803e142a0d6c10717dd04de665812f033a0e24307832f055e159a00fc01f2b06007c0d6813713f60d8c3a481570b7a1a041c487890b722b3c56d897b15b22b4c56b8acb0a860cbc15790b90fe61dd436882ff0bc104de0d68807003e04da17fc3a7120a243c4658887115226c4181826f07a104de5718137172506b600f81ac83fb0f6c4c541ad95aa2e1409bc95b0b79007e00f84ef13f614f41b1874902ae04dc09d81ad0a86143c4d98bdf1746210c5dc41ad835a2e845db8bdd10862f2a0d6c3a9035a127c343808d0ade4f94b10916322b24b5a0d6d6150b7217844c78905025e4f4c74f413b93b6134209bc01f06c61d24b0a81570a7a27ec27785b9026e06e409d859d0bc22e242508b868277243c4548b7d16fe2e0c5c0832f08d104de00f87490a7a143c04688970b6a105c85c401f887a12f413c8961100e06b41a583c50dfe52c47fe87910b761b842c3857d0b1217d417f813b026e120c0ac81fd003d0bfe81d8cb50ee605643238a66835b25e41d488292c0a09e42dc81ad27a6228417f84d10a1e150cb1784631b1525e641481b90a1e0bfc64484d092c310f44148279097a143c54089790d0e02342b782ff112e26948ac84d10bbe25844f985b90bc2150c67c8d6d025e07b47b28181243d27ce48293d3252a2eca414c279097a20a24bcc43d03720bfc2dacc650a86134221ece6d0b6a25e42da843d0ad627cc40384c30d0e02342258a2509a2177c5028130835b332c0d68cf3017e361a502cbab03ae2f524f9c5b5087a15ac2618687011a112c51284d10bbe04c44f3cb9d03ae2f1a4eec90527a6332c5ec45b58a1e16d42618687011a15bc44b843b089615ecad395628b6b2774403850f0b6a13424eec4c30d0e02342b78897089626948ac916325ae276e2a18bee92f3130c343843b0af625e24c5cc49100e3142499cb85100e2e4a45ac8b513162c4c4998b1a890f0cc424349d1a45e48441018219244238b483249ad96462d7c3be8b0e934f1e347d1492b8b3e24aa4cdcd43100635024c9c3e5175911c60ce8acf15b22b342388ad2931b332c569498b962e128458c497b946a2b5a340c04b07b62baa0eec1dd0d02310a4bccd070dca))) (q (ReplayFast.packedGroup 6 0x179c0e3814b86d21e5c0a58f0d0ef61ee463140279766007c0048bc7021a068c04f8935003e0024053835711da142c1ef8ec50bce0e1c3a2929d02521f2c0a68c551966009c6b541a3813e24d400f8009014e04341ab88ed07b6142c1ef8ec50bce045c1c38745253a0d4c09487cb029a2ccc65981ad0d1905361578a7b15aa2fbc5ce81ad066615242bc412986a6100a086c09f025220045e1801f0012029c0d181b902520c9c04f8e3906062a3440088071b36053423188a127a604320d1c1291002027c0538327003e002474e81b903461a5c6298d3708c6249445041a3813e04a44008bc3013e04a44008bad013e04a440081b9067611a40abc8a127a63722094c10f1c72027c00f8009037204a434b8d451892329469d8027852e009a094cbb303722e7404f80a7064e24d45ec838f045a0a5c1988bf90ea62e12087c09f0a15043694a84f2814f007c04f891117e1027e736801f013e029c1b1810d0139029e04f801f0012029c34b81fd021e16fc1ab91c30d1623b43688bc7100e26b469a8caf066e068a053c09f003e00240ab835703d2470c345829511da1b4437083a305c2029c40381290b7e26b419e824d034633cc49e8d1c849b335c49e8cb683470a642348751114258046c34129900e007c004835711da04a461d8c4518ba0cf423488a110de3a0a053c0a7034609342908b1519d624f467c424d960632cc49e8cbc83472cfc6b5893d1b55029e6db8aef187a31b461a8c6518aa08b42a480a682af007c4418bf0813f007c004809f02ae04345e74157803e002404f869703fa043c1d9868b0da2055c4038d55017e4a5443b88571a9621c441485c3195d055e34586d123861a5c69d8d2d017e012c94a8d3910ae20a4438872d1949043e69e88071ab9027e00f80090372027c29e8157021a2fc44f689af171a2eec5d28c0b17c20a644e3410d86ba0a541b8836709a6068caef8aa8813f06e404f8807021a1a2c368810f10522e4c5e08bab0efa3042087c80712662f0460888771809043604f88070372007c6478d21021a37844148cdd1bee0a6494a875127a61b4445094b108d20cbc6c8410d900e007c64c8df6813f06e400f8bf10d161b4404f8829170a2ecc5f685211739027e00f81b917e21a2c3688b8517da2fac025c8771765007e04f804b003e04341dd88b3062e043c08681bb037e027c00f824d0ffa16e44de827b87f22e5460e8ae52b9a3a3a087c04b021a0eec459809f003e0c5c00f810d037e027c087824dab960fe2087c3f92b9a132a086c09f021a202471d410d813e007c1da409f849a012c1e4810f1006027c459810d2b962f52086c09f00960f2445981bf0376093400f8470813f043c404824d0096007c086827b021e2024126804b013e2f1a13dc10f10120934025801f04f6043608685710fca266a13dc10f10120934025801f037209ec26e85dd1cca29ec2dc8b8517de277449c427b901229ec40183c90b72143c17e899b13ca58b473a834f094a178448293d32c0e52c43c886eb05ee2924733410f809609341e4801f04f622cc5e9409f879221140878e75125e192c04f427b849a012c1e4801f17a6076c5fa90130dba1dbc498857d0b7a30645f287f115c2150c1d2877503721e145c8410d89ba0432126c04b003e0934404880304f60aec0dd82d92b961374ae696150b7a25ec4e782ca85b306ec15f8ae318222e4c2de8907183616bc16c83491ffa26a42c48bab090a3a2a16cc5bd0a8e16e45f396650eb203fc3ba838305b2327215dcad503b613742de427b837e012c0dc824d10120afc00f8bed03b639a45c284dd0bba13ac5f58bd9173a167c34e82af075e04bc1c7827b131e214c2a1887f118e2fbc9e2876307d214244f380ff06620b12126c2bf0096007c2dc8c0f049a2b842a385bd09ba076c61681bb0f9216845c8819d05762f941a494b11ffa1e444d48913140215f42c48ba914fa0644242833f03ae4a148a992910a32123424894d8857716f4b32891f0eb203fc60c87752cce161c2b492bc849b012c00f81b9037e2e4460785b903b62fd426e85dd093e0ea44aa82bb17ca1dd42cf844f199604bcb1e8857131e1b44411944c809710f4250804b003e093418bca1717a5093618b84a72b9a0932201c11715ca30744c981070805132e6178be515c2132c60c44cf9436200c3fe8d66894f007c1fc843d887a0c5cae6843d062e007ca5886d11e3626a42538803178214fc5c944a79e362efc5d48b91181e08b41d99295017e215c5008871138110f6250804b049a2f1412683db062e1284025801f087a572c238cbd315a22e045e68907179510f6126850f09420f6c0a9804b062e007c21e8547024e0f6c238864f10aa213c34b83bf1e5e07b419c921b244205d43dd9219044e488a238cc511006313a21ecb2d10062cba126c3170942007c253824d176210f4ae58b7f177224f4567443d977e200c5e0424d894e0c5c250843d2b9609342dc8b8317be2b4c1d981250a86041c19f8a14849b0e6423885bd024e211c3f18695055609345be447185562b2a21ec4a1094e007c21e880308e110f6025843c894f06ec18b43d1852e0f42250c1bf062d11c65c982ab17cd10f65df8bd317ca0aac5c843d183ae08b43e483ad055e0cc443587d910e90c5e1e88317087a20243fe804b15aa2ecc5fc8bc70a8e) (q (ReplayFast.packedGroup 6 0x190c39b45d787360e144b48cd1015e16fa2e1c7030e2a1c3c39093c08b8349ac10690748b7f0da47a0412982520f922dec60b051d16ee05986bb097a1202001c0032b5116e600185d68b6b000c35f40938006024a0eac00303a916ce00185ea8b47000c31745a1800617c22cfc0031b19167600195d68af3000c6f2457780063bca2b8c003129512b600184ac8ad7000c57a456780062c2a2b2c0031941155e0018b1e8953000c2544551800630a22a7c0030a9d12c600184b0895f000c257454b800620322a4c0031015151e001854a8a87000c2a8453f800633c229ec00317c514ee0018d708a43000c642450b80062d92284c0031a3113ce0018c1e89e3000c6de44ef80062e3a275c00318b113960018c4c89bb000c63444d380062d12268c0031b8d133e0018da28997000c65544b58006351a253c003165512960018d3e8943000c6af449f80063582249c00316d5121e0018b38890b000c5ba447380062dc2238c00315bd11a60018b7288c7000c671443d800630e220bc0031999100e0018cc087f3000c67043eb80062e9a1f2c00317e50f7e0018c2a87b7000c4e543b5800630021d9c00317a10e9e0018c16874b000c6fd437f800630321b2c0031b050d8e0018dae86af000c5de434b8006344a19dc00319f90c5e0018c268607000c5ad42fd8006354217cc00319c90bd63ba817485c32e54612963315c90b66718841308810b2e96f851524350aee8e8922302c24c0a149c2332b6e4f9a13ec893052509ee42c85cb1fb509b631c88b8849f31b43fb8c6a849b37043fb8dbe83fb1f4c3ea802883ef35dc6b987f71ae9068e90d84e5244d055e0de81a30d0a055c34381c503ee2f045d98805177d07de00189a10d0e27240d184c1038207542b694f5038a07dc0fe8241252a23249e988a1185a2fd4123c38d053a0d04a8f42419822303c4028bec83fb07f46e88d9d100a374a0fec24103fa49d2120d29527a6228442a888b10ae21c405f8d7b1b4a048c51f829d05e907f64028bea83ef2e4c5c881df900a2e120edc1ed025e48620d1c56d12b1055e0ab8174833716b430b417587923aa20abc9e32a6d05361b38902827b1b1c122824721c104de00181c1012630a440280030382024c61480030382309c00181c117a2000c09e81c10372575c3e48c1f171e053460b86ff17c6000c09b8a6d143e2ef20a6c0030b4a1f24606814d1802113c13e894f1c86268a0a6c00307520e343e48279097a23b45de8ba7017e0a6411680b517c60d2c3c883c50b76379c147885b1145052e0018d308253000c094413d800607040498c2902531fec615410f8ff630ba086c5ab07d5030e40287fb192902d60ce83910f920abc1b28e468163530cb2c409f93b2027a053c0b31055027e67f86d519ed0226059808904660e5c13286af04be2b0c06583bf04821fc467694b90afa1624007847f01c64092044c3bf01121bb4249408984660e5c9fd837f157d01b60ce826c8097056425a848280330cbc00c4027a346466c2899194803f01b40a8401987124f52004c0df0015000e04480190096002404f802706ae000c05885fb099d000e0048019004e0d5c04f80890096007c1a68349099e1f5c3e783992b96000c42385b32afe574c3f187930fc2042c3db80a718c619b433983bb037614ec18d8385050211cc07580e50d46030c08685df016a1ff43cc8b30816b34cc09e8b2d016a3562086c6270335030e6ab87fd1aa5027e00c8009013e009c1ab85fb013e00241cc8019004e0d5c2d987e10f721edc0dd80030f260afc423956703c6572c044804b014e19b40ef80c31b321ff45a140c3857e045c13d87fd143230640838ae0814f00641ab85f90bbe12dc709409f8112012c1fc4089801200640df83572c7e012c05889f5001206fc058801906ae2244476963f097a012c0fb824f067e04c42ef808906924a242ab8117080646f43fc809d820e306a044c019001206fc1ab84bd01622244476963f0096093c09885df03ee0cfc4ab82af0376105c091864f075e2154427888b02ea0c04040821503d6083484182f90f763e3200cc04b003e270c0258009003e06fc044963f00322b72044c01f11f2012e004801f0e8e012c04e8089037613744238bbb10f62e32044c09d00121d1c00f8088813b002402583bf0e8e007c1b188a5097a06ec13c88b3051e3a64476878707063cbc368809d19521a5c62585211a9d02765dd8c230722308c5f08ba5137e0f4414b8f4e8097009c0048747003e0272013c1bf00130024013804b10120ed2025c0a7013e0024013955b03d2121c3454009804e38f4061809f014e009c00f955b0012350469d81e918921a2c368955b0d2e012c5568d39108e3292061c0c3004e38f2061c09f014e470c0f4829506ce34140618ad5170a2f6449e8bee8187027c14a83670f1e029c3458561021e0434061866114c9043604f80a70ac2043c08e81e92ab6009c5a78955021a2eca087c29506e2134c1b3878f0d16227c52e87610fc104365c283e517e9027e00f80270aee027a053c1db004f009c08785a3014e0d5c2b084c30d0e182204fc01f17e1009e04f802710022f0c04f801f0012009c4008bd7004e0e9c400801f0012029c086835711da027c28583df1d8a179c94e829d0252052c572815702ed009e0538027021a0d5c2ed810f1d8a) (ReplayFast.packedGroup 6 0x90404b8bf717ce2e4c6168c050552128c0e081d5024603a491640978a02032c15681c5012e0c945f540978f92140406581b707921b7c3e880d70c42506c119828d073602641848283055a071412085cf00f211dc149809b012e169c17a8bf5170a1a6425180570582131c2cc85a917de1324aad8bf085eb07ac4028be517220cd42e482f510b20c2a17ac88f2ab6308409782f5060d0c964028c028617518c0e081d4855b1b7c3e883c901ae1884119828d036e032c1cd850101320c2403c84770506506c149809b03d61b4418b842d06c60c2c156880509b90c2e18b8235846a1342156c59d062e135c1568805099d0ab63e485c9062e1a64251844f00ae11ac8a0880513a62314aad853b055a232c44384f1075e125c097851906150c2638085d6835f056c0e384ef045a0d5c1dd853d024608bc118836106b608ac19f83db03ae0e3c0498551035e21f416382c50612223c42c895f1e0613cc3a383de835f4f4c4439535017206bc2e4837e8613040408282af067e048c51683010cba07bc30241ed8a7a07b41ab4305871a0e4c20140e38466038c074874d029a0a32147ce75051d0be60498128843f0ebc0ce83ef04564c220c4c999125904f61d286c91af100360e2800c816307f448a400d868a0ecc058800d037e06ec0c4813d068a0d244d487970eea0f7c27781ab08e213cc2e583b703ae04941f3885912ba1fac36885730e5e0c7c90440b19352062409e86af01260d141a482f9037e0c1418b87f7054a1a6c058849e83131e44006413d868a0ecc0df833f08e100b62d68092801b0d2401681c5001a0c5c09e838307bd04f60e280b781261fdc2a8402d838a06fc00683c1068a14b43f7872f005a0eca026c851282100b623881ab067e075c94783de801b0f041a28189050606fc29683d7037607141b4839906460c94144800d08c606ac01694ab009a0ecc0ea833f0dd61bb40eb80b720da46f4010816b000605442aa9288805b0d141e0852d038a0f5c1cc8369064a06fc0c483230512003410f8463005a013630c95bf149900b6016808b086100b60ea81ab005a0cfc250869f096900b60d586fb06121ca4016813d009a0db412292830b4204c21b6d30d0b424c2a09ec13d242d0c262618736843f06fc0ea81c50376087c0f081e301c2470c9f5421f8d9615e437c8431086e10ac07580e507f20cfc3758455082d00361e083d706d20c8c1a28189050614b40fa82890612224425e86e90df611641b7836d038a06ec3008649130e0f64343873f288e1764006835909621114469800928062bf4265930b043e4c82265c21704364d42239c48d06fd0c261eb8369064a0c8c1cc81c5037606fc1848463a53a4a4c3df43098612045ca55949f00a216bc8e180c92852118a184c70323861fc4a23858707f20c244748472861306ac19f86ff03ae59644e6949d061246f4152890d034d0fe62658bd305fa0fe415288e9086249ec8bd932f01d60394246852a8e0750a423982f90dfe12845e987f7093d1bfe19f86ed2cb210c438c831688e7129c234856716a611ca231c0e901d610c417c83f90dd60c16182847287f3128434d8bd285f3118c1fc87f705f11bae19f86ea8df31be437f927b044a4b0237fc21f042e4d1a37cd31326e2086c94642838782238a0c4c28303111bb607286eb827a596236ec45f281e549425846c78d1e282c37c46c1a20e433c0b090d8835b06b45e346bf8d7e1b04904816520d91b060b3816f20b51afe908928902c641ca35ec6bd110104a609485508d731abc0dd880507c91abe04985508d4b17342ad89628d4720145c9469d8ffe325a34bc7f71b511a3604f831c8d0348ec84b816526b9193e5e987ff1661185e360861684430884825916b040e4572110c221209208248234221844221b2317c6910905185e1fa94a88c1f016425dc48d2b0a1772124c1312c5242bc840410d84920c8a054c4bb0219027e054809f1b99182e3ff8c308c1323d4a568b268bf71f349ad45f5878a1fd22f8c5130a2a496a242c12517e111569a9936108be44521d2c6c9024631ca1b1c363100a0e921f5c0c3192508d640285508153027c4b98d02813308d4054809908aa37120d3cbd3020e306200cc1a700310cde2d689fe860b11a43fb8484858715b4259896284eb15142fa41ab82ea2df40de83ea82eb0fac0ba81c1159905de2e583b71ec206aa0bac1750be22e720bac177175205d43ff8bac82eb05dc5d483eb0b9e3ff40ba8b9b174a556c5cb82d500322e64a428805175500660918019060a09d20bbc1770ada0faa0bbc5f1173a0fac0bb8ba30b5224a45d281252c66131442a94f511162eb416194850e9635345cc877510c22e6a0bbc15b02ee17c45ce83a907d624a42d68bab2c0a1f243fd8bad1462470c5198b9717362e6409182af066e069c13a41778be22e7456683eb174a171409284c90a8a13140bb8bad058652145cc85f5867a041c3c042c38ff62eaa0bbc3eb150e0b0c2fe8b97173e2e840368baa82eb2ea41f585cf1ffa2e6c1d785c52c664f4c4508805175652145cc875902ee1dd40ba82d48be307141f545eb8c0e41fa255c5eb095605bc0b6904c8bd7417c91e816b23610326a1480c88bcf2ea45208c028bcb04940938c5a897312e439b45e186660abc3a792a68bbf155c05f856a8bbb123425445db8c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3419285e70e2e03ac7094325a5b24d1c104927a863f156c3c7830b02ae1f12185c2dd02ae1ef2184c06b062d084e10985150a2648da176c5f124b2147c9de42e3a456084c28b9332859316ac131966f09050af6926939d0a2e4e82158d23f26d2059484d429394463acc241853908a214da0f0c52f0a620d620a1c14303c101f6339807d1471050e0a184aa84c304c484b8219261908d614e82a91a3507b603986d282931b5c609400f801e1304049402b8056376a069c0d3029107862558ab702c2059482941dd8eba364a0dacc8702de058c91740b7816e05bc6ec4011988200440b0816b20c506be0ee812507c105ee010801b01b105d684e91ed02d64daa0afc02d073e1f82085c1c5012500468fb91b502ca4152007c02d01260e7c73889fd278e211ca0281bd002258d471b8e0b001e3e22008c093073e00b4008810b278e1edc22580930d4a4edc4fe9485278e211c0e08117073e00b4008810b0f6e071468f944706a617b4a02951d01be002439582fb02be05d410182c882eb47648ee91c9226e25248f0415f812652140e0839f005a004408594052a3a4f1c3db884703aa1a944fe93b7034e17cc75685f91c2615142518c088023024c4fe8847033619fc0af400f8022003c9f880ec82bf057c337851c82bf15b46974155834e0aa40d640d382aa034c98641558e421c249b1414f829e1c7c38e930c829f4d7c391931082934d7c3859372828f039c5b3820a8287057c0b3816320ad05062328eb681d31c6c22e8c0281a71c1c98a40b7a15a059c8314089a88e53e4146406b8112201403583e4811301ac049823480d7024c2a8806b008b0efc35c88b70e8e06fc01784a703aa011405b859f02a63cbc044856720520a94af440b7801a02da022c6fb037e1ae4017856b094e1d1c500859f02a601142b382a50d36075caf34045837e280424383310e8e124c049804505c6155a017c3b30df606fc3a383bf0fa21ae404980d3001a28bc2cf8153028224dca7f8f1d1ca6006c0078143072e08cc044941b19da03a4017951104c252e4222402f805e0af445c41438d7240a40a1814703ae05d20a3d207054a06aa0a1c5b5087a0a9490341418df61ae4069800d0126011427783910b3a1f2429e83af055e06ac152869b035e1d9a022c5970112037402240d3837e1d1c1df86b9016e167c0a98f2f06ae0a7c0f69218816f52c45008771122501ae05b83de808b08cc1dd839727f600341498c9f1cbd004e1be82628007000c06983c71fa6050c0a481bd07861ae418b84c30aba1a1c00980410a49004e26180ed01161492001c1bd0d720c5c26180d3000611dc0dd81bd05f1000e00981bd0d720c5c00180d3078e01141d882390dc61b9c1468315063e1a1c2b48e04808b004c0a08147000611d408483fb0ad255c2009c003037a1ae418b809301a60f1c0098079288e40e4a7f9021046619ecaf0873107e6282a009c1bd0d720c5c1e38aab07020dac0dc80d302aa000c0dd809300260d4c343806b01e605ec7f88878802706f435c83170f3e1b9c37186870abe54ca001c1bd0d720c5c3438013028e1f7c0da81bd0d720c5c0dc81410d0e06ec04980d3078e1114084808b01a208e452b81d5051a01140a783150006479489c847323cd06d60de86b9062e06d4069843501da38dc32441b5837a1ae418b8687036a004e0dc801314ae06ec0de809301a60f1c2bb9039008a08cc001835303c2474c8de821b23d506d60de86b9062e1a1c0da81f51cc606f435c83170d0e06d418a831f0f8607d423a80d1014906d60de86b9062e0f1c3cf8aab0dce08e47318474833f01ecab14045878e034c35c831703720ac40da836b0a5240e414686e3068e0c841768045063e051c0cf893f0f7d0ac61588154836b034c1e3819f226a06d481c838100d506d61a38321280101ae0cf83c7070a08e40da86b9062e26240dc80d300260c24035830b0c920074177430b8ed613f2184c4c3061203b44eb8a3705dd0c2634384c30ebe192423d865712ca38c2183c455221e11748884019855e0ea419e838900310bd6a03811685831aa43708732855b1aec25c42418ab6001c53c423b8afe550a0e1c5cd1321001e3eb86af000e146a0dbc3391a59061686090bb0a2a4312003c0070125053e1a0833f0949000e2388003076502963568e30800f053c2b68687030a1ac435b80070eae1d8c3118d1e800f053c2b6800701be1a1c2fe85ad0fc21ef43e3836706d619a4424828d18e1001e0c286b10d0e053c2d6856d0bda161c35294850892112cab18623001e1d5c9e4858b2c22001c0528352830b1a1c39b814f898a024a0a6d56f0125032e8a39239247e15c491d4025862a01e401294fe80d7115c348823a804b01ac012920f27b101ae012920f062a01e40c2884904b24084902806b1a2217342ea941f01960d340e340cb8126184430380cb0cfa0c5c36287150b861c7438b93468197024c3038613257a29e2035c185062a01e407d814f004a1334902860704b254049078a9f13e2070c06883fe804b511c9078449241e0c5403c818500d63c7412c81532042068407d8025037a110435c8093062e14a43988381141606d41ac409ba592053204cc805062d01de03b9562812f0e6c3e885010dbe0f240658233036e035c310941b051a02641498309050601e423b82ad038a) (ReplayFast.packedGroup 6 0x49fc0e98116811f005c938808f018e41ac01a808500b203748a8408f81b649dc00b9271105a23ac1b48542810720b4475854f0a1e55c200bc0eb24f218f4063906b01b649dc00b841d24e606040ea816b02de46ec937805107fe136c3d8928129de144c45f88eb0a8d005e22c80eb24f2031c835841d085e0fdc1f99273026205f492f82110cbe49bcaa780c720d6036c93b85b329de05ac04188bb2376183c41994d722a2437c00b808f014105f60759279083a49cc063906b01b649dc0c89267067503ae063906b01b649dc33b80eb02fa3e341149267032249bc94095010b6649ca0c8c3f3018e41ac06d927702b605ac09691ba81d703ac0bec0c720d6036c33b8f8d04520ad493740eb818e41ac1a680eb24e6031c06d84190cee00947c640eb818e41ac06d92770cee06040ea816b02de46ec937805101e63e3403c8315106205f4810802304721652063c191083e49cc21b92790ca6011c1b080eb0262036c93b80c723760dac45e88bf11aa23ac2a384db09c649fcb1a84590e3a12c2063c36d02b60644023836f29560dbc1b6815b0322107c939843724f2194c1b080db24ee481c06388bf11d655642a3436f86fa064420f9273086e49e432980eb0262036c93b82df24fe18a41b79207018e2304490871d0cf10dbe1be836d02b6064420f9273086e49e4329836101d6036c93b802501e6497c034836f08190df61b6815b0322107c939843724f2194c1b080db24ee49bc0b3816d240e46ec1b580f306df22fc475854709b6520a1b6c191083e49cc21b92790ca60d8406d92770a9e23bca39836b86c203ac0988407091a037c8a8436989b61384a6b91ba832306449384363aaf6151a0c8c36101d604c406f80e522a2437c22f836306ca49cc215819086cb0194246834508110d8e075813113d21b74939842b24f10d8628780088697036c93b85130a2a0d2c94042e7aa423e320c0c0db24ee0d841738515240e499c92f8211030249ba1aec23b0bd10b9e1ae927100be056c06d927706c610bc2a782e702610d8e06d927724f2194c2a7957308190b9e4779473081a1024173848d22a10d860ad80db067649da1aec15b01b649dc19d80db080202041f4844702b649dc3d4927f06b7137ca6e93f70a850d66417808486970c64903433b8b664a0206dc0db04ef13042618308832f0cec20541918e3a49e206dc56d01b649cc214906b04ee49e47c68229065224dc937800d0006065c0e340db869609dc200844500120d2c13b8401088a143c938813124f2036c8a8806529a249b206dc50f04ee49e432980db21be503ca6888ad00d251cc92f84070322122c93e434b84ee49e421a906b06960d36114926e869715bc21a906b083649cc02f827724f2194c09887b30ad215743dc9281069649fc314871d0cf22464a39840d0a3e481c70e8f8c869704c48a885a301da1c4c71b927a84ef09dc21f906a84ef09dc21c8130868b51ec25442778ada09da19dc8bd11aa12ba13bc309084e49cc219827724e10b9e32c865f24fa064492f42778df60b9c13b927b0cb213ea13bc6fb05ce49ec392927d091612bca3d8b6284e70c4c167427184ee09c4139826f244909c68a1827122990cde6b9812318d509de90c923504ee4512126c79b049a4d6428f936e849b14542fd413f866e09343ff813e866f38644da8dc2866b23fcaab86571109044608888b3069a0dc475786490d521a1c26183318f8e1f140d28734822306fc1cb88b306e64ab40e2834d190626a4198834d02210cc621d81d50da20e9c1ef853d08ce1574279418f8a3615b44d5818f0d1e06941f143278ada25b2192c39303550c7e744847086175254a7a41a58e7a0692182cc2f05ff1fec61642fda23e448c28a90da84cb0e6c132409b86e60d9c04d42eda65a4be410192a4857b4bac9908203253104ee17682bc811350cc044410d878a043205ac3af016901b62e4806c814f029c09d42ef835a2b52173c0350b410026075800883bb16c40ee426d8e4a09b216ac33701250a6e0de86b8852b00b4b134247a90a024a0fdc1fd130107a63fb8d76829713cc0de8b8c827f26d470a408d8036126200cc0190f1e055c27b89c905361d1c0e083528033556c357813f0032052c184856105361e3c47686870d160a543de836706e60234a4886b50e4e11b20a5ce55061100668e1801903d213ac0a5856b071a0c240f4829b09ca395429085a5020e390c2f0401982960e3414d801910e6155c1a5833d0b920c248e18e550a7e142415794630e9e386a00cc13f02961f2414d8309238623b40ea8019252a4f4c450824680330bf400c836482971d1c1f2413f85361d1c0fd8561064e04fc0a582e705aa0bbc2b2887303ae22242b0878f06121a1c04687bd15363e32177c2e703f6158409f878f06121a1c3e287bd011a2a6cafe42e78e8e07a40fd832701260a6c268853b09ba0cec20184a5060a06741e841fba3860a6c3a3835306120a6c1ae81fb05fd0a6e3f6829a85ab0a8c14e856485370a6c184417b8c6205ec08a40b7816e1a0214dc78f0ab60a6c0ab8a528537156c2e9896d0f1e1d1c2ad955b14660a541b981e90842521417381570f7a1f143b4830b11724f3461982d517ea2ecc14d83bd19710b9e14a837306ce0dc42ad8a332ab61084a4289c90ba60c7c17782e70ed21edc45c8d09279a)) (q (ReplayFast.packedGroup 6 0x36006802f0356029c04b84ff01250036184806b001a0c7c00683e5026e149c049c53d00d613bc049802f035600341848129003213cc09780990de6025204cc01909e600bc0d587a106ae0dfc03584ef012615441da806d098610ec34384c90af60b043728835074d01ae049802f0356003435c831703a204a2017c00d05f20034049855107ca0264006802f0a7a01ac1ab8093019901ae017853d00d60ecc13484fe80d700bc29e800d07ca0e2c15f80a7238613cc0358357053204dc2388f1b067a2364277406b80d60c5c017853d2916029e00682f8805f1abc006802f0fae0064094402f805e13bc2ce806b062e1f2400683e509e6029c05a83b3055e0cbca5985e30eea20fc1ab40b5805e00340e3806b062e0d3c26186870ade341c54c8330814f1f5c0068128805f003400183570fae04a43f990b900321b443ba84f3037211c4093888c801b029c1ab800d085a0eca006c37f014e0d5c00184ef0b92003429e82af014e0d5c00184ef075e16741dd80930aa200bc19281ab0f920f6c18481bf08e20ccc091875928c6087c3ba885310aa21f441f881711160f7c118822f06021de419982af03ae0b1c0f782c5019e0414080881e814f003429e80a707660abc01781ab075a024c2a887c90376167427794c910a6036a053c8b3037613bc2ce802f035608b4006853d075a024c2a883250f920efc1ef81bf08e23c0c4298857102e21c41bf80bf0db609fcb35402f805e0444184402f801a06fc23881bb076600bc1ab80a707be14f427780b51e064efc76540a7805e0d5c1d9800d0a7a00640dd84f3055613ba017c1bf08e2024c2a880a707be1e840178316814f003429e800309de0ebc0df8471016a0ecc19982af072e172c781875910ae2154411888b060207ac2cb83090fd202e405380e306fe03741da80df27ce24ec22788f32972239424e40dba52a0dfa006c3b911660ecc4d481ab069200340df835708e20cfc0eb829711110336a458128816b14f409184ee811f0114047806f12cd023e0e28316808b2b9402289a103a901160478ae5008a159c0668557045a15ac00c8493012611a406d83bf1166129c18185df016a121c74c830881b7134c06d84a70aae024c234822d0ad6006424983030bbe02d424384f92961036e2ab82990ad60064249806b062e3a441818153090e167c2ef91452a32076a066c1d504f20c22022cae503aa211c234804506ce0dcc1df84d3255a0262022c1d5012a0c5c4238469008a23f204ac5bb13d6269c25e828f2971023e57281bd03aa0f2c35c831704d6269c25e85bc810b0d9ca89406f812607541238007108e559c0f1808f038a02141a989c90c9e0754423800700de2c340eb82a3002d01be0379434811f042c0ea9567048e211c0f18007010a02544d0808e812b2f4c4088b0c811f0754ab38247108e078c15480170ffe2c440eb8b30810b2d1c5818b2700df0a9403740838d5655ba037c1d7002d017632c848b0e1e065a02dc5cd0ab651fa009c013090100d601a919a80b30d444be85170a26492a02ad05f0f764192024c609295a06da01ad1950a2a452a018c00f193d008e31c964e802f031c835802324de005c1149278802f031c8358017240e016c06d927702ca00c494095490b6649cc2a7841d11ee49c44178035010900c633180db24ee031c8358017240e059434387a924fe0d6c184927102ae10bc20e8131047649cc2f481810a2a2db4385871724fa50a493d4023802e481c02a91bb018e41ac018802324e6016c06d927702ca016420e927109c201242a14059818e008c9398017240e036c02c82e72a910166063906b00aa46ec0119273002e481c06d927702ca153c477950f00ba326a02ac0c7004649cc02a82e700b2136c02a802324e601bca84927e80df031c83580db24ee49e400b920702ca55242a788ef29fa4a04328879500bb0bcc29a4059818e41ac06d927700aa49e40119273002e481c0b2854311e2500cb3f92710832062c0ea83f30a1616ac06380db0bda01f47c64055804649cc063906b002e481c06d927702ca1074938835b2ad501261ac88f68047031c8358017240e016c06d927702ca14542d9854f250223bca39840d0ca61ec493c4017818e41ac06d9277002e05ac0b791bb009249ba00bc0c720d6008c939818101b6005c22184b703a9012602c805500910166011927301d649e406d92770a26553a02ac02324e603ac93c920f24be197c063906b00be060406d9277002e49c420688bb117e500c47594dd0a8e49fc26d82df0231012606d9277018e41ac011927301d649e4907925f0cbe017c00b927100aa50f4287804880ab008c93980eb24f2483c92f865f018e41ac02f80db24ee005c938834b0093103402c88ba8047036c93b80c720d6005c93880eb24f2229c794807b084604c402a815b02d605bc8dd926f0046437c22f805c804703cc02486150046025416782730365017606380db002e03ac93c842300f655c4063906b01b649dc02a816f24de005c93880eb24f200d4287836309be55aa02cd40329ba55aa02ac0db24ee031c835801724e203ac93c842300f600d402a80830109015645380c720d601648a880eb24f2199402e925f1ca63ca403d8cc70502005c06d927724e201bc2118131011e437c22f8035019a511c2878139028a0d8c02a84db09be) (q (ReplayFast.packedGroup 6 0x704036804515c61fec56a406d8c92069432080ff068e0cb421d869509861a1c68381bd031e001c0f181b30f16188c366861d039e2a7c22483fd29720204072949b013616fc079811d00da2fe46128b95178629dc14e88d880db02d45fb8bb317e22e145f58bed00da59ac2888176816b1fec5c98bd518462f0414e80b4836706cc0db87fb18362e4c5ea8275184506de6128c31183a0d0c5eb41b397ee2f1c5f7834317e1069607f84c30d0e341c0f182a50f2e06ca0c7c349024f19241628641031d04661db827b07cd03fe261811906c216040e082fb03aa1a1c00381e303b619240de843b1a0e1b440db832d034a181c32186410c8a15ec22582d9054a1b1c04080df011621240728775010a0d4c3da897714aa03fc0938bf717f20e4cae88b84824f2a2c0938b9504b63f8c0918be884b7172460941278ff6049c3f5896f0b8e31fa0d2c43b0c920bec00383992935049e4ae885917263c0c5f341198986078c11d8687000e0704170877506aa19240de843b1a0e1a540a986d10cd23b840d2805703fa1d04a658345071a11f40ea8391055a0e5c12d823301ca09741c2828702321fec1ae4119984a049c08c438d95160e7c5728c2513f22e521a2c1db08761b440de8397068a2fe2170c1bd05c20e34003843b0da20e7e3fd835d17cd0e360ed843b0da20d145ec42e185c2076c5fc42e183820a943a28687000e0f34324869514ee0e341cf885305c10e7e4a88c310fb6169460e438d83c61f143b58352855b001c21d86d1072e0e641568c3106bb308c3678b92855b0e641cb843b0da2076c15687fb068b2fc43678b84855b1a1c15681db06ba0d145fc435d8b4e301a1a2c38d06ba0e641cb81c10d0e0ab40ea86490d2a078c2618683087608ec6128345172a0b842e2885310aa254441087db0e8a0a943ba87591e2e2f5c60e839b05e21ddc49d94ca8733078c26186830d0e341c21d864903b608ec0e083d3054a074c3358e84872f076c0038be917ce0e4e3fd8bd88723001c324843b14161864a4d87a70c820a921c7c54727ee54aa1c1c68709861e8c21d43818c6e217c550437f84c64354514437d846e0992163c1e3058d0dbe9d293950a2a49421b6c1a7013a2014177435b8bca363c0918c8c82bf057ca3e814c8403080409f4359879e2fda1abc3570e3a1c5c1ac435786b60d5a100c201024a025a04ec09d17a90dae8fc871f23b10da636a86d917850d8e117826a86c308c4116821086bb09dc35a8dce86b709dc3888719266d0d66391934686af09dc99c871f27590d460aa91ec82db4d9c0b691fc82cf123c24a939326ae059c925410d856e04321a7c2770276016439080ea84cf08c4173412d825a099ca4f434d8cc21a3c4a68029043e09fc173929a824307147598210823f0d3408f81210ed90d360e588151026219c41c81f10246030218ec31d0e1a334a110ccbd0ffe336205fd5fd017e08821a5ccff0546328a1a2c12702462e3219dc33b100a1ffc701433b97ee1fdc6da4335a74a4cd410792fa8667071423f858904210cc6409832f90c607c2195c13718050c9e4908678826f04dc4028696863f12c4a928afc862f372c9ec41298c8a2192006c1290019025604a800c805f00bc00640db81b60032053c0a700190c2e193800c86130d740064307866a00320c7c18f00190c0e185800c8107020c0064301aaba003202dc05b001901f603e800c8483090400642c98592003217dca0d00190be6442800c85e3209400642e792da0032156c2ad001908ee11d800c8387070c00642e38b6e0032168c6a500190b0e161800c859f185c006415782ae0032163c9630019066e0cd800c815302a400642c593560032160c2f100190ad64d0800c855f53d400642ab9d520032152c9b700190a664e4800c84cf099c006428f85f60032140c9ef001909fe2fe800c84f3187c0064273ac8e0032135d6530019093eb24800c849752540064239a81a0032118c5cd001908be2b1800c845b156400642298b5200320e0c1c10019087e2e7800c843b1744006421389660032108c5ed001907162d5800c814701bc04740318062028a037c00d038a1bec0378200840b1ef41a982df05a203f20ccc0e5001a19b42d581990c5e00a2100c9670089035614880b3283603541e094fe83df53e423041eb8aa600320f1c56d0019076e0e2800c8303122c32c8180819300342d586610191075e00685a91489074e2ff800c837b06f4006404385be140c0214099a3b6478c28991d680930124304407180e2558a04bc099012d0746508800c838f037c7b241bf836a489a0ddc1bf002e06ec55241bf9372088c55141bb840a087483d41b9a37a47140b7904e836f157427a89d4836707342ed899e832f52e4027844a83231e5c27b418baa821ef205ec0bd0e6906061a2840a82fb48b438e92308283190c7054139a2c6098c32188b8826f369c3ff8dec825f043c5fa4129896616ac21b843f0bda03942c4940c82333e34088c49b2a89042e4ca83fe820b0ca410040f3839a0caa075c21305c501261a0804881c711e412540db8ada1f1a05fcdb1017e31aa034c069081d033e39a8077088903364dd8c20818701ac46c40b587122362053c56d08850266061869d07d5025e1278c6e812b173449b8d110bd1024e22a8141060d01ae1c581aa805f15f42bf855b2815) (ReplayFast.packedGroup 6 0xfcc20d821307ea07f41fb8137038a120c34a8057083e4b5c7c680ed0146126ca7c823103c229c4088811502c20594827402181520104022841f002619cc109824908b200843eb802b0d863e3409184b111ae24042a582a3035500ae1098eb305850086054841b0082084c090801b0bd6010402280a9083e19cc20a83f70cde19ac20d83f300260134010802b0736062a026c213009a03b406c823314de4fba054c04104721624185407b834e023a025c209259d011620e823908a2292200dc0410426006c20e84270665006e020804507ea012c20886730035012e0e2802908a2012a00dc045083e004c4a283f307ea0104109807b1d66006c335873080f701141fa82131309011602082130aea056420880450472162421482e680830394020807b042602a4225847b0e6d02a6020807b0426106c35980bd0e6d01060f18013016601ec0ed80e504260714225804107ea11bc0e081bd0156028c05494471f1a048c06e80bf06960a44335819f2ac6224c088828306b501ee0ed8427083a19940098213038a04cc01493cb0d561a3c353807b026f01f4173407b856a109c20e86650856084c0e281bb2106039c3db82e706c209ac10e8a592ae207bc09f807b0382028ca1d82010a8a08fc13882350e4633fa099c427083a084c31c8272815308c49ec841303fa39ba009c0a911fe02cc05488ff07ea084c08d8411082a004a08dc1c50052296cb314013815204cc009841b282a00543de40a98266004c10980a90c0e10443bb811b0d2a195c02b82390b1e114c0f1844b032a46ac084951d037a0acc07e8a6b0626054a08dc213023502a610980a9026600a4322811b8aea078c08d40a9838a02a2099c213038a199420e863f005202a622893cb0cae0be2009c213026604dc009879d0152162417341398dba4c2a09bc8ff13ee112a009c2130166004c1678a5b0c4619cc0e38290826710a411683788153084c183841f015104be0148a8503c9049e99a839d267d048e1248f8d09361c842e040338342060c019411b81ca112a08cc1e3055d03fe0ed80f7838209dc0038c0306560a6400c815703aa0a6c09e80f382a605f4391871f24a102963e2878d0149033e11f802519a5006e0e281fd282600a400d845109b102e63099412815f4c6c28a9228813b0274385871d2691027699b87052675025e685836902922eda044cc9f03f61b2a02fc0892472417c02f85410286084c91d8f071e0a1f342a283f307ee056c0de922701ee2e2c02e81192486025c07691472a06123410f8df2812f15040a1815b022e417c782817b05160a1414482d30596081c35f40898a820fcc20f841d056202242a28125037a2e2a044c50f288e486c10a905e809b08741734043845210dc0218504809309dc33081e30d0a1a1c0ed804d28fa07040ea81bd012e00b412382c705a2057c7dd8757280a0bd4aee828f0f6e1ea444983670112026c024834108b6038453489e70011026e04d83512625026e13b809b0e32598204dc1a7035646f412291d2812f055c34381db107601de03b860b185901de402810e809f0d0441d404d8d0e055c37a81e30cc2066c34380770136013420081db02ae1b4400181c1009e045c04b883b07520274182404f83c6013c330819b0d0e01dc04d804d06ea08cc001840104da076c0ab86d1279a28ec87883a3012e0274053c30517e901d622785c900ea125a04ec1c103aa09dc19d8137089e128c2e48011092e047403ac971119d013e0e081d50466000c0f1866103361a1c03b809b009a1074136868503fa076c0ab8277009e02bc06e806d07364f3403a8a51051a0dc404e8a57016e025c05381a3024602e419d84a3026d02e619b8a271b2d029e0da834106721c8c6b9409d8382075413b8cd305d6051c1bb8723180611740ba812f06b101b6514811719a60db40dc8219042e414a027c2330cc2066c0f1868702ae1a14131806d21aa013c9f681430ee614cc3e0409b8cc2066c136868702ae022c072866104c60dfc544837d0de101de330819b04da078c1148077013610dc045946103ae164204dc27703d6078c13b8661033609b403b809b014e0fec11481db0d0e055c0e081d5013a141c50387b70f521dfc669813f08621c645e9833f0172086485090950a26426205cd2892522144c942409d83c61a1c3308157045209dc108858d0dea07040ea819b04da01dc04d80a70d0a07f43688603013a07fc65392a90eee1f0204ec1e304ee029c0e081bd03b61a1c0ab82812972027419687b1016b08040ed868702ae01560f1813f01d6046c10c906720c2144c02a409d83c609dc3e080b70eea025c09f843102321c5c617409b8452078c343815704ee198420e94610a060c040cb855f130608dc1b081890de901de0f18277047501b613b80ed04c6099403b94b9014d01360f18277014e29a40578138808b033c07640078986001c10f82e30582095c00c868703c6192473192871c61001e09386490d2a015c21d86d1037a03fc0c784c303c608ec343800703820cb41a381a50e8a19043d6804505f6016c1b081eb0482070c0ea949b0802160c2cd916107060ae408e8313062a08cc12a8133051a0e1c05c80df00da2fdc5fc804d170901b603687fb0fb6301c5ca8c13129e113c2e4899680db30c45c9809d075605c47c6820d05d1011607f818f000e)))) (q (q (ReplayFast.packedGroup 6 0x4f0c75b805526c5026613b930d24761454027849500924d8a04bc277037a076c0e0809702a60d4c003824702ae1ec402c813e812f021c13b80df001a0254048803b04f2076c179808f012e2a4c66388490622002c02c81c90092019413b83b1021203bc40988391176031420684950cb64ee204bc091007607040ea82770092025c97d92d3243e109428a804e812f019413b865f023e48b492a84950a19025613b8269198e01241ea408f85e6019413b80df037a022c04381c100be05449078313063203bc15580850112020c13483d5000e1bd2044c65f0cb64c02042d4031026072c2fb92fb1282473a041c863117607c420692fb0a264c02027c007009e37d2036c27704761ec40e9405f94e607aca34405b8886112431e8053049643c4a5c88ff05ba141c3d78a6880af119425840558e4a0d32027c2a91b59013636e801b0139012e42481c3288d011e335941300321532022c1c1014607540158734806702e4000402f80ca12ea015c005089601c4220401f845e08eca0c401b8e421b72009c2770026006c10f82e28037001c05181db009e09dc009822f0476001c0518229065a1d8c7dd876f001e1f1c2818281297e10dc02381b48027001c009801b0146007c0ed804e803f09dc0f1832d056a055c05280da8037028c0ed824706820cfc5e3401384ee0b4413b8231000e006419681db03c608ec17380a306820ce419f8bf70026006c00f879700b61f0417281910f2e078c024891708561a3200fc339068207a4025401b8376079c215805b03ed004e13b81e3037a08c410885850b0208ec17380a3012a04140c88797005e016c0fa868500921f0418d842b0026045c18e8bd280270f047b88321112602243494003890a2e12000c01f0002078c00982130886112431e867f000623fc52480070382028c0de82b507ee07440ed81c506c200ac0198247040204fc022804d24ce51a40678223042e41bc00d9072809b06fc023c2170d7d01160e2821306c2001c0ed82b50066091c09f81e3037a0704100801300021124221863d149219fc00188ff003e00ac05183f703a209840228a5700be48f2022c247019e1c8c05340338026070400081db000e078c1098449088618f415a81bd149219fc00188ff003e07141b0802b01460fdc0e88117019e055403681b90d7a085c04d402b865a1edc3d8920f010602d200fc00103c6004c1098443089218f433f800311fe292400381c1014606f415a83f703a2076c0e289470376039c841832d0f6e1ec404183610402015409f946902a61e0c189830f07420db405880990e460082001c0b3023500060de8007000600040ed801f05520a7c5d9401f84ee0034000809d04ee000c0f181c5051e0842000c1c1000a004c13b800d03c611041fa8003010e00cc000802b02a6007c1bd80fb008a0ad437a4045838a002404b87d1043e166422885f48057004c001800503c6070413b800d08820fcc0478001184203ac1ca877508b212c44689473005615145c58df11a360ad4b358e0c80574d0499580df151e45da000c0df000100862a281db0055000600180050382078c0098277001a11041f9808f1842021c1fa8a9f0002054c0ed802b0a8a00842fc82b511fe1bd4542812f039a19d2010c92304b216e40108341056a027a010d18326d24d642d1935c8003021c019844107ea2a7c0408001004220f40fc813b04360894005824d11fe1ddc188830d016602b407e801d1445008622083f3056a076c37a802b0a8a57fc2dc80211a2a0cb40b3402b846a36e2010c6f52bfe16e46218d29035e05da000c459006a12c4469883303b600040d582970695000622c823d016600040c24009a6764d2499885a322f900160f182668007001c068800303b600ac00981c1004209dc06f843507ea0424002829100123c740228671008e135404a40478146054c023835b0096032c913404b86820ce46b94047869e034c1a083391add011606f81c1004200ac0ed800505220fd40048f1d086a0394023827710920d4c025836706e601145b387bc808b091c12f80448097091c1488f1d086a506c022c5eb0241002614883c107e1001613b808700660344084802b07ea10d400981c505ee01340258057008a00ac0688109078200140e28013086a0fd413b808700660134010819908b217e470980df0012086c10182ed22d64c1c289836480af00ac21a827704760714009802b01a210d41fa81090382021c01982f7009a000c0a990212552076c010808500ae52e2042c1c102a608140f340578566294c07e404d84621354acd83dd03a5012e01583f504ee066401580d102120704001804d02a60f0400280f914e6012c1f984350146076c009802104ee1164191832d0bf2015c04c85451716039406f80850256186c06181ac800b0014a5c80d711fd015e06f8056809b037c0ed802b086a004c02580eb07ea0bdc010827708b20134143805711fe003c09f404d805610d400980eb04ee0fd40108459009a0a3411988ff00af031c709817f06ca0bb410492d0809b09dc0cc404b80560fd417b8277038a01163348029285211444a94041864a58145fb402b84ee004c01081e30881008e02582bc804309dc21b80230042037c148860d0cce0f0413e4021839e0bdc064401b8a2641e2009c1c101520fd4020801b008a004c010802908a2) (q (ReplayFast.packedGroup 6 0x2c89281c100264d7c9ca93370882022c1b780210f7a21240bc4021848600e403293a50c8e1eb49d9865b081a22ec45f883311d6212c93285468017002413b800d0882037c045808704760704009800b26ba4cd410d820f02624bec3258cc9297223fca2a82cd004a092c07e82d7015a141c085400b801209dc006844101be022c043823b0382004c005932926ae083c97a8025043604c43258cc928aa009c1258506801709dc006844101160194329800b0a1e0d840f5840d04964a1c460862506ae0c9a005c0650042002413b800d0882037c11d800b005e00c401a8515072a083c90f40358ca6022c0438277081a22fc475854709b6009c70940318ca601940488277037a022c04381c100be05440a980ef05e60c64018933f25a6476428981cb006e2882018c65300ca024438f820f239e4c0401b8513081a12fc45d86790bee204a017c1c1002609dc986820f25c1002e00682770016009493387c4801701940108091001209dc006844101be021c13c81db0382004c005930d01961454027849526c6086c3368a4f0261002e329800904ee003422080df0116021c11d81c11092016420688bf1186230447589210a8e136c013800b039200e410d862d103e48b433c80ef01e204541b54027999252e447f82cd22c603f40564021801209dc0068441010e09e4072808b03b607040099111223e441410790f9109200940e182fd009e086c24a81312252192c3368864801309dc006844101be03940ed8081004e116400282e7043e3acc0178009006200840038c0f091a189c4739429041e19b497b402187e6001c0108dbf027e0a8c0078cda8043070405185451b72000401082a30c264fb406a81aa8063002413b80df001a009c22c82e7043e0394759802f000a021c13c800704ee11041fa808b010e303c000861327da00c424591a90436002c1078865084900c68cc821b0016083c43291668013009c22c827701be0034173821f01ca3acc0178001000e4fb401880351eba0022018c27727da00d42478008805f09dc37d871d0e4602749969179285219340174027801a037c01380310e3a1c8c996848d22f100c601881c103aa06f40ed8013007e003c0038b9117ea01ac01e403f806209dc0068441000e07040ea827701ca06f40ed803f008208a4108821f014d01068b1814104c500fe0e0801300822e4401ecc2117ea06ac15188d8806309dc00684410116076c1b081eb005a092c0a085db06ae2fd400c8076804f09dc003800d088200fc0038277006a0d5c04e86430d1e00c445c827f0ddd003613b80df0116076c0068027007a010c22f80f7005a18ec007804906c20794005831f15fa1c2c39188b1266245f446a85dc8087009c00680df01ca010c02e90c109160124864405d891a123c02491208087010c01a870b0092442a021c007007f1c8c607403d804e003421b80df01ca00fc021803d222e42fc881806500ba012488e40438382004c9a6917f2616019402e804926a900fe98f93792316019402e8049271500f60368027001a10dc13b80df037a022c043823b038200f4878805f0016010c077806105be00fc16a918722e2452407f806708ca01748c7826d2321018613b91610f6e0d8a01fc061057e0b7c01f4043822a010c089406180ca0184923403f812200e40e4880f103e230c01f931b015e485201fc8d110ba00e43918243095e0764246863526f900f603681c103aa09dc0de823b03b60c0401f8055007a47548d991f10a2a1234027403d82c248a492387230079015689d8161229100fe0e081d502a2054c907831901de0bcc01f91872276464c2898094807f024401f931b23aa4b3c9938065091a00dc0e585131ce601a201fc0910e4600f497291f126fe072c031826f0cba00dc198403d891a00d60038c0e804f070400681d5086e09dc06f80e5037a021c009802727024ddc8c4931d22324d3c032809100da00d48f9803702c249240a88153241e0c6407782f325ce02240e5826f1026020a01ac43704ee070498e80df23124e0400681bd0116076c02f92490a2a013c24a8049270d009e13b80e50382004c01391232222015401a803f007a04c487890d280ab136c27084df21a65424895403584ee03940e08013004e444403680df2186441488f800d03b600d417e804f092a0124894403584ee039406f90c3220a07040099111224610dc0de808b0476076c02f815306320c04047912d171602ec289804e804f070400681d5086e09dc06f81bd011608ec009803b010a01548cd9181006a0c0489e81612296054c18c8027012b1e0c75640358382004c13b80df00aa46048cd808b007602140de90f100be002c01a809509b6137c8b082df2341025631b838e80ab022c01d8085038200340ea827701be06f404380130122025402a932927264d5c04b924b00c205848fa90f10016072431b8243013254ac1c088ad057e04d4407409989b6137c8b082df2731025e0e0827702a2054c907831901de0bcc97a939b0396018c32e8330810b09dc11d81c10026143c0f5830903a601b452b935d0f52479c9b284e10c660e3a02ac065010e09dc06f8437001a0254048803b038207540de808b03b6004c04b935d261a026402f815102a6479c07782f309c20154289816d24ce4b84042865f065d01568f3823b0602013c7568dd7092a) (ReplayFast.packedGroup 6 0x3d411d801b21021edc33387b1216242cc3a186350cb622ac39d802911821a2440d401b84ee080c845400183c6009c13b81e30002110a00ac013212d000618c831304ee009431e80e72972014c878801511fe00042c980fb004628ec0f680ec80030bc473e800107fd002e006801b001602040e0827703c61124221823b0c7a06f40158021004a0c4c18c830f03a60384125821101ce163413b801d00b500860408277004100ae13b808103c61124006801b0016009c010d22d002243c4010402784ee06f40e08153296e07ac0028a688047094c72b401b801a002c04081c104ee006c22284430046004c91d4023845e08b40e081bd01c251a404082770416008c03c8faf127e098200dc00b0102070413b820b0036499c03c81bd025a008c7d7930d04c2089c02989c526bd008e13b822302d2476200dc277245a088c91d400b810209dc08e800b001a078c05b400b8382006c005811d010209dc0f18a088037078c13b82190262047404081c1089243c4008800a802f09dc9948009214e003400d91f5002e492c0b1816526ae4e4c117818d05b6008610c8130802f09dc00d91f50012429c00b800d0c2a535c117939302de4d5c01282db01cd006e13b800d037a00248539329038205ac0b4815d27264d5c925822d02a60c5410692f4802f09dc00480ed03c600340de82770012429c0e09393088605bc0b2816b26ae492c8fa8073283e0c64096400d8382002e00380a28013078c0e0801304ee022c07280df001210ac20f800b001a053c889935f26a2461422f803b063e12c494588d3280620cca3a915b109500360058009083e10ac043827701ca076c00b800d00361cd404e8c03000a00ca00dc41f0856008a00bc27701ca037c004802f0016107c2158017224a446c87e90c70e4609bc010802b00361cdc074912e8043431c13b91250e6a44c414889428037021c01a8008802f09dc04380df001200bc005841f0856006c3918021231a4bac048806304de009c00b8465091e4e3401a938e804f002c004842b083e09dc06f918d03b612b4247938f004700ac03882d101ed008600d872304ee037c004802f001610ac20f80450382004c040845f00760c7c25888d311a2235ca0186f7106e2404a3a83ed0bde17dc31984db005a00c401380210045009e013916105be4b12018c2bb004e49aa016c03b28060fb4419800b04ee002421580df037a022c0e0805f004602440504023a34a138489f402190660244425806304de204c15181f10182040cae88548803709dc04580df001200bc005842b083e01140de823b03824e0c9d2919d25fa00ec04881cb00c6006c928805f060247e427080212a5622b440780ef02023d241a38bcc804318dc319813128aa4ec200dc27702c200c48fc40178e46117c257918d25d62344048806304de20dc062400d84ee4cdc884845f2641002e13b808701ca037c004800d005e006c20f800b0e3a06f42158045002e008436e802300564c7c8ea8161245229f4108802d01fe119401a9322804709dc39a80388043070488186c1220e433c01081932219005e13b80e501be0024006802f0036002c20f842b004e005c01187350072013401b403985224b3c8b889492649008e13b80e500120034017801b083e009c00b800b085600ac0388361005a03fc0118037841243ca011c45f004500bea80804a803709dc0728009083e002c38e801b005e00342158045037a070410790fb0436437401390cd02c2064c86b802121fd00d60038046805f083c87b401b801a002c13b80090856107c02280df037a070400d802f2316086c8aa9455004e015401087bc805f002c00d871d0012107c1078035123a00bc46a805725d900d6004841f25d20034005871d04ee10ac02281bd0382086c9319455004e4bc48e6862902c219e490e865100424bca017c009083e002c00d820f25d2003438e82770116246c48e948d11aa086c2579263091e51540138645258e4bbc97891cd0c460afc31484e30e721d52006c00b0e3a002420f80e50382004c0068035005e006c10792dc806b04e4880402f841e43d2006c00b0012107c043827904ee037c072808b0382004c03e893706520b9c10883c10b0200b43da80ff0212024c4ce82b7003a086c941801b21c1002e004841f010e09e413b80e501160704009800b261a4444017807d0ce60b9c108802d043603fc09881291d6d002e00482770016012c0058277001210ac20f8045001a4bec90f8161239e00c6709802785ca0b6c1b19160801b002c13b80090856107c0228655001a009c3d6836322c20b6c709402781ca083c13b931d266a049c882862b00760e3c26d84df22c20b7c99e400d84ee0034916933502c24762005c009083e10ac13b80df01ca06f404581c100be00940058021004e072c32a8063001a4c7499a910523b218ac9ed803b01221384456838f101e143c07786a0804f09dc97392fb25a6473c980871f03250086299950c801b09dc19a871f041e4b9c0c391ce801709dc8ba820f22d1002613b80df037a022c043823b0382004c00684410012002c8ba919d2302086c013400b801209dc006844101be06f4045808704760704009800b26be0084013c1310c963324a5c94550496141c1b08783004d0086006800904ee002c0e0801326be0084012817880430034004827701ca))) (q (ReplayFast.packedGroup 5 0x6f45c881c10146071413b81e3055e30bc00b80051841005e13a8bd3048e0bfa006c2b5001a0056402860a801b071400682770ffe0d840f182af1849003600681c100de003c0f1800b0355003600a8017001e002415a81c100de06f45c5801103b60882004c00d04ee08bc1f981dd0d7a0024501401784ee00741f9801b002d00760e2880504ee1ffc08c8e0e802b00544028247038a09dc1b08e0707e6006e3b58362802b005400bc3f3045e07140e0827700120d8400f808d2ae100560e282770ffe0d8408c8e08801b078c12783f3002a00340028c14801b076c12783f3002a2fbc0038c19037a2e2c00681c504ee00440d5800f18361fdc1578c1c802b093c1f983e9000e00340de80150b4a001400b801b1722052c5c9800b001e06aa00dc00d049e0fa41f980150b4a001400b80070036308c616827500222f540d580b3004243541328bc104560a847d9401b801a093c1f483f3002a16940028017000e09dc13f800f0356006c0a682470e8a008cb1985450039008e3ff8c20803b070442988dd09da1ffc03d401783b606f413b8b8517ee2fc413f854517f20f9c42988dd029a091c3a281ad09d900560028015049e0fd41fb8007003a308400b89ba803b007400a80230b92067412783f5000e003422c81bd038258cc264854504ea049442988551042148c200840500020604246848911361f2c7c7901520323c4c761871b02a60dec0d88c2f17a60d1c67782890219008e003800d037a2e440a5800b0356003c351401d837a2e2400a8021003a06aa010c19d049e0fcc006800f01660b246088c0b089a58cc26485c512d5007600a824f07ea0fdc003800d002e006c3ff8c0e803730bc0088c24802f09dc181401583b62fb40ed81bd170a06740038bf5049e0fcc1f4800d038a172400e93d3119a4a54a318bb317b200545f880030992151400b895f0352148c46f835f092223ea00ac0d1049e0fd41fb82770036051407280dd062e005200ec1db000e2fd412783f307d200340e288db002e00145f8401583fa005200bc1db038209dc2648545002e139c1778745052a2fdc3fb82af17f1006e0e295290906051414987a504a1005e264854509d1005611880e508de038c0f9807e80230a9c1c581c100262362005c1bd0a8a136c153838b0a1e070400580e128d2476c0838009211a334c0b488d90f062e02005c2a70016002411f400b8012070426d81170a8a0a9c9178125036a201498782df0382136c08b81bd05aa2e4a000c00b0002070413b8009002900060f18277000200242244001801200340f1800b002e070413b84430c7a0004008906300a243c403381310392) (q (ReplayFast.packedGroup 4 0x45fc800d038200140ea81bd04ee006414c8157000603ca000c00503b600245f5800d038207540de82770fce20ec168800300022fb2004c00d04ee002400c82d1002900260e0800503aa0034004800b024a06f413b800f0532055c079400f8012070400281d50016003400881ab001e0052005c0131846002c0664013900a00360ed8bf504ee004c617800d05a20bfa006c013185e076c5fa800d17a60e240e0800503aa0cf400482ff001e00f2009c00d17a6078c0ed8bf50012070400281d504ee00641578c21045209d460c400d83b62fd41238013002e0bfc60c800d185d005e0e0800503aa076c5fa8247185a1f24601800918421bf4607401383b62fd41238c2d0032043a000c4a30002100400483b70daa01d2005c21f04ee0b1a004c1bd00122e2c0e0800503aa076c13b8b85002606ac0038b9103c6002c0a582d10d45004e0de8013000e2e42009c1bd001e2e4c0ed81de801306f41178007172200241148277055e1ffc5ca400d845e08a413b82ae8013076c0de8b84800b00340ed81bd03822b5400b8009000a2fc400181e303b62fbc0e08ad50a8a06f45c2827704fe2fe41f38855048e213c0d6801302e5005e00681db038a09dc0f18007055e20ea006c007001a071413b8017045e002461682af021d005e0068c19001a) (ReplayFast.packedGroup 0 0x3800903b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38897 : (runProg 6 (evenMask 217) (s38897,get4 s38897 0) p38897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h64 h72 h78 h80 h88 h100 h103 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38897 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3274 64),Z6610,(R u1 Z4 1)⟩,⟨Z988,Z4318,Z7276,Z988⟩,⟨Z1765,(R (R Z5160 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u49 Z2502 49),(R Z5834 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z141,Z3566,Z6810,Z141⟩,⟨Z1186,Z4607,(R Z7510 u88 88),Z1186⟩,⟨Z1973,(R Z5291 u103 103),Z1973,Z1973⟩,⟨(R u124 Z2665 124),Z6062,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z462,Z3741,(R Z6971 u88 88),Z462⟩,⟨Z1381,Z4954,Z7610,Z1381⟩,⟨Z2182,Z5540,Z2182,Z2182⟩,⟨Z2843,Z6242,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z597 80),Z4096,Z7120,(R u80 Z597 80)⟩,⟨(R u93 Z1497 93),(R (R Z5060 u14 14) u78 78),Z7741,(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R Z5681 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3023 u60 60),(R Z6454 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3333,Z6654,(R u65 Z28 65)⟩,⟨(R u20 Z1005 20),Z4386,Z7325,(R u20 Z1005 20)⟩,⟨(R u100 Z1849 100),(R (R Z5179 u14 14) u78 78),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2519 113),Z5871,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3614,Z6837,(R (R Z269 u8 8) u14 14)⟩,⟨Z1210,Z4660,Z7531,Z1210⟩,⟨Z2032,Z5426,Z2032,Z2032⟩,⟨Z2755,Z6096,Z2755,Z2755⟩⟩,⟨⟨Z515,Z3799,Z7005,Z515⟩,⟨Z1407,Z4975,(R Z7646 u88 88),Z1407⟩,⟨Z2210,Z5575,Z2210,Z2210⟩,⟨Z2859,Z6284,Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4138 u14 14) u78 78),Z7149,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u78 78),(R (R (R Z5094 u14 14) u78 78) u103 103),Z7785,(R Z1552 u78 78)⟩,⟨(R u45 Z2332 45),Z5719,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3043,(R Z6484 u88 88),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,Z6696,(R u65 Z62 65)⟩,⟨Z1101,Z4470,Z7348,Z1101⟩,⟨(R u100 Z1865 100),Z5229,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2553 113),Z5988,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3649,Z6892,(R Z321 u8 8)⟩,⟨Z1324,Z4717,Z7552,Z1324⟩,⟨(R u100 (R u72 Z2074 72) 100),Z5459,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨Z2779,Z6140,Z2779,Z2779⟩⟩,⟨⟨Z550,Z3854,Z7054,Z550⟩,⟨(R u20 Z1430 20),Z5005,(R Z7667 u88 88),(R u20 Z1430 20)⟩,⟨Z2242,Z5604,Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z6382,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z4163 u14 14) u78 78),Z7206,(R u80 (R u72 Z821 72) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5113 u14 14) u78 78),Z7833,(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),Z5741,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6520,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,Z6770,(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z4532,Z7490,(R Z1143 u88 88)⟩,⟨Z1938,Z5259,Z1938,Z1938⟩,⟨(R u113 Z2602 113),Z6020,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3713,Z6948,(R u72 Z386 72)⟩,⟨Z1350,(R (R Z4917 u14 14) u78 78),Z7580,Z1350⟩,⟨Z2151,Z5499,Z2151,Z2151⟩,⟨Z2815,Z6190,Z2815,Z2815⟩⟩,⟨⟨Z569,(R Z3942 u103 103),Z7092,Z569⟩,⟨(R u29 Z1477 29),(R Z5035 u103 103),Z7707,(R u29 Z1477 29)⟩,⟨(R u124 Z2278 124),Z5646,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z2983 124),Z6418,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4186 u14 14) u78 78),(R Z7234 u88 88),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5132 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2457 u16 16),Z5805,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3207 u128 128),Z6564,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3284 64),Z6618,(R u1 Z10 1)⟩,⟨(R u20 Z993 20),Z4336,Z7309,(R u20 Z993 20)⟩,⟨(R Z1787 u36 36),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2507 113),Z5842,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3574,(R Z6819 u88 88),(R u100 Z176 100)⟩,⟨Z1193,Z4618,Z7515,Z1193⟩,⟨Z1978,Z5296,Z1978,Z1978⟩,⟨Z2681,Z6070,Z2681,Z2681⟩⟩,⟨⟨Z479,Z3760,(R Z6976 u88 88),Z479⟩,⟨Z1385,Z4960,Z7625,Z1385⟩,⟨Z2186,Z5553,Z2186,Z2186⟩,⟨Z2847,Z6254,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z602 80),Z4115,Z7129,(R u80 Z602 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5065 u14 14) u78 78) u103 103),Z7748,(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z5687,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3028 124),(R Z6462 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,Z6662,(R u65 Z32 65)⟩,⟨(R u20 Z1009 20),Z4396,(R Z7333 u88 88),(R u20 Z1009 20)⟩,⟨(R u100 Z1853 100),(R (R Z5185 u14 14) u78 78),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2524 49),Z5958,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3619,Z6849,(R u72 Z276 72)⟩,⟨(R u20 Z1219 20),Z4678,Z7535,(R u20 Z1219 20)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5437,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2764,Z6116,Z2764,Z2764⟩⟩,⟨⟨Z524,Z3813,Z7012,Z524⟩,⟨Z1411,(R Z4983 u103 103),(R Z7652 u88 88),Z1411⟩,⟨Z2223,Z5583,Z2223,Z2223⟩,⟨Z2872,(R Z6354 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4143 u14 14) u78 78),Z7159,(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5098 u14 14) u78 78),Z7799,(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5724,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3080 124),Z6496,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,Z6735,(R u65 Z66 65)⟩,⟨Z1114,Z4498,Z7354,Z1114⟩,⟨(R u100 Z1869 100),Z5236,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2557 113),Z5996,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3675,Z6897,(R Z325 u8 8)⟩,⟨Z1330,Z4732,Z7559,Z1330⟩,⟨(R u45 Z2084 45),Z5474,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2783,Z6150,Z2783,Z2783⟩⟩,⟨⟨Z556,Z3861,Z7058,Z556⟩,⟨(R u124 Z1446 124),Z5010,(R Z7674 u88 88),(R u124 Z1446 124)⟩,⟨Z2255,Z5621,Z2255,Z2255⟩,⟨Z2953,Z6390,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4168 u14 14) u78 78),(R Z7215 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2397 45),Z5746,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6534,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z6793,(R u1 Z104 1)⟩,⟨Z1148,Z4540,Z7494,Z1148⟩,⟨Z1945,Z5263,Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6032,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3719,Z6952,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1355,Z4923,Z7590,Z1355⟩,⟨Z2158,Z5516,Z2158,Z2158⟩,⟨Z2822,Z6202,Z2822,Z2822⟩⟩,⟨⟨Z579,(R (R Z4052 u14 14) u78 78),Z7099,Z579⟩,⟨(R u93 Z1485 93),Z5041,Z7712,(R u93 Z1485 93)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z5654,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u124 Z2987 124),Z6426,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z934,Z4196,Z7241,Z934⟩,⟨Z1712,(R (R Z5137 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u80 Z2476 80),Z5812,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3216 64),Z6578,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z6632,(R u65 Z20 65)⟩,⟨(R u20 Z997 20),Z4350,Z7313,(R u20 Z997 20)⟩,⟨(R u100 Z1799 100),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2511 113),Z5853,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3579,(R Z6824 u88 88),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R Z4633 u103 103),Z7520,(R Z1197 u88 88)⟩,⟨Z1990,Z5302,Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z6078,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z3765,Z6984,Z505⟩,⟨Z1391,Z4965,(R Z7637 u88 88),Z1391⟩,⟨Z2192,(R Z5560 u103 103),Z2192,Z2192⟩,⟨(R u64 Z2851 64),Z6264,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z606,(R (R Z4122 u14 14) u78 78),Z7133,Z606⟩,⟨(R u29 Z1507 29),(R (R Z5069 u14 14) u78 78),Z7761,(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),Z5696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3032 124),(R Z6468 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,Z6674,(R u1 Z37 1)⟩,⟨(R u29 Z1051 29),Z4426,(R Z7337 u88 88),(R u29 Z1051 29)⟩,⟨(R u100 Z1857 100),(R (R Z5192 u14 14) u78 78),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2528 49),Z5966,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3635,Z6860,(R u72 Z286 72)⟩,⟨(R u93 Z1281 93),Z4694,Z7540,(R u93 Z1281 93)⟩,⟨(R (R Z2056 u8 8) u36 36),Z5442,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2771,(R Z6124 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z534,Z3823,Z7023,Z534⟩,⟨(R u20 Z1415 20),Z4990,(R Z7656 u88 88),(R u20 Z1415 20)⟩,⟨Z2233,Z5593,Z2233,Z2233⟩,⟨(R Z2889 u88 88),Z6364,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4148 u14 14) u78 78),Z7177,(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R (R Z5103 u14 14) u78 78),Z7805,(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),(R Z5728 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3087 124),Z6504,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,(R Z6752 u88 88),(R u65 Z70 65)⟩,⟨Z1121,Z4512,Z7371,Z1121⟩,⟨(R u109 Z1905 109),Z5245,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),Z6004,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3689,Z6906,(R u72 Z332 72)⟩,⟨Z1337,(R (R Z4908 u14 14) u78 78),(R Z7569 u88 88),Z1337⟩,⟨(R u109 Z2116 109),Z5480,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z6160,Z2787,Z2787⟩⟩,⟨⟨Z560,Z3874,(R Z7083 u88 88),Z560⟩,⟨(R u124 Z1458 124),Z5023,Z7691,(R u124 Z1458 124)⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z5627 u103 103),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R Z2967 u60 60),(R Z6402 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4172 u14 14) u78 78),Z7221,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z5122 u14 14) u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2412 109),(R Z5792 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6544,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z6798,(R u65 Z118 65)⟩,⟨Z1155,Z4552,(R Z7502 u88 88),Z1155⟩,⟨Z1960,(R Z5277 u103 103),Z1960,Z1960⟩,⟨(R u113 Z2616 113),Z6046,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3726,Z6957,(R u1 Z408 1)⟩,⟨Z1359,Z4928,Z7594,Z1359⟩,⟨Z2166,Z5527,Z2166,Z2166⟩,⟨Z2835,Z6212,Z2835,Z2835⟩⟩,⟨⟨(R Z586 u16 16),Z4075,(R Z7108 u88 88),(R Z586 u16 16)⟩,⟨(R u93 Z1489 93),Z5047,Z7718,(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z5658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2992,Z6434,Z2992,Z2992⟩⟩,⟨⟨Z962,(R Z4224 u103 103),Z7248,Z962⟩,⟨(R Z1736 u36 36),(R (R Z5142 u14 14) u78 78),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2491 49),(R Z5819 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3260 u128 128),Z6586,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,Z6639,(R u65 Z24 65)⟩,⟨(R u20 Z1001 20),Z4364,(R Z7320 u88 88),(R u20 Z1001 20)⟩,⟨(R u100 Z1845 100),(R (R Z5174 u14 14) u78 78),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2515 113),Z5862,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3593,Z6832,Z244⟩,⟨Z1203,(R Z4648 u103 103),Z7525,Z1203⟩,⟨Z1999,Z5419,Z1999,Z1999⟩,⟨Z2748,Z6086,Z2748,Z2748⟩⟩,⟨⟨Z509,Z3793,Z6993,Z509⟩,⟨Z1396,(R Z4971 u103 103),(R Z7641 u88 88),Z1396⟩,⟨Z2203,Z5567,Z2203,Z2203⟩,⟨(R u64 Z2855 64),Z6272,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z611,(R (R Z4131 u14 14) u78 78),Z7139,Z611⟩,⟨(R u93 Z1530 93),(R (R Z5089 u14 14) u78 78),Z7773,(R u93 Z1530 93)⟩,⟨(R u109 Z2328 109),Z5704,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3037,(R Z6476 u88 88),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3384,Z6682,(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4454,Z7344,(R u93 Z1082 93)⟩,⟨(R u100 Z1861 100),Z5217,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2549 113),Z5980,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3642,Z6876,Z300⟩,⟨(R u93 Z1293 93),Z4706,Z7544,(R u93 Z1293 93)⟩,⟨Z2070,Z5455,Z2070,Z2070⟩,⟨Z2775,Z6132,Z2775,Z2775⟩⟩,⟨⟨Z542,Z3847,Z7042,Z542⟩,⟨(R u20 Z1421 20),Z4997,(R Z7662 u88 88),(R u20 Z1421 20)⟩,⟨Z2238,Z5599,Z2238,Z2238⟩,⟨Z2893,Z6372,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R (R Z4158 u14 14) u78 78) u103 103),Z7202,(R u80 (R u72 Z808 72) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5108 u14 14) u78 78),Z7813,(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z5734,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3094 124),Z6512,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z6760,(R u1 Z89 1)⟩,⟨Z1139,(R Z4524 u103 103),Z7377,Z1139⟩,⟨Z1924,Z5253,Z1924,Z1924⟩,⟨(R u49 Z2587 49),Z6012,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3696,(R Z6920 u88 88),(R Z352 u103 103)⟩,⟨Z1345,(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z7573 u88 88),Z1345⟩,⟨Z2133,Z5493,Z2133,Z2133⟩,⟨Z2797,Z6184,Z2797,Z2797⟩⟩,⟨⟨Z564,Z3881,Z7087,Z564⟩,⟨(R u29 Z1473 29),(R Z5030 u103 103),Z7698,(R u29 Z1473 29)⟩,⟨(R u100 Z2273 100),Z5634,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u124 Z2975 124),Z6410,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z908,(R (R Z4182 u14 14) u78 78),(R Z7230 u88 88),Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5127 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2433 u103 103),Z5798,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 Z3169 64),Z6552,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,Z6804,(R u65 Z128 65)⟩,⟨Z1169,Z4596,(R Z7506 u88 88),Z1169⟩,⟨Z1968,Z5284,Z1968,Z1968⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z6054 u88 88),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,Z6963,(R u65 Z446 65)⟩,⟨Z1369,Z4935,Z7599,Z1369⟩,⟨Z2177,Z5535,Z2177,Z2177⟩,⟨(R Z2839 u103 103),Z6220,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z592 80),Z4087,(R Z7112 u88 88),(R u80 Z592 80)⟩,⟨(R u93 Z1493 93),Z5053,Z7734,(R u93 Z1493 93)⟩,⟨(R u45 Z2308 45),Z5674,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3017,Z6442,Z3017,Z3017⟩⟩,⟨⟨(R Z983 u84 84),Z4248,Z7266,(R Z983 u84 84)⟩,⟨(R u100 Z1752 100),(R (R Z5147 u14 14) u78 78),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2496 49),(R Z5827 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3267 64),Z6596,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3278 64),Z6612,(R u1 Z5 1)⟩,⟨(R u20 Z990 20),Z4326,Z7285,(R u20 Z990 20)⟩,⟨Z1782,(R (R Z5161 u14 14) u78 78),Z1782,Z1782⟩,⟨(R u49 Z2503 49),(R Z5837 u103 103),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u20 Z155 20),Z3569,Z6811,(R u20 Z155 20)⟩,⟨Z1187,Z4608,Z7512,Z1187⟩,⟨Z1974,Z5292,Z1974,Z1974⟩,⟨(R u100 Z2666 100),Z6064,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z463,Z3756,(R Z6972 u88 88),Z463⟩,⟨Z1382,Z4955,Z7612,Z1382⟩,⟨Z2183,Z5541,Z2183,Z2183⟩,⟨Z2844,(R Z6246 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u80 Z598 80),Z4097,Z7121,(R u80 Z598 80)⟩,⟨(R u93 Z1498 93),(R (R Z5061 u14 14) u78 78),Z7742,(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),(R Z5682 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3024 u60 60),(R Z6456 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,Z6656,(R u65 Z29 65)⟩,⟨(R u20 Z1006 20),Z4388,Z7326,(R u20 Z1006 20)⟩,⟨(R u100 Z1850 100),(R (R Z5181 u14 14) u78 78),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2521 113),Z5875,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3615,Z6841,(R Z270 u8 8)⟩,⟨(R u20 Z1212 20),Z4668,Z7532,(R u20 Z1212 20)⟩,⟨Z2033,Z5427,Z2033,Z2033⟩,⟨Z2757,Z6106,Z2757,Z2757⟩⟩,⟨⟨Z518,Z3803,Z7009,Z518⟩,⟨Z1408,Z4977,(R Z7647 u88 88),Z1408⟩,⟨Z2211,Z5576,Z2211,Z2211⟩,⟨(R u64 Z2860 64),Z6288,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4139 u14 14) u78 78),Z7150,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R Z5095 u14 14) u78 78),Z7789,Z1553⟩,⟨(R u45 Z2334 45),Z5720,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,(R Z6486 u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,Z6704,(R u65 Z63 65)⟩,⟨Z1107,Z4472,Z7349,Z1107⟩,⟨(R u100 Z1866 100),Z5231,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2554 113),Z5990,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3651,Z6893,(R Z322 u8 8)⟩,⟨Z1327,Z4718,Z7553,Z1327⟩,⟨(R u100 (R u72 Z2075 72) 100),Z5462,(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨Z2780,Z6143,Z2780,Z2780⟩⟩,⟨⟨Z551,Z3855,Z7055,Z551⟩,⟨(R Z1436 u60 60),Z5006,(R Z7669 u88 88),(R Z1436 u60 60)⟩,⟨Z2243,Z5606,Z2243,Z2243⟩,⟨Z2942,Z6384,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z822 80),(R (R Z4164 u14 14) u78 78),Z7207,(R u80 Z822 80)⟩,⟨(R u93 Z1591 93),(R (R Z5114 u14 14) u78 78),Z7835,(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z5742,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3102 124),Z6524,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z6771,(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),Z4534,Z7491,(R Z1144 u88 88)⟩,⟨Z1939,(R Z5260 u103 103),Z1939,Z1939⟩,⟨(R u113 Z2603 113),Z6022,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3715,Z6949,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1352,(R (R Z4919 u14 14) u78 78),Z7582,Z1352⟩,⟨Z2152,Z5501,Z2152,Z2152⟩,⟨Z2817,Z6194,Z2817,Z2817⟩⟩,⟨⟨Z573,Z3958,Z7093,Z573⟩,⟨(R u29 Z1478 29),Z5036,Z7708,(R u29 Z1478 29)⟩,⟨(R u100 Z2279 100),Z5648,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u124 Z2984 124),Z6420,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4187 u14 14) u78 78),(R Z7236 u88 88),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5133 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2468 80),Z5806,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3208 u128 128),Z6570,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R Z3289 u60 60) 64),Z6620,(R u1 Z12 1)⟩,⟨(R u20 Z994 20),(R Z4338 u103 103),Z7310,(R u20 Z994 20)⟩,⟨(R Z1788 u36 36),(R (R (R Z5166 u14 14) u78 78) u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2508 113),Z5848,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3575,(R Z6821 u88 88),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1194,Z4620,Z7516,Z1194⟩,⟨Z1983,Z5298,Z1983,Z1983⟩,⟨(R u49 Z2682 49),Z6072,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z483,Z3762,(R Z6978 u88 88),Z483⟩,⟨Z1386,Z4961,(R Z7633 u88 88),Z1386⟩,⟨Z2187,Z5555,Z2187,Z2187⟩,⟨(R u64 Z2848 64),Z6256,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z603 80),Z4116,Z7130,(R u80 Z603 80)⟩,⟨(R u29 Z1502 29),(R (R Z5066 u14 14) u78 78),Z7750,(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z5691,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3029 124),(R Z6464 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z6664,(R u65 Z34 65)⟩,⟨Z1042,Z4406,(R Z7334 u88 88),Z1042⟩,⟨(R u100 Z1854 100),(R (R Z5186 u14 14) u78 78),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2525 49),Z5960,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3620,Z6850,(R u72 Z277 72)⟩,⟨(R Z1225 u8 8),Z4680,Z7536,(R Z1225 u8 8)⟩,⟨(R (R Z2053 u8 8) u36 36),Z5438,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2768,Z6118,Z2768,Z2768⟩⟩,⟨⟨Z525,Z3816,Z7013,Z525⟩,⟨Z1412,Z4986,(R Z7653 u88 88),Z1412⟩,⟨Z2224,Z5586,Z2224,Z2224⟩,⟨Z2878,(R Z6356 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4144 u14 14) u78 78),Z7165,(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5100 u14 14) u78 78),Z7801,(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),(R Z5725 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3081 124),Z6498,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3430,Z6742,(R u65 Z67 65)⟩,⟨Z1116,Z4506,Z7362,Z1116⟩,⟨(R u100 Z1870 100),Z5241,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2558 113),Z5998,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3680,Z6903,(R u72 Z328 72)⟩,⟨Z1333,(R (R Z4904 u14 14) u78 78),Z7562,Z1333⟩,⟨(R u45 Z2096 45),Z5475,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2784,Z6152,Z2784,Z2784⟩⟩,⟨⟨Z557,Z3866,Z7060,Z557⟩,⟨(R u124 Z1449 124),Z5011,(R Z7680 u88 88),(R u124 Z1449 124)⟩,⟨(R (R Z2263 u36 36) u60 60),Z5623,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z2963,Z6394,Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4169 u14 14) u78 78),Z7216,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2398 45),Z5748,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6536,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,(R Z6794 u88 88),(R u65 Z115 65)⟩,⟨Z1149,Z4546,Z7495,Z1149⟩,⟨Z1948,Z5264,Z1948,Z1948⟩,⟨(R u113 Z2613 113),Z6034,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3722,Z6953,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1356,Z4924,Z7591,Z1356⟩,⟨Z2159,Z5521,Z2159,Z2159⟩,⟨Z2828,Z6204,Z2828,Z2828⟩⟩,⟨⟨Z580,Z4067,Z7101,Z580⟩,⟨(R u93 Z1486 93),Z5042,Z7713,(R u93 Z1486 93)⟩,⟨(R u124 Z2284 124),(R Z5655 u103 103),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z2988 124),Z6428,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z936,Z4202,Z7242,Z936⟩,⟨(R Z1733 u36 36),(R (R Z5139 u14 14) u78 78),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u80 Z2479 80),Z5813,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3237,Z6580,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z6634,(R u65 Z21 65)⟩,⟨(R u20 Z998 20),Z4354,Z7314,(R u20 Z998 20)⟩,⟨(R u100 Z1800 100),(R (R (R Z5171 u14 14) u78 78) u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2512 113),Z5856,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,Z6829,(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),(R Z4636 u103 103),Z7522,(R Z1198 u88 88)⟩,⟨Z1995,Z5308,Z1995,Z1995⟩,⟨Z2731,Z6080,Z2731,Z2731⟩⟩,⟨⟨(R Z506 u78 78),Z3767,Z6986,(R Z506 u78 78)⟩,⟨Z1392,Z4967,(R Z7638 u88 88),Z1392⟩,⟨Z2197,(R Z5561 u103 103),Z2197,Z2197⟩,⟨Z2852,Z6267,Z2852,Z2852⟩⟩,⟨⟨Z607,(R (R Z4123 u14 14) u78 78),Z7135,Z607⟩,⟨(R u29 Z1509 29),(R (R Z5071 u14 14) u78 78),Z7769,(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),Z5697,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3033 124),(R Z6470 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,Z6676,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4428,(R Z7338 u88 88),(R u93 Z1070 93)⟩,⟨(R u100 Z1858 100),Z5208,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2530 49),Z5974,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3637,Z6861,(R u72 Z289 72)⟩,⟨(R u93 Z1286 93),Z4696,Z7541,(R u93 Z1286 93)⟩,⟨(R u100 Z2067 100),Z5443,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2772,Z6126,Z2772,Z2772⟩⟩,⟨⟨Z536,Z3824,Z7029,Z536⟩,⟨Z1416,Z4991,(R Z7658 u88 88),Z1416⟩,⟨Z2235,Z5594,Z2235,Z2235⟩,⟨(R (R Z2890 u88 88) u128 128),Z6366,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4154 u14 14) u78 78),Z7178,(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R (R Z5104 u14 14) u78 78),Z7806,(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),(R Z5730 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3088 124),Z6506,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,Z6753,(R u65 Z71 65)⟩,⟨Z1127,Z4518,Z7372,Z1127⟩,⟨(R u109 Z1906 109),Z5246,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),Z6006,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3690,Z6909,(R u72 Z334 72)⟩,⟨Z1341,(R (R Z4909 u14 14) u78 78),(R Z7570 u88 88),Z1341⟩,⟨(R u109 Z2121 109),(R Z5482 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2789,Z6164,Z2789,Z2789⟩⟩,⟨⟨Z561,Z3875,Z7084,Z561⟩,⟨(R Z1460 u84 84),Z5025,Z7692,(R Z1460 u84 84)⟩,⟨Z2269,(R Z5628 u103 103),Z2269,Z2269⟩,⟨(R Z2968 u60 60),(R Z6404 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4174 u14 14) u78 78),(R Z7227 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1638 80),(R (R Z5123 u14 14) u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2420 109),(R Z5794 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6546,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,Z6799,(R u65 Z125 65)⟩,⟨Z1158,(R Z4590 u103 103),(R Z7503 u88 88),Z1158⟩,⟨Z1962,Z5279,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z6048,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3729,(R Z6959 u88 88),(R u65 Z434 65)⟩,⟨Z1360,Z4931,Z7595,Z1360⟩,⟨Z2171,Z5530,Z2171,Z2171⟩,⟨(R Z2836 u103 103),Z6214,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z588 u16 16),Z4078,(R Z7109 u88 88),(R Z588 u16 16)⟩,⟨(R u93 Z1490 93),Z5049,Z7719,(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z5659,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,Z6436,Z2997,Z2997⟩⟩,⟨⟨Z979,Z4234,Z7249,Z979⟩,⟨(R u100 Z1749 100),(R (R Z5143 u14 14) u78 78),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2492 49),(R Z5822 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3261 u128 128),Z6588,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,Z6640,(R u65 Z25 65)⟩,⟨(R u20 Z1002 20),Z4366,Z7321,(R u20 Z1002 20)⟩,⟨(R u100 Z1846 100),(R (R Z5176 u14 14) u78 78),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2516 113),Z5864,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3594,Z6833,Z247⟩,⟨Z1205,Z4652,Z7527,Z1205⟩,⟨Z2001,Z5422,Z2001,Z2001⟩,⟨Z2749,Z6088,Z2749,Z2749⟩⟩,⟨⟨(R Z511 u78 78),Z3794,Z6995,(R Z511 u78 78)⟩,⟨Z1400,Z4972,(R Z7643 u88 88),Z1400⟩,⟨Z2204,Z5568,Z2204,Z2204⟩,⟨Z2856,Z6274,Z2856,Z2856⟩⟩,⟨⟨Z618,(R (R Z4133 u14 14) u78 78),Z7145,Z618⟩,⟨(R u93 Z1531 93),(R (R Z5090 u14 14) u78 78),Z7774,(R u93 Z1531 93)⟩,⟨Z2329,Z5707,Z2329,Z2329⟩,⟨Z3038,(R Z6478 u88 88),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,Z6684,(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z4462,Z7345,(R u93 Z1083 93)⟩,⟨(R u100 Z1862 100),Z5220,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2550 113),(R Z5982 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z315,Z3644,Z6885,Z315⟩,⟨(R u93 Z1299 93),Z4708,Z7546,(R u93 Z1299 93)⟩,⟨(R u72 Z2071 72),(R Z5456 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2776,Z6134,Z2776,Z2776⟩⟩,⟨⟨Z546,Z3848,Z7043,Z546⟩,⟨(R u20 Z1424 20),Z5000,(R Z7663 u88 88),(R u20 Z1424 20)⟩,⟨Z2239,(R Z5600 u103 103),Z2239,Z2239⟩,⟨(R u49 Z2895 49),Z6374,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z7203 u88 88),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5109 u14 14) u78 78),Z7819,(R u93 Z1581 93)⟩,⟨(R u45 Z2384 45),Z5736,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u124 Z3098 124),Z6514,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,Z6765,(R u1 Z90 1)⟩,⟨Z1140,Z4527,Z7386,Z1140⟩,⟨Z1925,Z5254,Z1925,Z1925⟩,⟨(R u49 Z2589 49),Z6014,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3707,Z6924,(R u72 Z380 72)⟩,⟨Z1347,(R (R Z4914 u14 14) u78 78),(R Z7576 u88 88),Z1347⟩,⟨Z2136,Z5495,Z2136,Z2136⟩,⟨Z2807,(R Z6186 u88 88),Z2807,Z2807⟩⟩,⟨⟨Z565,Z3883,Z7088,Z565⟩,⟨(R u29 Z1474 29),(R Z5031 u103 103),Z7703,(R u29 Z1474 29)⟩,⟨(R u124 Z2274 124),Z5637,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2976 124),Z6412,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z926,(R (R Z4183 u14 14) u78 78),(R Z7231 u88 88),Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5129 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z5800,Z2435,Z2435⟩,⟨Z3183,Z6554,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,(R Z6806 u88 88),(R u65 Z129 65)⟩,⟨Z1170,Z4599,(R Z7507 u88 88),Z1170⟩,⟨Z1969,(R Z5286 u103 103),Z1969,Z1969⟩,⟨(R u124 Z2659 124),(R Z6056 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,Z6964,(R u65 Z447 65)⟩,⟨Z1370,Z4936,Z7605,Z1370⟩,⟨Z2178,Z5536,Z2178,Z2178⟩,⟨Z2840,Z6224,Z2840,Z2840⟩⟩,⟨⟨Z593,(R Z4091 u103 103),(R Z7113 u88 88),Z593⟩,⟨(R u93 Z1494 93),Z5056,Z7735,(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z5676,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z6444,Z3018,Z3018⟩⟩,⟨⟨(R Z984 u84 84),Z4252,Z7267,(R Z984 u84 84)⟩,⟨(R u100 Z1753 100),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2497 49),(R Z5830 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3268 64),Z6604,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3279 64),Z6614,(R u1 Z6 1)⟩,⟨(R u20 Z991 20),Z4333,Z7307,(R u20 Z991 20)⟩,⟨Z1783,(R (R Z5163 u14 14) u78 78),Z1783,Z1783⟩,⟨(R u49 Z2505 49),Z5839,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3570,Z6812,(R (R Z163 u8 8) u36 36)⟩,⟨Z1190,Z4614,Z7513,Z1190⟩,⟨Z1975,Z5293,Z1975,Z1975⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6066,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z473,Z3758,(R Z6974 u88 88),Z473⟩,⟨Z1383,Z4957,Z7614,Z1383⟩,⟨Z2184,(R Z5551 u103 103),Z2184,Z2184⟩,⟨(R u64 Z2845 64),Z6250,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z599,Z4099,Z7122,Z599⟩,⟨(R u93 Z1499 93),(R (R Z5062 u14 14) u78 78),Z7743,(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R Z5683 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3025,(R Z6458 u88 88),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,Z6658,(R u65 Z30 65)⟩,⟨(R u20 Z1007 20),(R Z4392 u103 103),Z7328,(R u20 Z1007 20)⟩,⟨(R u100 Z1851 100),(R (R Z5182 u14 14) u78 78),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2522,Z5954,Z2522,Z2522⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3616,Z6842,(R (R Z271 u8 8) u14 14)⟩,⟨(R u20 Z1214 20),Z4672,Z7533,(R u20 Z1214 20)⟩,⟨Z2038,Z5432,Z2038,Z2038⟩,⟨Z2762,Z6108,Z2762,Z2762⟩⟩,⟨⟨Z519,Z3810,Z7010,Z519⟩,⟨Z1409,Z4978,(R Z7648 u88 88),Z1409⟩,⟨Z2212,Z5580,Z2212,Z2212⟩,⟨Z2867,Z6350,Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R Z4140 u14 14) u78 78),Z7152,Z724⟩,⟨(R u29 Z1554 29),(R (R Z5096 u14 14) u78 78),Z7797,(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),Z5721,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3045,(R Z6488 u88 88),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3422,(R Z6719 u88 88),(R u65 Z64 65)⟩,⟨Z1108,Z4494,Z7351,Z1108⟩,⟨(R u100 Z1867 100),Z5233,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2555 113),Z5992,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3671,Z6894,(R Z323 u8 8)⟩,⟨Z1328,Z4720,Z7554,Z1328⟩,⟨(R u72 Z2076 72),Z5463,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2781,Z6146,Z2781,Z2781⟩⟩,⟨⟨Z554,Z3856,(R Z7056 u88 88),Z554⟩,⟨Z1440,Z5007,(R Z7671 u88 88),Z1440⟩,⟨Z2246,Z5607,Z2246,Z2246⟩,⟨Z2946,Z6386,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4166 u14 14) u78 78),Z7208,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5115 u14 14) u78 78),Z7844,(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),Z5743,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6526,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,Z6772,(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),Z4536,Z7492,(R Z1145 u88 88)⟩,⟨Z1940,Z5261,Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z6024,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3716,Z6950,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1353,(R (R Z4920 u14 14) u78 78),Z7588,Z1353⟩,⟨Z2156,Z5502,Z2156,Z2156⟩,⟨Z2818,Z6198,Z2818,Z2818⟩⟩,⟨⟨Z574,(R (R Z4050 u14 14) u78 78),(R Z7095 u88 88),Z574⟩,⟨(R u29 Z1483 29),Z5037,Z7709,(R u29 Z1483 29)⟩,⟨(R u124 Z2280 124),Z5649,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z2985 124),Z6422,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4188 u14 14) u78 78),Z7239,(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5134 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2470 80),Z5807,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3209,Z6572,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R Z3290 u60 60) 64),Z6624,(R u1 Z18 1)⟩,⟨(R u20 Z995 20),(R Z4340 u103 103),Z7311,(R u20 Z995 20)⟩,⟨(R Z1789 u36 36),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2509 113),Z5849,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3577,(R Z6822 u88 88),(R u100 (R u72 Z185 72) 100)⟩,⟨(R Z1195 u88 88),(R Z4624 u103 103),Z7517,(R Z1195 u88 88)⟩,⟨Z1984,Z5299,Z1984,Z1984⟩,⟨Z2705,Z6074,Z2705,Z2705⟩⟩,⟨⟨Z495,Z3763,(R Z6980 u88 88),Z495⟩,⟨Z1388,Z4962,(R Z7635 u88 88),Z1388⟩,⟨Z2188,Z5557,Z2188,Z2188⟩,⟨(R u64 Z2849 64),Z6258,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 Z604 80),Z4119,Z7131,(R u80 Z604 80)⟩,⟨(R u29 Z1504 29),(R (R Z5067 u14 14) u78 78),Z7754,(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z5693,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3030 124),(R Z6466 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z35,Z3355,Z6666,Z35⟩,⟨(R u29 Z1044 29),Z4422,(R Z7335 u88 88),(R u29 Z1044 29)⟩,⟨(R u100 Z1855 100),(R (R Z5188 u14 14) u78 78),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2526 49),Z5962,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3632,Z6856,Z283⟩,⟨Z1254,Z4688,Z7537,Z1254⟩,⟨(R Z2054 u8 8),Z5439,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2769,Z6120,Z2769,Z2769⟩⟩,⟨⟨Z529,Z3818,Z7014,Z529⟩,⟨Z1413,Z4987,(R Z7654 u88 88),Z1413⟩,⟨Z2225,Z5587,Z2225,Z2225⟩,⟨(R Z2887 u128 128),Z6358,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4146 u14 14) u78 78),Z7174,(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5101 u14 14) u78 78),Z7803,(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),(R Z5726 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3082 124),Z6500,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,Z6748,(R u65 Z68 65)⟩,⟨Z1117,Z4508,Z7364,Z1117⟩,⟨Z1871,Z5242,Z1871,Z1871⟩,⟨Z2575,Z6000,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z329 72),Z3684,Z6904,(R u72 Z329 72)⟩,⟨Z1335,(R (R Z4906 u14 14) u78 78),(R Z7567 u88 88),Z1335⟩,⟨(R u109 Z2110 109),Z5476,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z6154,Z2785,Z2785⟩⟩,⟨⟨Z558,Z3868,Z7064,Z558⟩,⟨(R u124 Z1452 124),(R Z5021 u103 103),Z7688,(R u124 Z1452 124)⟩,⟨(R (R Z2266 u36 36) u60 60),Z5624,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z2964,Z6396,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4170 u14 14) u78 78),Z7217,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R Z5120 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z5749,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6538,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,Z6795,(R u65 Z116 65)⟩,⟨Z1151,Z4548,Z7497,Z1151⟩,⟨Z1956,Z5266,Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z6036,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3724,Z6955,(R (R u72 Z402 72) u88 88)⟩,⟨Z1357,Z4925,Z7592,Z1357⟩,⟨Z2160,(R Z5524 u103 103),Z2160,Z2160⟩,⟨Z2831,Z6208,Z2831,Z2831⟩⟩,⟨⟨Z581,Z4070,Z7103,Z581⟩,⟨(R u93 Z1487 93),Z5043,Z7714,(R u93 Z1487 93)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z5656,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z2990,Z6430,Z2990,Z2990⟩⟩,⟨⟨(R u20 Z941 20),Z4204,Z7243,(R u20 Z941 20)⟩,⟨(R Z1734 u36 36),(R (R (R Z5140 u14 14) u78 78) u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2482 u128 128),Z5816,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3258 u128 128),Z6582,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z6635,(R u65 Z22 65)⟩,⟨(R u20 Z999 20),Z4356,Z7316,(R u20 Z999 20)⟩,⟨(R u100 Z1801 100),(R (R Z5172 u14 14) u78 78),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2513 113),Z5858,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,Z6830,(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R Z4644 u103 103),Z7523,(R Z1199 u88 88)⟩,⟨Z1996,Z5309,Z1996,Z1996⟩,⟨Z2734,Z6082,Z2734,Z2734⟩⟩,⟨⟨(R Z507 u78 78),Z3773,Z6987,(R Z507 u78 78)⟩,⟨Z1394,Z4968,(R Z7639 u88 88),Z1394⟩,⟨Z2198,(R Z5562 u103 103),Z2198,Z2198⟩,⟨Z2853,Z6268,Z2853,Z2853⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4124 u14 14) u78 78),Z7137,(R u80 Z608 80)⟩,⟨(R u93 Z1527 93),(R (R Z5072 u14 14) u78 78),Z7770,(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z5701,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3034 124),(R Z6472 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z6678,(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4448,(R Z7339 u88 88),(R u93 Z1076 93)⟩,⟨(R u100 Z1859 100),Z5211,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2531 49),Z5976,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3639,Z6863,Z292⟩,⟨(R u93 Z1287 93),Z4702,Z7542,(R u93 Z1287 93)⟩,⟨(R u100 Z2068 100),Z5448,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2773,Z6128,Z2773,Z2773⟩⟩,⟨⟨Z538,Z3830,Z7039,Z538⟩,⟨(R u20 Z1418 20),Z4993,(R Z7660 u88 88),(R u20 Z1418 20)⟩,⟨Z2236,Z5596,Z2236,Z2236⟩,⟨(R (R Z2891 u88 88) u128 128),Z6368,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4155 u14 14) u78 78),Z7180,(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),(R (R Z5106 u14 14) u78 78),Z7808,(R u29 Z1568 29)⟩,⟨(R Z2381 u78 78),(R Z5731 u103 103),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u124 Z3092 124),Z6508,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z87,Z3463,Z6756,Z87⟩,⟨Z1128,Z4519,Z7373,Z1128⟩,⟨(R u109 Z1917 109),Z5247,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2579 49),Z6008,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z3691,Z6918,Z340⟩,⟨Z1343,(R (R Z4910 u14 14) u78 78),(R Z7571 u88 88),Z1343⟩,⟨(R u109 Z2122 109),(R Z5487 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2795,Z6178,Z2795,Z2795⟩⟩,⟨⟨Z562,Z3876,Z7085,Z562⟩,⟨(R u29 Z1469 29),Z5027,Z7693,(R u29 Z1469 29)⟩,⟨(R u100 Z2270 100),(R Z5630 u103 103),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z2970 u60 60),Z6406,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z883,(R (R Z4175 u14 14) u78 78),(R Z7228 u88 88),Z883⟩,⟨(R u80 Z1644 80),(R (R Z5125 u14 14) u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2421 109),(R Z5795 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6548,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,Z6800,(R u65 Z126 65)⟩,⟨Z1160,(R Z4592 u103 103),(R Z7504 u88 88),Z1160⟩,⟨Z1963,Z5281,Z1963,Z1963⟩,⟨Z2626,Z6050,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3730,Z6960,(R u65 Z440 65)⟩,⟨Z1362,Z4932,Z7597,Z1362⟩,⟨Z2172,Z5531,Z2172,Z2172⟩,⟨(R Z2837 u103 103),Z6216,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z590 u16 16),Z4079,(R Z7110 u88 88),(R Z590 u16 16)⟩,⟨(R u93 Z1491 93),Z5050,Z7725,(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z5661,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2999,Z6438,Z2999,Z2999⟩⟩,⟨⟨Z980,Z4238,Z7257,Z980⟩,⟨(R u100 Z1750 100),(R (R Z5144 u14 14) u78 78),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2493 49),(R Z5824 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,Z6590,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,Z6644,(R u65 Z26 65)⟩,⟨(R u20 Z1003 20),Z4370,Z7322,(R u20 Z1003 20)⟩,⟨(R u100 Z1847 100),(R (R Z5177 u14 14) u78 78),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2517 113),Z5865,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z266,Z3595,Z6834,Z266⟩,⟨(R u20 Z1206 20),Z4656,Z7528,(R u20 Z1206 20)⟩,⟨Z2003,(R Z5423 u103 103),Z2003,Z2003⟩,⟨Z2750,Z6090,Z2750,Z2750⟩⟩,⟨⟨Z512,Z3795,Z6997,Z512⟩,⟨Z1402,Z4973,(R Z7644 u88 88),Z1402⟩,⟨Z2205,Z5570,Z2205,Z2205⟩,⟨(R u64 Z2857 64),Z6278,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4134 u14 14) u78 78),Z7146,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5091 u14 14) u78 78),Z7776,(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),(R Z5717 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3041,(R Z6480 u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3386,Z6690,(R u1 Z44 1)⟩,⟨Z1095,Z4464,Z7346,Z1095⟩,⟨(R u100 Z1863 100),Z5224,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2551 113),(R Z5984 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z318,Z3645,Z6887,Z318⟩,⟨Z1304,Z4714,Z7548,Z1304⟩,⟨(R u72 Z2072 72),Z5457,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2777,Z6136,Z2777,Z2777⟩⟩,⟨⟨Z547,Z3850,Z7045,Z547⟩,⟨Z1425,Z5003,(R Z7664 u88 88),Z1425⟩,⟨Z2240,Z5602,Z2240,Z2240⟩,⟨(R u113 Z2921 113),Z6378,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z4160 u14 14) u78 78) u103 103),Z7204,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5110 u14 14) u78 78),Z7821,(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),Z5738,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6516,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R Z6767 u88 88),(R u1 Z91 1)⟩,⟨Z1141,Z4528,Z7390,Z1141⟩,⟨Z1936,Z5256,Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z6016,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3708,Z6946,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1348,(R (R Z4915 u14 14) u78 78),Z7578,Z1348⟩,⟨Z2146,Z5497,Z2146,Z2146⟩,⟨Z2809,(R Z6188 u88 88),Z2809,Z2809⟩⟩,⟨⟨Z567,Z3885,Z7089,Z567⟩,⟨(R u29 Z1475 29),(R Z5032 u103 103),Z7705,(R u29 Z1475 29)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z5641,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z2978,Z6414,Z2978,Z2978⟩⟩,⟨⟨Z927,(R (R Z4184 u14 14) u78 78),(R Z7232 u88 88),Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2441 64),Z5801,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R Z3205 u128 128),Z6556,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,Z6807,(R u65 Z130 65)⟩,⟨Z1172,Z4604,(R Z7508 u88 88),Z1172⟩,⟨Z1971,(R Z5288 u103 103),Z1971,Z1971⟩,⟨(R u100 Z2660 100),Z6058,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z455,Z3737,Z6965,Z455⟩,⟨Z1375,Z4952,Z7606,Z1375⟩,⟨Z2180,Z5537,Z2180,Z2180⟩,⟨Z2841,Z6228,Z2841,Z2841⟩⟩,⟨⟨Z594,Z4094,(R Z7114 u88 88),Z594⟩,⟨(R u93 Z1495 93),(R (R Z5058 u14 14) u78 78),Z7738,(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z5678,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3020 u60 60),(R Z6450 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z985 u84 84),Z4314,Z7270,(R Z985 u84 84)⟩,⟨Z1756,(R (R Z5158 u14 14) u78 78),Z1756,Z1756⟩,⟨(R u49 Z2498 49),(R Z5831 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3272 64),Z6606,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3280 64),Z6616,(R u1 Z8 1)⟩,⟨(R u20 Z992 20),Z4334,(R Z7308 u88 88),(R u20 Z992 20)⟩,⟨(R Z1786 u36 36),(R (R Z5164 u14 14) u78 78),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2506 113),Z5841,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3572,(R Z6818 u88 88),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1192,Z4616,Z7514,Z1192⟩,⟨Z1976,Z5294,Z1976,Z1976⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6068,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z475,Z3759,(R Z6975 u88 88),Z475⟩,⟨Z1384,(R Z4958 u103 103),Z7621,Z1384⟩,⟨Z2185,Z5552,Z2185,Z2185⟩,⟨Z2846,Z6252,Z2846,Z2846⟩⟩,⟨⟨Z600,Z4108,Z7128,Z600⟩,⟨Z1500,(R (R Z5064 u14 14) u78 78),Z7744,Z1500⟩,⟨(R u109 Z2318 109),(R Z5685 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3026 124),(R Z6460 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,Z6660,(R u65 Z31 65)⟩,⟨(R u20 Z1008 20),Z4395,(R Z7332 u88 88),(R u20 Z1008 20)⟩,⟨(R u100 Z1852 100),(R (R Z5183 u14 14) u78 78),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2523 49),Z5956,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3618,Z6848,(R (R Z273 u8 8) u14 14)⟩,⟨Z1216,Z4674,Z7534,Z1216⟩,⟨Z2044,Z5436,Z2044,Z2044⟩,⟨Z2763,Z6114,Z2763,Z2763⟩⟩,⟨⟨Z522,Z3811,Z7011,Z522⟩,⟨Z1410,Z4980,(R Z7650 u88 88),Z1410⟩,⟨Z2215,Z5582,Z2215,Z2215⟩,⟨Z2869,Z6352,Z2869,Z2869⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4142 u14 14) u78 78),Z7154,(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5097 u14 14) u78 78),Z7798,(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z5723,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3051,Z6494,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3425,Z6734,(R u65 Z65 65)⟩,⟨Z1111,Z4497,Z7353,Z1111⟩,⟨(R u100 Z1868 100),Z5234,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2556 113),Z5994,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3672,Z6895,(R Z324 u8 8)⟩,⟨Z1329,Z4730,Z7555,Z1329⟩,⟨Z2083,(R Z5473 u103 103),Z2083,Z2083⟩,⟨Z2782,Z6148,Z2782,Z2782⟩⟩,⟨⟨Z555,Z3857,Z7057,Z555⟩,⟨(R u124 Z1443 124),Z5008,(R Z7673 u88 88),(R u124 Z1443 124)⟩,⟨Z2249,Z5620,Z2249,Z2249⟩,⟨Z2952,Z6388,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R Z4167 u14 14) u78 78),Z7213,(R u80 (R Z826 u78 78) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5116 u14 14) u78 78),Z7846,(R u93 Z1593 93)⟩,⟨(R u45 Z2396 45),Z5745,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6528,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,Z6777,(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),Z4538,Z7493,(R Z1147 u88 88)⟩,⟨Z1943,Z5262,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6030,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3718,Z6951,(R u72 Z392 72)⟩,⟨Z1354,Z4922,Z7589,Z1354⟩,⟨Z2157,Z5508,Z2157,Z2157⟩,⟨Z2820,Z6200,Z2820,Z2820⟩⟩,⟨⟨Z575,(R (R Z4051 u14 14) u78 78),Z7098,Z575⟩,⟨(R u93 Z1484 93),Z5040,Z7710,(R u93 Z1484 93)⟩,⟨Z2281,Z5652,Z2281,Z2281⟩,⟨(R u124 Z2986 124),Z6424,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4194,Z7240,(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5136 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),Z5809,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3211,Z6576,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z6630,(R u65 Z19 65)⟩,⟨(R u20 Z996 20),Z4348,Z7312,(R u20 Z996 20)⟩,⟨Z1791,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2510 113),Z5852,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3578,(R Z6823 u88 88),Z194⟩,⟨(R Z1196 u88 88),(R Z4628 u103 103),Z7518,(R Z1196 u88 88)⟩,⟨Z1987,Z5301,Z1987,Z1987⟩,⟨(R u113 Z2708 113),Z6076,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,Z3764,Z6982,Z501⟩,⟨Z1389,Z4964,(R Z7636 u88 88),Z1389⟩,⟨Z2189,(R Z5559 u103 103),Z2189,Z2189⟩,⟨Z2850,Z6260,Z2850,Z2850⟩⟩,⟨⟨Z605,Z4120,Z7132,Z605⟩,⟨(R u29 Z1505 29),(R (R Z5068 u14 14) u78 78),Z7755,(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z5694,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3031 124),(R Z6467 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,Z6668,(R u1 Z36 1)⟩,⟨(R u29 Z1050 29),Z4424,(R Z7336 u88 88),(R u29 Z1050 29)⟩,⟨(R u100 Z1856 100),(R (R Z5189 u14 14) u78 78),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2527 49),Z5964,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3633,Z6857,(R u72 Z285 72)⟩,⟨(R u29 Z1255 29),Z4692,Z7539,(R u29 Z1255 29)⟩,⟨(R (R Z2055 u8 8) u36 36),Z5441,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2770,(R Z6122 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z531,Z3821,Z7022,Z531⟩,⟨Z1414,Z4989,(R Z7655 u88 88),Z1414⟩,⟨Z2230,Z5592,Z2230,Z2230⟩,⟨(R (R Z2888 u88 88) u128 128),Z6362,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z750,(R (R Z4147 u14 14) u78 78),(R Z7176 u88 88),Z750⟩,⟨(R u29 Z1565 29),(R (R Z5102 u14 14) u78 78),Z7804,(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),(R Z5727 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3086 124),Z6502,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,Z6750,(R u65 Z69 65)⟩,⟨Z1118,Z4510,Z7370,Z1118⟩,⟨(R u45 Z1873 45),Z5243,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2576 49),Z6002,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3688,(R Z6905 u88 88),(R u72 Z331 72)⟩,⟨Z1336,(R (R Z4907 u14 14) u78 78),(R Z7568 u88 88),Z1336⟩,⟨(R u109 Z2115 109),Z5477,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2786,Z6156,Z2786,Z2786⟩⟩,⟨⟨Z559,Z3873,Z7082,Z559⟩,⟨(R u124 Z1455 124),Z5022,Z7689,(R u124 Z1455 124)⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z5626 u103 103),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z2965,(R Z6401 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4171 u14 14) u78 78),Z7219,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1624 64),(R (R Z5121 u14 14) u78 78),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2411 109),Z5752,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6540,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z6797,(R u65 Z117 65)⟩,⟨Z1154,Z4550,(R Z7501 u88 88),Z1154⟩,⟨Z1957,Z5267,Z1957,Z1957⟩,⟨(R u113 Z2615 113),Z6038,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z3725,Z6956,Z406⟩,⟨Z1358,Z4926,Z7593,Z1358⟩,⟨Z2162,Z5526,Z2162,Z2162⟩,⟨(R Z2834 u103 103),Z6210,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z585,Z4074,(R Z7107 u88 88),Z585⟩,⟨(R u93 Z1488 93),Z5045,Z7716,(R u93 Z1488 93)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z5657,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨Z2991,Z6432,Z2991,Z2991⟩⟩,⟨⟨(R u20 Z944 20),Z4212,Z7244,(R u20 Z944 20)⟩,⟨(R Z1735 u36 36),(R (R Z5141 u14 14) u78 78),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2490 49),(R Z5817 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3259 u128 128),Z6584,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,Z6636,(R u65 Z23 65)⟩,⟨(R u20 Z1000 20),Z4362,Z7318,(R u20 Z1000 20)⟩,⟨(R Z1817 u103 103),(R (R Z5173 u14 14) u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2514 113),Z5859,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,Z6831,(R u65 Z227 65)⟩,⟨(R u20 Z1202 20),(R Z4647 u103 103),Z7524,(R u20 Z1202 20)⟩,⟨Z1998,Z5312,Z1998,Z1998⟩,⟨Z2742,Z6084,Z2742,Z2742⟩⟩,⟨⟨(R Z508 u78 78),Z3774,Z6992,(R Z508 u78 78)⟩,⟨Z1395,Z4970,(R Z7640 u88 88),Z1395⟩,⟨Z2199,Z5566,Z2199,Z2199⟩,⟨(R u64 Z2854 64),Z6270,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4130 u14 14) u78 78),Z7138,(R u80 Z610 80)⟩,⟨(R u93 Z1528 93),(R (R Z5088 u14 14) u78 78),Z7771,(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z5703,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3035 124),(R Z6474 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,Z6680,(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z4450,(R Z7341 u88 88),(R u93 Z1077 93)⟩,⟨(R u100 Z1860 100),Z5216,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2532 49),Z5978,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3641,Z6865,(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),Z4704,Z7543,(R u93 Z1292 93)⟩,⟨(R u100 (R u72 Z2069 72) 100),Z5452,(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨Z2774,Z6130,Z2774,Z2774⟩⟩,⟨⟨Z541,Z3843,(R Z7041 u88 88),Z541⟩,⟨Z1419,Z4996,(R Z7661 u88 88),Z1419⟩,⟨Z2237,Z5597,Z2237,Z2237⟩,⟨(R (R Z2892 u88 88) u128 128),Z6370,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z776,(R (R Z4156 u14 14) u78 78),Z7181,Z776⟩,⟨(R u29 Z1569 29),(R (R (R Z5107 u14 14) u78 78) u103 103),Z7810,(R u29 Z1569 29)⟩,⟨Z2382,Z5732,Z2382,Z2382⟩,⟨(R u124 Z3093 124),Z6510,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z6757,Z88⟩,⟨Z1138,Z4520,Z7375,Z1138⟩,⟨(R Z1920 u103 103),Z5249,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2586 49),Z6010,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,Z3692,Z6919,Z343⟩,⟨Z1344,(R (R Z4912 u14 14) u78 78),(R Z7572 u88 88),Z1344⟩,⟨(R u109 Z2128 109),Z5492,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2796,Z6182,Z2796,Z2796⟩⟩,⟨⟨Z563,Z3880,Z7086,Z563⟩,⟨(R u29 Z1470 29),Z5028,Z7697,(R u29 Z1470 29)⟩,⟨(R u124 Z2271 124),(R Z5631 u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2973 124),Z6408,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4176 u14 14) u78 78),(R Z7229 u88 88),(R u20 Z894 20)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5126 u14 14) u78 78),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2424 109),Z5796,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3158,Z6550,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,Z6801,(R u65 Z127 65)⟩,⟨Z1167,Z4595,(R Z7505 u88 88),Z1167⟩,⟨Z1967,Z5283,Z1967,Z1967⟩,⟨Z2628,Z6052,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z3732,Z6961,(R u65 Z441 65)⟩,⟨Z1368,Z4933,Z7598,Z1368⟩,⟨Z2175,(R Z5534 u103 103),Z2175,Z2175⟩,⟨(R Z2838 u103 103),Z6218,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z591 u16 16),Z4080,(R Z7111 u88 88),(R Z591 u16 16)⟩,⟨(R u93 Z1492 93),Z5052,Z7733,(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z5662,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3011,Z6440,Z3011,Z3011⟩⟩,⟨⟨Z981,Z4240,Z7265,Z981⟩,⟨(R u100 Z1751 100),(R (R Z5146 u14 14) u78 78),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2494 49),(R Z5826 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3266 64),Z6592,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,Z6648,(R u65 Z27 65)⟩,⟨(R u20 Z1004 20),Z4378,Z7324,(R u20 Z1004 20)⟩,⟨(R u100 Z1848 100),(R (R Z5178 u14 14) u78 78),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2518 113),Z5868,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3613,Z6835,(R (R Z268 u8 8) u14 14)⟩,⟨(R u20 Z1208 20),Z4659,Z7529,(R u20 Z1208 20)⟩,⟨Z2030,Z5424,Z2030,Z2030⟩,⟨Z2754,Z6092,Z2754,Z2754⟩⟩,⟨⟨Z513,Z3797,Z7001,Z513⟩,⟨Z1406,Z4974,(R Z7645 u88 88),Z1406⟩,⟨Z2209,Z5573,Z2209,Z2209⟩,⟨(R u64 Z2858 64),Z6280,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4135 u14 14) u78 78),Z7148,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5093 u14 14) u78 78),Z7778,(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),Z5718,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3042,(R Z6482 u88 88),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,Z6692,(R u1 Z45 1)⟩,⟨Z1096,Z4466,Z7347,Z1096⟩,⟨(R u100 Z1864 100),(R Z5227 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2552 113),Z5986,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3647,Z6891,Z320⟩,⟨Z1307,Z4716,Z7550,Z1307⟩,⟨(R u100 Z2073 100),Z5458,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2778,Z6138,Z2778,Z2778⟩⟩,⟨⟨Z548,Z3852,Z7047,Z548⟩,⟨(R u20 Z1427 20),(R Z5004 u103 103),(R Z7665 u88 88),(R u20 Z1427 20)⟩,⟨Z2241,Z5603,Z2241,Z2241⟩,⟨(R u113 Z2927 113),Z6380,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z4162 u14 14) u78 78),Z7205,(R u80 (R u72 Z820 72) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5111 u14 14) u78 78),Z7825,(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z5739,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6518,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z6768,(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),Z4531,(R Z7489 u88 88),(R Z1142 u88 88)⟩,⟨Z1937,Z5257,Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z6018,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3710,(R Z6947 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1349,(R (R Z4916 u14 14) u78 78),Z7579,Z1349⟩,⟨Z2150,Z5498,Z2150,Z2150⟩,⟨Z2810,Z6189,Z2810,Z2810⟩⟩,⟨⟨Z568,Z3890,Z7091,Z568⟩,⟨(R u29 Z1476 29),(R Z5034 u103 103),Z7706,(R u29 Z1476 29)⟩,⟨(R u100 Z2277 100),Z5645,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z2979,Z6416,Z2979,Z2979⟩⟩,⟨⟨Z929,(R (R Z4185 u14 14) u78 78),(R Z7233 u88 88),Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5131 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2452 64),Z5803,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3206 u128 128),Z6560,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3564,Z6808,Z139⟩,⟨Z1174,Z4606,(R Z7509 u88 88),Z1174⟩,⟨Z1972,(R Z5290 u103 103),Z1972,Z1972⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6060,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z459,Z3738,Z6969,Z459⟩,⟨Z1380,Z4953,Z7608,Z1380⟩,⟨Z2181,Z5538,Z2181,Z2181⟩,⟨(R u64 Z2842 64),Z6238,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z596 80),Z4095,Z7118,(R u80 Z596 80)⟩,⟨(R u93 Z1496 93),(R (R Z5059 u14 14) u78 78),Z7739,(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z5679,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3022 u60 60),(R Z6452 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z986 u84 84),Z4316,Z7274,(R Z986 u84 84)⟩,⟨Z1763,(R (R Z5159 u14 14) u78 78),Z1763,Z1763⟩,⟨(R u49 Z2499 49),(R Z5833 u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3273 64),Z6608,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38897 ok38897)
