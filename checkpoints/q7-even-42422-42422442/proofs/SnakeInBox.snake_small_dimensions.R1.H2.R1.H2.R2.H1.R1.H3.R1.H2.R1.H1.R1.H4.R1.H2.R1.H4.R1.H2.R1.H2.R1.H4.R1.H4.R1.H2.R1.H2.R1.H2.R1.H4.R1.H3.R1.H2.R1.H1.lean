import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s37411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662549) (lf 6789068426640514777096) (lf 57349)) (node (lf 6509813789) (lf 3178857) (lf 1153022668267110456) (lf 6509813789)) (node (lf 12953526441) (lf 1008889885857382424) (lf 12953526441) (lf 12953526441)) (node (lf 778315) (lf 8264961094718503436332) (lf 778315) (lf 778315))) (node (node (lf 11342520455) (lf 17248919773) (lf 9445561705045130936332) (lf 11342520455)) (node (lf 97318121808009) (lf 1008895936929988632) (lf 9445777919608686968920) (lf 97318121808009)) (node (lf 1153027620231151800) (lf 810734797835190300) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 8855446061760190873654) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11879424137) (lf 3244301) (lf 8560262109091584475156) (lf 11879424137)) (node (lf 131403384971431) (lf 1144003926154002462) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 1008916274136809500) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 85221546950668) (lf 1908841) (lf 1908841))) (node (node (lf 7895918115861830975622) (lf 3277113) (lf 9445561719338782097446) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 1008913531129298998) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 9371846796239801221150) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 828759098861748272) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1597579) (lf 69826975162455) (lf 792708305905909768) (lf 1597579)) (node (lf 1466531) (lf 3408241) (lf 140746078863428) (lf 1466531)) (node (lf 1564827) (lf 774711505085366296) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 8855446056262632734764) (lf 1663131) (lf 1663131))) (node (node (lf 2885804043) (lf 1153061708850118878) (lf 9445795892225754628108) (lf 2885804043)) (node (lf 3154485291) (lf 95662008287260) (lf 3154485291) (lf 3154485291)) (node (lf 97926090784102505085681668) (lf 112161460944924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 8265105220901695832128) (lf 1990885) (lf 1990885))) (node (node (lf 7748434236364146507923) (lf 3440925) (lf 972859988790263830) (lf 7748434236364146507923)) (node (lf 11216124835161333678124) (lf 116561320149076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306960629901) (lf 1144046255204073500) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145161) (lf 85221681184782) (lf 16175145161) (lf 16175145161))) (node (node (lf 1677893641) (lf 3195205) (lf 9076770953051996094502) (lf 1677893641)) (node (lf 31339772698647) (lf 1080969471201927232) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 918828893258481708) (lf 1761367) (lf 1761367)) (node (lf 70926084186161) (lf 972878684984377400) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 10000343173) (lf 140204310421687) (lf 1062924286098440200) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 3416479) (lf 1108015258624950340) (lf 8412526040113757855906)) (node (lf 1548461) (lf 7379481339386699038744) (lf 1548461) (lf 1548461)) (node (lf 8523620447) (lf 7896161322331974303790) (lf 8523620447) (lf 8523620447))) (node (node (lf 11610988677) (lf 141304358904001) (lf 1152999578522927118) (lf 11610988677)) (node (lf 90673421238059478307651596) (lf 117653516083228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852103) (lf 864786790262095900) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 9372026971011221946454) (lf 7852597349) (lf 7852597349))) (node (node (lf 810731505810817156) (lf 3326245) (lf 90164651655204) (lf 810731505810817156)) (node (lf 132503030833321) (lf 1008913530458210348) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395977) (lf 7895981169550786134046) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 1062934734143586324) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 101715094446217) (lf 3178833) (lf 1153018270220582960) (lf 101715094446217)) (node (lf 135801968320663) (lf 1008918479804039244) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1144013272673927220) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363561) (lf 114359611818054) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4765048839) (lf 16443580601) (lf 8707836055084459556872) (lf 4765048839)) (node (lf 100617059360903) (lf 711652308504789016) (lf 1099008059235991622) (lf 100617059360903)) (node (lf 12819292335) (lf 7527172385566955733016) (lf 12819292335) (lf 12819292335)) (node (lf 6510338137) (lf 7822338320538517733428) (lf 6510338137) (lf 6510338137))) (node (node (lf 11745353871) (lf 3285391) (lf 828743699860488212) (lf 11745353871)) (node (lf 61026184060967) (lf 783713201077731358) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668971721) (lf 864791188308672540) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986815079) (lf 972852292208517128) (lf 7986815079) (lf 7986815079))) (node (node (lf 84023517546408279848181766) (lf 3178801) (lf 9076734923155465437220) (lf 84023517546408279848181766)) (node (lf 16308953267) (lf 864790095440904244) (lf 16308953267) (lf 16308953267)) (node (lf 1974481) (lf 7379517371482252951582) (lf 1974481) (lf 1974481)) (node (lf 1957999) (lf 936838892849070116) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 3342681) (lf 9445705840024416354352) (lf 1269899)) (node (lf 1405158271937314840) (lf 1144037461594194016) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14564384981) (lf 963886879764824148) (lf 14564384981) (lf 14564384981)) (node (lf 9445818464107209818288) (lf 1062968269717995608) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 155659) (lf 2007269) (lf 8559955857719852957704) (lf 155659)) (node (lf 4362313753) (lf 3309929) (lf 8707836081472738623544) (lf 4362313753)) (node (lf 499763) (lf 6346391613663047041048) (lf 499763) (lf 499763)) (node (lf 679963) (lf 7896071249239915102252) (lf 679963) (lf 679963))) (node (node (lf 10268778629) (lf 140753864851644) (lf 1044912086343778316) (lf 10268778629)) (node (lf 128104447385737) (lf 1080971123154092056) (lf 9445795934007196483672) (lf 128104447385737)) (node (lf 1597507) (lf 918821190502694940) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 7896107289032050409536) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 96766553849992) (lf 3211535) (lf 9445840932620074926100) (lf 96766553849992)) (node (lf 7010555477762724118670) (lf 107213927809068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132727140421) (lf 1008918473160097820) (lf 51132727140421) (lf 51132727140421)) (node (lf 1621353597059760200) (lf 1044920335097200652) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7896026205551422750854) (lf 3440955) (lf 1044926379994939430) (lf 7896026205551422750854)) (node (lf 134702591025317) (lf 918839882200670272) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 9371864810638310735902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 936845489918836784) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1089541) (lf 13798732086116386390102) (lf 9445525674049088651272) (lf 1089541)) (node (lf 10773348927599370608674) (lf 3195253) (lf 1071971067906097220) (lf 10773348927599370608674)) (node (lf 855787295240175770) (lf 918826693161484312) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321741) (lf 7822230230848925761582) (lf 6510321741) (lf 6510321741))) (node (node (lf 7453250302387237781643) (lf 1148553160883421374) (lf 7969741115451901263886) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 100066497314844) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 139649252048924) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990887) (lf 9371954901322555981888) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509587) (lf 3359007) (lf 9076861016248450646038) (lf 46731190509587)) (node (lf 97318524526761) (lf 123158389915744) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898132620) (lf 819747501761806366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 747682760227078164) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 48929945329673) (lf 3342661) (lf 828759093157494832) (lf 48929945329673)) (node (lf 65424633159703) (lf 1144021520621748288) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 1080958479844114476) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129454063665) (lf 1153022670079524920) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 11074183301) (lf 17249001717) (lf 936823494653034504) (lf 11074183301)) (node (lf 1368103) (lf 3441023) (lf 1044949469739221062) (lf 1368103)) (node (lf 4362592287) (lf 7379508360984463310872) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 9371954891426951331886) (lf 8523603999) (lf 8523603999))) (node (node (lf 1171471) (lf 2105537) (lf 8781623034677966864398) (lf 1171471)) (node (lf 97318390243469) (lf 123151745310748) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964745) (lf 963865983540641820) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 698134917183275016) (lf 7315693605) (lf 7315693605))) (node (node (lf 954862087049461892) (lf 3260711) (lf 1062939679261229092) (lf 954862087049461892)) (node (lf 12953460905) (lf 864786796906020910) (lf 12953460905) (lf 12953460905)) (node (lf 1513262256791060552) (lf 7084333437505344225310) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175177963) (lf 792718756635082774) (lf 16175177963) (lf 16175177963))) (node (node (lf 828746454143238280) (lf 3391829) (lf 1071953475719970864) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 1008922871206674499) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 954868685393788992) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419363505) (lf 130852286480454) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 10134610055) (lf 17248755897) (lf 9445705818034183798792) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 107213659242520) (lf 8560262142076933308496) (lf 8486322021408760414342)) (node (lf 17114325167) (lf 8855337958876459368472) (lf 17114325167) (lf 17114325167)) (node (lf 6510321745) (lf 8265105214304626065460) (lf 6510321745) (lf 6510321745))) (node (node (lf 10671480971) (lf 3449251) (lf 9002839851673342902292) (lf 10671480971)) (node (lf 34637770711055) (lf 864780749256523806) (lf 34637770711055) (lf 34637770711055)) (node (lf 127557846040777) (lf 1008906378532012060) (lf 127557846040777) (lf 127557846040777)) (node (lf 7449927751) (lf 1062934733338279944) (lf 7449927751) (lf 7449927751))) (node (node (lf 87421443301511) (lf 3375413) (lf 8781623046772594769956) (lf 87421443301511)) (node (lf 31339638579221) (lf 1008905283517022260) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206729) (lf 7379562407478526738462) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 1071946881670430756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080563215) (lf 3318163) (lf 936849882932084792) (lf 2080563215)) (node (lf 106115288719513) (lf 1144046259834699888) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441666201) (lf 1080987067146436704) (lf 119311441666201) (lf 119311441666201)) (node (lf 7986913395) (lf 1153040260453589080) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1204357) (lf 16443547829) (lf 738665110377365512) (lf 1204357)) (node (lf 1297089471254331416) (lf 3309933) (lf 9445795916415010439224) (lf 1297089471254331416)) (node (lf 417819) (lf 7084261376612771282968) (lf 417819) (lf 417819)) (node (lf 1810643) (lf 7527172396562072010796) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370117) (lf 2089087) (lf 1044912086343794700) (lf 110511187370117)) (node (lf 128105521160329) (lf 86865915133980) (lf 9076861061328427384936) (lf 128105521160329)) (node (lf 680003) (lf 1080950779503951900) (lf 680003) (lf 680003)) (node (lf 942181) (lf 7896125303430559924288) (lf 942181) (lf 942181))) (node (node (lf 114361021612168) (lf 3391763) (lf 7969786155846221561878) (lf 114361021612168)) (node (lf 8781505959783715618958) (lf 98967322124340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 1008922871206674460) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 1107970729880502284) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 31337759301653) (lf 3350935) (lf 1153012772662460454) (lf 31337759301653)) (node (lf 6936804533563976614036) (lf 963875884313002048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 8855401012569777553438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946225) (lf 1071953478740197424) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4630585349) (lf 16577880279) (lf 8560117987306438590472) (lf 4630585349)) (node (lf 99517413531813) (lf 3211639) (lf 1044953867785797700) (lf 99517413531813)) (node (lf 4094074925) (lf 7084324427007554584600) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 7379562416274619760686) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143932933) (lf 70927023611969) (lf 828740401459822606) (lf 42333143932933)) (node (lf 24741897609229) (lf 105557613084700) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736542807803314182) (lf 918828887084204060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 9371954905720602493000) (lf 1925315) (lf 1925315))) (node (node (lf 46732801155093) (lf 3211553) (lf 792723699068698660) (lf 46732801155093)) (node (lf 106114751783081) (lf 783720904101576748) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040730767) (lf 963862689837924382) (lf 16040730767) (lf 16040730767)) (node (lf 7449960523) (lf 828743703551475732) (lf 7449960523) (lf 7449960523))) (node (node (lf 5973155865) (lf 3260743) (lf 9445561724836340236336) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 1008916278633300040) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103366625961301253300994070) (lf 1008901985317683246) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 111225344864161882050265136) (lf 114359611818052) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1543577607) (lf 17249001705) (lf 1098953083654291464) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 13086515228) (lf 1153035862406725702) (lf 10847144907794593103878)) (node (lf 8523341879) (lf 8264961083723387158552) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 7822284277342989189172) (lf 15101321375) (lf 15101321375))) (node (node (lf 1215997190170861578) (lf 17248952545) (lf 6789077440436839301140) (lf 1215997190170861578)) (node (lf 6936768500368374268044) (lf 131954482479132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 819754091852234780) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 738675560167014408) (lf 15906709733) (lf 15906709733))) (node (node (lf 47830836387863) (lf 3391789) (lf 1044925280483328036) (lf 47830836387863)) (node (lf 8855301943827497320616) (lf 918829992434565166) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14027432137) (lf 8264925058224903012382) (lf 14027432137) (lf 14027432137)) (node (lf 16175177957) (lf 1044920335768289302) (lf 16175177957) (lf 16175177957))) (node (node (lf 972878684850667656) (lf 3359063) (lf 7969930285327948841008) (lf 972878684850667656)) (node (lf 31339772813337) (lf 1008923975214694486) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332377) (lf 918844286421270600) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507057856689) (lf 972891879123910736) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1122313) (lf 1153056760913395896) (lf 7674512144379207122956) (lf 1122313)) (node (lf 92919941079177) (lf 810737553325326360) (lf 9076770976141740277840) (lf 92919941079177)) (node (lf 4362543153) (lf 8265105198911463276568) (lf 4362543153) (lf 4362543153)) (node (lf 8657838169) (lf 7527136373262611120182) (lf 8657838169) (lf 8657838169))) (node (node (lf 11745222791) (lf 3178761) (lf 972858889278619668) (lf 11745222791)) (node (lf 91277957880799342247591950) (lf 900827138461597726) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044953874766045320) (lf 918839882200645660) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 6912794663) (lf 1153006725885853704) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879239) (lf 3359031) (lf 9076861023945032040484) (lf 118207768879239)) (node (lf 64325255864357) (lf 1144021519816441908) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 8265006123018195828766) (lf 14430150867) (lf 14430150867)) (node (lf 16175194343) (lf 828753599156125734) (lf 16175194343) (lf 16175194343))) (node (node (lf 122608365592727) (lf 3490145) (lf 1098979471933341752) (lf 122608365592727)) (node (lf 12416639129) (lf 783709901133414424) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 7822203208151649861676) (lf 14564368537) (lf 14564368537)) (node (lf 1108019665060905138) (lf 1108013062084804712) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1204359) (lf 16443416757) (lf 747672309497905160) (lf 1204359)) (node (lf 319523) (lf 3244399) (lf 118753161953348) (lf 319523)) (node (lf 1548459) (lf 7895918115857467949080) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 8855355984270085161004) (lf 1827019) (lf 1827019))) (node (node (lf 13490266249) (lf 115457138711704186634616894) (lf 8560262104693537964044) (lf 13490266249)) (node (lf 8560118005452542083208) (lf 94568939094044) (lf 9445840980998586548332) (lf 8560118005452542083208)) (node (lf 42336097181701) (lf 98967321215004) (lf 42336097181701) (lf 42336097181701)) (node (lf 942187) (lf 7896161332227578953792) (lf 942187) (lf 942187))) (node (node (lf 82814444134824463330082835) (lf 3277079) (lf 82468070260758) (lf 82814444134824463330082835)) (node (lf 62125695688749) (lf 109962438402120) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947084) (lf 1080981565829988380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145189) (lf 747682759824424974) (lf 16175145189) (lf 16175145189))) (node (node (lf 5972893719) (lf 3506497) (lf 8560262118987189125158) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 1008911880586788928) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 9372026940224896368670) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856716849) (lf 1153018270221033520) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483200005) (lf 17114783927) (lf 74771488866312) (lf 2483200005)) (node (lf 99517413499013) (lf 3342711) (lf 1108004263508508740) (lf 99517413499013)) (node (lf 12953559213) (lf 8264916047727113371672) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 8265006131814288850990) (lf 1810645) (lf 1810645))) (node (node (lf 9887797112474035109892) (lf 17249067233) (lf 1044913185855406094) (lf 9887797112474035109892)) (node (lf 59926403915789) (lf 112155286855708) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 1080958476085461020) (lf 44535120453701) (lf 44535120453701)) (node (lf 1597603) (lf 9371954907919625748556) (lf 1597603) (lf 1597603))) (node (node (lf 117108257235091) (lf 3195173) (lf 828752496087728164) (lf 117108257235091)) (node (lf 132504104607919) (lf 900827139401121836) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978771065159822) (lf 6420241643651337650206) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1071986469458493610) (lf 936833944576983060) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119307280507029) (lf 3375437) (lf 1044931877553078320) (lf 119307280507029)) (node (lf 101717107859607) (lf 954875284275494988) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878962176150) (lf 954862088324022324) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 132507192107241) (lf 130852286480452) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2617368583) (lf 16577667257) (lf 8560226073697495678984) (lf 2617368583)) (node (lf 96218610196615) (lf 89620398440472) (lf 1098997064119550022) (lf 96218610196615)) (node (lf 12953575607) (lf 7896071238244798824472) (lf 12953575607) (lf 12953575607)) (node (lf 2089183) (lf 9371810779537410097204) (lf 2089183) (lf 2089183))) (node (node (lf 1171595) (lf 3187075) (lf 6789194534027151147028) (lf 1171595)) (node (lf 8707709976289488437388) (lf 92369916772382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 963869282075574300) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 828737106481709064) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832447049751) (lf 3408175) (lf 8560226089090658467876) (lf 47832447049751)) (node (lf 12282405043) (lf 1008901980485607470) (lf 12282405043) (lf 12282405043)) (node (lf 16174948553) (lf 8264952079822667284510) (lf 16174948553) (lf 16174948553)) (node (lf 15906676941) (lf 792723704772952100) (lf 15906676941) (lf 15906676941))) (node (node (lf 253979) (lf 3539287) (lf 8707836077074692112432) (lf 253979)) (node (lf 1405158271937331252) (lf 1144031966183538774) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12691760790363645214744) (lf 1080973873006903368) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 132506789224625) (lf 1153035862406725659) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 9740205143286557491204) (lf 1040507) (lf 792710504929165324) (lf 9740205143286557491204)) (node (lf 128104984289447) (lf 878307490654584856) (lf 8781713142954398154832) (lf 128104984289447)) (node (lf 96718788228421268288241712) (lf 9372026936926361485336) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345490649) (lf 8855301946572114755638) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 14026924173) (lf 3293449) (lf 1044916484390305812) (lf 14026924173)) (node (lf 97318524510375) (lf 1008913529518686238) (lf 97318524510375) (lf 97318524510375)) (node (lf 12175328511995280900106) (lf 1080969471201902620) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577847527) (lf 738675560435449868) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985488007) (lf 3506487) (lf 7969786164642314584102) (lf 100615985488007)) (node (lf 93091568025198314593337380) (lf 900827140072210486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 7822320294045380313118) (lf 14430134419) (lf 14430134419)) (node (lf 16175194287) (lf 1044926383417786406) (lf 16175194287) (lf 16175194287))) (node (node (lf 999903581552459918) (lf 3195235) (lf 1044936275599605816) (lf 999903581552459918)) (node (lf 101716973658265) (lf 900803493189877784) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 7822230229749414133804) (lf 761939) (lf 761939)) (node (lf 1675403390463148084) (lf 1153052356893474926) (lf 1675403390463148084) (lf 1675403390463148084)))))) (node (node (node (node (node (lf 155653) (lf 16443662517) (lf 666607516205088776) (lf 155653)) (node (lf 4362330137) (lf 3211625) (lf 7969930289725995352120) (lf 4362330137)) (node (lf 12953526425) (lf 1080947480969052184) (lf 12953526425) (lf 12953526425)) (node (lf 1007711) (lf 7379562415175108132908) (lf 1007711) (lf 1007711))) (node (node (lf 13490004103) (lf 16443613405) (lf 76970512121868) (lf 13490004103)) (node (lf 128104984289445) (lf 1008889885857701912) (lf 8781713147352444665944) (lf 128104984289445)) (node (lf 1153027620231151792) (lf 819741997224149020) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9445746397716005191888) (lf 9371954895824997842998) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 14026907785) (lf 3260685) (lf 9445705824631253565460) (lf 14026907785)) (node (lf 131403384971407) (lf 1144001175226966046) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 1144024264971190300) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 85221546967052) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7896026205551489900690) (lf 3326265) (lf 91264163282982) (lf 7896026205551489900690)) (node (lf 134702322573477) (lf 1080971125167358006) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 7896125284738862252062) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 828759096714264624) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335443) (lf 69826975162423) (lf 7969786148149640167432) (lf 1335443)) (node (lf 1351717) (lf 3457393) (lf 972891874627551300) (lf 1351717)) (node (lf 1466539) (lf 783718704340123672) (lf 1466539) (lf 1466539)) (node (lf 999920077649821850) (lf 9371954890327439704108) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 9597722763) (lf 1153061708850118846) (lf 7674512145478718750734) (lf 9597722763)) (node (lf 11745468587) (lf 107214061027356) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 117659019165724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 8855401031261475225664) (lf 1876163) (lf 1876163))) (node (node (lf 1220629) (lf 3473693) (lf 1044917583901933590) (lf 1220629)) (node (lf 1369155862660497452) (lf 117659019796566) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1062970472298815690) (lf 774711505488019486) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16175145129) (lf 1044920335231418382) (lf 16175145129) (lf 16175145129))) (node (node (lf 3825410069) (lf 3227973) (lf 9445705834526858215462) (lf 3825410069)) (node (lf 65424767508519) (lf 1080971125838446656) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 954857690277511212) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722499121) (lf 1044936279022436408) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 11074084997) (lf 140204310323383) (lf 1098953083654275080) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 3359103) (lf 1153051255569743940) (lf 8412490009117514285188)) (node (lf 1564735) (lf 7895990173451506008088) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 8265096203806836424750) (lf 6510338079) (lf 6510338079))) (node (node (lf 13758472325) (lf 141304358772929) (lf 9445669792535699652622) (lf 13758472325)) (node (lf 90673421238057828838834188) (lf 117660831105052) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874311) (lf 900815587817930780) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 9372026976508780085344) (lf 7047258181) (lf 7047258181))) (node (node (lf 954846693886673028) (lf 3162407) (lf 936838887815807012) (lf 954846693886673028)) (node (lf 12953460909) (lf 1080958479508570156) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 8264916051025648255006) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429734148749317144620) (lf 1071941933398343700) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 119307280490633) (lf 3211601) (lf 936845484885590064) (lf 119307280490633)) (node (lf 7010591510958326464662) (lf 1080976073842098252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1008906383364194358) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 118757658394694) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 9597689991) (lf 16443449529) (lf 8781623031379431981064) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 878288798956634136) (lf 1108015258624950342) (lf 6715398561535624495238)) (node (lf 12819292319) (lf 7822320290746845429784) (lf 12819292319) (lf 12819292319)) (node (lf 6510338129) (lf 8265060178308352278580) (lf 6510338129) (lf 6510338129))) (node (node (lf 1302671) (lf 3293443) (lf 828743699994705940) (lf 1302671)) (node (lf 61026184060943) (lf 878297595452440606) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311039013001) (lf 900819985864507420) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 972862740790706184) (lf 7047274567) (lf 7047274567))) (node (node (lf 87421443301523) (lf 3211569) (lf 9445669804630327558180) (lf 87421443301523)) (node (lf 8929043885775664726162) (lf 878307492533633076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432137) (lf 7527091324072197799966) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574767) (lf 972867689868099620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1946329101) (lf 3359067) (lf 9076861030542101807152) (lf 1946329101)) (node (lf 106115288719541) (lf 1144037459110920259) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764505) (lf 1008922876038611028) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445818464106941382832) (lf 1071975468972752984) (lf 9445818464106941382832) (lf 9445818464106941382832))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2007253) (lf 9002677715489687502856) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 3342697) (lf 8781623057767711047736) (lf 6509797401)) (node (lf 499755) (lf 6420178589958019465240) (lf 499755) (lf 499755)) (node (lf 1007691) (lf 8265006130714777223212) (lf 1007691) (lf 1007691))) (node (node (lf 11342520453) (lf 140753864720572) (lf 1062926485121695756) (lf 11342520453)) (node (lf 101716705222793) (lf 1143997876692082712) (lf 9076870059731589120088) (lf 101716705222793)) (node (lf 565315) (lf 954849988058529820) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 8265042170506912530496) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 114358739894408) (lf 3244303) (lf 7674584207470803320854) (lf 114358739894408)) (node (lf 8781505959783715651750) (lf 95668786282531) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 1080976068271767580) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621357445551800392) (lf 1062934733606715404) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1253401) (lf 3473723) (lf 1153012772662444070) (lf 1253401)) (node (lf 134702591025301) (lf 918841539252813888) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 8265096195010743402526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 972874286937866288) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 872488965) (lf 13798732086116386390070) (lf 828737102790721544) (lf 872488965)) (node (lf 10773348923200854310916) (lf 3277173) (lf 1098992666072973380) (lf 10773348923200854310916)) (node (lf 4362575925) (lf 963862689435271192) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 8264952088618760306734) (lf 6510321693) (lf 6510321693))) (node (node (lf 1155085) (lf 2105473) (lf 7969786151448175050766) (lf 1155085)) (node (lf 15772016811) (lf 100060054863900) (lf 15772016811) (lf 15772016811)) (node (lf 47833655336967) (lf 783720896249823260) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892547) (lf 9372026958916594040896) (lf 1892547) (lf 1892547))) (node (node (lf 46732801122323) (lf 3408159) (lf 7674593222366639472676) (lf 46732801122323)) (node (lf 106114751783085) (lf 131954482937968) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097464460) (lf 864783498035593246) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1925227) (lf 792714901499109396) (lf 1925227) (lf 1925227))) (node (node (lf 48932092846101) (lf 3162439) (lf 7674674293757002055728) (lf 48932092846101)) (node (lf 93694038668630720082395158) (lf 918844288233209928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907527) (lf 810743601713020974) (lf 65427317907527) (lf 65427317907527)) (node (lf 70926083956785) (lf 1153022668267544632) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 738671712145571973) (lf 16577896681) (lf 972852292208869384) (lf 738671712145571973)) (node (lf 30239724199943) (lf 3473791) (lf 1062963868517138502) (lf 30239724199943)) (node (lf 8523358271) (lf 8264952076524132401176) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 8264961099116549947444) (lf 15101321431) (lf 15101321431))) (node (node (lf 9961448981879698046982) (lf 17248952545) (lf 9076770939857856561166) (lf 9961448981879698046982)) (node (lf 130304007577765) (lf 123158389325852) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 1008901980485435420) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 698136016694919176) (lf 7852564549) (lf 7852564549))) (node (node (lf 954862087250813060) (lf 3309863) (lf 1153011673150816292) (lf 954862087250813060)) (node (lf 132504104607913) (lf 878307492130979886) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271052884082760) (lf 7379481342685233922078) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507057873069) (lf 85222218039318) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 972861642219094152) (lf 3424597) (lf 1098975073886847024) (lf 972861642219094152)) (node (lf 9076653869361651826838) (lf 1008922877850550356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1008911880922333248) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507191877809) (lf 134150821412934) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11208351879) (lf 15638143161) (lf 9445777875628221857800) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 774708756306296856) (lf 8707836094666878156880) (lf 8486322024707295297670)) (node (lf 17114325151) (lf 7822338305145354944536) (lf 17114325151) (lf 17114325151)) (node (lf 8657838173) (lf 8855446060660679245876) (lf 8657838173) (lf 8657838173))) (node (node (lf 11745222795) (lf 3482023) (lf 9076626827968315326484) (lf 11745222795)) (node (lf 61026049777679) (lf 864777994370547742) (lf 61026049777679) (lf 61026049777679)) (node (lf 118761216090248) (lf 1080963973643681820) (lf 118761216090248) (lf 118761216090248)) (node (lf 7449927719) (lf 1071941932593037320) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615985504407) (lf 3391797) (lf 9002983975657512042532) (lf 100615985504407)) (node (lf 29140480991253) (lf 1008905279020490804) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 7527136360068471586846) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 1107975678689460260) (lf 16175194347) (lf 16175194347))) (node (node (lf 4228112399) (lf 3375457) (lf 972878680487919672) (lf 4228112399)) (node (lf 12953526455) (lf 711652306021744664) (lf 12953526455) (lf 12953526455)) (node (lf 14564384921) (lf 1144037461929738336) (lf 14564384921) (lf 14564384921)) (node (lf 16577896691) (lf 1062977065811017832) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1335429) (lf 16443416757) (lf 7674584199774221926408) (lf 1335429)) (node (lf 1297089473536049176) (lf 3342701) (lf 9445804923614265196600) (lf 1297089473536049176)) (node (lf 94905178124558540946620442) (lf 7379409281792660979736) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 8265042159511796252716) (lf 1810635) (lf 1810635))) (node (node (lf 110512261111941) (lf 70927023792239) (lf 7969930265536739541004) (lf 110512261111941)) (node (lf 6789194545579406164104) (lf 107212987154460) (lf 9076870070726705397868) (lf 6789194545579406164104)) (node (lf 1663171) (lf 1144001175226662940) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 8265060184905422045248) (lf 827459) (lf 827459))) (node (node (lf 114361021595784) (lf 3178773) (lf 828744799506333718) (lf 114361021595784)) (node (lf 8781505959233624260750) (lf 100066833752118) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 1080980466318344220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404841) (lf 1153006726154289164) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 48929945346069) (lf 3375425) (lf 7969930279830390702118) (lf 48929945346069)) (node (lf 9002857885867424759972) (lf 963875879145463872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 9371909846634584522782) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913489) (lf 1098975076504469552) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1409392645) (lf 16577880247) (lf 8707691939896383438856) (lf 1409392645)) (node (lf 95119098552453) (lf 3252619) (lf 1062968266563715140) (lf 95119098552453)) (node (lf 4094074909) (lf 7379472332187444281368) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 7527136368864564609070) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217674757) (lf 70926084087873) (lf 7969822180245194080270) (lf 42334217674757)) (node (lf 26941055082509) (lf 107215269134364) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 954857684640038940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 8265096220299510841420) (lf 1925283) (lf 1925283))) (node (node (lf 46732801187861) (lf 3244321) (lf 7674638258362913259556) (lf 46732801187861)) (node (lf 11879702697) (lf 878297596391964716) (lf 11879702697) (lf 11879702697)) (node (lf 130856783577290) (lf 1008898686111711262) (lf 130856783577290) (lf 130856783577290)) (node (lf 16040960235) (lf 85222083821588) (lf 16040960235) (lf 16040960235))) (node (node (lf 48932092846089) (lf 3293511) (lf 96761721421872) (lf 48932092846089)) (node (lf 101717107957927) (lf 1008916280780783688) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 864790095776448564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111225898279995991998988336) (lf 118757658394692) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 2617319431) (lf 17249001689) (lf 1107960283043250184) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 13087604771) (lf 1044953867785797702) (lf 10847144912192639614982)) (node (lf 4228243487) (lf 7379562404179991855128) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 7896071253637961613364) (lf 1827031) (lf 1827031))) (node (node (lf 1215997190170861574) (lf 17248952513) (lf 7674584206371291693076) (lf 1215997190170861574)) (node (lf 8707709976289488486564) (lf 139648916504604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745221) (lf 864790088797028380) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 747682759421771784) (lf 16443580645) (lf 16443580645))) (node (node (lf 47832447000599) (lf 3457325) (lf 1062939679261245476) (lf 47832447000599)) (node (lf 1466419) (lf 918841538044854318) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 8855220868584682405918) (lf 16174948557) (lf 16174948557)) (node (lf 132507057823917) (lf 1062934734277804054) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 972878684850651272) (lf 3408215) (lf 8707800048277673082928) (lf 972878684850651272)) (node (lf 35737953558553) (lf 1008923970718318659) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 954873083440300104) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303419347153) (lf 972891876976427088) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1188963496369373188) (lf 1108019664322756792) (lf 7674584201973245181964) (lf 1188963496369373188)) (node (lf 128104447402149) (lf 864774695634100248) (lf 9445705857616602398800) (lf 128104447402149)) (node (lf 70922862534705) (lf 9371909843336049639448) (lf 70922862534705) (lf 70922862534705)) (node (lf 8657838161) (lf 7822284278442500816950) (lf 8657838161) (lf 8657838161))) (node (node (lf 11745353871) (lf 3211529) (lf 1044916484390289428) (lf 11745353871)) (node (lf 91277957943850287122169870) (lf 918841536971112478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044953874766045320) (lf 954868679756480540) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040927463) (lf 698136016963354636) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782161559) (lf 3408183) (lf 9445804912619148918820) (lf 118209782161559)) (node (lf 64325255864341) (lf 864791194952532022) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 8855301933377975222302) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 91269867536422) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 855771350710796430) (lf 3514795) (lf 1153022668267094072) (lf 855771350710796430)) (node (lf 106115288703145) (lf 810731499300290584) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272217) (lf 8264925065921484406828) (lf 15101272217) (lf 15101272217)) (node (lf 2007157) (lf 1071986464089030764) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335431) (lf 2023543) (lf 747672309632122888) (lf 1335431)) (node (lf 1351843) (lf 3285391) (lf 127550328717380) (lf 1351843)) (node (lf 1548443) (lf 8264852997332330070040) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 8265096202707324796972) (lf 1826971) (lf 1826971))) (node (node (lf 110512261243017) (lf 115457138711704186097745982) (lf 8707836057283482812428) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 94562496643100) (lf 9445831974898843418734) (lf 8560118009301034123400)) (node (lf 46734143692805) (lf 100066832859164) (lf 46734143692805) (lf 46734143692805)) (node (lf 106994141370981130044981282) (lf 8265096213702441074752) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3326231) (lf 936831191234412566) (lf 10134659219)) (node (lf 62126769446959) (lf 109964250382408) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939107644646129676) (lf 1144031961552699420) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388457) (lf 792718756098211854) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 31337759301641) (lf 3522881) (lf 8707836071577133973542) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 1008911876090257472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098997070630109332) (lf 783720904437121068) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129722695761) (lf 101165472186424) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630683653) (lf 16577781975) (lf 936823494653018120) (lf 4630683653)) (node (lf 125906229502117) (lf 3449251) (lf 1153040260453302340) (lf 125906229502117)) (node (lf 1581245) (lf 6641611576436974796824) (lf 1581245) (lf 1581245)) (node (lf 1810637) (lf 8855301942174068244526) (lf 1810637) (lf 1810637))) (node (node (lf 9887797121270128132100) (lf 17249067201) (lf 1152999578522910734) (lf 9887797121270128132100)) (node (lf 90671650296583557193433100) (lf 112163272884252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964805) (lf 1144008871808172060) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 8855446078252865290324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516071190661) (lf 3227941) (lf 7674674287159932289060) (lf 99516071190661)) (node (lf 16174686383) (lf 918828892922937388) (lf 16174686383) (lf 16174686383)) (node (lf 130856783577230) (lf 7084324430306089467934) (lf 130856783577230) (lf 130856783577230)) (node (lf 1941613) (lf 936830094608564244) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462601) (lf 3391821) (lf 1062946276330995760) (lf 101715094462601)) (node (lf 135802102669479) (lf 963882483530252364) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 963869287578779700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363565) (lf 134150821412932) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4764852231) (lf 17248985321) (lf 8707800026287440527368) (lf 4764852231)) (node (lf 127005338443943) (lf 83567380234264) (lf 1108004263508508742) (lf 127005338443943)) (node (lf 12953575599) (lf 8265006119719660945432) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 7527172400960118521908) (lf 1826975) (lf 1826975))) (node (node (lf 10671480967) (lf 3195139) (lf 792714902841458708) (lf 10671480967)) (node (lf 1433647) (lf 107213659291678) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 1008905279020367900) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 85221278515208) (lf 16443547813) (lf 16443547813))) (node (node (lf 84022336846697872777953286) (lf 3440943) (lf 8707800041680603316260) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 1008913530592428078) (lf 12148170899) (lf 12148170899)) (node (lf 1712329) (lf 8855247890182446678046) (lf 1712329) (lf 1712329)) (node (lf 15906676909) (lf 828752501791981604) (lf 15906676909) (lf 15906676909))) (node (node (lf 221203) (lf 3178841) (lf 8781623053369664536624) (lf 221203)) (node (lf 11511056563710617616408) (lf 1080987066810892384) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12691792317210438467608) (lf 954875282463555660) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303419117745) (lf 1153035864219058256) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1188989885655097350) (lf 1007731) (lf 7969786150348663422988) (lf 1188989885655097350)) (node (lf 101716168335497) (lf 918841536568459288) (lf 9076861048134287851600) (lf 101716168335497)) (node (lf 141300197695665) (lf 92369580179484) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 9371810780636921724982) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11879440521) (lf 3326217) (lf 7969930269934786052116) (lf 11879440521)) (node (lf 105015240155303) (lf 1080953531370700830) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679563) (lf 1144019866924613660) (lf 1679563) (lf 1679563)) (node (lf 16040911015) (lf 747682759690207244) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532423) (lf 3522871) (lf 828753595465138214) (lf 118208171532423)) (node (lf 93091568025198314593337364) (lf 954870335600754742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 7896107270340352737310) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 1062940781927301158) (lf 17114718443) (lf 17114718443))) (node (node (lf 8191210140077751713934) (lf 3260771) (lf 1062950674377523256) (lf 8191210140077751713934)) (node (lf 12416622761) (lf 918817891967795224) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 8264952087519248678956) (lf 761931) (lf 761931)) (node (lf 13724904574675183108148) (lf 630578719186059272) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 90119) (lf 16443662549) (lf 666607516339306504) (lf 90119)) (node (lf 6509813785) (lf 3228009) (lf 9445669815625443835960) (lf 6509813785)) (node (lf 12416524441) (lf 1143997876691763224) (lf 12416524441) (lf 12416524441)) (node (lf 778267) (lf 7527136367765052981292) (lf 778267) (lf 778267))) (node (node (lf 92919001325703) (lf 16443613373) (lf 936825693676273676) (lf 92919001325703)) (node (lf 101716168319113) (lf 1008913529116033048) (lf 9003074076237361938520) (lf 101716168319113)) (node (lf 1153027620231119024) (lf 864777994168942620) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1013431976714764496) (lf 7527172407557188288576) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14027202701) (lf 3293453) (lf 9076861015148939018260) (lf 14027202701)) (node (lf 131404458746023) (lf 1144021518340046878) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388921925) (lf 954875276826345500) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621357445551800420) (lf 936833944040112140) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7896026202252887867526) (lf 3359035) (lf 936839987327434790) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 900825489529700416) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 8265060166213724373022) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718383) (lf 96767425675312) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1597587) (lf 69826975031351) (lf 8560081958509419560968) (lf 1597587)) (node (lf 29140078338053) (lf 3482023) (lf 1044949469739221060) (lf 29140078338053)) (node (lf 1466523) (lf 864783497632940056) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 9372026947921477763116) (lf 1810525) (lf 1810525))) (node (node (lf 11476770955) (lf 1153061708849987774) (lf 7674584203072756809742) (lf 11476770955)) (node (lf 11611234443) (lf 98966985670684) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 123156577386524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 9371909865326282195008) (lf 1876131) (lf 1876131))) (node (node (lf 29138736029715) (lf 3490077) (lf 7969930271034297679894) (lf 29138736029715)) (node (lf 1369155863667154990) (lf 117660831776854) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 990906280989769868) (lf 783718704742776862) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132506789159081) (lf 1062934733740933134) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5972893717) (lf 3260741) (lf 9076861025044543668262) (lf 5972893717)) (node (lf 65424767508503) (lf 1144019869408149568) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 963864889532268588) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084153425) (lf 1062950677531951160) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 10000375941) (lf 140204310192311) (lf 1107960283043233800) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 3383707) (lf 1153055653616320580) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 8264925054926368129048) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 8265105211006091182126) (lf 8523604055) (lf 8523604055))) (node (node (lf 13758734477) (lf 2105585) (lf 8560262105793049591822) (lf 13758734477)) (node (lf 90673421238059478307602444) (lf 123151745048604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 918829986595848220) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 129752774959212) (lf 7047258149) (lf 7047258149))) (node (node (lf 954862087250813074) (lf 3211559) (lf 972867685371641892) (lf 954862087250813074)) (node (lf 132504104607917) (lf 1080971124496269356) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 8855211861385427648542) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 738675561106538518) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119309428007061) (lf 3244369) (lf 972874282441424944) (lf 119309428007061)) (node (lf 9076653869361651925158) (lf 1144026468625399884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 900825489865244736) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192074417) (lf 127553751547974) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10134560903) (lf 17248887001) (lf 9002983960264349253640) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 92369177567256) (lf 1153051255569743942) (lf 8486322024707362447522)) (node (lf 17114325175) (lf 7896107267041817853976) (lf 17114325175) (lf 17114325175)) (node (lf 8657838175) (lf 7896161325630509187124) (lf 8657838175) (lf 8657838175))) (node (node (lf 1433743) (lf 3318163) (lf 7674674278363839266836) (lf 1433743)) (node (lf 25841409253391) (lf 810737553727979550) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 918834384642424860) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 972852294557827080) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615582834835) (lf 3244337) (lf 8560262117887677497380) (lf 100615582834835)) (node (lf 1482805) (lf 954862087988478004) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 8264961087021922041886) (lf 15101206733) (lf 15101206733)) (node (lf 110621361578709332567834670) (lf 1044925283906158628) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 85837127663780156267462668) (lf 3391835) (lf 9076870037741356564528) (lf 85837127663780156267462668)) (node (lf 101717107974297) (lf 1144037463741677664) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272279) (lf 1080980470076670036) (lf 15101272279) (lf 15101272279)) (node (lf 9445818463007429755056) (lf 1153040260453302299) (lf 9445818463007429755056) (lf 9445818463007429755056))))) (node (node (node (node (lf 1106053) (lf 2007221) (lf 6789077433839769534472) (lf 1106053)) (node (lf 6510092317) (lf 3195245) (lf 9445705844422462865464) (lf 6510092317)) (node (lf 516139) (lf 6641539518842936737816) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 8855301941074556616748) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13490004101) (lf 140753327849660) (lf 936825693676290060) (lf 13490004101)) (node (lf 128105521225897) (lf 1144021517937393688) (lf 9445804941206451241048) (lf 128105521225897)) (node (lf 581699) (lf 963857187447488540) (lf 581699) (lf 581699)) (node (lf 1153045214430691536) (lf 9371846814931498893376) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 936845489046913160) (lf 3260687) (lf 7969732112650693017622) (lf 936845489046913160)) (node (lf 8781442908838841073806) (lf 95668787241006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 1144026463994478620) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621357445551784008) (lf 1071941932861472780) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1677910037) (lf 3506491) (lf 972868784883286054) (lf 1677910037)) (node (lf 103915996881045) (lf 954868679756505152) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974708232082422267924) (lf 8855392005370522796062) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 70926084202605) (lf 1044931880975925296) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 1409359877) (lf 13798700558169410289718) (lf 828737102924939272) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 3309941) (lf 1107999865461932100) (lf 10773348927598900822020)) (node (lf 4362575917) (lf 1008898685709058072) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 7084369475098456277038) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143932939) (lf 70927023743073) (lf 9445525677347623534606) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 105557411520540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504451858498) (lf 819749693805658140) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 8855355999663247949896) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 3490079) (lf 7969741127546529169444) (lf 29139004497941)) (node (lf 11879702701) (lf 139649252352126) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472298815628) (lf 900812295054622750) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7449976939) (lf 792718756500865044) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410057) (lf 3211591) (lf 7969822198936891752496) (lf 3825410057)) (node (lf 93696104730989123407855654) (lf 963880282359513160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 900815594260594734) (lf 65426780905495) (lf 65426780905495)) (node (lf 111225898279995991999184976) (lf 4698177563) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 1105927) (lf 16577896665) (lf 1044909887320539144) (lf 1105927)) (node (lf 56628540203047) (lf 3506559) (lf 1098992666072973382) (lf 56628540203047)) (node (lf 4228309039) (lf 7084369463003828371480) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 7379562419573154644020) (lf 1843423) (lf 1843423))) (node (node (lf 1215988393071165446) (lf 17248952513) (lf 9445705821332718682126) (lf 1215988393071165446)) (node (lf 103915460010125) (lf 131952334995484) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852101) (lf 1080959575597105180) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 698139315229851656) (lf 7852564517) (lf 7852564517))) (node (node (lf 1237015) (lf 3326247) (lf 936838887815823396) (lf 1237015)) (node (lf 16174686377) (lf 900815593925050414) (lf 16174686377) (lf 16174686377)) (node (lf 1513271053890756680) (lf 7527055295275178770462) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 15906726093) (lf 85222218055702) (lf 15906726093) (lf 15906726093))) (node (node (lf 972878684850667668) (lf 3490133) (lf 1107982273275805744) (lf 972878684850667668)) (node (lf 1515577) (lf 1080980471888609364) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 1080969474960392256) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303419347177) (lf 135250333057094) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 11208417415) (lf 1153056760913527000) (lf 9003074032256896827400) (lf 11208417415)) (node (lf 97318121824421) (lf 878296495538143256) (lf 8781623070961850581072) (lf 97318121824421)) (node (lf 1581121) (lf 8265060162915189489688) (lf 1581121) (lf 1581121)) (node (lf 70925010280529) (lf 9371954894725486215220) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 96217938911367) (lf 3514795) (lf 9445561709443177447444) (lf 96217938911367)) (node (lf 91276186993368266130636814) (lf 878307491057238046) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127557309112456) (lf 1144014369366392860) (lf 127557309112456) (lf 127557309112456)) (node (lf 7986798663) (lf 1098963530357309448) (lf 7986798663) (lf 7986798663))) (node (node (lf 118208171548823) (lf 3424565) (lf 9076770951952484466724) (lf 118208171548823)) (node (lf 64324987412517) (lf 1008913530995081268) (lf 64324987412517) (lf 64324987412517)) (node (lf 16175079633) (lf 7822284265248361283614) (lf 16175079633) (lf 16175079633)) (node (lf 132507192090799) (lf 1153011674963247140) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86441664369572064459407374) (lf 3408225) (lf 1044936275599589432) (lf 86441664369572064459407374)) (node (lf 101717107875993) (lf 92369177509912) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368585) (lf 7084333445201925619756) (lf 14564368585) (lf 14564368585)) (node (lf 16577880275) (lf 1071984265065775208) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1597573) (lf 16443547861) (lf 7969732104954111623176) (lf 1597573)) (node (lf 1297089473536032792) (lf 3162479) (lf 9445831945212029468728) (lf 1297089473536032792)) (node (lf 1564861) (lf 7526983234382605828120) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 7822338316140471222316) (lf 1810587) (lf 1810587))) (node (node (lf 11342651529) (lf 115457138711704186634747998) (lf 8560226075896518934540) (lf 11342651529)) (node (lf 8560118009301034123428) (lf 11275624476) (lf 9076897092324469669996) (lf 8560118009301034123428)) (node (lf 1728707) (lf 94569274638364) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 8855355995265201438784) (lf 942183) (lf 942183))) (node (node (lf 1204243) (lf 3162391) (lf 7674674279463350894614) (lf 1204243)) (node (lf 1450033) (lf 105564391891008) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 1144030862041055260) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 698140415144149006) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910025) (lf 3408193) (lf 8707800042780114944038) (lf 1677910025)) (node (lf 9002857885867424759956) (lf 963877535526600768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854716114) (lf 8855446048566051340318) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856913457) (lf 1107982275759226928) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2483134469) (lf 17114783975) (lf 9002839845076273135624) (lf 2483134469)) (node (lf 125905692598437) (lf 3277175) (lf 1071975465952673860) (lf 125905692598437)) (node (lf 4094009373) (lf 7527046284777389129752) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 7822284274044454305838) (lf 1843421) (lf 1843421))) (node (node (lf 42334217805837) (lf 2105599) (lf 78070023749646) (lf 42334217805837)) (node (lf 59926672416805) (lf 109962102112284) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736550504384708614) (lf 963864884028997660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 8265105227498765598796) (lf 1990851) (lf 1990851))) (node (node (lf 83418980732527781374738436) (lf 3277089) (lf 7969786163542802956324) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 864785697394393132) (lf 132503030849705) (lf 132503030849705)) (node (lf 122059750981774) (lf 1080956280149770270) (lf 122059750981774) (lf 122059750981774)) (node (lf 16040943819) (lf 85222083837972) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122774184073) (lf 3342663) (lf 936845484885573680) (lf 84122774184073)) (node (lf 101717107957911) (lf 1080973874818842696) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038389123694614) (lf 900818892795478068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111225898279995991730552880) (lf 127553751547972) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 4764803079) (lf 16577798361) (lf 1152996279988043784) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 107214463729699) (lf 1062968266563715142) (lf 88859811120685952352403462)) (node (lf 8523341871) (lf 7527136356769936703512) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 8265006135112823734324) (lf 17114587351) (lf 17114587351))) (node (node (lf 10671480971) (lf 17248821441) (lf 9076536755975767752724) (lf 10671480971)) (node (lf 8707655931444491223180) (lf 139646432993308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 918833285130780700) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 792718755695558664) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832446984211) (lf 3506477) (lf 1153011673150832676) (lf 47832446984211)) (node (lf 3691421747) (lf 954870335063883822) (lf 3691421747) (lf 3691421747)) (node (lf 1712333) (lf 7084360459103108497438) (lf 1712333) (lf 1712333)) (node (lf 16175177933) (lf 1071941933532561430) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269787) (lf 3424599) (lf 9445669811227397324848) (lf 1269787)) (node (lf 35737953542169) (lf 1008923977362178134) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287234073) (lf 963880282695057480) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303419314385) (lf 1044949473161969744) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 9740205143286557491204) (lf 1153056760108089528) (lf 6789194529629104635916) (lf 9740205143286557491204)) (node (lf 101716705222823) (lf 864780748853870616) (lf 8707908152260916215888) (lf 101716705222823)) (node (lf 8657575993) (lf 8855446045267516456984) (lf 8657575993) (lf 8657575993)) (node (lf 106390194929471084095537232) (lf 7896071254737473241142) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9597722761) (lf 3227913) (lf 1071938082557165588) (lf 9597722761)) (node (lf 91277957943850287122137102) (lf 1008895937332641822) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 963875879145439260) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 698139315498287116) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488019) (lf 3424567) (lf 792724798446108710) (lf 100615985488019)) (node (lf 64324987297813) (lf 864791188510081078) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 9371810767442782191646) (lf 14295916691) (lf 14295916691)) (node (lf 17114734831) (lf 91269867552806) (lf 17114734831) (lf 17114734831))) (node (node (lf 999886538786652302) (lf 3539297) (lf 936849882932101176) (lf 999886538786652302)) (node (lf 106115288703129) (lf 819738698689249304) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564270233) (lf 7084360466799689891884) (lf 14564270233) (lf 14564270233)) (node (lf 1675403390463279188) (lf 1099008061853302892) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 1597575) (lf 69826975260759) (lf 7969741112153366380552) (lf 1597575)) (node (lf 1368227) (lf 3342703) (lf 129749620408388) (lf 1368227)) (node (lf 1564851) (lf 8855148807692109463576) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 8265105209906579554348) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793297612932) (lf 115457101795695841518534718) (lf 9445705820233207054348) (lf 7379454317793297612932)) (node (lf 8560118009301034107016) (lf 107213926793244) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 55531042086981) (lf 105564391079964) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 8855392024062220468288) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 3375389) (lf 972859988790247446) (lf 12013707411)) (node (lf 62126769446957) (lf 112161461657676) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114897932) (lf 1080987063388209180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 828747553117241358) (lf 15638241481) (lf 15638241481))) (node (node (lf 48929945346057) (lf 3547567) (lf 8781623047872106397734) (lf 48929945346057)) (node (lf 1499191) (lf 1008913531800387648) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 864785697729937452) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722695729) (lf 101165472202808) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 4630814725) (lf 16577781943) (lf 972852292208853000) (lf 4630814725)) (node (lf 125905692565637) (lf 3187075) (lf 1153049056546455620) (lf 125905692565637)) (node (lf 12685058221) (lf 6715398552731947221016) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 9371810776238875213870) (lf 1826911) (lf 1826911))) (node (node (lf 11610988683) (lf 17249067249) (lf 972855590743752718) (lf 11610988683)) (node (lf 90673421238059478307651620) (lf 116553870237724) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 810743593928343580) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 9371954912317672259668) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235077) (lf 3260709) (lf 7969822192339821985828) (lf 117108257235077)) (node (lf 106114751766697) (lf 918841537910636588) (lf 106114751766697) (lf 106114751766697)) (node (lf 130856783528078) (lf 7379472335485979164702) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722712109) (lf 972862741596012564) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 119307280507017) (lf 3457357) (lf 1098975073886830640) (lf 119307280507017)) (node (lf 135802102669463) (lf 1008918477656555596) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 1008905283852566580) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 132507192107217) (lf 135250333057092) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2617434119) (lf 17248985305) (lf 9445669789237164769288) (lf 2617434119)) (node (lf 127005875314855) (lf 107212584484888) (lf 1153040260453302342) (lf 127005875314855)) (node (lf 12953575583) (lf 8855301930079440338968) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 7896107282434980642868) (lf 17114587295) (lf 17114587295))) (node (node (lf 11745222791) (lf 3219847) (lf 7674638249566820237332) (lf 11745222791)) (node (lf 26941189349415) (lf 774708756708950046) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 1080962874132037660) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 85221278531592) (lf 1892455) (lf 1892455))) (node (node (lf 84023517438318590189256710) (lf 3457327) (lf 8781587017975575740452) (lf 84023517438318590189256710)) (node (lf 16308936883) (lf 1080971124630487086) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 9371756724247253647390) (lf 16175079633) (lf 16175079633)) (node (lf 15906480301) (lf 90170355908644) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302683) (lf 3211609) (lf 9002983982254581809200) (lf 1302683)) (node (lf 1405154423445291032) (lf 1080987063388209219) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691792317210304249880) (lf 1008918477992099916) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445818464107210014896) (lf 1044953867785797659) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1188989885655097348) (lf 1007723) (lf 828739301813977100) (lf 1188989885655097348)) (node (lf 128105521160359) (lf 954852741401444376) (lf 8707908156658962727000) (lf 128105521160359)) (node (lf 869299194305118384) (lf 774706000279355420) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709890961617) (lf 8265060179407863906358) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14026924169) (lf 3178765) (lf 8560226080294565445652) (lf 14026924169)) (node (lf 97318524477583) (lf 1080950779504255006) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 918844280247222300) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 792718755963994124) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782210711) (lf 3178809) (lf 828753595599355942) (lf 118209782210711)) (node (lf 93091568025196665124454420) (lf 1008906383028650038) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327135158341) (lf 8265042151815214858270) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203773485231) (lf 1071947981182058534) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080612377) (lf 3309923) (lf 1098979471933358136) (lf 2080612377)) (node (lf 12416622745) (lf 954846689523630104) (lf 12416622745) (lf 12416622745)) (node (lf 1007709) (lf 8855247897879028072492) (lf 1007709) (lf 1007709)) (node (lf 1675403389523623988) (lf 7969624018563054534664) (lf 1675403389523623988) (lf 1675403389523623988)))))) (node (node (node (node (node (lf 548871) (lf 16443662517) (lf 7969660047360073564168) (lf 548871)) (node (lf 6510092319) (lf 3260777) (lf 8560262128882793775160) (lf 6510092319)) (node (lf 7084382990303170461848) (lf 756691609017630744) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 680011) (lf 7822284272944942678060) (lf 680011) (lf 680011))) (node (node (lf 110511187370119) (lf 140753864851676) (lf 972854491232108556) (lf 110511187370119)) (node (lf 128105521160357) (lf 1080947480969371672) (lf 9076861052532334362712) (lf 128105521160357)) (node (lf 1153027620096901296) (lf 900806791724777500) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564942040) (lf 7822320312737077985344) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 14027202697) (lf 3162383) (lf 9076897043945958047764) (lf 14027202697)) (node (lf 131403384938639) (lf 94569275613228) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 963882476215304220) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040712) (lf 972862741059141644) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7896026205551489900678) (lf 3391803) (lf 972868784883269670) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 900827140743299136) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 8855355976573503766558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762366017710) (lf 96767425691696) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 7158066364012550996100) (lf 65427854778423) (lf 8781442887394336833544) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 3178869) (lf 1062963868517138500) (lf 55528894341157)) (node (lf 1400987) (lf 900812294651969560) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 7084360467899201519662) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 1153061708313116862) (lf 7969732108252646506510) (lf 11476787339)) (node (lf 15772000427) (lf 98960543219740) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 131952670539804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 8855446067257749012544) (lf 1925351) (lf 1925351))) (node (node (lf 29139004465171) (lf 3522845) (lf 8560262110191096102934) (lf 29139004465171)) (node (lf 1369155863667154988) (lf 123156577935456) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1062963875027697804) (lf 810740302507048990) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15638012073) (lf 1071941932995690510) (lf 15638012073) (lf 15638012073))) (node (node (lf 31337759285257) (lf 3293509) (lf 828759093023277104) (lf 31337759285257)) (node (lf 65424633258023) (lf 1144019866924638272) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 1008900885806055468) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084153393) (lf 1071957876786708536) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 11074117765) (lf 9372058511608756486326) (lf 1152996279988027400) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 3408255) (lf 972891874627551302) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 7084360455804573614104) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 8855446057362144362542) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828891447050372) (lf 2105569) (lf 8707836058382994440206) (lf 918828891447050372)) (node (lf 95119232770189) (lf 123156241842204) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745223) (lf 954858784151683100) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 130852286586990) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822230218758660702340) (lf 3227943) (lf 1044925280483311652) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 1144021519279570988) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 6641611579735509680158) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429720636300764741676) (lf 747682760361295894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119309428007049) (lf 3375445) (lf 1044931877553094704) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 963886881576763476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 918839888374759488) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419363537) (lf 129752774836294) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 11208302727) (lf 17248886969) (lf 9076770936559321677832) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 92369916723224) (lf 1153055653616320582) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 8265042148516679974936) (lf 12819226783) (lf 12819226783)) (node (lf 6510321753) (lf 9371900851529957670964) (lf 6510321753) (lf 6510321753))) (node (node (lf 96217938911371) (lf 3350935) (lf 7969822183543728963604) (lf 96217938911371)) (node (lf 61026049810471) (lf 864777994168983582) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 954863182198259740) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986864231) (lf 1044920334828765192) (lf 7986864231) (lf 7986864231))) (node (node (lf 118207768879251) (lf 3309873) (lf 8707836070477622345764) (lf 118207768879251)) (node (lf 31339638579237) (lf 954870335466537012) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 8855256897381701435422) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 1062939682415673380) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302559) (lf 3490139) (lf 101159767932984) (lf 1302559)) (node (lf 12416639157) (lf 1144046257687216240) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 1008923975550238806) (lf 14564384969) (lf 14564384969)) (node (lf 1990771) (lf 1153040262265569368) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1138821) (lf 16443547861) (lf 738665110243147784) (lf 1138821)) (node (lf 6510092313) (lf 3244397) (lf 9076861034940148318264) (lf 6510092313)) (node (lf 417835) (lf 6715326495137909162008) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 9371810775139363586092) (lf 1827037) (lf 1827037))) (node (node (lf 92919001325701) (lf 134156258083004) (lf 972854491232124940) (lf 92919001325701)) (node (lf 128104984289417) (lf 89620801110044) (lf 9445831962804215513176) (lf 128104984289417)) (node (lf 614467) (lf 1008893184392282140) (lf 614467) (lf 614467)) (node (lf 843877) (lf 7822338327135587500096) (lf 843877) (lf 843877))) (node (node (lf 114361021612172) (lf 3293455) (lf 9076536757075279380502) (lf 114361021612172)) (node (lf 8781505959783715651726) (lf 107214062026798) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 963886874261880860) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145191) (lf 1098963530625744908) (lf 16175145191) (lf 16175145191))) (node (node (lf 13745439023113) (lf 3522875) (lf 1044926379994955814) (lf 13745439023113)) (node (lf 134702322458773) (lf 954870336271843392) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 8265105202209998159902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946257) (lf 1062946279485440048) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483101701) (lf 17114783987) (lf 7969822176946659196936) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 3162487) (lf 1153035862406725700) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 1080956279747117080) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 8264961095818015064110) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217674763) (lf 70927023743041) (lf 828740401325604878) (lf 42334217674763)) (node (lf 1417261) (lf 105564055535644) (lf 1417261) (lf 1417261)) (node (lf 12027664485213765386246) (lf 864785690750451740) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990891) (lf 8855392028460266979400) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3522847) (lf 792723698934480932) (lf 46731190542357)) (node (lf 132503030849709) (lf 139651064332414) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845521) (lf 918826693564137502) (lf 16040845521) (lf 16040845521)) (node (lf 7315742795) (lf 792714906532446228) (lf 7315742795) (lf 7315742795))) (node (node (lf 5972893705) (lf 3227975) (lf 9076626843361478115376) (lf 5972893705)) (node (lf 93696104730989123407855638) (lf 963880284506996808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 954858789789138990) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111225898279995991999184944) (lf 10402447428) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 1006706695) (lf 16577896633) (lf 1062924286098456584) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 3539327) (lf 1107999865461932102) (lf 10847144912193109418018)) (node (lf 4228309023) (lf 7379517368183718068248) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 7527136372163099492404) (lf 17114603743) (lf 17114603743))) (node (node (lf 1215997189164187654) (lf 17248821441) (lf 9076861011850404134926) (lf 1215997189164187654)) (node (lf 130303739076749) (lf 131948912074780) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874309) (lf 1144009971319816220) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 698140414741495816) (lf 6778560549) (lf 6778560549))) (node (node (lf 17044108140563) (lf 3375405) (lf 972867685371658276) (lf 17044108140563)) (node (lf 16174817457) (lf 900827139535339566) (lf 16174817457) (lf 16174817457)) (node (lf 12396716473473078755400) (lf 7822203200455068467230) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906726061) (lf 936833944711200790) (lf 15906726061) (lf 15906726061))) (node (node (lf 7969822186296669536392) (lf 3539285) (lf 1153018270220599344) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 1144030866671910996) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 1144019869743693888) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507057856721) (lf 140747891277894) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 747680011046158471) (lf 1153056760913526968) (lf 9076861008551869251592) (lf 747680011046158471)) (node (lf 101716168335525) (lf 878297595049787416) (lf 9002983999846767853648) (lf 101716168335525)) (node (lf 8657575999) (lf 8265096191712208519192) (lf 8657575999) (lf 8657575999)) (node (lf 6510288977) (lf 7379562420672666271798) (lf 6510288977) (lf 6510288977))) (node (node (lf 10671480967) (lf 3547567) (lf 81368558632980) (lf 10671480967)) (node (lf 91277957943850287122169894) (lf 900809546275553310) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127557845983368) (lf 900825483422728220) (lf 127557845983368) (lf 127557845983368)) (node (lf 7986798631) (lf 1107970729612066824) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834823) (lf 3506485) (lf 9445705833427346587684) (lf 100615582834823)) (node (lf 31339638464533) (lf 1080971125033140276) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 7896071241543333707806) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 792724804284579878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 105014031999119) (lf 3473761) (lf 1062950674377506872) (lf 105014031999119)) (node (lf 12416639145) (lf 774702701744455704) (lf 12416639145) (lf 12416639145)) (node (lf 119311307448473) (lf 7527055302971760164908) (lf 119311307448473) (lf 119311307448473)) (node (lf 16577880243) (lf 1099005862830047336) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1138823) (lf 16443547829) (lf 8707601867903835865096) (lf 1138823)) (node (lf 303139) (lf 3211631) (lf 114354578571332) (lf 303139)) (node (lf 1548467) (lf 7822131139562495524888) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 8265060173910305767468) (lf 1827027) (lf 1827027))) (node (node (lf 13490135177) (lf 115457138711704186634747966) (lf 8707800028486463782924) (lf 13490135177)) (node (lf 8560081976655523119240) (lf 13087604764) (lf 9445831973799331790956) (lf 8560081976655523119240)) (node (lf 46734412161093) (lf 95668786282524) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 9371864829330008408128) (lf 843811) (lf 843811))) (node (node (lf 1543675923) (lf 3211543) (lf 9445561710542689075222) (lf 1543675923)) (node (lf 35737416622125) (lf 107215269986368) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827885064449117683724) (lf 1008923970718318620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257833) (lf 738675560569667598) (lf 15638257833) (lf 15638257833))) (node (node (lf 3825410071) (lf 3473729) (lf 9445669805729839185958) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 1008911876090232867) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990910679573217428) (lf 9371954882630858309662) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 70926084202545) (lf 1153018272033013808) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 4630618117) (lf 17114783959) (lf 9445561702846107680776) (lf 4630618117)) (node (lf 99517145063557) (lf 3309943) (lf 1098997064119550020) (lf 99517145063557)) (node (lf 12953559221) (lf 7895981166252251250712) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 7896071250339426730030) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887652997285959254020) (lf 17249067249) (lf 972855590743736334) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 109955995164700) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 1008900880973791260) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 8855446073854818779212) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190675) (lf 3178789) (lf 828752495953510436) (lf 99516071190675)) (node (lf 12953460911) (lf 878307491996762156) (lf 12953460911) (lf 12953460911)) (node (lf 130855844003982) (lf 1144006674933071902) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040943787) (lf 936830091722448916) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094462613) (lf 3293515) (lf 972874282441408560) (lf 101715094462613)) (node (lf 105015777091751) (lf 1144024269602144328) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568621101266) (lf 918833291304992820) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 111225898279994892218925104) (lf 129752774836292) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 1543626759) (lf 16577798329) (lf 7969930263337716285448) (lf 1543626759)) (node (lf 100617059377319) (lf 117660831105059) (lf 1071975465952673862) (lf 100617059377319)) (node (lf 8523341855) (lf 7822284261949826400280) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 8855301945472603127860) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745222795) (lf 3162371) (lf 7674593213570546450452) (lf 11745222795)) (node (lf 8707709976289488486540) (lf 139651063988252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 954862082686615580) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 828747552714588168) (lf 16443613413) (lf 16443613413))) (node (node (lf 47830836371463) (lf 3359023) (lf 7969930278730879074340) (lf 47830836371463)) (node (lf 7717953587) (lf 1008901984982138926) (lf 7717953587) (lf 7717953587)) (node (lf 15101206729) (lf 7379508364282998194206) (lf 15101206729) (lf 15101206729)) (node (lf 16175177901) (lf 747687708499165220) (lf 16175177901) (lf 16175177901))) (node (node (lf 237595) (lf 3490135) (lf 8560262124484747264048) (lf 237595)) (node (lf 11511056563710617616408) (lf 1080981571400237142) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12691792317210438565960) (lf 1008916278968844360) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303419314353) (lf 1062963871671484496) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1188989884648439812) (lf 1153055660596461752) (lf 792710504794947596) (lf 1188989884648439812)) (node (lf 97318121824393) (lf 864774695835664408) (lf 9445777915210640457808) (lf 97318121824393)) (node (lf 8657575985) (lf 9371954879332323426328) (lf 8657575985) (lf 8657575985)) (node (lf 123710025179345) (lf 8265006136212335362102) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11879440525) (lf 3260681) (lf 972858889278636052) (lf 11879440525)) (node (lf 91277957943849737030778894) (lf 1008893184392585246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7181279307) (lf 1008911876090232860) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 698140415009931276) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532435) (lf 3473719) (lf 792724798580326438) (lf 118208171532435)) (node (lf 93089501971846011145191444) (lf 878307492667850806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 7527172388865490616350) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735727) (lf 936839992360697894) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999903581552459926) (lf 3162467) (lf 972878680487936056) (lf 999903581552459926)) (node (lf 12953526453) (lf 864774695634042904) (lf 12953526453) (lf 12953526453)) (node (lf 8265118743802991411352) (lf 7527082324569524437036) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1675403390463279156) (lf 1108015261108060268) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1204363) (lf 69826975260727) (lf 792708305771692040) (lf 1204363)) (node (lf 1400995) (lf 3375473) (lf 134148203790404) (lf 1400995)) (node (lf 1564843) (lf 9371657641756916432920) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 9371909854331165917228) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 141304358953199) (lf 9076861010750892507148) (lf 1006739467)) (node (lf 1400875) (lf 95668450738204) (lf 1400875) (lf 1400875)) (node (lf 97926681115943860034904130) (lf 109962437656604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 9371900858127027437632) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3391773) (lf 1044917583901917206) (lf 12013723795)) (node (lf 1369129474381430828) (lf 112163273637964) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306155323533) (lf 1144037459110920220) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 85221681168398) (lf 15638241449) (lf 15638241449))) (node (node (lf 48932092846103) (lf 3178821) (lf 9002983976757023670310) (lf 48932092846103)) (node (lf 31339772796967) (lf 1080969474624847936) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716052) (lf 900814494748966956) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 70926084186193) (lf 936849887965347896) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 9463472261) (lf 16577650871) (lf 1044909887320522760) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 3219847) (lf 1099008059235991620) (lf 6641602578041397330052)) (node (lf 1548469) (lf 7084333434206809341976) (lf 1548469) (lf 1548469)) (node (lf 6510338135) (lf 8265060175009817395246) (lf 6510338135) (lf 6510338135))) (node (node (lf 13758472331) (lf 17249067201) (lf 1044913185855422478) (lf 13758472331)) (node (lf 90673421184014633310388236) (lf 117658683621404) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 819750793317302300) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 8855446079352376918102) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136316053) (lf 3309861) (lf 9445561718239270469668) (lf 117110136316053)) (node (lf 11879686313) (lf 1008900880973979692) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 7527046288075924013086) (lf 1712209) (lf 1712209)) (node (lf 62129722662957) (lf 1044920335634071572) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 119309428007063) (lf 3490125) (lf 1107982273275789360) (lf 119309428007063)) (node (lf 105015642742935) (lf 1008918473160097859) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568621101206) (lf 1080962877890625588) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 132507192107185) (lf 140747891277892) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4764917767) (lf 16443580633) (lf 8560262102494514708488) (lf 4764917767)) (node (lf 127004935774343) (lf 734173610880778264) (lf 1153049056546455622) (lf 127004935774343)) (node (lf 17114341567) (lf 9371810764144247308312) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 8265042163909842763828) (lf 1843297) (lf 1843297))) (node (node (lf 1171591) (lf 3260675) (lf 9445525680646158417940) (lf 1171591)) (node (lf 26941189316623) (lf 878296495940796446) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745161) (lf 1144013269854748700) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 936833943771676680) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517546404981246148614) (lf 3506479) (lf 9002947946860493013028) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 819754099167117364) (lf 12282388627) (lf 12282388627)) (node (lf 1843409) (lf 7084369466302363254814) (lf 1843409) (lf 1843409)) (node (lf 8855504637150434525356) (lf 90170355925028) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269907) (lf 3277145) (lf 9076770958549554233392) (lf 1269907)) (node (lf 1405158271937331224) (lf 1080987068958376032) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 119311441764553) (lf 1080976072030158924) (lf 119311441764553) (lf 119311441764553)) (node (lf 8892402629997261095088) (lf 1044953871208480856) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 10268778631) (lf 17248985325) (lf 828739301948194828) (lf 10268778631)) (node (lf 128104447402121) (lf 954870333587488792) (lf 8781695132953935151192) (lf 128104447402121)) (node (lf 9445602264933595545776) (lf 783713199668314140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345474257) (lf 8265105215404137693238) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 14027202703) (lf 3195149) (lf 9445669795834234535956) (lf 14027202703)) (node (lf 131403519221927) (lf 1080971123556745246) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925323) (lf 963880277192015900) (lf 1925323) (lf 1925323)) (node (lf 1108016365787996326) (lf 828747552983023628) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 6715326495144419672198) (lf 3211577) (lf 7969822193439333613606) (lf 6715326495144419672198)) (node (lf 93091568025198314593222676) (lf 1008906378532118582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 8855337962174994251806) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718439) (lf 1098969578946330662) (lf 17114718439) (lf 17114718439))) (node (node (lf 4362330141) (lf 3342691) (lf 1107986671322316856) (lf 4362330141)) (node (lf 106115288604825) (lf 963853888912588824) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 7084369473998944649260) (lf 761883) (lf 761883)) (node (lf 2007283) (lf 6051198663690790535176) (lf 2007283) (lf 2007283)))))))
set_option maxRecDepth 524288 in
private def p37411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45849e8910b262a44ec10e826904d609e416d913300aa4f8403b88f913d2259ca04886522c550263d084730649501e02a93e1280d4d8e10c819b07424d8c03d5407a7fe01daa00c2df04a14fde1e093f722154fe68ad914d22ae4fe48958055035e5002a02c9b327d20942a01d16322ae1a2c33884751d15500603d93ff91f64ff64c889b526dd4fe68ab914d043a1bdc9fc827d262a09a488583bb0b4a06742de93fb87e230aa9fcc6f7043a455c8a6805500e244ec0d9807b11f623e44c889e9136a259c9f8916127f2442c1e0826904d609e416d913308e20c940888791060e45729fcd14d22ae12349fbc5a5095d4fd615b9072a7e7011499753f1891a1bb42d184b2a7df0bfc97e53ed88d619740fb53eb8fd220b2505ca0b12994ef610c81970742056c9de8252a7d327a44a553e593664f9438148d991b2267a357c6af0f0d4f9e036912b229a1bc40329013099201340d79378a7c74f8c38453e593d228229f1d34914014f860189142a7bf0b8412845bf89161b2c2c084a48b7b16f430b85bea7bb178c9edc5710b754f662c184a482bf057c0018078941726445058704a7af1b0c8a153bb891a12cc0ae93bb13614f560ce93d38b4a31929e8c6ed0b5a12ca9e7d3a900aa28249e6c079279727a447c43cb837a019404e43c9879210741e553c980ae07a40ae4039842e00e29e3c0e303054f1610c82df04a2032c9e1c947278328cc48553bf802200340bf53bd92924eee50d89188737157c99c43978736105c1cb53b98ca616da9dbc16d0cae16ea9dac55d2767193434448298d3620a44fc8a3f14614ec632c877511414bb623492ec830f183c23288a48307061c00c8182a61f20e498753af8436011c11f53ad89f614d29d5c11b0281254e5128952a7531b8c38453a785420bca9d2c7330f0d03a60748026a747118c233826aa74311841e1539f8d6e009a9cec11b03014e6e46a868a8f1749b4934878b24d54ade1798879256d4e464c88a0a92a34e444a853998e122364500422b842e00d415c822aa72f046c0a3539587f60e4a9c9c6530c454e465208a46a71f08749c6c6fd04d54e2e30786130a654e2620084848d1b106420f833d09051a2e346860f0d15263e5278413133a263a9c3c3af270b29244baca3b12e907e623381f8a707100423e53818ae61fc29bfca3f14514df610f82a5004d4dee44f8786a6f312c49a6807aa6ef01549a753758746094a9b9c45b08f94dc647888d991b226ac258536f8de212c624684b0a6db123403084b2a6d724f49b4ca1b14554d9e1ac8428a6cb087437d86baa6c7094c9b0d2b911e14d7e03b893992724d7651f88f2a6b728144b2ca3312c94d66383935784a24d5695c8a00a6a728f44b05351a69227029a7c48d096201dc9a6c9ab147a23c24e5ca3b13951fb635d87ed0c454d2e22384788947122c2515349947a26aa9a3c6150c4214929a2c21704554d0e6778c8704062fe29a0c06b0a694cfe24586c3099e128a99ec1e317f94cee27d8524a6731934342403986de1b1401c822ca66f1b0c2698708a66b0f74999c943147a25f2998c81911154cbe08d8142a65b197423588a6a57b118c95e532b88be20bc994c8bf11494c8e40a88050d7507de0ee81f69187117c32788c3114a1be421d8635111a1ccc0a5451d8c9e4c8a28bc5170bf61472993c6270b9e19d2992c6391016223a991c8c32643117c453531f8c76223246ec4ff0cb21dec453841f0e71052e445888d0fd61b5c35d4145828a00440a544878436010c36d8389050a0912242c487082a121246dc00b11ba236a98ec82f114a185c3f8531ba55227aa96bc32b25ad4c6623488a8a62f1b541398728a62b08741dc827d04d14c4e3ca86df0e154c46362822aa61f1194451530d8dee09a297ec21d0dee09e41334007800e000497e530b86c210a2984c35907894c1e4a0897e93bf10fc220824691c328f450045d991c2277c2ec530594362602516c6370c45285651e8a1491cb239451653039e4e188a980c94114054bfe4f489a6928328fc49c48e791ce250217dc0270153078405442f985f60be421452fd8d861c2496d84a4a5e3007c0c44929a5e224a297dc26b0df61bf445452f98dfa09a297bc21d04d54bd608d817ea5e703cc18752f1948a27aa09ec139027a009a977c23305a107e632d81dd01e607e2976c6590f0a229a975c9a3120328cc48052e98876120a94fc5f5253d283e5198a0ea5cf28fc4d049d1948a27424ebca4112a127564f989d691d323a44ea52e593ae27cc4bc52e3934e27a449f52e18c7614aa96fc43925a14b764d08a3f13b94b6e4d08a3f14054b6622584551c61290e3d98a239486291450f48eb91d6288a96bc43908f94b561fa92a4a5a7087c1108428a5a30a8c16b52cf88821d7444752c3888a4b0a48fca41123d4b36118843d05a125ae520896aa597124c24a8622a59315bc2d952c786b24b16151843d08514b0e1aa83aea5830fb40e852bf827e074a95ec1dd02d607da95dc937257328f44a1499b949e11e4477c8ef133527de46c89f70d354ade44d92b594962576512895c92af29144ab52b38236009a958c1dd03f14abe2b88598a55b291449452ab949a24b64f9892ca553291452152a787e64a9621b847ca54710f416952a1948629144c948ed91da249294fc09b03a54a7639c84270c45) (ReplayFast.packedGroup 6 0x1bc4030821905c205822edc943147a25f4a0a43a58386065e020809c82c31cb4128815b8ece25344c88a1c801300240ad411d948a26142094003823a01348ac914d000605840328067221644ac378886b10ae21848ab916122be16949f887e90752500a0c8c199277505868ac811d00064534809886b10ce215c8ab916322c250442d189ab147a276ca10415f84325002001d14d091a013489d800300ca019c031910b225642941d086f102c206448ab819f02bd0646895913b22160e842738855032d0586033912b0de244ec032910b0742018c852848d009a062c0438e5d22ae057e2d284b31362286c48c81e902c1000e89d914d009a404c1d29157000644ac0af910b27ce455a0afc5a5189d000e89d9013229a0e94026806d00d6442c852914d22ae169480981b302be4584428916313c2000c9e48671123606442ed49e18b4a06cc03a88fb13222784a0f43a5a27601341d2806d22564f840d693fe874b44ec246804d2216215442f916122be1bb42d683a527a21fa4a014c658da21ccc3dc875e98c71a3c25844af891a12ba627c48d1ec13126869913b22be0e5c1b985851b71057e1d2815e946f0e84a0548e580c24ff4a05459f8dde4c543f4882d280e2532135c83f079106ae0da809c832f0f240cb8c4e823b09ac8099159229a0474148886b10ae21848ab916122be168c3f481ab22165024895806127e226b451f8a2922861b2c2c087f483571bb4246805f27a226cc4f48a37105a0e741d4912b043a4c3208ed14d227604740d587270e2a139c8ab88e5225606c48a191571cbe44ec9e9915722762144425916322be160434584750ce2177462d89dd090a28fc08089a120e600dc2df459b8b3618442cf48e5a27606c410e8269078245842d186ed073a1234a1141aba29a047472f913b11ca455c631912b18ca027402090d30356312442593d3a7a64582632d13b1cbe23948ab828f18ca458442881b1226644ec8b18473090a314a632c06127d1318e8ab914d043a09fc37b8269013a0f0402091612286434c2d185830356318c63285710b2e183c2db48e5891a215442f916122be1fa4472809d04fe44ac030931527fb4ff44a648e5805201048a190d30d960dcc2c284a511ca1fea72fd13b031606f40da9157287e44ac9e99161012e397a9e9c6f100c2168c1d193d327e1397e86991572276214442591630d16457c1cb867106e6397aa1fc1bd22ae062c246821d04fe1bdc134839d0782458437685a3284712b49e9c9b3135627a451e8a3713b620b4a0f87e92845047689d914d091a442c02f811d09ce455c2d293d322563d8637883a11ec14f4e9e9914d2216047427391570b4a44ec0cf87150e4e0874134943b1855508e8af885b22c54f4e04b811c832326444f0411da29a442c02f913b023a062c0cf819122ae434c42a804122c2027413f942522550476885913b229a047489583a12846313c1e48855107e4f4c8ab5423a2760e84378805f091a39748ab85a51ec3508c259411da216453410e827f0dee09a408e809d0082312442f915728764f4a624d0d32276457c1cb83731891047637b827f043a09a4885914d1cba50ec8858e5d22ae16945d786f704fe0874134826708c244ec04481cd1ec20bf406b9133004e11c408e8e89078e50f642884849ec3442c7b090a503e607a46bd543b907e16f272ed13b10aa217c2f581c322c2457c1cb90d30b5a0dcc72e4135806e045c2c181e302694eee02d848d0b4a07a425993bb135e0024519890b019550e606793c1135d50de30e86190b6d50d689d913308e2314c9538bf92756078c86953fb934228fc03093faa6a74d4c4a1543383d234b248aca3d122950c630e85b6a80726cca01882ca7d34fc49f49314a7ff4ffc03c542f89f614e2a16c86510aa217c8b1916122be224c3f4882aa62b086498a542b8e5a1d1217ec2fd25f950a62bc85baa84f1aac3568026a84b12341d493d12847502c9f4d3e91365503e37484b084d7503c1355421835e507e33885daa83b18d41cd540fa81e4532a0dc6cb2285506602a84b0a82f20bc35d541180aa4fc2a07c68f2821057e0ce86ed02bd501e4c88a3893f328fc4fc869aa80727a451b49a7843a09a2472c8e5134d4fe69fc86ba82bf015424685a5096626ac4d88a3d143623c448c815ea7f726b49b753f7803e031a9bac21900a64c56377937480fb1ccc3af407b80f6000403e515b877609a2135d14d04d6501c895426ba29a456c8ac821d0dee09ac89d886b262a09f442b9157221609a48b085bd033a16b49fd426b8dee08748a680550da2503c8ab81b300f623ec47c899113d226d44b393f122c22144425916327ee09a413582790e461c9c16d913308e60c7c19282af0f2e4574399875f0c76222c21d9402a81f45349f08855281d4fde9f89161091a4fdaa0ac47107bd504e3789376a7f313fc39c535da6ba26829fac0310b7d456e8ad9159229a4fd49fc5411a7c24ddaa07d161281b1bb49bb540b84321bc412954098dee4c529fac05527c201dc47c89e912ce23ec4c88a39136a23cc51f8a29091a501c89586f710aa458437693d122164c5489d9409073a219442f916322be1fa441587f50fee224c2bd836506e6457486993ef023606e4899814708e61e8402293f5064d5026a03912b0dee01549f0807711f626444da848d10aa)) (q (ReplayFast.packedGroup 6 0x942127c219049d225e43c8896913b21e444e489990f2226244ac879112912d624684b4913721e444d499d89a64f9a4bdc99d12f524be4ce892e924f2674493498993e626224e6c9f313e126fe4f989cc932327cc4df49839322260a47dc99111f513e64f484f891c727a447149b393d226ca487c9e9121d24164f48904937b28944de496d947625b24c3ca41130d237e52088de8233290408c49bb948226ea306ca450c1925c65228970938b286c51a4935943624d24dbca33138924ce519893291ff28fc47f48d7947a235a34dc9ff0d35262e4fe869a8c1b278c306498993ce18324c3c9e50c1913e64db84f88827262420949119316104a46fc9870825046648881188017237c00548d791ae002a471c8e30015312602d940e93f70184a0549df89925042115c6c904552686030936e9303116c96b485d8436277a256c6f7262d04860ef8120855b087c1564267843a099a132c21d04c9091e10d8246848b086c122424184360902121c21b0485098e10e826286c708841b1423f843608fa0fac1dd03e907ee0ee81fa83e707740f943c180da0f02252c65913f50efe036940885fb01ac17e41838c764b3a003c423083e0f12001c003077e001c38085e709d1001e0038c4f077e4d548ab84b72792453462480612256016c852910b00ca03ec071939d0306434c1dc913b03462172003c003229a1b8c9ab83bf096e3124030912b2216313c13d913b0e12281c50d89812286001c2bd82772266024c9e4806508e21294869811b028e06141b2839d07b112968a68c4900c244ac6278277226609ec89d847100061b8c9aa915726ae0efc25b910b0e12281c50d89812286001c25693c9043a016c85280650b0a12940d1915f22c20f7c412839d0306196c07981ef25f6268462f5355877e000c38085c309d10efe1df85a1229a000c9ab9355095b1b8c24693e3095941ce2b885b6877f4f248a68c4900b64294627910b00ca0efc04e80e3002206021dfd10b229a3124030912b2792313c032805b214a4f1c1dc913b077e03ec04580f501c641cc9ce90d303464eeca1a53fd82c6009a9e4cc4f0006453488581b521a606f49e4915685b3202c43942d585aa106416c52dd8c2614e2885d10b1892017c8a645dd8b7e4b742ee498d8c1a104c4c689e6a71b134c9c653e9813e033a9f3c03b27194f86072810e91c3183c309853484a71b8c12988e127514b1e23092c6924b2494209898d93e626329efc2af016d26ae033827b145125360f48c06928726444a64253843212344a189ab04a612cc1ce85a103094f5e13d84e90139242e4d78a33121603329abd3d700054c4e10c931305c24d5a9ecc1e301714f4e27d8528a6b30864170879526b14f2626386e3228600ec99b92db27193126001914d26aa31229ddc003229a4d5625e9142a5f34d543844c49a2864eec8a6485da28644ec8998471184e30942f6848510ba31221e0c21d07824be29ddc00327471b0c3719398a2b708749d181f29343217424244a58076000c36186e3091a1c245018a3f134212942c2884d22bd404e32d84fb0a6509a610e826904ce0ecc17c4a29843a28a2627d0130006313c8ad539193da272652089c8a71b122c36193d89cbb123472e531989161292986c21904a5456e8a6915b136627a4504930ca2b7404c02a915aa61b000c9eb93a8a2c70864a0782eb28094576036821d07824e328adc00322b31b8c2584f61932223ec03d4e5f805a06a403c40eb81d6009a72ec5a5096536e610c93de989f135c8a14a2f8dca057a515c6c30dbe1e543834a298dfa456a47cca0913d223e403b4a27a5b64ea250ec8fb27221c1a506d39111f527ee3c2931893c31e7438341978382065a4bed36100e524364a6869b132227fa2cfc28f0fae1ca21edc28f07b50ea6029859e84ab11cc1ef4003a2b245342468255009a2434809806500ce442c89586f1000644ec435885710c2455c8b0915f0b4a0ea44be43db8f8a1ca2001d14d00060f6c12a890d2026019c895806522160e848a686f1009a12348ac885510be45848af85ad12fb1fa441689e11469243650e914c8feb069c1b98a188a7728fc5064255a29a000c8ac825510d60f6a12ad14d000609541edd1570976450a12ad13b229a000c25b915910aa217c8b0915f0dda1fa450e901307b644cc14783a521a60dcc8a1890d144e28f451782550dee1bcc895915d074650b212ac85f22be0dcc8a6885522c21bb4246853b225601841d1821910aa458442f915f0fd21b2c4868a2b144e286c51e89fb129228bc34d8255285a20ac39582db22ba22443e287868a770bf49f785378a6e186429d43dba2b2217c8af886522c621548b084730fea44ac37b83da8feb11cc3f486ed00c20e8c98a8945129a250c51f8991147a28a451c897d105a0f641ef85ad06ca0dcc0c5910b21a6046c020941b028e15ec3fa43dba2b221548b0885f22be1fa400184b7043a09fc1338269074a0e74869837307b6450c486c6cb0b0a1fea1edd15910be457c00184b704fe0e94869837305b621548b087e90dda28ac5138a29143628f451f890d145e25fca16882d07b645742d085ad0956062c183910b013a429400880d303ce060250ec003097e450a50cc3a3266a4c524f0ca1b136212d2483ca3d120d26165198a1892370adc3638511285524669a9832282c3) (ReplayFast.packedGroup 6 0x264a218c32833f084c8949241007a1b3c05c91e3033e49ec07e8103219e427c02b809f03d20acc9a293bd126d067e1099129250e483c0cf92410172478c2668931012e0254238866f1b8a456c6eb4931a4824a1c2668213225202e41eb80f5219e07a433793cf01324dba1ebc53f2482088c8f1909f05aa149c159850d1869084e92092870172478c0329435288a427c07a8103219e49ec266866f27ae483c23881b1260224c44bf821303ce4e5c88281b507ad4e5e01e86cf27760dbc4d488e704590f5e9d592f506ca0e741eb5301807a1b3c973894127764c6411691050af60d949809396a7af06ec920928724f613340329447234a0efc9eb54478172478c8a69262a88b02e48f19435007a1b3c94382b3268a24fc97f944327764c64882857b036a4cbaa21d43f250d50d611192870172478c020803f01160224882909f05aa0acc0d28c20a8671b3c92053bb8b064c62980c1b50376483c1b79104a5fb1b0c9204b19a60a0f82166c2cd047d26d625d924093630b6c12849af8a6249ea485c6cf268a4b8c98c452d8dee1b5417dc9a704ce09149638242842b263c44b40b9820e49ec05c92410972498a05cc0b9234a4eec949806701f6433c931805b189226b44d792e72782040484f809f020e49ec06782db25fa26d2066c7d90e5102e607d90cf017214b4083927b0202427c17d9287019a44140d281e30cde00cc931809f00b226844d689af259e23fc9e089330f1202dc0678215055e0b6c23683508bb317644d8452d81720334882828f05160a04948920f22e21b9401c930128690bee05c82fb09c6139c920926324f64a444d0852d1359239690788e522510bee05c8107020249ec84f82fb241e0a2c92085270a1a374217dc0cd220a040484f81e30172068c17d809517f10bee06691050346040405c80fb219e2c6c6138b1900fe02240de82fb286644a205cd4450172510c94340b98a9a4a444329299019a441407d90cf0202427c339886b241e068c23a80b90a1a4902066c0cd24c515362679240819b1534943804101f6433c02d8107020249ec84f94471216469413b93bb019a3124949490b8a9a4a1c083927b288e03ec8678101213e016c020890b019a2682a23c4b92481033604f89ad135e4b9c9e080cd03d244a41e584e7136b49048b19290921703ec867810724f6016c2a6928703860a3c145828101024a44907917109861b1447291290236094a2a6c0fb219e242c894926300b60194083810124f6427c33784c1013e26d48d293bb252631244d793c1136e033c2a682db0f264bf494849b5813e130402d811b036a019437889a1135e26d49e08943019a079c0bf839d2619242e4859445820e49ea485c0fb219e07a4080909f013e242c9315443899a4902485c0570982169448584aea883160c9fdd3fb263150fe25d9262a87312f49205435850245c43628708a85b427c96d87a901f6478a296d2e722c6040484f45278a4e184c29654258de20184170913aa8471b0c5139162a8434cec27d941f8c1e14ca887c3070df64bda51fc307147d443688685a5221d4b6e96d91629cbb017c72e541b8ffe1aea631c3e908f9270e4a989109383152c4e189c125ce4d24631541180b63124171943881a70aac35d40d181a60014068540f8c36188429a540ba2c614349ce5405a80a4c42975c6c7013e00dc15b80bb25d6128a8abc2df00b2027c01b850d019e242497384a30d1e455aa04c6730a994e769ce854a876b0ed40c2438b87161652a03c45b09014f96258879327c950165009403a6922682a00c65d25614f9e2388c68a7c71b043845163806e458a9eac6cb26314dbe633936f18254f466138dd502a234b29e7cc0726de30b29e4c09f22af0b7c8ab53c783e6118c2338262a78b1de4133510f8b5a45b2886d10d0b46443a9e1c46303e523961d088e4a77b241c06653bb84ee019c89545498a924e764db89a28e1b09fc39442fb83ea185c17d470b8e1a1a3c385536f8ca207d2381ca010e050bee0f981f5083a107c30c812105f54d6627e80a8a6af3d7c31153558cb607d29a8c50d0945318e63184a2a5b74b6c988533fa6221b0c01d8a0325ce4c62967d2cf134128be02c8a2ea62f1b9412853118d861c1a97dc05b0cde4b5e37187a909624b3e9a8854ca587016416f82512786034a8b1c50d267d458643b87eb10e944ee89d89a0a2bf1c7c42a885f0fe21aea885c6170c3a14d2634d10b18d1456e46a8484926b194495840b9813e078c01980b9042a24d44815157819e4f0c128514d80b6450e4d086f105be44ee4da894304a144ce3378dd6a2570bfc51fc6fb04cd28f651e8a3f229d442e62990d391a61212852c65b08d64ac2627cc5b183607fc6004a459806083462e4a4183020614231865b256128fe25c9144947b1334260914084d309d41344a3b8dca4ef251bc059278928d626593ce94671b949ac49e18d7e2782512c1dd22b5286e37491629433014c50c4135834a04d24ffc4c927a927f610e92fa93e7013c51743db8de60f6a1d4c3a307511fd602987f492371e4448d49f180a6057a4f4c0612849279e24693d093cb018451b48c3842e4c4228ec8c30a3908a610b8228845f085c117422d842e08b20f2c1d703c9127e245849e8943122c25044a78916129a4f1c3cf258507b60ec81ec8967123425942518432))) (q (q (ReplayFast.packedGroup 6 0x12e48ab4cff8a9a44a484f8191122a483c0e380b923c6065c04e91050086045c8b882170566235c47e80ba87af064448a920f038e153489480b900c6065c04e9105008606341eb91709383064405c91e3096e139c931929100be1ea44e0454da13e064405c91e32482153425b84e309ce49ec948850d22c61ea49ce454da13e06442a69241006e019448a920f0172478c0cb83cb220a010c8b882d505661b3c9c9893b120233fc93d80fd219e36d604f81e3016d33fe29f850d0a4e36822a6c915241e02e48f18285052209ec8b89291234a1b143729393126e250495c8a03145e433c07e927b0f5215343834c4180b24f22619d4032349281e26780b923c61ea496d909f262228049a48c40922b24548d28a070de2498a503ca07252233fc8b886d5186533fe6da8cff140e4a4405c91e3260249ec9b7894512824e4c081909ea72700d41599344a6df02e48f18915234a498c030815f01fa433a980c1910172478c3d58865253136d635e8c33286645c2619ca07252202e48f18915234a064402182891b6a09148948365074230cc4a48865260133fe50392910172478c48a91a5032233fc89483a1186625144a48941260a4dbc8b8804305121b54122886506ca44cc94c536fa482281c9488191007a08b41b8885f252933fe50392910172478c48a91a5032206f4931806119fe433c0af8945128249046da917126b600f4882822d0082046c1b28371028e164c94a535b80760dbc1164db589ce010c14483ca99ff281c94892632482064427380f501fa427c293927b0a1a12e46e887231d5930ce02e83a12619281e9319241122a469403086e50d8612f49cc491598664a4448a926324821b0c67f491598664a4450381911b6a09c48b8891506e20dbc94a91050082070c2c99241028e046c8949263097a017c9d1491598664a446da8271122936d66199291140e019c0c883a5220a4d6c6da943924c54d6e1b9836f252a45c4021933d8db6091248ad241122a45c2619c067032202e48f18ff709ce09fc61986f7074a45c442f89a7220a4904367803d252a0e741ba822d10ca24f4980d299260a44ce23983d8940f06448998a0725f7217c9484a07a4820d9403386c3122a45c4021827124c612f49d48a07260a4bec67f809ca5f702e48f1818b259f11c41f049158d862454931513386ca0f3494a913322e20e5c366926300ce45c4967827f2522490448ac03d097a245411652cf83220e94273926319fe4a42899d29506ca019c05c91e31fee010c1388c3325221b0493186e319fe02740c5847107c24c1450394390e1133fe3718191096e138c9d4927b24822804a119349213e310607a90cf00b612c2385c32326b61c2a4dac0c50a4d121e09f92ae833f059c0904191833e45c494380b923c6498c2438191055e26d494886e3098e33fc620809504e20a148d2920f2266433c07e927b0f5206c49f3513380c202e48f1815f05be251c4b28471063d33fe9439263136a4a4426380b923c603d408190cf25f649ea620c191033e45c4021909f19fe091421e8c4099ff4a1c93189b52522131c3718487033e45c402186db24824a5443980370b7e267c9a48e5d18d244a2620c19101724b4416b928724c626d494884c70dc6121c0cf91710086478c67f91a51882433c07e927b285a490267fc41f0846019c131809d04ce0f941e386ab02ca4df2620c2df1b5926d69319287136a067c8b881910512010c36a8245087a121c05c91e31882433c03180f5013a0b5c20f92d519fe483c2388dc499ff427c2439263033e45c494383870376441489485bd03c6169467f4c419fee067c8b88c33234a064414480430daa091421e84870172478c16f8c4124f6040c9688dac98d301940dd809c98833fdc0cf91711866469414486d5090e498c94380b923c619bc96787890f321ca4379929298670a2402180670a59289e36a82428323121c931819f22e2010c94380b923c6064404a82850512483c94881b108e2131c6198c5318d221cc18c86db1882091c22d92a68323121c931819f22e2010c11f82430daa1b6c0c8809d07fa21ca0c8c19f22e21b5494886e3250e490425d80b923c6019c0328063234a44a486782df0321121e931819f22e2010c94384b70132025c920930124f603f408184e5219e427c9488037013e1b0c24382430db64a5451385be890f1b8c920909f006e067c8b88043250e0abc24382450db64a542df899f13464d244808e5d016e44a40f193ab2209121e84f9241033e45c494380b9087a0b5c20f933d090e0e1c94a91050b361614899533da3c6483c23e81b108e23092980d2632482025c04c8083096e067c8b88043250e02e48f18ff70a7e13a429686d5234a0914980920f229a433c07a909f0a4e06c42868c28a603490425b819f22e24a1c2438387252a4414365803b288144ce0d2933c926325045018706922b250450193a88d27282438546858ae24e4a109c09f056600d402b8217022e078c05b88fd120a235c49f86932689002602b8907122a0024065419fa4824a1ca1f9241250e067c88285830426025404b803d0172478c48582b3213e040c93d86852265067e10981c1033d1a169209287220a160c6e986330b2e185c3424213842644a4943930124f606644985301842644a49208223250e02e48f18103213e0b5415981991842) (ReplayFast.packedGroup 6 0xab494886a106de441408d806d017241bc017804f275e23cc4a0939d252a23dc98281c510b64a6412a839d25ee4bd40c283050cae4ac2093c0b920de09a48f181c5055a4a440c890cf05f21bec0278ff704e649042458031275e23cc47b88ff260a1cdc0368915134e011c024839d213e441404f81a7185e29941ef83dd11b60c7409380b68e6f0ab4948819104e612b405c906f04d2478c0e29129033630bc25784e110ca49ec3d59298895f498c89492870b7a169461541c5a482062c1569291032202e483790cf009e0be401884af252a1b2c39b920f26f245c403988f325ce25041168375220a071494384d50b7d4de613e86fb0daa0fc41fe89a713ff00341224737817241bc01893af11e64b9c4a0939d22e212b425b85bf0bea4a1a257c4af03160ab49488191219e09a48f18861241e4de413991710d4202e48378031219e013c13491e30316064415692910e6e01d447992e7095e25049bc827322e21b3c251850310c2483c9c9909f268a0abc1b7910513fe011400b80c6a6f302e417c88610df61b4c39485f503a14bee139824493ff0ab49488ff713fe1b3ca1649ff86ca02e48378031219e013c0c582ad25221cdc03a88f312824b9c7fb9319094615ec28189ff250e4eec88280450a5a45c49a282af140f4fdc0a449ff855a4bea39bc0b920de135442f92868d2702e483780310af6164c5039318895f062c1569291017241bc867826923c60be437d804f00da0efc9078693134e4bdc13982db22e200bc03988f311ea4b9c4b286a106ca0dbc88281b902364a1c238831f044e0acc84f924109aa4c642bd84ae8d4302e4837802f009e01cc4798941273a4a5447b930510b64a6423983e08d270e7405c906f04d2478c15692910316433c0279241006201cc47b9305077e483c0c59414895f01140a4400983d2002223dc06d0772269a1dbc4ef13fd0e0602486db071e0912156d26324821b8c05c906f099650ca0c8c0b920de433c027819107020ab21d9c6c527250e063c480b920de490426b803106030c0403b42ad8e464a420c8c789219e09a48f182f903224a443e187c124f64a64156920f017241bc0279263017241bc26293e7070201da156c0b920de013c23982ad00da498c89484c5033601ec1c0c8f5136e5022156c0b920de0be437d8ff704ce0b6c192896727964ebc014802f27f5064617c86fb03220ab49e24301a7961a4a156c0b920de013c03692632252132c371819b26f1064605c906f0f120be437d804f1fee483c1568265134e0c141809263003200341639171032210a41c083630d420912156d20f0f120be43bc82ac870b25941914191817241bc02782c722e206441c2909e858f1b8c26582c6855b0ecc1db82f90df602e4837804f04ce005c006926309961b8c1569171058f00bc362943e855b3fdc1568385213e064416343858dc602e483784cb272d0ab611f8243070a1a7c156842887af1cdc156426985f2433ca1c929127de01b4931912907ae09a447988f112824d2423d9263017241bc867804f095e1694943886509c2217c470888688f70be437d82ff04f209943e280b920de12b439491710d7a1a7c369802f268a08b43c39295055e1964232837106a211ec4525439a19e02e48379447287209a605c906f009e510c84f826922e200bc03b426985f20bfc37d80b920de3fdc136804704ce09a4036920f225249040cd803100f1511e05c906f219e013c93188f1269202e483784cb22b1511636286df0f2a24c49c954438056013c03b544180aa498a3c9c02b0dbe1e4ca1fca1d00ed50e626b9240a86b28249e5807a88f711ec90753e58172068483742c7858e10a2949c6df27c90be605c906f24c60be4920929324c61ba405c906f286700c49bb542da2e2011c29654238d9a4e4a9fdd1710a5b09cc2964db98dd636e29f3c0b920de00a4017802d22e244149ebc2870daa0e1c12253cf806249029cec37127394ebe05c906f00ee4eae17c9262a7531b3c251534f81724d3c837539d8d9a08b29a8c6cf26a14e66374939780564dda9b7c359078d4c06365858527f54bf698383dca5f302e40d6906ea58716fc92051578dd24dda67fc86b140f1354943491580da14b22a6c0b920de066c0c7920f070e44121ebc0b920de0be625f9240859b013c16642c981720654837426983220b2412193af0d3a1a7c1c0826905f2005c13282ad076e10a2166cc49269a01d20c8c385059902e693183d7007e064448a920f038e02e437186f12522469427382910797019c04e40b987ae00fc0c88915241e071c05c91e30a9a4a44273829101ea02741e590cf00ce44a40f492c323491536a1c80b923c64bf42a68067234a018c86792f9145d15361eb803f0322245490781c70172478c2a6809d04f6040c07a91a524f6433c4d7c4c3229915360c884e324f6281c92043d787ae2454907827b234a02e48f1854d2252017414892910dca0a148b8909f006a0acc46189372572057c867825105c24a4c4a08a0325fa498c4d789c18f52130c38343d78a9a44a484f80b923c60f5c93d80fd219e027c0f489c100ce498c8d286f1146d27061eb927b0322245490781c709c603f4867854d2252427c05c91e3032e02748828043042645c21ebc0b923c6427c2a691292482122c01b850d13820f5c867809f00ae33fc0339263234a)) (q (ReplayFast.packedGroup 6 0x232e4eb891f0876233c4658c87016a18c40f2945b07fe304c096812f1aae4cc46bc43ff87fe34b2a2dc48509020c5422d945b0581518627d852291971cec3a0888d119635faa2fc5610ef2039429c545d880a1c8c14e54558ee214da1cdc39b28aa35f21cdc6350735516e1508d4a8737516c2f9839aa8b711b49a15457918e273e406888a8aeb15d423689cf26855126280944891c709849d0475391c6262a3a5c7530e961aea9a7c44b1131273e9a79457139e35f2a2cc8d12769515e2ba934f28ab08346434575a69e35a464385751afa082c609935d86864a1e20193fe98c711646314575a69e4d746c08c871ad210e446785750c6a4a1c6bf888d1a964bf43b1875d1aee18c4467863511161fcc43c81d7101a4c042f2880b1aae35846bd8d79086619142b7882502662274523891f1392261c0f285070b1d514e0728308a6bb4d3c6b4845f08720d0c9ae545191a64de2a25c0c12895513e151832d01ca1e14234830ea89b1d8c44d544b817a009aa24c0d90151511e19f823105254e360a481d2a69f4e349a7938d139e4d0aa20c441118e18d44455439875e50ce9c28898a83b4d3c4e7c5f3283915d631a9432824315d4090492783ca249c4e7543391964eaaa16c8cb0ada1a2a9a7d34f19de081c6805415875607a41765409919e4f9a9c6d38d06864ffe4648484a7f708c41c9538d88064e32943c43906564a1a9fbc5710b714fbe46993e7880612129d9c55f27654f9646a85f327af18d49d753d58ec6290a9d7c64d0d0d4e361a1938d275e4f3e633820117f14ebe9c693aea78b19342af86350d114ebe46a84850802309a4bbc95d12ed4eae3ab888ca71b062c0fe8205268634041a188d5090a100464f537987ee12129aec8bf0905290e521889aa6874d0c9ae820903fe304a9aecc5303fa35a29a7c20103fe3a2a94ac879104a0d5494a530188b24c029a6c45908764c061f58480a5fb115422b8d4aa5f310ec94851e388ce478a961c42305a54ace20f82d2a54b02ac0f25299a24e2272894c9891499192e05a91288bcb192c2f28686a52b263c44e5291866e4a1e22d8482a4f7209444c526386aa0472894c497248244a428b5241886218b405a920f826607928f1c0e1126946961ff917186921212894c9bd1245449e4ea8a4ca20b1b6c12050cfa18a07a4893509f83c643c2837c45907c64a927fbc2570611397e36a824099ff11641f4848098674d342594c2f8d9e4e4a615c6d5122b010c12148e5a73a0dc497e4253834e4d6c49c807a824f01a495940b9817241bc9e7825305f2049c93180b920de14c493d84c5122a01da129c2f9024e498c05c906f0a6249ec262891511ca094c47988f125ce25049a489a109624694347827904e609f48f19171241e4e4c0179345045a427c157836f01464414022924114cb128c28180c6947f1bc4128494da6be4e4a48ac0b9288241ba472c0b920de510493180b920de4f3c05c906f2522132c371934e8e6f0abc18f46a180d6443a2a6c6c5005e23cc47889412572230c116931708620a842a64693805e4d7c1d9454d8dca014c98b930d06aa1134182c2f312ba2442129d26304a645c417c8127032246943788305017241bc017937684a70be405c906f04a612dc93184cb098a4a4493d86f30daa12be3e1872884a7094c93142c9805a397c9ae938c84a712bc05c906f05924414016825325220be40938191234a49044309301252912be05c906f0592441401682f9024e06448d28053241e069c9ff43818b0a4f52164c25325220be405c906f024e06448d2805300924f5c90782c911e24be49e7807885930be409381911865094e12982f9024e06448d280b920de014c39b80b920de0e0494a86c10d25094e05c906f04a606b49074253817241bc129838703424412129c18b059244a412993e52209094e25780b920de0be40938191234a014c024811b048a1af412944af817241bc093806922520654093806924c602e483784af2522132c2a682f90322469435080b920de132c02983870e6f441401693fe8d4302e48379263095e4a4400682450d7a1a4e92080311469153617c8127032223948d244af85f2049c0c891a524c601a4894800d0daa09141b2854d095e483c4f283a1266912be00686d5024e01a489482450a9a049c034886b07fa12ba0c8c06b147d049e8678305017241bc0279241006201dc4789349024e06448d2430581724eac83742e98d8a00bc372804f11e623c44a092b9118608b44f99317261a0d5421882e505d20ab608e894f058109a601684d52775071616f831e832326849314127817241bc867804f03220ab49488127241e4f9c1df886122524a540e29105031e09a48b884ad096e21ac03a928711e64b9c96142698d9a0dd40398939045907161569291024e483c12a9171038a490212ac04927ad07161569291024e483c9f380b920de433c02781c5127e4f2c67f8076838b0ab49488127241e218494a86cd077e44a49f380b920de4d140ca82ad2522049c907827d038a064413491e305f230bc18c8c23060a0ab49488127241e0efc894827d038a433c0f9894c824f07141569291017241bc867826923c6013c0939171005e4ebc47992e712824e7494a82552252066c350924106ca0dbc36791050d26051212ac0b920de06b40939171219e0be437d826923c6) (q (ReplayFast.packedGroup 6 0x2cc2a5ac4210836109c16b94a529660c2425886210c2a52d415b8b310a5652de59d85111ee60b7c78f54b59df63bcc77c82df056a2cc2a57c1df03c252baa59c4b10836109c16b86210c2a14c4294853129660adca5a54b38a623c143d194b31df20ad4a5ad4ad167552ce78185311e0a077c0f0821b004e3c04a5684b9163e2f0c5d594b181321c9427654af8486086c35180269677077c0f08b3b167a009aa56d4ad0a1e142c78054ad9e0a14447d844b18836109c16b94a503be078425880271f6e106c21382d71ef6086c7b38f0b0566188430a8c2f0a5624dc59d92b90a1a3f5c7e386f100c252b2258c41b084e0b5ca528f7b1e16188430a852b1f6e3f1c01b86f100c212c47b382b30d9e2cf49a2850d126e3f5c95c94ad82be14c479244b19ef63f1c3788fb7006e1a8c121824709623fac1448ee9294f12fc9bb44b19ef63f1c03086f11f6e12f436194a7295a26cc25854ad8de2252c5048a2f13823c9407e8fd6a94f3edc7e384bd0e023dec03080371dd20a6c1c3838900ee3d047fa88f325ce0e02a52c1df03c2087401386a3294a3c2c7db8fc7006e529c7b3824304e209cc7748feb09ae52ae3719376a94f3edc01b82b316732ce47f58fb70d9e0acc01b8fc7161209fc77484bf294d2ce67e38fb7097a230c59c8b09127e02649e58ee92953015403b54a58c2a188429594a3056a1b2459e94a51e023c0c01e94a91e121e7437184bd1262230aa54c6150c4214ac15a8b3d294a3c042858f0508361f0c5a287a129523c4aa52c2b50836185401a85110a1e3ec4a528fb50f862d143d08fbf2953216c44754a780aa2532a52c2b51f5e1b243ce86e3118625045018704a9471a8ca5182b7167a14442878fb11eba3ebc121827104e63b6c7da84cb0f3a2ce42b58b44a947077c7808f031df21b1c121826f04e209cc77f8ec91e1200c426b80550f3a1b8c3838a0314124b9c9e5931900f215ec0c581a702863bd2500c41b084e0b5c78587011dfa3c343ef8a01293f3c3478586bf1dfa3bec7808f0300c212f45194b3183be07845998b31004d280636f86bf0f12077c0f0821d004e3c0478184bd0e0e28049a49419293e528615a8ef8a83307840ef8f010dbe087499f80270d463c0c12184bd04e25064764533f9e0200a402180491d923bd426b933f0e0e16145048f0f27961b6ca5081a71dfe09bca4e54a180f20154781549f9e0612f42ac8b38a66318e421f93308bb3168c2ec93f0a93b0e24120549b84ae0fb414d41cf880a1c8c0e7804905391cd639a8622a933087c10e8308a92f05dc0bd8026a92b190443c81d70c56261a1c7c38f28f1524e154830ea923124c291548f8ea21d2435d548d900e205c35d548b88c6195c0be81f6a91318fc3208ea4a90f118c0b581f283eb195c0b681f4a90b195c0b681f6858b118c0bc81f2857f0b1420582bea907154ca1754818c82190c6ba5059a44a416425f924880fb1ef403e53438c2e187429e45e581560324087439b8bca0e6c9a1541d866604421cdc5e5283a0e6aa2ec095069a5172a3fc0dd022151f641c84650cb22292a2fc60f0c26517aa35c42d062e51aaa3dc095069a044aa3cc6db048d51de12c8292a8eb181c2828588a8e71e141864311906e1954452430d8622107c18654718ca6059c2f585baa8df1c0414e546d906e1292a35c2a1058151a6055810aa8cf1d54291545b829a03240f654598192042a45cc17103a11a2631a864f11721a22a0ac63528b1501e20193e5919212029e7c43b111934b63248457104a34b29dac43707ea12029d7c31905421d0405a82c0a70b1d8c97ec4570c92226a6bcc45f117612022f2c39b0bca23246bc52ab8a0202a28b8c45b066e11f26c0c0ab057535fe2a28a429af71b641214d7991aa375c1008c9e8bcb4f942f24d7788b6516a357c6a90d5d358615082ac9aaf0c649ea4d3da70a2272696c159113a4aac0f64af1901a0e4a577c3f70901235620091708bcb0e6c57788d515e2121420085e4984f1b641204af186921792577d3cf03fa0814680495f907222922f2cc2703fa327a2bac44f03b2104c488897512ba505228ec92d12bd0ffe28c86010ce90e6e2ba8d3d073610d4643439b873635a446483fe86630cc424143ff8a3a35f41ff839b1ad210ec31d888b260220346b08d5706aa2bbc6c084511af217946098d4b0806501a577c45f28cd17962ba8d3d054214746be83ff073635a421d931f0eaa35fc43c8641115a1d8c44d8a471aee237a28ec3ff073635a421d863b111615d469e8af115de14746c08d2d1a964bf415093b5260217944068d611af6355c32292951aef075c6434d2d9ad210ec22d8483066234b21ffc39b1ad210ec5788aef1aee0ffc52394691afa147446786351b02222c98085e51ac235ec322882528d6116c2408863275d51ae6a592fd113a4ed63b193b51afd51a61cd8d69119235e46098403090a0d2469654678902100469654659016222aa31c43b11924a421ffc39b1ad223241ff545b866e4b52465c2a106320b021ffc39b1ad210ec2ba8d3d11961cec3a0888d1afe18d46be8c870416304c1a783ff0909232e2ba8d3d073635a421d89d728ca516c1ff8c13119618d46bc8d7c919715d469e9465073635a421d88cb28c635f2a32c0b5190d518e4eb839b1ad215d469e945b07fe304c6bcc20b190d) (ReplayFast.packedGroup 6 0x12c420d842705ae188430a84250e4a0f3459d8191021a1f0c6d487a11bf2012472f852b072a368442d85111f7d37e60c88f17013e37e259dc70b056e12c401482731e3a3c5c04f8b3b1bf93c7694e88f50a6226dc0018f5f0f46143c262854a9bfb013c0148dfd00ed37e615b8029253a2cee47988ff017614447ae47258e4a09cc13e8f5a8e4b1c2c37982b70962106c21382d70322099c4d38b3b1cbe1c943b684ad07ce12dc78e8f9b186f14449754b3b8de6269c20d842705ae186c30f8f5b077e28a47a28f6b10d63d8c2dd85a7033a0fc461b4725802a106c21280490daa397c9b2872510060e52392c4250c3e28a43924a1194224bfc2514725a93a1fc238dc58506ea37e2385c71b09621c2c20d842705ae0b6c01487250f222cec76480431e02528477c86c706464d146cdc94112c52cee3c882b70646258c29d8941123608ac3f3cedb00863d72392c6210c2a3c3477582b70a563fcc7dc470b8e360b6c25880290e16528439286c9268a24ec4b283230f3a1e443d08fed1e1a3fe47e48055129a13244328fe28e17109c210871b061612c420d82d70c421854295804905b600a40ee87e70e161e4459d8d9b056e0c8c4b189670a764f2c48d80731e66062c0c781a71e963e6c794c3b9277d366e78084bf1e052cee3c8807711e623c447a92e72692259419182b71e023bd4363826907023c1c787941910be3c22385c2db1e1a3ee415b85111b4209cc7f6879d09ae1c2a500c17f07723cd40d38f9c8fcf01547818fc90f220adc19189630a76246c7d74725a9423be47b487910646258c29d891b1eb91c6e258841b084e0b5c39294a11e521e4499f871b1da21f9c59d8f568fcf1c9499f871b1da2106c21382d709623ca43c894a100521f9c50092f71b3609f47ad929d11ea25942388326a53b00a4310861b0c2a187c6fe807700aa4d5a6fecf5d097e3d7a6cdc0291da20a747b283b91e8a01446cd807709ae3d726cdc6df0d7e1e44310861b0c2a187c9e58a090e0e132c9ab4a018dba1bdc7af8f6500aa1afc265943e8fcf366c6d4471b8e36106c21382d709621c94794872d29421e44364822b1276283c3a1471ba67e106c21382d709621c9479487912942185430d86210c3e4a740148ef91d921b249a289372572280438d8efb00a636e238dc72d0f223be43648029268a25045018937042e004c00a841b084a527c78486f704fa3bfc780848b294627dc3f386bb0da61c6c787839306e237f2a51c6e91e05527e36f870709ae3c02500c41b084e0b5c5008da91df6366e6cd8266a67f106c21382d709621c9479494a1267e3be436487910e5a00a49a2893b141e25943a294ad01fa50d4779533f8c2a1884258852b0836109c16b87251e521e4439694a1267e1b24115893b141e259448d8745295a50d407e8f1ea86b0b8c191533f9eba3fce288808b1b413ca6a508f691e523c3431086150a5637bc7dc4f298d923c34115893f25fe3c3401486210c2a14ac7dc85111962128c2538f291dd601040478f43025e30d2794c4bf1f911c96258841b084e0b5c3108615009214ac3928fb91e1a3d0c28882b7141b078c65849e18dee099a392c6150c4214ac25880430836109c16b872d0f2227845068f011d921b1c3928efb04ce1b7437b933f1e11283615b8a0d1bdf14446d04d9b8dee2d0e2b087de941b0adc3c88edb14023dcc13386f71f5e3ed402a84cb0d7e1e4c6cf8da90ad63ec2500c2e11b3527863c88049008600a411b8a01056e283476d8f3313c23dcc59dc2e10dd6014c191935304a1278613782731f363ed40d386df167250d44f04b3989963eba506c2b70a221b1c48d8def196237dc50882e125fe128c25381331e523b3413984d71e7d28063c8872d00863c0476486c70e4a3bec1398f090dbe4cfa392c2e10dd6014c0ad82508963106c21382d70c42077c210861503c212c4500821b044652bca5280270a562ce450682b729463c347808f031df6527c185879105c23c245ae82890e4a3b2425f8b4e941b1854310852b084e10847858ff31f6e3f1c506830b1ef60b845a980b515452836374803704e209cc7748feb097e015403b8795141a4c4259cc41b084e0b5c50081e103be086c01386a3048e52bc21081dd15be2a7495381ff166d2806258841b084e0b5c0ef84210c2a0784a5494b729422cec5a1830b043a009c59c94ad296a3c343c88b4514023c243ea888ca96b2a740ee8adf0a2252ec2b6820116812ce6a508a9d1e163d9c0588b389687528459d81df03c22cc4a5a8b431fe63d9c17080351ef6087459c802696872cec310861b0a2214cc0ef81e10ac252ec01394b9168552ee5a294b98f223ee2a5acb3103be07847858f0d0f220b8477d821d004e2d142b094aca94352d4a508f0aa96f188430a852aa96b0acc15b8f66a96752cc17182df1ef952ce310861b0c2a187c78c82e1260552a620d842705ae188430a8f8f29523bf2258c41b084e0b5c310861509623e3c77e94a5295314ac7ac82b9167614447c254a59dfa3e3c20d842705ae18840ef861503c2086ca5780270a563e1428886c7006e3e1ca528bab094602644d48ed511f652a2a52c4bd097e3e341448ed48963106c21382d70c42108430a94a5096252cc18494b5295e14aca5b8efb1de63c047818059228612f425f8f0905123b22a5bc2b7296e))))) (q (q (q (ReplayFast.packedGroup 6 0x6a4379810d0da2004c00a87330d76012c7c58f8509aa3e1c134805509aa23cc47892e726924fd49f88f930fd63e520d4cf8500963e2c1208ed509aa3e44014810d1dfa186c21081a900923d64367826911e64b9c4a093f509464d147c980b510fe3e5c453884b1f2a224c65487271a0509a67c581af00f506a67c2804b1f16090476a84d500523cb40d4807b11e64b9c134868f294e3e1a120c04b1f163e1408686d10c2a187c0208f2d0b2e160c12087cf09ca09bc37b870c84df3e4421384211ede0c2c07e8f1b05d6022c6d742419f0a012c7c580411e5a160c30f86150b2e3bf47c493470a1a022c6ed404b9f0a00a402586dd0de63e1ca538ed5008209ba025cf85091600a40098015021a1b4477e84270836109430f804b0082012476a82d11eb2085c36782411f2212841cc8f890f9e217c394885510d6457c7c98f951f021cac3f486e7273a12c6473869a873313441cc44a1896e0e669cc8f8684831b4431086150f721ccc120875f09c21492025cf85005204343688efd1e5a09bc3dc8733048212dc27084e71f0e3e249a38ed500960154286875f00ee08e411988f31b6e32849738133094109be7c88f2d1f0a106c30d84210c2a109430f885f10ca21544358f930b3a3e5c4538f951f020e542c2889306e6399a120c013002a1b44212861f0f721ccc8af8728831f106c30a812590be2194445410d821a3e140868efd1f1e12c420d842705ae188430a86c70a2214ac09282b91eb2010c0248ed51e5a063c7c584d5035209a47b089a8831f012479680431daa00a430a861f073208bc251899f134626a495c890111f6063c12086db1f2616742c28e611a0a04b4482418f80923cb40218ed503ba01ec0c5818f034e3d247c093bf04de0e747b789fb1f0d0e660218ed50092106c212839909ae3e3443587e707290e660248f2d00863b5401484a3134626a448088fb0732241603a800527b10e660248f2d0086068476a41258c2a1884295810d1dfa3e3c28884b10836109c16b81250086012476a83991bee08dc6d047e789aa217c7c543999e5a3c741178e10824b1854310852b021a3bf47c78511096200a420d842705ae049476a8f590a221b1c115893f25fe128c117c4bf1f0d0496658804103c63cb2086c4b10836109c16b86210c2a0434785852b1f6e0e647748043294202347e381251e4a03f47eb850d09723842092cfc700863d9c367821700823d042458029013e016c0f180b7011223f44828bef11ae24fc092822e8e1707741cd4399821a106c21382d709623edc0148f0b07323d9c024870b1fd6135c3f393771f8d1f9e3718fc68e173edc385871b897e3f1a385cfb707323d9c36a8f410e1623cc47888f725ce4d2498283811fea3f1c4d08f7b04e61bdc120949d134e0d947d2839d034e0f72385c07700aa3f1a1cccc2f127e4f2c7e38055097e01da086c4b10836109c16b870b021a1c6c61b808d0c2a0104310852b07320adc3f38511141a3cf469f8f348fcf187c30a80410b2e0adc01487e71f663ccc6da94ad1c2238542e98089186936d636482b7272624ec48080fd1b6a3c7a05dc09f017534fe3108615097614ac7084c378e162876089853102111c6e20d842705ae12c4385810d0e36044c086841b084e0b5c258870b07320adc3108615143a144429581dd1a7e32c420d8421040207fc70b8e050d02120a50ec41b084e0b5c258870b021a3b6c38dc399056e010438d8f3303c6022c64a471b8c2a188429582b71fe50e6601486210c2a3b2402180410a563c04a508ef9143a3c241cc871b295a217c77a8f010c2a187c78385970b06385238dcef51e02185430f84e50f863c0c42d885f1e263c1c2cb87a10976160c75743999dea3be4780841b0c2a109430f8f0f0732167438d4a1d8d8e1e74461894114063c0c25e86e30e0d04360868f03021a12c4014841b0c2a30dc7848a1d09923c1c42f888e943b00a461b8f0900aa01dc47992e7128237bc77c86c9143937be01480491e023bd4363826907023c1c42f8f0e943b52849a28ef8821b1c2c25880290836109c16b810d1bde37f450e8c370a623c8a61bc0550f3a1afc26586e3287d287650e8fb5097e30da50ec79d0d7e132c3718a1d288537f615b8fc50f3a188430a852b1f5e144426b8e190ad638426fcc4dd1f8937be0388112821b043438584b10c2a106c44786c9272624fc9e5893b12020adc014841b084e0b5c2108df9017600144a680731bfa1f0c42d886110be11fc6f784c903663e726f7cfa11bde3f9a6fec85f1bfa3f0426d8fc29bfb13142648fd09bf3106c21382d70a220adc20d8421295a1f0c42d886108fe3efc7cd8def8f422cee2398e0c821b0adc25880290836109c16b86210c2a043459d8df9009208dc143852b1bde37f42888f9b1ee63ccc0d3805300e623c495c931510963ef278eccb10c2a187c099812d1c2a30d42f785969bfb32c46fb86150c3e37f40998e1510be165a6fecf330e4e217c70884d51e7937e6038841b0c2a0a4c430888e96770adc385841b084e0b5c3108615167637bc42d8f6d0f4236a43e185290006143c6d04def883618544474b3b8962106c21382d70c42185402486d51cbe14ac59d8def293a223a6f7c2b71bde3e6a59dc2b70836108421283cd072a368442d851108fe3efc392c4731b39043615b80710e16) (ReplayFast.packedGroup 6 0x4a6094866d0d073b6c25e8edc8cdb135c59c419d91e601ca094c04b033a1e9447c802b025252ac01581df03ba3f247d78a2b0d86280c50492e727964c6403d80770af6062c029805103263dd45008f4c8253067402588d90f4a23e401581e103be043436c821b0d061ccc3368faf09161b0c2988f21013e013ca2188f311e24b9c47f92b9120e4c6425189f3019e15ec2818f7505b61d7c37d8267055e08cc11880b7004e052479a81290266295446d466d833a19b447ccf01006223e23d2c19d0f4a3be401788f9a9563c0a3d2c04b033a00ac3d248d98e021f9e0ee86e189da0e6a341c04b033a1e242b086e100561a0c3d2d4ab0e02188430d86150c3e4d5c349944500a6013c0288fc91eea3c847a68191221e0ee414e47099f5e0b1c7ae468380561c0431086150a4a13b434194ab1f5d1a0e01587091f821b8c02a86828e13086c0ef81e122c6143496d89a91756374467e86e311f6009c11b807b0092396c0968f348dc31e2478186e300aa3c04018868391f24c42336c02b29550b1e02a82c68a9f188430d8532833b0674310861b077a14ca273c06114650ef60ee83b78ab60e6a164c09f28210676086819d0f763b6c76487010096188430a82c91dbe14943d4850d09da3ab20cecec91db6012c778819d1dbe0b2676e85312746016c765419d8f4e502a0c9c1df0092050a092c73326c9017e7e68fcf10923f2a025c04b1f1a049402f8f8103263b5426f81b300f64f2c5048f851f0e1b8c99b419380963e34092805f1dfa109c20d854f0326086c10e82d11eb23dbc14a80350d8a1b9454a8709160e280c05a92e709463e120c9c12500be06747c0841b084211f40c9419d80963e34092854f0e15064e0d881df03c2025c03a808d004d01d60ee8a5d14c607fc53c405f824a012c7c68efd03be07840ee8193033a153c02f8f9500ea3d24164839b076e070404d8f2d03c62a540138ac30b4a3e1a1dbc04b1f1a04942a781dd07360e2e2ad811285933bf40258f8d032604940ce854f00be3e5403a85c30c36187c2dc40758316077c0ee81bb077a3b540c4802b0b423e1c3718055186601d202fc5c303be186c30f81dd1036017c1f885b70311017e40d85c30c36187c7a485bb0b4e0b240c585c31f0a3e1c277805f0bb207042c18f2c8593077c0f08bad175e009a0cec193024a012c7c686e105923dbc1c58f95076e3d242a786e1033a19b21dbcf95031606ec76a84df0d0601ea1c5c40514510b262738f49037606dc76a8f2d09be014c1648f84832704940ef81dd032606040bf83bd0c3e170c9dc4193824a3d241db85c303be185430f81e11f0a0e2c79685970b06064c53f8a7d004d0e2e0ef86150c3e050c1c581408e1b299c04c8296876f049402583b689cf139c2a7c4d31f09139e37286e10e1206765018a0925ce4f2c2738ed5033a01ea1dbc3b71f0d13ce2ad84f2876f3d242e18f8d0c36187c37184c71cba16e44d692e709ce0edc76a44e780823e144ce8f2c824b012c7c684e7024914ae26b8f8489cf14ac7c2412580963e3409286e100523e2c77e86210c2a139c021804109423e147ac8f2d1f1214948b1850d1352239c11680391f02071c2a7812d1942024c67e454f9852024c63044e780963e3409280291daa139c2a780768dc31b0c7c24683a7962824336c6e10e11153e9e58a091f0a1b0c38486e31f0d139e02a8f86824b3e2c7c3812500963e347c284bd09423b5402a86e30d863bf401b84e70af6236498c44e79f1604940258f8d1f0a3bf42738f931f0e3e2c25e84a11daa0154371803700ee4f2c50493e28a5712f47c344e79f1a3e143618efd006e077c7c384bd10c63e042508ed5146a062c0d381431e5912860ee84e307350e660ef81e10d6a4e7a092c04b1f1a043421381df0836078409280270436087435286b305a23dbc3728f891dfa188430a8f850a4a133c96d87890ebd04967c4804b1f1a3bf408686210c2a07747c285251f0e458c267850d0dc64b9c55d8af3140604943d28f9710fe4f8c7c94125a2c6268c4db850d099e08042a7404b9dfa043431081df0c2a07840258125004e3e147c383991f12149428684b9175612847c584e7022512867c286150c3e170c250887f1f2616542c08bb88943170c7c4861b0c2a3e5c341866d17810e6677e81e103be012c09280271f0a00dc7c386b104820434368842708361f3c0c78f8b097612841688f590ebe1b3c28184a3133e26a49a488fb0a563b544ef83991f2a215c7c0452b83ba13941cd439980aa0e62250cf871f0a3e2c01b84a11f0e139476a80551f0a3e2c25d80370352129c1cc8f80894f3e2c7c38f850c36185430f886110ae3e4c2ca8f950b6e16042d18bc6894312ec39484ad050e0a247b78f811daa01840d48399836601e2137c3a316f1049620d861504de04947c5426f809608747b7821b1eb2106c0ef84210c2a1094137888b10c2212c405880d1f020f147ca814907463cb41b78b5e84df3e142e1821b1eb2106c30a84250c3e216c4338f930b2a3e041c9858106e22d92134caf503fe2e62120c1df03c2509a0d4c4d511e623c4973934927ea277c7c9884b1f29012e7c28029021a1b443108427083618540258f8b03521ee439986f304823b54021804105a23d64796875f0d9e160c2818525094e13944d4872911ce0a449ad8f808483)) (q (ReplayFast.packedGroup 6 0xe4049c191281d00e609483871e02012c0ee827f04f609c47848eff1df2133c01c8093073500e601e86c3099e077c78186e31382280c9738941263208b401c857b06ca052477a4385870a24ea519cf050566000a386cadd1e010e1e2a7804b14d60e1c3868a3316712d96310861b0c2a187c78182b326ad2ce6310861b0c2a187c78193571f8a0ecc49f92ff22c63eba54cc8b511151c3654c838714d604a42a78a330e1a130c56fc4b91f691c360ee870d011a0e6a386c1df03c2009c38581dd012e02643868a9503fa2b62519c10d0836109c1c382d114652a6620d8427070e0b44535804b021a188430a86a30d6214943af878915323c0477d84b90de250947868c65280a3c2254cc41b084e0e1c168810d0c4218542928a6b02522a640254add85663d7254cc6b10d461d7c310861b0a6631943dd8a991ee63ed47df8061098619cc96b4a998a1a12e45d58099163d0e1e53581e103be188430a8525043604a402180271532012c08681dd070e3c0425c839b012e026454b8adb03fa29a254eca85159607f457c438783c2077c10d8043004e1b6454e804315ba0a1412283871e66078c54b4add883610840ee847d1f3611c458b8aed156602540fe8074953b077428684b915762bcc5d5809703fa29ea54cc129083610840ee8f031f5e143455d8af303c607f40ff8f3514f62e2c0e0847c94d73f04094810d03be10840f081dd14d6086c36c8043004e3ec454c8245152e2b6c0fe81ff14d24b5458b4a9983ba2ce2535cf050252012c21381df083607840ee82d100060acc5b28b79012a29ac0138adf153a07f45364a6b83ba2b7454c81fd14d52de60ef81e1160e2c240134b658082022c79c8b5f83c632525aec2d10ebd2cee3c487bb06460c947ed82af056611cc0018f9f00860a14a574b39851202647ea8ac3897a0e6a52ac2730321213620d86150e5221341494a33a68e319212acf691f4e09547a145bb8ffe222a120c4d10481160e3ff87f0895b1b44212861f0e661aec43088570fe109be03b93611b7104a60948112848330bc9719350825304a41208f0904de3fb47e286e91dce00aca538fb488f712fc7da424184de012c086842703be106c21081e10da21f3c23d82d1043612b47758edb04823b742c1823304e60a1c0138ed306160b842dd8a33097621947714a338ab62d3a2c1c55b0e510906775842708421bdc37a82411da60c2c02482e10b0621ac43285ba8b073b347778edd1db6186c30a861f1dc616dc2cb85830b463902506cefb1efa3dd41648f18940300ac0188f008dbb382c65782011a75169e23884771f5111ee23d84ad8ab6063c0ee88f9073511ee1378ec9021a012c76d8eeb0da2109c21086150c3e11ec2568ed306160b842d38287293a09547768ecd0b3a16146d745a78f9e12b476982e10b7621fc2d345bb9dae106c2108ef108fe1e5c2398e3a8b4f3b5c10d8edb0836185430f8eed1116169c2dd8049046e3b342ce858506e638a22ddc7cf03be07840138b3116ba0c744648b4a8b4f106c2128e5f295e01241ca44ad8836109437b82731cbe52bc4d3880d00920f9c1ca447b9dd628043e786d11da21b7425685030ebe1cac36782b3042e122c617893708f6169c50689f70dd23b722d3ced708361084778847f0f2e2cea23dc61b0c3e09f4514847b10d63bbc76785bb1dc6169c6d24a0d90fe3bb43f488511ddd280676882b31dd6109c21081dd1da60c2c1708c2f1a7232ac49d896513e707fc18f46dd9da21b7437b8ed31dba0b840308c2f13bf4aec12844ad8d9e12b49c9484d90ce218444544ad8d9e00dc49f92ff09463b740c784bb1dc509be137884d095924160c788f991f2132425f8fb291f33ebc26a8fc290a700bc0158ef8909b0434368855500f912b6086826f0252012c7848ee71f6a00ac2568f650d9e1e944a680551f891e9625f8fc4895b1ef439986d90f4a1b6403e81dd0aa20e6a137c10d0252012c213841b05a209bc2568f090e661ef436c87a5109a0774277839a909b3f14015884d281a3fc2426c41b0c2a214c2ecc84d111512b6379810d0e661ef420d842705a21b6410d861b084218542ec84ad114a236444587ff101a1aec00a92fa895b1bcc20d842705a204343de8733116a23642ad84ac91b3109c21087870a620c222ecc41b0c2a2144425888a84df012c094810d0e661ef420d842705a21b643d281e103be086c21086150c3e3b6c77386f31dba09bc771870b11b2009c35d8049046608e476685970b0623e476980610bb2214442b8ef108fe3b5c2398dc88bb33b8c76e861b0c3e3bbc2db85d891f33b8c76e861b0c3e269c0c888331d963bbc2db805b0bb3168c2ec8e65025a343a46cc26f1dc63b7430d861f0e4e236477785b70b462c9246ccee31db6185430f884b0b2a3bb42c08b2084df1bcc36c821b0f7a1ccc21084250c3e138442a886b0e5212b47778ed7078a457c1378ed28f4b086c20d8421084a187c25b88d91dba3b6c77384bb0de61ca42568ee3050e219442a915f1da63b5c1e2847f1de21e9477748d9896e086c20d8421084a187c46c84bf09aa3f147e186f30e5212b4143886510aa457c7ba8f9d078a11fc7e787a51f99236625b821b08361084212861f1f5e3ed426486f30e5212b47d9828710ca21548af8f731f360f1423f8fbf1f7a1e961d1847316ed) (q (ReplayFast.packedGroup 6 0x50c0a0859310d60e4a086c0a11fae084c0838f8e81ef02847eb810d01ee040c77440f79f6e077407b8fc6821b3f1c0ee839b01423f5c08681eb020e3ba20f5c4bf1f6d03de25f839a814309b47b38fb70d9e00f4245853f0c2a188429180f71e4a085c1208f0b1d8a07540f082f91dd213440278077032223cc47a82af25ce250449980c727524c6411680450a1214142188f410afe0dac09881330256236c0508111062a0ab416081eb129e0844331860c85f3109c20d81e1007e040416980c683231b3c01e935f268903de1208f0b032203dc7c7419184da3d9c1208f0b0a7e109c20d831505a603d4774802f05fa077c0f081dd1f8e13141cd84b300aa01dc7bd88f1043a01ac9a48027008a3edc2768f410d9e094c7d283bf04fa3d4c0c88a2913ce0be2259c26d1ece090478580f51dd200bc262941285fb18540f080152922031a136c2411e1609b47bd82fd1f6e3f1c59d80f51dd200c4a09426d84da0bf67db84b91f8d09b629f86210c3614d41208f0b0a7e188430d81dd01ea0e6c2768a550a65090629f80ab169a3c94120852909663dec035810d04da0bf2294cb2516623ba2259c24104362c947748b4d1e4a14fc3108615015614a40ef81e10a9a3fac259810d05063edc2868b1f1942009c0248b50896700ac029807711e24d2495c88f3049208643108615015614a40ee80691f8e3d4c386848d0de227ec259828702b205546978c7b015a236a2a6cb251dd200ac0298b3900ed09d62f684f084832c94774802b169a3b140ea8f6704823fac26e86c504ea3dec029879300ee1a4c2a64275964a3ba41208feb09ba2d3479280ab0a7e01ac08682fd04ea3e940d6807b167323cc9738b3885fb01ac895854e84833d9c7db8b251dd200ac5a68f2509a209049a88f8f13520bf447d8f7b00a601da592cb4d1e4a02ac5924b5183c63d025a6c0c9167714fca074b39a2c63eda598c4c51f8d2c9603180fb02192c762628df8958708046b54aa39b963294535c1ff1a6514ae2958f8c94673c7c25e8f209263254c4cb470d9ef63d4c7e38fa51fae1bc426293628bbf00e41d280df1d95169e15b879d064515a628880ba874b032408441938da21ca2094c8370b6d00e60948193013200e2025c795176900e601c85550252064c045804a870f0e947804151870e054425e84d31f850e1e7d78fb5098e3eca0a8c5df1f89012e0ef81e100961a8c35280268097043409480390326109c0ef841b03c215a401386b100961f3c1448b5c809724c40f081df0ad2009c358810d025200e40c9804b083610840a8807d0ebe1f4c1c3827b04e211fc2d3870d16ca0acc7b28f5b1eda12f42398b868b4f169c59b4387884e108418580fd29662a8c59880b516a5054649881e103be15a4013810d025200e40c9804b0c42109c20d861b055e0b441388285070e28cc7d78f730dc601840a88f730a624f2478f43879ef23f143788061070e14c49e48f229467109c2108a33061603f4a598b4f097a3dd47908fc9145e1e549a994349467109c21087bd0a620c2451984bd1eea3c84534c6e5188128ce20d8421176a2d3c18d847d170d24c60f081df0ad2009c358810d025200e40c98427083607747808f0314660b44144893094673c040ee875f0f9e24c65618f088ad3043409480390096109c20d84210436087435982d10ebe01f43e7830b01fa52cc5988b4d153e2d4438680b5074b28cc7844193807204a402584270836064c10d82d1160e0e9415980fd043a3bec21094991de60b7c58643a5952a086c77c80b50aaa2c720c9c1930252012c31084270836186c30a861f03ba0e9402182d112621c342b4808d073612f49ab456982520e9420d842700860b444988041009615a41598ef48ad3106c2138129074a010c168804b0ad23c040c9812903ba02341cd8a33897a3c0a498c1dd1a4632540fe8089184115a61598b5e874b077c0f080270d4600e4094842103ba2a5c56d83a5048a15a404e92d503fe2c5a2b4c1dd15b62a5c2b4820116510e960c9803900960434213841b05a22de43868b65097a2c6c35886a30ad6158c3af4193874a064c784804b084e106c10d801305a23d941598b78874b064c1d28fb48bbf12ec7ef43a583263c24094803903be07840ee855b0abe3f141cd84bb1fbe0e9479f81e3152e31ec6528027040a02245f643878c42186c0a84193807204a408686210c361b443e784e50e521bcc0a8c0fd0a79024e4648482807304a41c3854f007205447ea827f012505460948387043a00e47d881df03c21c044988a330086009c7e084bd03be077454b8adb1636025c2748a6903262c842ef8181164a05447a741938af604bc0c98f38946700e4782804b070e153c49886fb04ce0b6c0948fb1021a1ccc31086150a4a109c20d861f05a228cc00183b316f2368449d8041011a25946cf8b3b092e1d7c6d186d70b3924c60948387043a00e47d886c31e0a04342a787330c421854292804b084e077c20d81e104e20b4400193931282280c04580270d463f043af84bd0dc61e24988403982520e1c025803914d609fc13889311f6a3d947e2850d006e0acc367934509724b8c25149318c42186c30a861f0f522b74498916325b626a437188e707664d5a498cfaf1eba1b8c1d986c512612b7626184cf1f5d29ae1c3854f0322043a01cc3870a9e) (ReplayFast.packedGroup 6 0x216c3f8407d8c42186c0d4878680f301e400081a710aa3e1c03e8f85006250347ca41a7834e01c427541a981e214d20d3cf8700fa00047c2807909c23e2c0188f8700aa06a403b407d897e3e1203cc0011f0a1c2c26a818f1f1500a603c8f85045e01e47c3800d0072011403c8f2d008e3d647c280290142000402a84e71f0201f47b781a70de60ba416d83b8834f3dbc7c8838114363c6a03ec27d10ce28a410b4079801a00e4023804500520004213842107121bdc03e890506020c3c133827d04de0154294852b034e0b3403c84e711e24d242bf42cd9f720b3478f452b801a00e4022802922ae3d0a294d1571f4d139e0ca81a7279a24fa137cfaf1e6a3d7c1378f9c8603003401c807d06011376106820717d50c1e1008bf680fb028400083890dee186c310800d00720ba418386d10a6a147c060807c87130e240508001084e108426e86f328a60ba226ecf731eea12fc014838fa2ae3df21c4c00d000202841248053071e23e41c484dd070252cc27388f1257236e412886f11f91139e014807689bb1f3c39986f311b21e141744389801a00e41c788f90492011c05080010da201c41c484eb0f721bcc42643b98de244ea1c7c18f00010e26014805300ee23c495c93491b7226847e4438180720c0607c854e85d3004c00a86d10836185439987b90d761a4c3c3426f8d9e094a0cac6cf26b50006000866d00021e947da40018002065403880a103c207747e2826f1eca0b3c02380c70a3e1b82137c0551f6a09bc0228f3f0d9e0154018807704a623cc7d192e707024eec7f788631fbd09be7da81d58d9e00c40f08077032223cc15792e714c900060ca807103ba00040ea8029006200bc137853f0dc109be05081e105d2031c1678f5c83ab09bc0ea94ab014207847e0851f01f2031c79082af059e013c7af80771272230a137c53f0601075605087330182030c023804503ba0754479807700f60154029805103163ebc79a8f5f1eea3d3436182531e523e720eac0a11282075479987091eba1e24362822d0ebe0dd436b8fba83ab4b9c36194ab1e6a3d7c1298381133a3e747e588631f8500060ca81df03ba0754137800129563f247d78a2b0d86280c50492e727964c6403b807b0af60134028818b1e9a05fc1dc8f9d034e4fcc79a42e98a3e3ec2000c0a103c200040148031005a3ee43ca8faf0e123ccc167838f018e3eec28f86c125263ec2137c2e90a55075613786e503aa3e1c9bb82e980623e12163c2cf018d075613786e5032a0b1c7e481d500524dda0eac2c71d8e014c05580a103aa0784180851f018e03e41678f271ed200bc1748076860301c43f342c78dca014c989426f832a01c405081e11ede3dd47be80550f2a0b1c7ab86d907b60b3c023829b048e031c1c4851f1efe3ddc3609292832b00e4026819500d60c04331826f1ede3bec015807727962824294426f8072065403583010cc609bc034804d0dca164c0158efd1e063bdc26e8f0d09ce4d8c3608eff109e3c3a2c9c6e50072013403b88f125724c5c2c982e126ee3e1a2c9c6e526ee3f22137c039009a3e347848f791fda00ac1374301832a14c401c819500d6164c1808fc51e123de40159412860306542c9868301421ccc01c806900d6006c00e841b0c2a0c0437193770056137437c86ea860300e40268f871f821ea4180468381ba00e22c9cb1d1faa132c7e044dd9e123bdc77d8f11099627a2180cfc51e063f0401584dd0601065601c804d003a0284310861b0d061b640ca8fc51f0e3c84781809f0b26510c47892b9120e28bc7ba80cf05b60b8c7e487330df64d9437386af0e66006c00e841b0c2a1a4e375847b8c361084212861f0fe221fc45241958072013423d84cb0dc61a4c03693970dc6132c779937103291a4e2658039009a1a4c0158efd1de6450c77d46938dc6132c9bb447b807201347c68f091e4600ac23d807711e24ae43498f5100da3de437889f08d2702847c68f231e1200e423d82c91fda1ccc026802b00ee23c49a4801b003a01c420d8615029a279c0378ff10df61a4c16d86eb8dbe052a373c7bd0a691b7e399889f0f761e1a349c47b009a00ac03b88f1120e4fa2341c039009a214c331807711e625043418fc51f0e2d944618f5e8d07214c33194ab00720134429866300ee23cc4a08f8d1eca3c246178fb48cc711ec7e2859389ae3eba23dc4cb08f515fe78b8c491ed114ae2958f871f1a3e4436f93768a9b1bac6dc825105d63c6a294cf791efa28ac7b9419580f6510c0ca44ad941a3dba253c427084201ac187826487b7011c1ed42178842186c25388a71f2e3e441df8f49042e1bdc10e86d1084a187c7ca88610dce224c7c385c11f261fc424685ad0fd21b3429444a78dee0874256886b094d14a64148bd90e561aea284c04901ed12ce341839a832b065477b421184223f521edc6d9059e090a17cc2f905fb0bf40ff820715950bf6559820117390be60ee826d95da2a4c1068af8848303d407d803884232b7c7e241eb8fa21b443af40f7859635ea050c0f70142156c7eb40f79f6e07741cd80f70e363ba2086c6d50fb20a0c39440f781ee003431084270836186c03180651e4a3f1c25e84bb1fd63f8408682890daa289c0f582d707b614f20f5c0a102063f5a086cf5301423f5c08681031e1504367b381df083610940868f410386)))) (q (q (ReplayFast.packedGroup 6 0xe4a1c3c38705dd03be0b493fc81d303bc07447718cb2229a173c40f05ce0eb2075c0f101d51db60ef835b25891dae11c813b072d1c6e4a989228e0f2814383470d830a07da385c9fd00d65002069c4230832109c0694709884610641c946f786ba1fc2375c393072a012412146e797b62f7c35d468990861a22370c61d0a651b7e18586df061d034e96980d308511b7e03589a68d8b10a496982a70d751b0e24985328d83007c0c246af80ce098a34bc8ab25d91a4e2f7859a8d13210435d46838ae61652336c8bd25d9198e09f859a8c430cd42a687dc8c3f1d8417745fb86b213822efc833107a1aea2c9c76b0ee21aea2bfc2310539153e32985388a9b1db43b986ba8a9711546ab427d915e09f2295c5fb28e914a637189c08a3f017451d44f988aa5132180c45d06010b3631f82cc89cf15e4a3844e38876501a270c43d27f50ed601e890a807700ec9dd41db823e0ed20afc05902bd04660ed81188967123c27c43bd8c920ef21dcc4510771090621f824083ab19640ea44ad80c228fa253c43b1af1128e26a93f48943117449a447b8f221ba4171872d0ecd0ede32d83b681431b6405043bf851230aa1dec45711310eee12b93a08773191493d43b788ce03cc0fd43998eee0e3e45e932c871305f49e14387a552226c44b8605074e04721c0c0e302150c061a1848285f3233497442e98cb60b3e07192b0859b171496442c788c23fda13ec44b0ec60c6c521426f8cba11ac452425382d6118c1e14241901a2222117c43b08ba501a10bc7752659084621e92c3072507563bf8835114106a641b8870834f20dc450419b8eba4c7a0c8c77b0d75063e41a9416829f11ac32e932d114a1dbca0b40f780860a0407b40a1808e0b3c123407d8dae049203cc87b10fa27da03ac02f0d8a28d2031c045140d017e31b84fb0d090146032811b036a0612014c1ff1d250006014805f0222000401480511dc60ef476d84bb1db9017e028800100523b8c2ef81dd01f23b7c76d84cd09d60e6a014c02900c60902014c0510142017c25b80750052054203ac039020601d47e18fc1099a3eba03ac0751f6613047d84075897612e47e8405f80a2017c01c8103281d017e213861b0842187c0ee808300ce0194040807f061216e46d693d11e923d1c16f8f148053069c014405180020774028805f0966017c02881dd00ea0e6c56e8fc1097a3ec203ac05f00a2063c081803900fa01d47c38f85097a128203ac06500ce01e47ba8f031e9a1b9403a407d80c60774519839a80f3019403386e303ba0e6c25e83871ee601d47a5405f831e00047c68ee71f8a017c08180391e12019c03180651ef23c8c7a886f100eb027c0f48a3680bf063c02881dd04220e6a028c051031e156c276405189c60144041803880a3188430d80f50a6900b62b584ec805700f436793448053188430d80630a7900060008905014200a4015819b005a01e47d780510072013403b88f12572017c0358f751b7214c47e4405f8c3600b430a86210c3e0284000802900563ebc0288f0300f2066c01c804d00ee23cc4a08c2f26ae23dc98288f1120e4ae424586d1084e108479081a9013e3f24187854d05c63dd406586f704e64bec03684a716160d947a6839d07ce236c7ce814f07b9014605081e10a3e03e40638f21059e013c0ea8f5e805700b405080010056017c12a8f5f00f200a47d7821d00e2077c20d842103c2077436781d5009a01440138f4d077e11f47ce839b08e206b412984eb14f206e479a405f80f200b47e0802b0052028400086d1083610840f08f7500a601d410d83db059e3ebc14380c700623e74281807711e623c497392b9094636e498a86cb1f923f347e5805f0e661ee437987eb10921eac23986bb08fe2e8a03ac02d1eea014c01580291ebe07547d7402b80f200b401c804d0036007405080010da23c0c015807711e24ae4a07806b1eea36e47e487330f721bcc35d821700f900b60c88a01032200bc0188f5d014200040148191033600b4018805500f21b4403881df084207840ee821b07b60b3c1238255050e3ccc7b98f9b0de245349b18f1f1e9601a49538027073606b427581b900e9066e017803103c228047ae851f058d064602a8029014207840cd822f04de147c07c80c7055e0b3c03b88f1269215fc0c88f1f18923ee2137c22f0a9d095613983da845f00a40cd80a100021ee4379825500aa01dc47a89b711e62504973822f00f21b44310861b03c21e14a0993770d1e1bb41de85350d1209bc063850309463ec47de854b0dbe1eac7df426f81421ccc20d8421055e0b3c9a28f571ed64d9435086df077611fc17c425581421ccc310861b03ba1e1c07283b70a6908be37987b90e661ad435b8399042e069c2ad807c8337028400081a90335085e399841b0c2a11ec44f814a835300e400d86d10de6007439986bb084a187c2c1801b0de60074399841b0c2a21440a5419b80aa01dc47b930511e24d2495c88f30072123403c8029014200043688621084e186c21086150c3e06a418782170dee01b49bb868f0d2e1ba478693031eaa253404f857f11b609cc97d811704ca0d9412a839d03360f720d4c03900d606a210bc4ad296628fa0d4d413071d069e00d801d0da2109c21087330f721bcc35d8729034e1e1c03e853104b20c220d3c61b0842109430f882f114a) (ReplayFast.packedGroup 6 0x7540c786bb114a16ec3ff841d0c221fc2787c74f11b93c3607181f48033006400681489e17038ca434f098c8e05640f649519196254427c4f07812a5072782c6390cb22374443888d264610543bf88a69b5f18e46d74a3583aa196451a874d11b93c0e23182e89bef112c2248d969b6f038c8524a359bb637dc20a88a48827235420982cf08be138c77f4413882623546de441391aa104c9f382cf1dfd104e46a8deb11aa0b3c9a6831506860cdc6f48eff146a21e476f8d33194a369c6d88dc30c9210cc150876306aa4a5476584131bce291c4ac896d113a0bbc40d83a3080617ac438843b1c221fcc6db8de29dff3bfc6524f018be204f40e94eff9a6607f46164efd88b2138a77dcd9703fa347a167c65b08ba0b3a77cc25728a53bde1aa8eca8daf1b4436b886e84bb097414d400787de095c00382c69deb1b641234ef3848e1b642914ef19b8636f41e78dca9ddf06ec0fb47eda5961fb2776c75b12b7202444442bb86aa10cc0eb82a1089a0bcc182895912b617f448f89d712ea079415d836f075d3bae4eb82ba81e303c41864ee788663b9a774c40503a13b9e317920e9dbf075c0ec8c8e9daf18e42ca4ed58bea0e6a6abc1651aad266e4cd83b89da70a8469f4d3982b232c21b4c1d71a720da40f24ed18fe6221a5a6c4511699396e0968e5a984f441461388889c2b116470a4ecf8876116470c4ecd88763842486c42b06f50ac6158837687770d7c1dd48c38432243412742e7a55221e446182e6941b03a450680269d970a8421888de9d930d2c9c44ec78d3a1b6456f43bb87de0eea762c3d106f50db64eb88df06da0af20cdc441033516ee22085ba9d5f110421448a9880a1c8c14d4689916a3842232c4650cb21a243bd88a89d5b0f441d7433d88720cf46d646898cb21aec344877f1151399e42293dc9b5b117c45f8dac98671d5c619888886f30d541bc4e658c1e4b72730c451169a20940a993869a7b114469e83b0884b10949c04e5f8ec2225272ec40127fd2d363228b4c9cb704c46884e298466023c14e4e19919238561f5847e9c2318e4a324dfd82a632c2532c80b14c937e6222844b1d0537de0c78def8c7637ba697c2951a5e0a6a61ac80b18691ebe380873b0f5d0cc622d83309bdf1d6440488869bb718ec98f888b0e9a1d64a0d4db782660dea181c80b060536d62b785889b5f202c44349c39e563cbc46f48f7916a23da1b4c36f06d2270c15d4d39886234e26d6c40108fd36964b68412946b28d471784511c910dae1b582ba9b471c9c14d4da18be216526bcc2c708460eea6abc35f07750c0e2f88876814f0c0c0534d3f889a1d8c32292949a732474491811d12a633f2697c04328f133f6207836705752416111890510dd32c62288825270e0ee2650c261061110361af842885eb1b5412242f185ea10341784c61907e05cc4f44c49901e21da61bc571276d30d62f8887086730ce422d847e98670b5c1698047267930ae24a8594939f10fc4e74b87901a18ec5c34c29808e01141c847fd88b60ce417c47f9887e0fdc9f246918ffa1a443fc4c2188b6138a5dec42d05792ee632d92ca975f10b41604bad93ae0b025c3c43f15f2223a5bcc39500920e4a5b2caf911112d7e21f88190c72223a5aecb0b00860e4246cc8d91b9524264a0890896a70ee47504a278e1e289a598c21f043a0c2a075c0eb16612c2e1c88b0b04852d4612d830c905317d44144b4d904a227259dc6370b2905e60bc8175004d2ce6501806d06112cc6186949304c2009a501ca03061d2a6631d83d7887e203454c40a7814e0f5a2d7d1270b5d2c962bc86229087196c9658842963b2ef45e0802692bf11944af4b0b87221b6c1ca4af987261b643754adf852a0a7403392f68ea7264428c438788aa255c1c34237827608da126c24d04961d4a173c44d255225c4173811c9183117c4604add85420aea532c5e1255d295632b81fa947f17d43908876947711543b182f2946b113422a8e8294671c8c3f248c191821faa515c1d3039217ac0c44a2983f23652513c6fd10dd286e0978e9a941b05a49aa47118e221f7a503c1f91ae1280e3c189a70611238e0b788e28707108c1c182d294034c9474d49fd901a060a4fbd2b308fd27c622e8480902f10f440b875b111115de2bb883110061bda3a5c74b27f127a62f585bc93cf12f482449c186b20f0a4dbc1f700d24ac24ced2a9077124fe30786130a790e7e27d853c842b0e7c10a49398ca614ca370c6530dc124d652383b8832319640ea8191114d0b964b8891c842b11341d182e504290f1e0b58253078e1bf4133806b03e524ce2f581d0847708ec108490b80ce269a482c29d052a019c9c748f7907209ba479c58123e5214e32284f8865f0cbc151846710a5208e2e492c8903f255c4b882ef11260eb2381c81f104627dc381461b8c36229246ccc2d07a6370a385c65d08d61c2a461c6051131225e21f88ab139d214e3bc92f2909b10fc46287e6909310bc2168cb6908703a495848418eae231412042e785ce225a3ddc5f50f7520f645a92ec90531c842784187916a20e40c3888a829f4cb43b4814e8dc31b842dc46df8dbe1bf41854237846e0e5a349c8190d251fae3ba877085db032417647e78eaa4c7a3ddc72710ed1ea60b885bc8f4b125c28b479582da0eda3c9c2a708511dde21e823b1022)) (q (ReplayFast.packedGroup 6 0x24f23a3d12f0456040c83b4719897644c46f291ca8ad33e4c8e842ff8ad2214442a88570da21c7c7ce8063020a0bfc92a91f724ba1e843cf8747238915a642888551096215c35e86d50da21c7c7ce8063020a0bfc38e84b90e3224ec49e8a0f12024da42b48dc1020e49aa6e0c85110aa212c42b86bd0daa1b4438f8f9d00c61c7408282ff09721c6449d8a0f120224f49b485691b82041c9014dc190a2215442588570d7a1b54368871f1f3a018c38e810505fe12e438c893b141e240449e93690ad21d1e083810124e6149c84984750a22371a348c107000515a625c8f870d221d1c2b48dc08e8f48343d08dbe8d234a3c3d091dc8ad312e41b8856923a21a443fb84970d321d1c15c8fa1820641ea2b4c03d056a1e84939810301fa42742b490cc9f0f459c9449209250a49ac8ec837108e636cc1088d9d05661e36081909a8e33214442a884b10ae1b543688063020a0bfc38e87190f1a3e168b39209250a3c3e01e939c8f1b1e346e0d1350f4245ba3c6c03d00560ad46df939d23b91c6608286d10daa21540838101000649ac115909285ff48ec91987a10f3e46dc0839222820b1c740318f9d0e3e1b4438c86d50d3e1a94351885710961bd442a88511b823e14082903d2476451491992370f1a1e840179235236e4e7449b921925720bfc3c38f0f06a10bfe16d82ff095a461a082c85110aa1b44031871d1b823e1c0828fa109a21e7c8344fa1a0ae3e7e25f92469f0f418425f9254820b214442a885700c61c746e08f850daa1af44258f8720ca40548348371007a1e841169023127624f450793690d221fdc24b86990e8e0ae40828ffc9f0f214442a885700c61c746e08f850daa1af442584bf006249748a792590f420dc49ce91c5127624f450793690d221fdc24b86990e8e0ae4082908e9f0b47ac81784bf23ed370638e86d50d7a215c42588511f0e370425d90511f1e3e546f2c03d0b020dc47c2939c9b83214442588570d7a1b5438f80630e3a1b446f28f87208e40ac80790430f421e7c1b8901f20763e7c49e93051b774da434885d30b8e0f846dd88af106e09046e04dbb848236ea7cfc22b020a3fea7c3c4c909aa450490f91e7036600bc1b8822d127a4c141f08475244137966f284c909aa48726f2d03320da405c820858106e200f43488ddfa6d608b26ecc4970b11374e1b892369b7f469c8d684bb2351367e8fb91e709aa40b238ecf9d0e3e1c746e280630e3e1b4438e884b10aa21446d78eed1bde221c6e98d9f1ba218d43a08dd711663e1a6d4d17306e24a6a031c71f0da21c6438e884b10aa214403148f391e64852031c2411b5e3bb46f788870c6a37646538dbf1bca36a46ef8de90b9e04cc05a849721e2018c8434f9d8da2212c4288f7e8c6718cc2ca4f9ba26e12ec89c4f97a32212ec8c54f95a05612ec8164f938f4249ca7c8d04306e240aa7c7d00f097640427c6c4bf22893e1e7c392969f1710dc79e847e93e327c41cd4f89820e12122eec5810bb927de21c89f69f0f4a242c092429f0b4dac3484f81a2aa12ec8a54f7f887622227bed16d221a4faa467c8cf1115003e007800d01223c027bdc3551bf9155e2ab93389ef323249e74f77901a3cfa7bac31d08f128d645a8a349ee7077402f4f6f887623343f34f6d879e11e2766c8c91d993dae23488a29e8f1d54784c8c51b5d27863ac8815111d263e43c82a1131e13e2035c06b13c127fe22b81ec8f773d1c26b84cb2365099613282630d3a27fa349c4050f7504fe09f86929ddb1104776444f889e3c226abc3ed1aad08de1fc8236860310e41804427884e000439d841b05ad3da62289294839f023c0e74f679ece3a1c2e88c529ecf17542e78c569ecb114471646d38da62a4c1058a628da708041028a5c84771b4c11d4f639e32301c1058c7a9ec320fc2db4ae388aa2b8a7afcc0f0416320a78cc201040a2fb278bcf172152432417090aa9e2f3c6478b91789ebb05cca1d4f5b8c82190c69b4f558cbe3d527accc830772324a574cd5f077235d2547ca8f15d1005e00b800d018d3d5e2e585cf178d067e09b819e9eab0bf4576820d15253d4e32086430c7e364a7a8c12303913d3e2e28e889e9b194c2dc4f4b878216da7a4d02b097a40b27a3d1b9097e471a6f0d1ed097e47e26eacde11ba617146ea4de18b9e172c6f0474b8d760a9c3a54f459e5a3cbe81e8f2f20bd3d0e812901f097a40827a0c61d0c26166279fc43f111d3cf620e841507253ce6a18853c9e6b10dc9b94f2d9e5a48c425f92529e673cb481e8f2f897a412a796c4cb09ae4862794c6290c4e3a3a0cfc579033d3c9e228943307613c967928c570b9a3a62792c5d10b8a3162682c62b0c52189c6824383887a0e0a791c43f291a223a291c63b0a453c861a681109e3f086c10e82989823086c6084f1d9852031a78dc0c3004d24a64948674922b1b6448a419f86b6067a362c43d0d89137626e8207041a31ea574cae904022aba547c207041a2a3a26ec4dd1a55304610e8292958730445618cf09823081c1068c8889bb080464e430789ba0c1c26e8c110416321226ec20f09b90c1e1028306938301a403589c09e330b8c16f919c9e2f0bac8ed4f15a3b241ec15c91349e2711141d64f11a35a45fc170920a8d83005c3604a1d867e025450e425d87e2025438b825c9e1f3c3c32c84411dda) (q (ReplayFast.packedGroup 6 0x31a44d5911d278e48e42de81e913510106157804300ce027485b809f236e0f342388041223a4f1c0f48d2b0872260463186ae808311c40218067013a062c02090f1213e00cc05b890311fe4c144b183e107be0c7c1b2839d05b60992164c09f00860b7c5178a37128e07a44b2911d0b4e31a491991eb1af611c439b40f78e020b24274868f0e020b2427492230e0e010c37190b712fe26cc29b88e114120f6c843933b1ba2143c91980f7236e45348c380670d790f6e383810107b646dc91986bf0a511c1e1388281230e46dc383908701ea040c85b89af24451c1e14091b704e2461c37187070986488c07e8c41216d1c1e1389187050246dc04c914d216e1a3e071839a85931b8c081810701fa421c8db90b7013e0b241388099230e0e6c0f38a368593041c8db8103210e03f485b82c9246a027c37180430ab61a3a35ecfb30df60bec13386bd0db20b6c91985a70f3a2594383468fa16e0e6c0f38a37230e1bec033890b013a05ac512424f8f763d0a02ec2b3006a258c4b088ff12824ae49c9868f04a2093c002805d073a02dc88f81e325ea43ca4d4c5ad1a6126962f8859a9347150456149a1a24207a485e42fd89ba2a8a136c2fd04d91c6631a8718933f0ad49a2478f8f1e50aa4bfc05b22b1246e39084e88903218c24044af8de612ba47dc7cf0e5123ce5058a2e919f0c1c62788c39186080c0fe8cf6918735c41048c8e8f4720ec2db479f85c21cb446147458de2057c38ed2bb00551c6621d88ce8d2b1a5425e84c7210d1a5684184d3211d17766cd83268baf22c49a7433991a60fdc19c45bf8de61bec14b45498b021b2c3fd450b8de61f04394450988720d1424144e5812a3c821e0c43f0c6a515a15cc45f265106ae27d8a2c8083019402081aa8333215442882b903320f0413f8f9723450f06428885505ff0bfc1e090548333214442a884b00760ae428584e50332142414785be8a13142c91791c10a9242ec16f85090b7f0bfc910450983624914144914b06e2488425685091291152691080fd05fd06664288855109600ec15c850b09ca135425d825520aa499c144828f0d9616040cc83dd007a0dc49ce8937127a4ae49b487fb0d2a057c07e90c089cb48ec947927309ca0bfc92e44e585120a3c8b791e1007a4e7449b92b924ba1bc4030815f1b721392285c53f04a9142698292ce89cb4334251c5312519127e99a89fa8573215442882b904ab09549289221099a497215cc4b705710f768f091cf0976470215cc0630dea0ae21e0d22109aa49721dac02f11c90bfe17f9069097e48ea17fc4bb0992411a17ac06105c236e49a9832084ab095491d84b924e50956260897e83333e048b7407796262c541e78b108077214442b91f310aa48344259215007640dc25189a911f600c41ee807700aa480201dc3dd10a2212c42b8855241a23cc8f9921500c61bd40cc91b100764814066c4e5019900ee14786cb04aa48042d291170782460417a89ad25ce127c2df803b0a1600f487692110a1244fa17ac9a12401095690082550cde175a12ac6cb13ba276c9739349093e16fc17a850b0a1a00f48c092112102095489f419990ae214442a920d05fe4814337819885eb1bc49b6419990a2212c42b8855241a23cc90a91f30d960f7417f9205033242042868549093d0666428885705fe48141ee884b242a47cc42a920d007e0bd490883b5227e00f42df899f033209fc2ee4199a42a0ed489f803d0b7e267c0cc85dda302500c90041998782445c33781990bb90ed614483da85eb214442b82ff240a0f74425921523e61b2c42a920d11e61e8c285849f1346269450793690e321d1434c87fb06ca0ed489f828905e90ed6428884b10ae215490688f323e60f741da8719855e0ad41df913e85ff0f7442b884b10a248548f986cb00c61bd427287190e521f3c3e1921124260bfc28880371422246a38cc3dd10a2212c42b8855241a23cc8f98289227e0ed415982fe87bb215c42891f310aa483425d920085ff040c84042b98ac21ca2066c28f0199018e42b88510e3a0bfc15c8063020b480425d91f280c70ae438c83dd05fe041438e806310ae1e7c0838691a3ea12ec8f442b98e320f7417f81050e3a018c36a88511b761e7c348884b0daa3e7408283dd0e32018c428871d05fe36ec3cf88551b7e370408381010d16421433884750572382a6e0c8511dd936fe3cf84bb1b7e041c9264dbf8f3e37943484dbb9b76041c4bf4dbb899a1304910497fa45e12ec928471987ba0bfc082871d0da21c6490e84c1020e489a38cc2ff0e3a1b4436a8857109637021eec10510a2215442588570d7a1b5436880630e3a0bfc1ee897f128236ec38c8f811b7e12ec01e9201273a499a6dfd1f3248a47043a3c371056a08a238cc79f0f4236fc38c8747236936ee6dd84bb23f6454c78792609b7748748dd914909824e4c913810321150f7617f871d0da21b5442b884b10a20f746dd8dc123de46ec8a4923f08e60dc40d883e09b8312ec8fd91531bca49826ddd243097649921eec2ff020a1c74031871f0daa1af442b884b0dea21446dd8f8107ba12ec9008de524cd0f7691091f3248a47041b882b5045224dc95c81b107c20f7418d839d095a242c8c54dbb85fe041438e80630e3e1b4436a885710962154428879f0f4236fc38c91b5225e46f41b887471b76) (ReplayFast.packedGroup 6 0x22349e78441096a12ec82084a9203d12d6827902109530ad439243758aca0b2625d84c7207d0a361e0819b1356001409484950f9e1c8c12088871efe183c2db870710ae3e5477885cf1641066e405858082530b24268406b8d46005419e8dad086e091a002c06b1e66417c0028861205e216c17f884b12060a341e0880b101a0dd4094819b09520ae41378f548953168c24b8960833701ac26883c1051a240c799905f000a216c42582ff10c240bc405880d06ea04a483386590a5e168c831849711262f12094c6a3004a005424984950c76066c3118247202a04a40a3900706de2dbc456865916e104a635180150336091c80a818b0252401c1b7819516de24f44598b1886eb0014351806b1e66417c406880b10c240bc42d828d0782009400a8bcb16da125c5e0819b048e40541b78149200d01ae002828d078212ec269904d1096202c4d489aa800b0f0400285a100d616044d5406b800a01ac25483750a1e3ccc82f89030782124c24a863b096a188c17f86590b450dd6254806b096e1a8c3558f3320be1ca4002828d07821ac42c08bcd179612d417f83751166168c3af833d171d12d642888b520ce20945e744a980d612a42c08b7a895301ac799905f078212a40cc88390b02168a254c6a30d5612dc799905f0e520fbc817806b051a41943658005209612ac25490670fd212d4448882b146228e49bf89430ff64c541b8901d04e6405225ad04b000a419c2d586a30d5612dc799905f0e5201ac26883c1096a0d24781826c896b0fbc438853f20460e3425a8581179912d635586b10f0e418c3c888c90b022e3c5e7827d16a9126e199838d81ca001a035c06b20ca0a342c29007093615ec25b86a30d563ccc82f8729000a16841e08025002a12d417f81490d561ad41fd902f10e2211c1ce857d05060e348118e1508e62e8c5ce8633915a2ea22bed02f20ca009400a901511ca062c0a144b5a0ca0a342c29007093615ec25b86a30d563ccc82f87290d96001482584ab1206219c428863320ce1fa409483650afa12d480a457d803a0054141852d204640741d1931512924c1423883d8896b4e74259c93d26d21fda094c025002a0522035c06b116a0bfa035d065051a1614803857b096e1a8c3558f3320be1ca445586b10d561a8c012801d002a050c0a4840504820f5c21f863b030e1d7ca2792f7288d0016146806b120641942c08129178e125c5dd80050cb218ec9654005851a15f424b83c117aa189c5eb8a571e66417c36584d10a7e412c7708ee509122f6432088ad03324c9c83389eb13de1bb43f4860d11d60014398872f0f5900164fc898b135a12cc00284b482530f04146806b09a23ccc82f85810aaa125432985b7025206642d18497178225865e188ad1789168e5e68bcb115a2f3a1bad0650d46009400a82411112052442e9007202a16141ba8b668b03125476b406b878212540358ed7135501ae14684bb20a2125476b86a30d5612dc14684bb09a64134394858107822f345e585d514fe10147ae902d16f601ac5c785a312c101ae25d84d3209a22cc1e7819920a61fa41d1806b203609cc7c745a38976134c82682c9096e1aac0868de51f1d0a3625b86ab0d4640e481e84c7207e1ca414685a30692407a4d5cf5717aa171c5e549a9892a4ee24b0c653092a50f42db45a3862a12dc35186ab207a40e4263903f0e523974146d03d2072131c81f83c112c2066482285a312fe1754485903d051a407c4b082ff2072131c81f886708e218ca4bfc49527722f524b0c28d203e1a8c35583c10d621ad44b086e7173a22bc18e831b17ca2d04a278b5a92c30a3480f84b70d461aac81e9039098e40fc39485cb0baa24544598473151210147ca491597462e544568ba9093f1954094428da07a1aac16484b72072131c81f810d1f1e1a8c394827920320a3481583c10362242c23a82ff0332216c8228f910746127a485c495173a29e42e58671172a06649db8f54878324541e084bb09920b2476d890a8acb40e42aec4d320990f0648a82c90aba245416483c11dba242a1e0c915059212dc35586a311f2137c26a867b2442486c0d78729078211d423b8d9f051a46ca1e0d2210d621a8c01280150aca23545c58ba314f210140e98961243a1d7ca2083c1101605224b0c7410f422cdc19f91b287b70f6c5c7491592061344485c67b27ad0f6e40583da89a3134481e904b0972415a268c90b098a134490c490b9f3e488a481c8f91dc51eee39087378bea025c2774707892a3d82361c467256119fe32686c28cf7124c24a867b0cfe188a35ed2bb2739056e03082e102b636e2353d21709a649242e1825510b60664926924f06e21fa403542c985921a9a357c4d713cd1a9e3539039098240ea353c4cd09764122164c4d505911a3e3ea87288c673e547a4902f10ca40c219cc4370671169e19f823105a904a624a81288a93025c27545298ab6136a287c6371855026e393809b09dd136e249865b09b513a649089cb0b11136e0718534890710dc24143e18eea14ca1edc4950c650b2626d84c9242d09961028201180503de34e86a70ebd01ae366803d1bbe1522033c2db05c60b8485b806b230d010637180430e0e03dc25b84c32446040c08380fd210e46dc85b82c9230e019c8f584710082245411f824324661a7415b890b20de3672033c067216e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d40049120805f001401780fb036700c408391d7097a46da07dc02f096e001435586a30e5206cc07d84b70d461aac39480050206041c47d856705aa41ec8db805323b106ce25b86a30d561ca401780050366040c08388fb1e2906ce00280fb80d603ec3e2853680d7474425c91b6805f001425b86ab0d4600bc035872911f61ee43ab8b0902520acc0d982ff81ea14da0d9d0930972421a094ca3d000501ae00a801d000a12dc04e818b0d5600c408180fd00d612f434a9145216e00d404f82b3076624dc49d92b9120228bc05b9187213e269c13381b5073a0b6c004911c80d71aac00e923122ca4264862803d013e0acc6178745127646644808965134e099c05b948705b627cc56d402f862a0014017803102060b545848067097a1a5415b923280cf459415a927c805f00bc25b86ab0d461ca4257850b0f12095403384b9000649ac01e86cf056a4d1449d896508ee0c9a033d1452466488c15a8b09136a2c7c2a0942d1651014e2888b3c806300c491184bd24d100c626184b9246100be00284b70d561a8c01887291656014c01787990f15014e18a8015003a0274355810301fa0b54584831d06322c5c587845b061a0c3c4d3841918c500c618a8b430f12294c18a84890ac21f84468885b10ce2144594802f00624514919806724461b2415a83230a821e3c29d896280631ba425c800324d649bc9019271007a1b3c396939d0fd212c2017d26d097248d2002c4b70d561a8c1e08129000a0a340d980310e5212bc47d87890faa1f6417f806b06e60cc40178b2900a612fc91992350d920ad4374872d00ce4d1449b893b142a25943b288b10641014e3ec86ab003a495402982b5134e099c584846105460c3c07c82d486e704a4002828d096e1a8c35580310e521f5447d801504820912018c005051a1c8c0184053a432463492a925700a60ad438e8db8866306cc0028f8d229d0436174826c80d706cc00291b7097e4712018c005051a0cc4428885b071a04340d9803100d612fc92d92590d961fa41b9918d04e6137c8a74373a4b21fa49ba87f5128a43dc9bf818106ca1fda0c0c025002a0502035c005051a214442d810d036623e4012801d002a486491c923700d64514296918707521fd42d085ad21e244740c2818108c64c240a0406b8366001414688512472216c91b87e909be0432018c19b03160014146833110a2216c455838d021a01ac0d988f9003a00541da8373006212fc92d92590fd2137c8a7852d231a014c4be937486e706cc002828d11f204a429f801d002a486491c92370fd2137c8a2852d09aa461c1b983a307522dec31f85a90c4e4c9c9c8858889bf00bc9ce86cd06e212ca1dac18b000a0a34198885110b60e3408681b311f20e7426f92370a1e0ed48a2450fa46e062c012801d002a14b426a836506e6052487844df873a062c002828d0662214442d838d021a06cc47c801d002a00c425f925b24b223948a782830a5a47148c685db26e9135691c8a19230d0cc646a833089a312fc87b433185fe01ac26f88b309aa245424f947d09a236dc012801d03122bb40ac833089bf0bfc1c6810d08ea2e8a1c6c06b000a0a34433840105fe0e3426a8ba311622fa226ac8b30c6513465bb88b317050e36002828d10ce1014200885700d609bc18343318366001489084bf223901ae3518005051a1aac1e086b10d6a1b9c035810d10ce100420282ff173a22bc5f288cf10ae09ba086c1b3000a47dc25f91ea80d706cc002828d025212dc355806b097e135491c833104f204348c3914526ea00bc4a28941273a48dc42d84d105fd0cc60d9800500d612fc26a92390d6a0f0435186ab0d621b9c8db833111922e744bf831d06362d045ad838d289e2e044128be4866306cc002806b097e46dc26a83cd0d6a0f0435186ab0d621b9c17f887108e61e843cb8b9d246648d419888851b591356002806b097e0f341e0828d036621440cc84d10a1e46da198c6b10d560cc2268c3c109bd01ae002828d03660f0426888510332212c26a806b09bf0d2426f406b879a1ad435186ab0d621b9c8e2829308e61e5c5ce925700d60cc63c3843b0661135692c83cd04e609e48a791c506e211cc5b68f8b173913461e68005051a06cc1e084d124b2216c17f84d5231a09e48e2850f88e612145ce44d58366496c00292190062014c9ba894b279606b403944d18366496c002921900620f3435a83c10d461aac35886e7051a12dc09487f310e223240cd8b9d1796125c5e0818316820c748e28279021a46348a786bd26e906ce002828d078206cc0cc89a906eb066c4d541b3800a132426a8d9f03660a3425b86a30d560dd439483c11156143c2e784d1234a3b3453f44d18b96134448a8bd71162127c5f4450f91562a148d284df88ea2e7226ac005051a12dc35186ab06ea1ca41e088670802101417f84b509a22a142e9819b1795134645985cb122912d635886ab0d461ad437385d515110dd6002828d0782066c3918b210b9e2ca2146cf2d0992137c26a921a800b04a4002828d0faa0dd479744a98d8e12a2146c0050f1204a43518015051a40f479787cf0fb21f0c391824120c2408c83182450d8e1cb480a84a9807a0ad43a18a1311ce267a146c19b05fe001409483c10d46005424a89ab06ea1f3c3ec8723051a0904122886110963e3c7ca85b70c1e) (ReplayFast.packedGroup 6 0x602115d23704ee4a120c0c0fd1f12431c3d08ba281f7019c004800500820a4413f8289051e033c01791ad226a45e48f0806101f624dc95c931523be121423a884b23ba0dc41208b6281f700240028041051e0a2489a80cf23b208ac7d0406780120014020829104fe0a24147802f10b6214403391b7235a44d48bc91dd23be00f4030815a80cf0104428885b00120014148827f05120a3c067802f00ce1bc407d8061030206cc4a28941050245148f592370d921d1a140c009000a0104147827f0522214401780cf0512216c03386f101f601840d989451282060424486c704ee429c89e916b22da1fa41d185310f3e45a213bc2b5005506ce6dc825103664c547888531216506ce945853121950606919916701724824942803d02b71af498a40fb805e0024067800500820a2413f829110b6214403386f102be25144a080fb1f0a48ca07dc02f0012033c0028041051209fc148885b10a2019c378815f128a250407d86c9056a08a405d8dd323d503ee0178009019e0014020828904fe0a4442d885100ce1bc40af8949138a4c140648025003a44f48b5916d07463df43f4882d0b4211c41988a4081770ad43a24067a30e45fc896919b233e4684367803d133e0dc43f484b28083033c0178009000a056c0208789017648c4862927d0d8e019c3e387db24fe475c374872d05c611ec07d8181142e466424c894104e2267c8b24067819e02ec93e815b218a48c40208789005e0024002928100ce466408181b321320adc378815f128e259416f8745064245942398285240d019e9188009000a09ec13b8271240e475c8b2847300ce177401540bb80821e240ad80cf005e002400286e3097a42dc91980bb0502461c13d827723d646dc1928965130a11ec91a87c7247611cc193433183160f7a192c02f097a010437180cf24661afc3c48a050e090a063c48009050246dc16f891902bd0a063e58341066a48d41758b32817700bc25e8005001201040ad90b7019e48cc05d9145056a06ca05dc6bf0dc61e241408271236e23cc8c3404182b6033c0178009000a025408181070aaa06cc2af80412462431493e909900b600dc15b8511013e02ec53d8bc111fa08149de4041805e001425e86952466010415b879d05aa2d12191c6510c45060693e872d01f61d9c8cc8a1704e214ec033942a82b703f400240fb8dd2056a067c00502061554017800501fa03ec3c487cf0f7a1f4c0d98181097a1a540209235216e451402d809f05c60ecc48480ce8303426493f9281218a11dc02d809f05c6033c192890f12cd03ee0028009005e041c0c083230d621a8c3af80fd08820cc416890a7228a107c15184bd01f645948b7868d04fe11dc5a582df22590cc60048005012a00bc0128015050a0a241188141066212f40204331a40e426488081e303462972191d135051206ca0c0c6b10d461d7c00281070882088c168841f0d621a8c3af800901f61a342af810c81f71cec00281070002002404a86b9004a005433d8881108603d63698a9c805f00240028025002a4864017918d04f609dc138827f23ee47148a79253007a133c92383311276240404a80fd020603d485e908f0f4e1e7404f82b324ba495405b81e321ee21fc2c0814281eb040c8478471056617741d9402fa4320024002802f229e03d48fb828b0522471492984cf0dca491c07e8103217a423c029c05302bd03d61e680fb0f124864017914f0d9e00f41248009000a0d348e282950302497423980f512c625044cf8c2f24aa423c3e7832281eb0c9c19282b305be423c07a90bc83031e243e087cd24ae495417082b5070a267a07dd219005e453c01e8009000a03ec92384cf24a60a3c14891c523ee025423881810f5649740cc885b24b649641d18371273a4c1c1ec4181a3ee47142388a8903462e8c87b88d510b6060479e92a686630ecc081908e81f74864017914f0d9e002400280fb24a60a3c14891c523ee03f408190bd211e11c416f82b3272606d66cd831e82030e8c47240fb800a03ec08391c481f700bc8a7800501fa040c85e908f145e014e95d83b2805f4864004800505120a0492991c5099e1b9492380fd020642f4620908e801312dc35586a3002a00241228243005e2104394402f80120014029802f008248c2017c005002a007425b8053006203f408180090d461aac0a882fb005e027425e919921321bc4862809f152e28dc0f190cf036a4402029c0150012007435186ab02a20bec0178005096e027490c9253231a133c3729247152e040c07e908f217a078c04f90f7146e06d44d0402f800a00bc0d99219238a494c08384cf248d00be00a86a30012090c25b86ab0e520d1c8e2856100d5002625b80050d561a8c01792190012494c3948053238a1f5c08381010fa24974a169247211e149c339850d1781014e25b86a30d5600bc00492530e52453c002805301f60acc15a908f24aa0c8e07a87b90a6d03ee18a8789229e4864367803d0d56007458493451276259419182db04ce463417082df24ae42f43dc80f505a9014e18a84b70d461aac017800924a61ca48a79219000a040c47d8567211e0b5492a82b300a50026017914f243200f400a801d000a12dc04e818b0d56133c9238103020e03f484791c5217a0acc1d9809f126e24ec95c8901145e02dc8c681e3134e099c87b839d05b6)) (q (ReplayFast.packedGroup 6 0xdc403080ba805700ac0048053098200dc018802f096e0014433869100d611c48da40318012014c26380370056001425b86ab0d46041c081803100661f5442d8471036221448de9077237e1ca4144827f225e45d401a8100806711c48dc4031803a00140838103007203f40048053098e00dc0158033012a00c405c827b237242e484491890cf6027c3788a370406081c5424031820603f4083803120fa42bc8d3828904fe216c7cd917b23e21bc40af92bb284500ce0158009096e1aac35180330d1e00c2019c015003a001425b809d0316040c07e81070012014c26380370d4602e46348197237242e4844911f21e6016c04f85a503d2045c0f18213006605748a38917048623fc9ef4053806e001425b86a3003a00540658053013a040c08380fd019e420c8d990b523ce31a40cb911921de084c8a083fd0489014e01b80b72436032c002810523ce0a2c142827b236645048c186e501fa040c85a80532105041601b80cb000a033e0838471236502de0658037000a1aac35180cd017202dc8d940cb806e12dc002802b001200bc03591b310ce02de23891e6806f00dc00484cd09a612ec0158005096e01ac083924880d71aac351859e806f00ac00484bb09a6133400284b70d561a8c03580b7020611c40d891c720f21f5401b872910b60a2413f8851239644c48bb8101239902de23891c280d7002426684d3097600ac035924910ce47d2035c005003a040c01c806b0012134c25d91a90172471a035c005020603f400484d3097600ac25b806b0172424485f8037013e015c142827b22a2463c1598c2f00b20b7c49b893b120e240406581ff016d015e848809f006e122400e801518d2065c89190f9026a015c08b81e31226294446b40b9800a0a440ad406b820603f426984bb096e1aac35191f920fe42c43ea867b0e52216c04a828904fe21448fe84b51f3645f48ff94230636016437789de80570024002802b00d6041c0a3815b019e019c25d84750171033e015806b00120014083814702b6033c082406788ea019a0adc4b7000a00740cb801518d2002435586a30e52218442b856d0b3616f44d5406b80120014035828b0522051e07d81470976134c23b91c6828f051c26384772365051e23b91b880d70024002806b020a11c41ee828f01f703ec25d84c7247903ee91084d324bd033e0158005020e11c41ee406b8056002400286ab0d4611d401880cd00d602e623b91a880d71a8c3558031019a12ec033c477234d00c601884bb098e47b2018d1f909a6479a015c009000a095401584bb09a613349248031051e0a448e1847323e900c6004802b09a612ec266924904aa010423a91f4805709540048005005e00c402084750055010600a801d000a12dc0048c69032e218442b85bd0b361a2c4d54031805e0a3c148802b08e646cc26091b4805f00bc90d84d9242d00be26384c1244900ae34884c123cd0026017804100620024391802f000a0024020803104fe00ac8c3806124460a44033828902520a3c03580b9019e09543d58ba3028e212c91c9315266603ea0a3d2371f160dc45b740fb804a00541d1913307be0d941b7818b028243c2067c85b10a248dc91c837101774c541d1933307b102e60028009005e0104018829100ce0a3c238806a805700bc0208009000a00c41488067051204a4147806b04fe12e401e919300c202e493580bb005611cc12a819910b649c40ad926e805709fc8c9803d0d9e0a3c0128015019e00ac18c84ad033625144a48941260a06549ce822d21f649bc1b2884b028e49c40c583a307bd00ae37880610d621aac012801d005624dc95c8db904a227ec4f2926d05b60e748928787093e02540c240cf8de2018435886ab1746033c01582f5168a24dc936833d257226c43c340cf8d621a8c15782b30ebe424c29088c908763b3c4458b8310960e8c93840bb805e01040048723006102e60178041000a0024018827f0972464c030829100ce0a24094828f00d60ad413b893725724c5493884710e461cec42885690301019e8f584b9240501060178009000a033c020828904fe0a4407d806723d645fc904913d04ee02ec030893721664ae46dc828080cf03ec0338009000a01041488289051e033c01781b30172459c8b787a108e608a43e1816122d108a62428ba2817300bc0d9806101f6019c06780b924764a2413b80bb126e433495c8db9094502e607d806700120014020829105120a3c067847301720ad43d0872303032e8c4fb8b44817303ec01781b300c206040028041019e48cc42580b9262a25144a08c2f0f1906ce07d8067000a0024020827f019e466c8d187a108e60a4414784850e462e8a0c0c0fb00ce00240028041052209fc14480cf0302461c8bf912d2336467c8d186c706e208a43d0893d09524da434c87f6830303ec0338009000a0104148827f051e033c01780610de208ac4a2815f030206ca115c29105122504114916f056e0c82114c22b064a1b3415a827704520dc48f54321a2ce44f43d084731efe2e8a15bc9410f121f0c15b832102c2459a190c94104560c84192d2331e1e4822190c94104561b3429d82b50e5a1d0a15bd23522d209dc9414181805e1bc400480fb02be01846dc800500820a443918199030242cc140c5312415060601786f1001203ec0af8067000a010414880cf08e6) (q (ReplayFast.packedGroup 6 0x18bc2b7809b0b8617d42c58bb3138e4aa46db8be50c8a043423a83b9269e2e0440d846302d64dba086d0e923fa47c40e184bf2069026e0028bb301362ca2067c8130be2198a066c15b019a36dc5f240cd82b6065c0298bd50336183c95e8b81159600540128021003a04d40678b1d0c6205fc5ef88af0772291c4e4810d0199066e0ad81dd177104d60bf80fd16da065c565842f02b61fcc09a8b4100a62f54565843f00b61ac435185030c6202d43af81e511123cfc48e88ab116a183c9548be5257a0ee45c0417f81fa2db40cb8acb085e016c012801d002a00840bf8b1d0c6221043dd8b41176602d4493810c832f2a141048aca82b711b4136410d800a170c02d85f10bd62f2c5ea84971b6903f62368acb04da0824542805301fa2f52029c4950bd6195c02940fd88da09b45658209150a0d940a080fd0b4209b402d8db717ca04344128b8107e205ac87185ad21a103f61e683cf01f90436565815b0d561ad4136805b21d6211c231810c832b11043ab8888830311049d5417f8ace00de31d803682c304146f09030805b0264016415f82fe17020aec34f28a1026e2fa809a8283009400a84950292050440586391b41056e0a38b9d165210141048a8482a322ec209414782a223240ad81470825056e9ff834b165105462008b28828f2ca446481468207203437540bb88ba1fe202dc0bb150a016c5b6812d1595016e56580bb0246040c02d414786920fcc24240fd97022ca40b58095039103362948bb2817702ec2f88bcb019a03f45b640cd87fa03340918129083a043209acbc10aaa136a094c80d022f10fc1ca41059e92132c26b91e68207125440c86390b3904062b594b081fb04cc56540cd959602ec09180150be223245e580cd02662db207dc5550a45033e249875d018a4b82066c43707ea46949da8485083a0d0c58540cb812e156c27540bb8246066c5e58acb02662db41fe80051766025c0e940b980622bb41048a62816f1174577409f8e421f92035c3fb04620e5a02ecbab0a8a2ed202dcbcb025e2a1202bc6410bad010698d8674807315ac2a440378926519a018c03114f207f45594031840607fc52e402f800a00c4017839a806318d42ab402f8c6a00262498495001100ae19592de801307741914005803a005425b8005001200ac01780310976131c01b804100b6027408380fd0206128401c806b237242e48448057050a09ec8a3918905660b7c02e831e80d700bc0208005020e00dc05c915a80b7010401b802f000a1aac351805b019a502202dc0370082002401884c7097600bc00286a3002a054433d810701fa040c04a8f89237242e484481bb03820fd488f90f3048a084c8a3404180120dd401b802f000a12dc02088d300b6100c7c4405b803a005446a809c808312547a6802f000a127c01b89a90ca620fc35886ab004a0074249810701fa0b3c29e817f0f0e100c04a845b22e2106450140378056124c24a80370c6a19340208b950b6e1a1c455819902a2188a020c02b0012171c020405382da16e201bc02b0012014c5ce4031806e00c4002802f017223247c44037803a001401780310056002425b801500b62e8c39180370139016e01580310012001425b86ab0d461e24394809514f217542e983db173900de2b6818b121500c6017802b001200140a88031006d015e33d848480a7173c020c19b171d00de90d84b70d561a8c00e8015020e03f408191b3216a420c01b809d0082450412282fb23060b7c58b8b0f07ea3cd2020d1b30d5600741d982b3162e24dc58492b9087228bc63189a7230500de081908301fa42d408391b324361aac00e8095006e45041d982b3126e24ec95c8965145e0c9c18f91830f4e0b6c07d92f70cf63c0c07a4037a16a46cc90d827114d2460a018c02f0056002400284b70d46007400a84d30062027408380fd0206471c85f9091006e463c16f804122a20a148fc81b114f229bc4c08f35048d010615981b5185d00de84891c704f609c48fc915103620acc53c8a6d087211f420f82d0806300242698151005e00ac00286ab0d46007400a803122a2041c07e8095238e42fc58b824505f635dc8c782df161d00c600484d3006e00bc01580050062463c355801d020e040c04a91c721222c5c13382b313022c2201bc00909a600bc00284b701fa040c04a8057217d00c600484d3005e00ac00280311276259401b91c7020603f484890bf0566071201bc02f020e0012018c00909a600bc0028031020e471a018cc2f02064242017c009006200bc25d84d3099a4922018c02b0012001401884bb099a00dc1448129051e0a4404a8691036229e424288ab0d4d00de004802b000a12dc35586a3003a005401b40318056002400284b70d561a8c00e8015006200de04e8729031650b44858035869e4fba018c005012a00c4002829123ce485c01580090cde06c4542939b14f100c600480310982001401a82910d2209540048005012a1a2c33881b1150900d601880090056001425b86ab0d46007400a809d0e5201040c5868b121600ce1a78484806300240158005096e007400a8031006602740c588d311a2242a019c009098200c43e692270f8248a43c484b7000a01ac8da802b051209fc0949185056a0bd2018c009098212dc00288670d2200ac35586a30e52216c144827f10a248ac0949185245a) (ReplayFast.packedGroup 6 0x3c2420b8415263a228c3b781c484f315bc31f85b0812710ec049416f82ca05bc09241278cb213fc3bd8538800b0014093400f800a003a13bc0050d8909ce002874a84db00147914267800a3c0212ac005146909460028f0482f300140bc4245800a2832077c00501dd090e0028464845b00146ed40eb800a03aa115c0050b250646002819081d3001407440d3800a034a0a7c005029d063e002818e80fb001403e4229800a1532109c0050c41076e00285de838f0014a4b413d800a04f20e2c005291d070e002944a838300149be41bb800a4c8a0a5c005029506ce00286ba804f001401341a78caa069a0cdcecb1329065e002846105460d64963876d03c2109c6148027138232820a0c0370dba32dc0ff8d42824b001405f8f1a82073c940814107800a1b6409241039d363a842e48c5a80532b0c6c280291a11040665b87411a3900de01b8201040e32ba01bcc7d041a34ea004c1bb10e900160048005006e09b202dc0e1290d002602d800881fb0a8c196830e806f196c01b405388ce4bca01bc0370926038c29e40318a8e010427c402f8cae057a004c009005e014a004c19700120014018402f800a03f40d94005805e4d74002404b8cba012a079c3e32611018632084f880bb117428440558ac214da025c8bb26410016002802f805e014c16786d2807b0cdc767402591920902010c1db0851007622a898e802b10ec9c14005800a23248d240059192001494381070d46009400e843b19fe100c271822f083a28ac0818140800b001400a80970bea13aa00ac015006e00bc02990130da500160028015006e0082002c015007a1aac351800500aa012c02e87288097012c09a405d90ca235202ac015006e0bfca10404b805e014c01b85472026066a01ecf6f00290086809839a802b00bc029803701e600549c584db007a040401087cd0876222c42f81c0804300bc02980f3002a00f401b8020807b070c02e401581e600dc35586a30096084c00a87290043234c0e240158802071c10992270452000c01e86cf2496012c00a802100c209fc13c905b23a612fc02a894d018e425a030c1c70426489c11480030d9e00dc93c924b00964654030822b051e474c6dc894512824e4c17f9096845708a41a48292845300dc0e3821324f2492c913804b01e61a8c00a8283048e0a1c13983bf23a610dc8ca905b05c212fc8b88b4e842703cc02586b10d461d7c0f587cd04260014435848484271c8c58d404b8d621a8c025875f02030d3c080404b838e03cc01b924b24f2489c93a84bd0426040402591d28427492c91384bd06922c6a0e3c73b006e4e2c7bc40f3806e124c299865b01e600bc02985f50da5040601b88cd0fc503ce01b84930a66196c275802f00a6025c369402f806e124c01780f30cf21a0429940f3806e00bc249810101e507161a787e0832f00dc249802f020319f4a0f40f3806e19fc38c843b005e19dc96584210901033623181f6806f00dc0298635006e014c9d9803700a62344079409b813611d423891d48137481423b91aa80b717cc01740398a56183201bc03700b603f401c405b806e03cc1a786d308ba0be201cc1b3006f00dc02d80391156065c26d80f3019a3d5201cc19709b603cc3bc8101013619043b081c7149a273433a81c50b8600e20e3d2fd15c6226a0e2c6750736170c0024101832e136c36981010a820e6c3dd80f2820300dc57982011575026e0cb803701e607140808673013500ce1fa8032813722ac10987e501361c845db800510be2f1400a8021048236bc0ca8ad7018e2dc40a08bcf168e02d40e3421381360d34597410181e6026c01b8bc5042615040808bb6842703cc04d803715ae2f1410980b50eae2d1a109c0f3006e026c00a802115ae084c3ab80c6842703cc3dc8197013642348429095097a2edc276809704162a320e3c13320e107160e280f3013604060808b2e838b08a4079809b006e2f140cb8bb70a82084c0e387c90f8a0712109c0f3026a1f049179251097e41720e3c0f301362edc5d48197038e2a341028212838f03cc00281c721a508a60cb80f30136081c109c4db160906ce559820b14f1065e2b080f2806f03cc2a9803701e502e682380b920a9057e07086c281eb22ec97440b9897a41aa018c03101722a4a079c0f301ea057c32786350365057e029819701e71aac358878702be03cc24980e50a6a193402986d318423d52101c097022107169179251097a49da0e1c5470a822f0a0afc6b10d561e1c2af81f904da03d435886ab0f0e057c20d81c282bf1aac3588787066e116c07a852f03f2156c2af84e302bd070e948886922e1057e012801d092a10ec96586390bee232470c847f10b2057a079c4930cb603cc29a41b591924c0207ac6b10d5606d43c381f901ea0706002839a81eb1aac35881b50f0e156c275809703f200bc07a41b5805e014c0cbc1b508d6065c45a8310832f06d447b81b508d619740cb8025003a1c320dac1970da506ce45a92cb0842106c2ec88a483372bfc1008ad0832f36dc32f826d02ff117c271415b916a51f209ac13520b212f4265903a828f219442a826e826b485c3579248821b4bdc8be40fd841e083452e40cd869e4f9a04dc561092619641f0405b8c5618a455d405380a6051c5ce4053832e03f45b6880d02b6033402d83fd00a6033c5658bd51796)))) (q (q (ReplayFast.packedGroup 6 0xcec18a8b0d160e2c54223842d07ba085c4c98479079a3c0c17d8076842f0f7432d834d06762c341a38b0705420d3c58a842d07c2158418a92a9118a085c59683e316260c7c1dc8761164614e4786838714ce083c59343e39e060f721f0c0e307bb0d3c1edd41503590f662338eae809301242cd40f184b203c21e5c8c9087608b21ddc63b111d03b63f187330fc9039e07680e7004e05e41dd43c58e460cd41e0c29b00860a521dfc5f503a50ed631c880b118a3c243a88749111621b420b870f270206ca0d5c5730355018e0318c48876700440068184871b010c1e540fd88c20cb4a4c80fc84c3048c0f240fd88c20a8c1848261088203f40e181df081903f622084610546109c98580fc86df0ff409442ff8caa0dba13dc8b505fe202c13d40eb88c203aa13cc5c504f10e1e30993b285eb178c17a40b7886e02da164c4c905910dce1e88f7a86df05cc733421f88c2087a17dc43f06dd01864568060844322dc17d409184420242135c3f104d50dc631c8a6481e71164079436d8c7627821b4c64913fd034e20f80d2865710c41b6424d886a0da210ac2eb0429086610c824c864f114440f42e7889a0b9a18fc879070d09ce2188ed281d72cc407542698c8a3da211dc22b04e5087e1998ef884371b4476341f1881233f20f7c6d10475053e45e814e80bf1554a07805e83d713ec2aa854e8363116417c402388be22fc188401b882a0ba2009c31f034a0cc40d6846b06560dc40d28331035a11ac18f821d0666004c1b98763064d004e0d2821f066206c404a8f1f082a0dbc009831f04d2087419986b30d5a06b423587870346086c00d88651b52484a00dc1a5043e0cc40d880951e3e10541b78013043a0ccc35986ad035a11ac3c3833f03a2006c0f881ef264a0e7c0f540138026008c405885f27190dbe110821b15e10c7e10e8333067e0c540d281a3173e2abc59a8b49086a0a84198821f035a06c45cc846b08c602545d2838d16e63c7c43c83870e021c9c50f87b50a8e2e1210fc331080a06c210ec1a5066208741b78374843b0cc40d281b1843a06c453a41a591920c7c46a8ad9152a08041988b2683470ecc0d181a5173e0c7c57d8201159906960d288ab0346197c6db81ad0d661a9410f82210876129c22f82850852213c30d41a5834622b40d2831f1602080456941a3876622ac19881a317310ece45586b30d5a1a9435b83b3076a4f1437343b5876611b40d28db7040e2bea1d9c8b3115e0ecc5f08db708da06b21d9c8ab27890ea61e78355121906961d481a5173d0ea645988ad17490e365cf8b490ec62e921c2c33f118e0dd658a8a95041a2c9a1b9ca9f159a1d8c569437195a608345f0432b959a08345ed4327841a2d5a192c0ab1dcd0c861a3810e84d32a941068b68843b06c452c820d150106fe320889a835f21e41508763070d06964588be68347235459341a186aa00720a3c9252481006e00980230292006c0e981a114f9006e19881a5034606fc00d814715022964100820d0641051e2018147035b2a3c1348ac6828f051c2028a95041a0dca0a3c40307e22df45cc8355028e17d40e5814d02da2f4427983cd0d661ab435286b710ce215c390826f0dce2f844578cb0828f2ec40d781cb02da2f442e390f109a2401a00dc21b028e2a0456381d3039217d45d8832500362e640ff8af502d62df41e790e1097e438a00dc1d30bd6006c0e480230439051e0d68201041a051c190ca5f14ea0c7e0ee845d063d051e00d802303a607242f58147043b08bc77e8188828f17ac5478b9102d62dcc0a38f1f1629051e10d8855028e2e9441290d521d60dc488341ad94b20c840e981c9043a17ac0a68a8f155e0c9c55f41a3834a0cc40d181ad03a607242f5814d037e04cc5638321157e08745478aaf064f05ac0a38aa915a60f3c1aa88b11961087642a85eb043a006c0118221045e062422c83c4837f0cc45528b690402083457282cf16c106b60d281a3080a06b20d7c1bf0565068e0d18a70835b2c440998a94834b0cac0d28331035a06bc20081b18362083c1058aae83632b1c1048b98835f087410d81a10532400439390e3064e2ec41058ab4835b0cac0d2821d04360f340d681a10532402c7ff886506e223541ba41a586622c9c1058a94834704cc52c41a1834206940d781b1200106860d0902f0346401a0d0c1ad0342439a1bacb6104122a921b9c40508062c52144c40505110dbe202809518210d2e412830e867b0fbc39388728663231c9e2432b825e04c45524327899612fc87981ad10d64382192d00520063ffc25e900910d6217c8008371201509ae0b9826a864716dc2dc881b029a50e2190c21d04360a6454a431f88764b4a187c3551d590bfe41a882f038a3c2217dc74905f6229c3078619111a106439c42fb882a107c44686130e71023e047823305250bd640c848685c30b2481c42b7901a138215ac55527a50ace0719354855f0c5c9a542918c5a125c28d428b8cb64eb2083c8370ffe0a1c14540fd854603f4196830925a2041c168428f892e144a145c65511410a2604a81d2850f1dfc3bd81b281231bd43f781b2810f02440438026850b222c3078615114a4b4c0c740a3a2164ee2002c0a3008a0012141c43f101a2d92140c4410b763bb4446874f0365052e37c888d0e66052a13fc44b0c8a4a642da427b9c22) (ReplayFast.packedGroup 6 0x271c0f5c1eb16d60904420873b167e02d428d41eb801e18c419883f3167e06040ca86390fe607ac5e443f3801e18c4198848b091e02d4920851b17920fa639d8f08866f0cc40318be303fa2e6c4578bdd11560f7443c800f03ae12442478f470c761d545e489cf110e18bc5b587f30c1a0cda1eec33100c62f8c324864515ee3c345e943b59dd6291a187c46516fd07f619881fd1d9a2f220fec00f06620c3c54182cf03fa2bda19bc9c703d50c3e198830f006a0c8e4648412861f0cc4201800f0c5e018c5f1887903ae12442478437045e2bdc3248989149a00d48b88bdd16b213e445584e3250e203401291a5083a0d0c57c406386620c3c5cd845f0ff2018a187c331001e07fc6db8af6857307fc007427f83fe2bda0fdc769044103ae2f180ea83d7003c24584910266163a075c637090d003e00783b4819b194c3d185bd28b64d0a031c8bf1182104a015c657038a07ea007c0cd0cce0334338800f15aa196418780cd0b8600ac558845f0046100c45f82b926562b040c885c500c62af2015c00f15aa36dc1038a90801f0c8c5678491091a00ac560800f1522124c0fc847d15420acc3b1814d04fd003e18780cd00562b042e58ab7012e171455e864110f20c8c56785c30922123c0ec845708ca261c1038aab148e2ac41f883dd113613e400781650ec22a8419b80ea8057190443c8323159e0c3c2458491091e3c3454881d908ae261c3068a471372226c27c8aa103d62ae42a285150a26081c055873b0e822ac40158a9a86470c3c0668323156e172c5608f0d006a122454843238ab2033424588c50cde48ba187c0cd0b86296c2e885cd157a2b042b8830f07e62b52187ca5b0942190443c80cd0ba22af42e68ac10ae2175455b85c30922123c329855b27724fdc40d883f029a2aac228840d148e29244ba830f154e204c1f48629130e104424a83d30645128606685d1157a22c4258449f916222b45d0414b913e052a206c8991136206c3b0840c88b70a840d2418d891612443138588819b0cc4564818d0c4e2af43148ab9019a2b0422d8f731521116e1988ac908b612261038ab088b70cc456484ad031907ae3b080e503d5063622d818d1561116e1988ac9040e2a440668ac106622b241078f0d14b506361988ac9031a190443c8491091e122422e845b15222a840ec82051312296c5268061006a2b3a244c3311592122410284e314b506360668ac115aa06340118ab0831b2b546db84b3152103360c680cd1562127c1178a90893f033455884a9031a07642508ad5093e056477e8aaa89430334558845f09c60632066c3311592081c5488db706622b240c68ad5116212845488aab02d60332254c331159206342578ab10952081c548816b155636dc56a88b1094112ce1988207159112a62578ab106622b243138abd031a12a456788b309662b542508207019912ce2f8848b116a48ea258cecd156112be1988ac9095b189c7668abc89530cc45648627157a18a47a38ab889431914248848d104a16bc1dc42c5a90e036c06a8026831b063452d40db81b60b120c6c3b5031a2af476684ae876b0cc4564418d86622b24254848b091a3eb40c6411787ce045a066ca911556196c066418d8c4e191443c848b092212841da89c70319024e1a78092895312a42568a90895f083c55844ad866212b46db8be2895b083c6db82cf174d06360c6858889530cc41028ac8894704cc2c444a18922123c43c86450c19127e43c8645076912560eb81d909272ac4244c2cf15210ed6248848d0769121e27d86850ae20784243817127ed121e09e859688fb2b04412847c89031f843ff821288ff0534159447d9e062aaa23dc31f129d119643c8491091e191489483b8885302ac1c043b5876a274c2d8442793a627242c444218922123441285b4881b50dc49c43f3906e4ee21f4cab916762af21f1c12303a50f8604b810a87bb07441f48ab087b716342fc8590830f10fc406818687970f2c91e84bf24bd0f2e26b84cb2441045e1ac8116876b123c2488986871b1ed451192fc870f268c1cd421186520b1a0f7c71704624a8c0f78211054e200c0d64385885a3dd21bac7570fc103fe07f893e85f71c5c38a82fb1b8a0cc46eb820d193d0bee38a8287859e0e6a141c1f9073509c6138838c8027004c1e540e78026039a140c013076909ee009827a800b004c00240878026021a0b7c01302dd09b600982868297004c0a5426780260a02083c013020d065e0098196824b004c092400f8026003a11dc01304750956009826c84a3004c3f642458026099a121c01304a908b6009825082f3004c0bc422b80260912077c01301dd08a60098242843b004c1164217802608aa0c8c013032103a600980e8829f004c0a7418f8026063a109c0130451076e0098212838f004c0ed41c58026071a09ec0130279070e00981c48377004c0e141b3802606ea0d6c0130365009e0098026834b115495b4013802608720d1c2a1147501de1fe82828027004c1a783db01c601da009c1a3002501de1a780131156085c1ed4013834a01dc35986ad035a36dc17484670f0e0f740098374835b069417d93c503590bee0d288b500ee0e1435986ad070e07e41a8878707ba004c17d43dd81c6157c29b4387918e06b217dc2e90359085e17484150ac214dc3df88e1111901de1a78347069a)) (q (ReplayFast.packedGroup 6 0xdd646283748a2b156c29b44d7916a069a045c33f0466022c26b45138ac23992288c6290c4e31aa279c2a1028d137e3a084f2842b178410a8f08813f15ac04f417d82fa0c1a260c74104f9125624a932682fb05f4107820d1b6e301445882b302f605dc5f8844717f618a4071948b17ea13045f983cf0856137c22382af08f22fbc18a831b0376043c2b08c0289830acc1748415083a12f426044df8c82264c4cc92a9139a226427c86751036300c2e185610145135613e8c02898313041fd8bec855f10b4157417d860e05f426f820b0cbe142c678862909a9143e0dd92cc89ab190466082e9082a038c2878cf900c229344e686750b8617542e88cef19e61354708450f81c61584462850d097a334c0a28cf3026243fa26fc8ab056605ec071820b2916197c2858cc119c222b467c84bd0ac233cc26f850d19a605141e881312146435c87282df080e0d3486e432183760c820becc55187e522c6268db718be0ba420a817d01c61904314850f118a31740308a4d139a19d42e184d507b23d9a26ac55b09a9143e159817b01c6317c3208c3f291612f42878c5d00c229344e686750b863d9c2ad84cd899a20ec051450f987e158426f919721860b7c612834d23a905f60718879089a22ac4568c5d1c2215840be8bf718ae30c41508147188e14361208577139e1d4410b8e64828f10d40eb8355028d142e67d84ff9b6e233a279c3190f6513b674a88ad1d2d137ea2a92f6899b503c329853711c2442c26644c7895a131a26cc7330de61ee43c34363802208cc1b144b58c721a120f9c17309b100ae0f981770056140425a44db8d420a6a075c65301d5136642285bc89ab194c29b8535286e13fc26a44d7852e16fc97b44d58df24dea259c889096621c2267c875099e21da118c2310e124b32269d20311ca49ba268c1051bc1133e36d81fc899b1cd43c344c78bd23d32261c355025a3b1217ac63905e9130640684c0810f067c1fe808689830e545bc932e84ab18ec12a44bd8bc20f662b884bc868318ac3138cf2865f0a8c1ec42638eae3c22004c5eb001227a20bec32f0ca61d5c0c08eed032a18443ff823b042e20ec38786ff0fba1704036834102fa098a25fc63909fe14040d9813d0b3112f64058ed683bf077c59244bb84620d04951436386c61aa44d3432985460ca416844b9889611547b244b582f607140e080a8896720c424540b9879602e21fcd3431e9902161fc832904620214a3b44ad82e212b2258c5e90f510b2e1fa87f9101a009494382cb1e7912be2a09326895b059c01340878bd2009c04388b8895301842a280408943206c72f830c893f08c496682d510fe1c2224ad31b00c1124e6d78c350e9a071a248c4411c2108863ba87eb276207541108415105e063c0e1895a891f3bb40c7448d8ffe085a1b5c9d70856111c150836b1d95121e2438ea3115a3a920c2c659030908fe45a823e89171d6c3a781ac89130fbc40685fa890f22cc4588ec086c31c8c202916110ee0d8443a447d8dfa211a232c81b057510e63b181a48843457443a42198e4621ba007c00f04311046007870280f3003c03c400b801e002a206c00f13f10fce007869a87bb003c46d430f88720c3a1b0cd2f0dfa095c423434588be22fc57742c3816a51aa07ac45f01e9064639d839304460b0a0c2c8b51dda22944178190823f047c0368184847f07541334049847e4414024433784462ef2187c34511a63852114c8c51fd1078e45a8692831b203c400822880c71c3c0e1400f801e018c105820d0922123c1b0818d03c629dc5d38641292a274c15980e3290e3c340a68b9308422dd20f1c361059e0636007806304160834100818d0922123c5758b0314c20f743209495148e13e46108ae0831b22ac00780630c56075c2458491091e19c4339820d0cca0d8418788790c1a26e44e38337093e0fcc20a8e110fce2e345c4818d03c614521f9c00f00c60834105820106c20c3c45682e907b90cde0078063040208341058361061e22b41ee83370127117404943dd95d6298401a8afc86c3003c031820b041a08046db8aeb02fe298219bc22f150d0c3e0078063041608341008ba7160608bc54542b986c2160a142c5eb0aee090440683fd038609fe41d887084a70f5c120843f101a184430787510e920a140c7841d0fe222843b781c2842b0a043a8874903fb20ec41881ac80c7003c19881fd1736018c1048a8283d702ac39d82b483070aa40bc40638662018c5ac800f03fa09fc5cd4063866207ac5df800f057218bc5e48f4717ba07f45cd880b03062cfc18e833707ba10bc0318be3089621e40eb84f90ec600741508a4b149e0d4c0d2895d11de0bbc1c28249042a07fc1e68b7f04a62bda15cc33103d62efc19b83dd001e07f45cd806317c6112c43c81d70922123c4c48a4d11361d8415c8af7061e2d6427c8bdd0cb6038ca41430f86620ae457b833700c62f8c00781d708ce52145e9805b061d0ae619881fd05722e6a0f5c3dd0662003c0318be310f2075c248848f0c62183448e89b9138e0fcc0f58bdc87e70cc40fe8b9b001e0f74247849100c62f8c43c81d70c620cdc2258989149a226c3b18b5904ff07e413f41eb801e18c4198848b091e23140f5433787ba0cc40fe8b9b00c62f8c43c800f03ae122c248848f115622bc5ee8337177e18c4306891d1372) (q (ReplayFast.packedGroup 6 0x10d405a88cb129e4aa44ab82cf1836114c0a88c7710f21d8c3249385055a0bbc44e88ab0492206c1d3841301e631420a8c34502a1010e2af852d09fe233c62d8c75188a31dc600842f0882316c78182e918a2107402183cd11b20f3c15b8c4a80870acc174841f01c622bc223831b08f2264c954885318e205dc0bd81bb185a512419f81c505a2010c084452d8a5a157e0fc88ce843f03941b9821f148e0a7c5d6452d98b630e42168c75063a31b462282a10abe4aa42968c77115e1d8c9c2831f18363c0c628452d8a5a36dc60d455f98b610b463a8741129e232c05a8c008a5b079c467452397ea20945ff4513a8be273a285c249288d142643f868309150b867a2828d05c1120e5fb8c570266311a235cc23063630921f7c2cf18290c4e18982491e250f9e1f783b907ce31421f7cc7123c6310a1f3d1e3187900561a4801480bb00f402e820f0a590176167805c816f22ac05b43c58482203421f884107ee1fe4764852280bb159401ec20f078a00f432f805d115a082c285405d878a01741058cf88043008422e8184878b0b3c1e2830701ea0d247b143c5807a0174102855f115a0cd61058c9080bb088402e41c7a5ca208a02ec05d007a22ac0be8335012652241e281c7139e4cc410c820b19f633cc670882502a6208c4748a49169a1d840718512838f0f142e6817d007a017419a8093291222ac1058cfb195e334c7818ce1104a054c1a583d106aa25cc4bc8e6113aa1d8441185b319e61824708854d0832330419d805281db158403ec723069a0fbc3f187e501da1d440e3886f0ffe01f469743c582fa0cd4049859e866b0cd41834219887e203412083e706b21d443a48af9038e086219ac03d1156082c10288d518f500962918024814f2094166402d869e3b3440683f709061c8c43b802d0bed017601e88ab02fa197c053820b0ce201743ab84911082334c0a28cf3068e027c09885310bee125c87840a7807a22ac2208841060e14241a388d5083e30ca052c31b197100f601e8db7060e00f4102820b01ea0d2463d404b814a164a010c65d08d626dc9f690a503ba10ec02584a7014e00820cbc32d032d00f6107803c858f0aa42c9427586b2118c0ee8eaf054a10f43c982748307108c20c839481cf0fbc19a8257078a039c16381831af1045e40681168943048c094433d8bda0cf21b9c33304ae1284003427587ce20343bb8b79038e05e49b7403d807a09d4167820b19f509d61b985cd0c7e00f413a8629059e082c67c85450cea27ac95483b90b450dce0be83730b3f082c67a4373859e00f62af817d1ea609d41b983070c5208142e6820b1922151433a89eb2552167c030803d18fd0fae7668e4086e7082c1028c8c84eb05f41f59489041633ec1058cf50b9a0c1c314865b01c6158478182b319c205341dc882506e629245268cd311d22734166867519e6150429a88130a621c842f6827500a23d021f5c34f040a082c0be88d328a212141f585a48b53038459c83b68b4b16941678c9319020dcc64145a5859e3232041c0df0105168e7818ce08b3f08141dc8c828b071d443a481c683630d3c0d844d189a231521c4c8c9139d0d8e1b188b3115a317a1b1cc79116231720bec17d03f2160a015ca5502ee05ec0dd838903ba110475782d106c600aa2cec9d7175d020e04181108b33166470788b31c49166645888ad1c19165e19a877316a1164e23093668b1b1de42c64591915a39ea2c6c0e500a90aae632875f05560c2a2c5c3ef0666095c04c8da28b07160c18345858b0a22c44598d988b0b35cc4568d74832f0f9c0cb40a38ab6028a2c1d46302f914de07287790a6d15f607280fc8abf082c1028c92807f043c088803f018d05f60be80230abd15962b2857c8b031d042b6c54507fe2554465455f82fa0b3c2b6855f0afb30541008bfa8adb157c2b2c20b040a32222afc17d059e157c2b28569981608045f845658abe08141058c7e87ff18a44e6899107fd157e0be855f0aca0b3c0be45658aca15a446488d517d915a62b282011192235460345658416081416786291922324c2a28061115a190452689cd0cea17447668c8a8abf05f42acc8d311aa024c7b14557980a080460f45538c82010444a448d8ac2085c3f04375832a3bb424683748a9f20342bb802507ee51440e187d1107621ba2a6c45510f23bda2a4c0a10fbd14ee04081108907233421d880d0482210424183f70a47107457c423d8ffe06b20e0c1bb09160b5c16a82a7038208f40d644cd8bce13320bec52302fa083c268c20d17f501c603884d086c700341b141ef87f607ba0bec50302f9130e21984c2891f22d42474437880a4a7a142c8c50509068e18c81a2869711441a54221916e0882129c8b504a50ae641982b8868b10dc1a242118546084229cc6531e710d2e0a9834a832f10f40cb4107916a041a299c0c90349149e2208757111d05f6291817d0a7e15042a2820d041e300c2938bf88a47148c183452f918a15dc12089cf0ea2184c10b89388a47148c62a852d841633c2291c52302fa14fc2a0865701c60acc17484150a62238429b852f0a6a223428087bf0a5914c6629820b19dd14be15980e30cae14dc29a87c90a0214b6088808d038914a643c84f28a4f179c48d452382fa148c1058cf10a8a33e2291cc550a8a3172083c809020d148631586291989) (ReplayFast.packedGroup 6 0x384475d81471cd609044e780f7274a24fa1d3c1d705d23c3420e8ebf0772291c48f854d03ca12847354321909222bc202826b05860c846f98ccb1c5e02d431882e91e1a0acc20e8e45029a20941dc8a471492247c4ba81e513c6048c0948e2a864310144248095064218c41a28383072b22bc1748f0d0566107420f8e1d029a05a44298825148e292448f897513c637ec094827702464a94a2443838ec60c6c4578382864322bc4248101196e0c8432284c112a214fc21442c3915e21246a88d43191e359418d8763070509ae78188af1092112c6a88d43191e0c6c3b18741054202d41618951129e19144ab8d8f05de09241354383854211ec1614345915e38043a080b512a219147868e7e85871d0416143219e1a345a16ac8af089635446a18d5906361d8c21682a1079e0c7c4c9822685a307fc16888af1a390b460ff8d1d03fe19240f380951092332c0a0810106361d8c15084c112a2069429f80ab28b10a9606e8d948257354406ec2b301c6058c0b481bb0211021622080dc803f2034042812b003e01aa14ec19f0255007e00f82768523042406b8244846b1c7c11a829c84970794091843703a63a2c2f8824a801f010c0078291021a3aa2148cea9107a0a420fdc8b503f50a467548ea71c7233dc0ba8dcb0c62382c21a87411196255447681e50246264445a8405086e013413fce8b049701c474d41ef87fa0cfc04a81ee847b0edc02d846701c2058c0b485a9042306ec03d408f865a095c6ab821107da023a0f7c1ef0afd08b605580710735089e1c28479063637ca0cec42b13ae237c1b38bbc801f003c021810d044d03762f5819c811f037406b808f004d089e1138d970566038c0b181690376069c115808902120cfc6f5422783fe347a0cec27f096505e604b92be82570cb4151823c8233048c1b7410d916a05e2041c55b0105003e0078ec31b6e02ce6ca80af83fe347203dc09506660422007c00f03f2003c03d883d015d01ee41e8d1e801f010c007807b0c6210bc6db8e491c460ba47818447016a1d0420e84151d0651ac4aa89d711da26540f2812301660e144558e111d7a04cc1b78e6c81670f341e781291cd901ee6db8d1e801f003c03d80af83fe365a03dc00f085e18c402181ff0282354405a874128d62554476899103ca22d403d8d8b0232013203dc123026601c46ac8d7d07fa01e604b83be801f347c0078c8e80e3150c3d2400f8086056c0a08ce9063a0a944558475001e0f5c406824126620bf468883fd012a1a4c6808543092e47a481591a700e2319407f400f99d2010c15288ab020e345c0ac847519960504150831d085a0404562844903b2336c1aa82fd012a10140268d11001e18b4a3582ad129e25543058ed912e2264428d829100f6278c24e88f1104e01e2026c22d0d120c0c20a8c650ee1003e0a080af0166010c6658ce919b60bf420280951a2e07545628d11001e048c09584371a02125c815819d009a12ac125810c833b0f740ce400f9a2e34442b7862d19d2336c1aa864703aa332c0a082a1085a11240ec800f02323cc44c6850721c1003e66d8ce90282332c080801925ee003c08cc40505f9003e68b8d110ade02bc05980ab06aa056418e8449001e24ac4b98a21089e0eac06482eb047e329468080950a8604143d8400f86aa0a8422481d913ae3b2c08c8bbd10f621f47b88227001d0a96665814105420c7445a82a519b60f5c406824126620bf468880950d2634042a18497245e470482380ff18ca0f2a152c31d085a11240ec83cf06aa0e144c9811d1f323eac202835084ef04dc09d8026847f156c1f0423d810a143a0fdc95f10724c3c1f886170c1e1e043be82b9035a202436b888683ef0c6c6d841a7854a51220c2c5e320e5041e1888837034e041c2f5841510da319444441799dda11040ea8185047e10740bc88dd047a22220bcc6110e9e122c441848f0fe105d670580b519ed03e607188e081cf039c46540438662010a073c931055d010e0738043119a235461640e7808631b4073875718b60d1c60088c5030218e463780f908ee210404f8c4b028a319c0998151892e436a07cc8cf02f231dc0c0860f18b60d1c3ab817518a207dc2388c2d01f2054462540f98302183c0ca81dd068e1d5c40b8383100e12ec2d3841f256209dc07c87130fc907de0c0863918de30041a388411896051409990de82f307ec247826e82eb118c06d92b103ee03540ba817903760b541198c2c82a30d541a385610566038c079814d064232c40bb8c7081cf316c073847708de22ac0218c6d119e07e40a842b78d8200fa0a8cc39085a31141508c0103ae18c405a8f0318a20adc63b887902a2312c21f880d04821ceca3582ad12aa0d4c47681e502460e541fd8c2c82a302d40eb8355028e054415642b784a642949f6932d04de312c064814d0ec211920a8c3e918dd039e62d804302a20b6c15b866d18ee039c62888cf076e00bc0af814d18e20f9c30788251492273c4ba89e31895039e46780e718590ade462804282a3316c61c8c450542111c0218c6d0ac2231427f8c7710f2054415b8c51119e0ba415980e3082a00fc6008e110d8231bc286814718950ade2b0821900fa30b20a8c043069a30b2079c0df0a75010e02180f3068623249bc841281e7010ca318c3918ea311418c82a118da1d040218c0103ae))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec256807f03a1003e2ad81108017011400780430096110419f8cf70016023c0fc8e771ae2007c72a80731d42009c45584911d3602443b080e5061a096c49f826681232d346968a470192247c192807a804f20940ac8e5506aa10143248095077a3c9c5238a4d0492247c4968293089e032403d80ab01423b9c500400b808a010c007804b067e025400580dd1ae1002e0228ea7001e38e43b184550086012c19f8441012a1924202800b1156124474d80271cee024475085eb010a07440e9880d0ffe05c40b3814903821c5c71440918c9205644128b4d1a5a15bc52480c911d204442d9855b0b8e3a2a013c4911d36025419f8405046a33dc3188441172e0e74244832104ba39547508267086604cc2b786110572122c0d688890e560a9c3f982d305ae088c05581e5123a2484954896d139622741bf858f103a20841ef849d13060fca005c043080a192422a8cf7067e02549c28a4d125a002c73b80271d4217ac0e8814d02e2059c0f681bb0749009e9c28a4d125a291c04a833f0c921d8c0ac8825089e0324088810901560e3416f8f2708120d540688e550e7607ba005d385149a24b452588eb12ba291c4e4891f08aa010c202876319ee18c42208095073a122419080911caa3a84745843300161cec9928e9b092e171c2b784a280173a2c2a18043012a0cfc2028b9701a21eb405580ad01621c040d381091c52032406f802706d2041408a815707be4c14005409187da0cfc04a855b01220444205843301920bdc2858e548123156c0418113015606ec0f281651ea1012e0488e39140e382c0488e3919ee10d431881751d4e1d041998001012a115c3248405009639dc0688a47125625cc05988ab04063a842f581d103a6053409181ed03ca03244918f07137a14fc28c84f5009e12d413f420388ae0ccc0ac8825169a113c3b080c9061a09241d88355127e273c72a40b3812a034452380b316a503462028631123e26ec12540b3880a192422b8631012a17ac0e881d3029a048c0f2891d255a4aa40f692fd077a03243b0881b0a71012e67b83331d4e382c3a0809508c2162c12b949b1d161c7c2a182ab009622ac6d782411d36192c72a404b9d4e0ccc04a81751c161d04068800108c20fb412b8d5729360a4c36a82ab2142005c0238027048e217402540919d4e382c3a08763012235c467b8175086a232c4a792a912ae068c064948703ea39dc5a68ea08123382c753831905421d8c22a874110f207643248cf702ea18c421a88cb12a20ab44a7895511560d4c95488ed080a22740f2881b024630d40948e9b24823952022c00f008601146f480b3012104ae9a185eb0ca63d2c1fc41018ab6080a048c091025604041e68d331e163bc410fc80d0ed607de17482b3083e058c0b480ef03765122095c10103ee22bc2258d33194a36c4217847913264aa44298f0d1bcd04060f382fc81e7112c4cd40919bd20244059c0b303f234ca059c1ff1949024604880b304d621246528db10c623c34457844b068a0e0c1ca8e1d079a214c9508226816709ac161409186a207dc45781e70c9207fc4248ccb028204043b1827d0542254429f85e5034901160078043012201140fc80b3012207e404784410666025422588af080a007c03980f31aca323c6ac8d8f085e0d541e78825077232c45238a49029a25ac4ba81c9075a048c124837704460a4a079c1ff19d2336c68b8355079e34e2039c405066602542f581d103a605c40b381bb06520a441198148809f03942ad8f06808b010c0078091008a34740ff8a28808b010c007809100e607e40218849080a22bc19980951a86323c027831d0e8202d4318800101ca01ec783853f0ab60a0c0688d6501e60ee46c785eb03a6048c02281e5018e248c28089bd096a01c46c540f3948e292c4eb88eb057e1edc111946e81a30ccc04a949b10a2126a039c091109210144578333012a112c0f3864903fe0504080831d01ca01ec78380ab0a7e087c5218ce90ec20c3412480731a2e17ac32981d3008a031c280853c80e719240ac882507723c9c523840f0b39013e457833305b602546a1831d2052039478390ad0ab6034402782832782470447a849900e5024604a82d1067e024468e81ff05490246168833f012a03cc095833f012a0e9c06e87630636101404a8d65012217ac0e881d3023605c40dd833f012a044c50e855b204e47248ed84c9073502463b1831b012a0cfc202823511220bc46c7880d03de15fc41284e10e9e136404891e4874f101419f809509120c8406e82f19ab20bc46c7432182e624ca178cc8f0ec60c6c457833f0882214c525895d11d60c8406482f10492368c14d839b0e02150c3da4321915e214c523891f0c8a0444084853f015609f4773873b264a362a079c8af067e025422581ff19960c6c3b193851496293c47588ef080a0e9c205847901e633a41e78cdb03de1ebc2bf40f3867e02549c28a4b12ba1d8c0f38321071a101419f809501e604440dd80c902ca0bc40e882490bea0a6c1e4819907350e360f3853f0ab60e341cd8701049d0e9e9c28a4b12ba1d8c32481a505de03241248111053614fc380838c8643079c19f80950226287429f855b204e0e341cd84cb23910b46225889110f20b4442483211b2a391c7108d1d016a18c42028f031d020e9c4558e471c420a8417480e3082a) (ReplayFast.packedGroup 6 0x18ec6a8819d1ab20f941ac820318c2363a101c43f0542365c457831d10a6291c4eb8202833b35441508d97115e37dc76f846d00160c74424819d1b1e08cc4c98479079a0bf404a8320846735446cb87631bee255c17981eb8192070a0cec2a1115e21e418e864510a600745238a4f13ae23bc23c819d03d607c2113c46d0141086632d81dd09f6038c2aa910b0c45063e45a8def0d1217c44058daf082e105498e874d031e06b445186f310d907be236800b03de039423681e7119e15540ffcf0705f9070e32981c283df05c422481d908da002c31d831d109207fc68f8ccb115e19243b182a109f200740d28a47149e0d4c064855513ae23bc23c83cd03de10fc101cf77101a1cec19b839283df11b40f388cf03fe0c7466d82fd03e20254a3441df87e237bc24941db8caa18ec27d855503b6077c06f81250a49076e32a81c38aaa4eb20d9c1252675052e227851d274d049e1b686590c7650bc093877f029609b40d984250355052632c80e50291064609c813d024a4d620b8c46d02cf090c00541618eb209520a4c785073d02c62368503001602c41048d1c820b0fec08240b188da140c00580b10173082465b40b188da140c005842d063a02e40588df9022a04a4457820919d20f4c23c80f31326345c0d7802f199504a61048d1e822b11b446140e78a860a3a06ec2d51ac902c678180b0817336dc058c46d0a06230c00540a19e06233a03bc42d01cd01ce0fb808901b9019e4628eed009706543ff848c808f002c021804b00ce2314039807728ba144c6ac80e102be01ec3078047014251e44434077918a0cec08a83fd101a090403b8751083a108c1ae81c30426289c185407383fe23142898cda80cf019c025800b0cda37e419d8043085602c40eb80731c02388c1aa887903fe350c1db8795029a387441289e312e625d446f8a49053e02e45a640738162012c00580670086052403983cf025101ce33688c5067605846f58dc305fa1e5417e8de7076e119c2d48825029a10640398e111bc5058633688c528ba1c8c20281610bd6133c8b0869f0e92076a0b0c33b012a0d94202872306c217d40b081f91af905260ff80b180ce012c00580b1079e33a2058c043194a231419d809528ba1c8c20288a904b602c443b91610db6070c0ed40b18bea02c2094c1f91ac904560fc8d58820b0d4c207843f0322222205cc76100a502ce68f8399191d019e005804b0086019c652805b14d5019e19d80950e46526a025c00b008608840258067118a024471583fd101a273c30786130ac236c41a680950e4622a44379341271d02467178df3199610b41aa83cf016608547219241026624844b6837704460242059ce2f1be6332c4628e491c8a20940ff8d510166044c72140b383fe354423f8072812351746d840678086332c0ff8f0b1aa1012e021800b0122012c6fd843f118a0ff44068e11147e386c709849700ce369c1a680950e46093c23980b880cf47cc059831500cd02ce8d3834d1b4d012e021800b0166024408a842f0c62075c110810510f2111c18b82a1016a231402583fd04821cec16082ad12aa0d4c47682610251012e1108105022a052405a82a1062e10bc0ff8d591e1a39a40b3804b08ea088c1da83b882cf20946de834d012a10144549075235e005c9c74149816a0a8418b842f03ae21e42238e4b087e23141fe82410e760ab41a9817100ed045665b831719b623141fe880d147e3404652834d012a1c8c12741059c4639b421f8d1f016a23141fe880d0482273c7088a3f0e763af4758946b092e07fc4aa8d971322145c29f80f8812302cc021800b012238041e78da7012a1c8c2028161020a384a089c01b1c21024621583650166111c021800b04420c5c150809103ae18c405a811310f204541268959132a0abc45581491b860d540a382ad0e763c246f14149880a0522089c0b503ae0a8418b842b088e002c0218e8306aa0f3c0898147055a0fa475e41139bd60d342028f8281230a8418b842b1a3e044c0b388ab19d2323c1aa83cf01220c9c4a7896903de0de415e87f30e76006c44441ef8446517465241c185420c5c223895912e60bbc4498f1282cf0a8418b842b088e33a464783cf01220abc07989931a2e255c17681f48227347c43c82a1062e10ac6748355079e02442ba40b38086002c11080b3022607fc462821902cd05c62b0947b09ca036478e41679e1635620b2c0d5012a09dc0e44113822607fc7858d4282af2314068411386ca10bc31881d7088e0c5c15080b503fe044c43c824d022a25644ca82af11560fc4068814902ae490448e811d06a634cc23183c682af3c2c6c54149869a0254a2e872320ea22a405082490c3e1f7208ac317085e075c48f836b03c9044e0ff8f0b1b2d04162fa84ee8167002c0598cdb01e3231410c40d187e23c242c18c3481670d9446280ed194902c60b08d00815b278c4bb93a681230924652808f869a0254454407393c60b94920404ba8ba3bc2005c00b1d26010c0258d8500e607dc07180c10112042419f8ddc80e73adc6db8eb903f2112c4578e17063a10b471f82a10ec601cc73e831f129e264c11383cd079e398c6ee880d046e0ba4159841f1e7a03bc1118d81289101ce95e94870c7a14ca025c00b03ce00a2022c32d054608f2013c0f100f6139c0dd400b808a002c6e5401f817a)) (q (ReplayFast.packedGroup 6 0x3a2c3248159104a15bc2e385b313b224bc2b081ed01922382057ce77008e39f2048c07f0036094c68f8091015e024c1048ea8815f094c77d4091803601fc1298eb9118a010c01980471d5100be1ac948702d6036c1f280d504ee072404a8b5c803701fc462801b005e1d542b3814f1b4d00be017807f006a006c705818b008e385a00dc07f00360244056c7550c76159ca304091805e01fc01a8e550316011c731401b80fe231400d8e11082a0ba400d807f005e17c41408f090e763d1c13d80af118a384420c841501a2085401a8edf016635c47498ea11cee0d540488e3906760d8477881df0ec21b7a048c35508ae21e421882a10a9a09a411a892b05c6113a00dc07f118a03b4048801b0fcd024601780ed086201fc462803501223a6c7498f0b1cee0d540568ea910f211440ba8cf7028e3b9c099829f0542248471c896d13960cec23381210b5102b6017807f006a39dc462866d071e09bc38590a527da38e40ba8cf70ec2206c06480d5029a03bc15d8089062a22a46e54091805e03b4218807f006a062c0238eb3027239f41e78355088a34240eb8133015a02bc43c815101221e541db8eb5029a20944f18973123e25ac46f82b11dcd054643c844506aa0f3c21882a1023a25a41bb822328ba3772056c445118a19b41c7826f214a4fb471f8761103603240a68317015904e6785802e81db01fc462802f01da1d542b38139029f0d345194139806a0bf2076c43100fe2314017803501da02cc74d8e931cee0d5467b9241026624844b689cb1b96048631680350e461014a2e822306fa1fcc34988771d16170c2f584970b1215bc75040ed80fe00bc01a80ed016700bc03f80350316011c01440af805e01fc01a818b1d52011c75c40a186be04e4090409180fe38e40488e3e805f01fc017809302e23bfa017c02f1c1602e461c402f805e395462580998412336a017c0a100fe10c4467809918b639dc67b812d005e3a6c10a827b1e8e3a847548e9306960b94057402f918a075c1aa843104423aa443c8451038e3a840178e39054204740a389691d2608dc2614099919e028403f824b118a053c1048113029e079c6888099199602cc01781c71a2d02660a78e5b028a23141e78355088a10c415083170442347c43c823d080e0d3439189c31e56437c0e0811d049225a41bb8223052e02641198d011a220544684423da1b20d3465241c78c8a0d2c4128153038d053e4628355088a10c40218c010c761d546f78f47047a075c443814f18de31143f98c7702660a841d488791b49092e628820919d1028603f81b1014108f6462833b0c761d542b38def0902221a11bc63b0eaa3b42076c0ed1b9508ce462863b0eaa159c7a388870fca051472d886121b103b603f88c501d902be67b81750c62079203fc23300fe02bc753802500fe02bc0b88ea6846701fc05783231d4d03ee27d80fa844f18ec15a41ff87c6079203fc22700fe07fc012c3f708761fe44068024801f02640074227864601fa0ffc17100fd07ae2a68a4682e3232446a407f80fe07e40b8807f83fe062c0058203015e38e40ff818b001601fc3b182431d5101fe0578d711c1638e403f81ff05fa062c0058cf7086a18ec04a8a991d523ddc324873b112e059e1508319034a03242a5816712a101fe03f81f900fe05c60ff818b02e2002a0efc45702b220949c38b4c839b025496041678a7e51a203fc1ff0316002c10180af1c1638e415083191caa07fc0c5800b19ee10d40eb8d7108a6059c75488790ec601fc73b83551a7e0c140f58ea083230fc4190407f83fe062c0058555015e38e40b38ea90ec635c432484531c160a8418c8cf7086a075c31d822707e2077c2f888ab270a069400e8a4b01920d4c4ae82ef049208cc1e181d1039a107c03f8190846705bc087c10b021e02541a842278316002c2aa8e391d52382c18c8e5519ee3a6c11381a312b2247c77380ab2675089e1f8818b00161554113816f2675089e6b881e9019233dc74d862f0316002c2aa8ea910f238e42298e0b05423954113809505f9089e08581d1015617d41268e8b222a444c262900c82cf07fc0c5816683ff07fc0fc80af1c7208dc72a82331cee089c75481ff18b6382c071823d1d42092c0e18e928497382c67b84350ec60a8418c8175043218c44a78955063e23b445581e52662286a11ecea91c721d8c5a68a4713ae080c67b82191d2508de0ff81f9015e08cc73b835518b60f447058431044e3aa422888791c720c6415087631cc23a8411b8e9319ee075c0f58304846f382c150831910f21d0411ace0b19ee05d40eb82ac84673c0c0ff42279b6e07fa10cc435275d07fe05788c318b5049e18c8d6081bb202c2cd40b18c760e22057c0dd01623adc05782031b2902be05780dd81ba02c470b820308da050208ac555024d037606e863b0432045206ec0dd016206761048d08822b045406ec0dd03f206720f7c0970ac6042a0cec1ef18360374236800b08da05c62aa80e503fd03760b881ef08da002c31d819d01ba080e0718555051506be5de82231e7a0ba206ecdf9063a212460d8edf1b2e35446b28879115e1d8c06e82a1035e10fc4a78993143e080c1e68d331eee203404a873b28d62ef43d980ab044614fc1c9810b06a60324182419d9e060672101c4792696112c724419d844e05c40f7846d0016) (q (ReplayFast.packedGroup 6 0x38ca07bc02f008e03da07cc2cf1c4d03de10182cf187e00f471940479b6e0b3c07c8047005e395c72c80f700c2190452689cd01fe04646fa8cd30c56080c72785451e1a038c0fb86751ca603042e5823f1c99046622a80bb0406393a07fc047005e311c07ec20b19a503e607c8035008e00bc07c80e30ac213946d940f9859e011c0178c47015a017207bce57115a396206dc29507823bd2023cdb7005e011c16783fd015e03dc67d8eab0c560ba410f820301b6107474b8435043202d44aa88ed0232079207bc0af00fe52241fe80a101ee22ac21f880d01c6196c17482b3043e080c20e8163019e03f45bc822b0a7e03e207bc0af00fe52241fe80a1019e038c32d82e9043e080c20e841501ee03f429f80331852031c07cc5010a6903de159816905d2107410183fd043e038c03f80cf015e028444b88ad090e09041b78e9d01ee06e42e292f7274a03e407f8f1681fb3ca422a80fd023a29344e686750b8a3a7474780bb1c0d047603083b91cf103f622a8ea31d2202ec70440ef88aa33e46578cf101db22b405dc31901d902de2e285cb1d0d011e0178047059e04745fb4047817622ac05b89cf0c76011c07740bb8c5600bc08e80fd0176038c08f8561118a23844e7411f81c61154320865f18ba1d8c0308a4d139a080c0be8c5518b2151433a85cb020614c45af873b14860c54007846a823b080c02e41058772313207ec2cf18bd036e1678e0e811722ac045402f805e036c1068cbc81b736dc06d802f040603f41068cd519be3c343208cdd19b201842a282e91e160acc524827d082a33440a688e90e762094166932519ad03f606d802f041a038c2b084e5193100ce174841f05660e04a24803281db19043b187411afd036e106802f041e2fca017c02f0406036c07680a1019e36dc1068cc9197e331c667882511620ee452488e908fe0b32076c20d00ba2fc206dc07f02f9029604b88288143118c1ac948707ca05ac1e380db02c900be6db802e81330c5c052402f88da00bc04c89fd01da0284077c05d06c503b601780ed13fa028406a40ed813200bc050820d0c8227f413a805d02fa2fec2918c0317fe18a42a2876304fa154c39d85c516be2ff204cc841005f0264057802f116622c4053c20d1a4100be017820d1a4232ec18d82a1101a0ff403f80cf1a36345431f85c50c4e080c68685450e8219d44f689d7035d00be106843f005e01fc0748a471492275c47480cf00fe0ff4406843f005e0ba4159841d083e3cf40a6816906de088c13b9449015603b46598cad014e32d2076c42d062e2b72074c06119d60ee468c40af918a011c4e7409988da02bc45588b101d202641b140e9887e1f9c06ac05d041a3012057c0af041a080c02e8c04815f02bc106820300ba19045fd8bef1806151426040af841a03c442688c5101a01740be824117de2fd45ff873b085a0c5c15083b901e6291c5f683cd13ae1c8c1a689050579028621e82e903ee107409d823907fa0e4203fc5eb00fe04ec03f816d0112072a04fc8250772449c166409980ba022e31d89ce810304440848567018d01ae0b780a10249012ea3482be8057066c157401b802200340c4400b803600b401582cf001601ac6e58209194900ae00d804b068600ac9bc88c9009501ae015800b0316006c19f880d07f601ac270823106b603040a1933116be206419f849f09c206ec1ae80810916097ca23404b815e002a015c01b00560d0c4648eed00960c8a015c00b0036022c04c832d0546062c05781dd01c2119c19783090056047c1db40998036002c0c580fd01c2233a045c00b003603a404c8e551d2639dc1e8835501161d5c1a38cf7086604b478488c51d36065404f87f31d160dec24b85d312de26fc1ed408b81d2026471c8e93001639dc46180d51d5239541e883551d4e1d8c7308ea119ee04b40c5801b01c60acc17480ed02f605dc20f84bd1d1606ec0a28e9b092e174c95581c521c243d4878840710d6022a076c55b09990356086801a8133035404c800a81ab002c0c5801b08820f5406a8757068e23141318889013e051472d820901d9035600583d501d2062c00d8441021a230c104824b05d20acc06a8d1d06aa107c4578dfd1a2e05ec0bb81bb194a069c19f92ef0389012e3ab804a81db34246888d010ba6125c878886321c103a60058f0311850356094800b8036002c05cc34700cf1d5c03340b38c722014293400b803600b400d804326ba002a048c097071501fe0fa819f01d100b6062875d044d006e03f801b109a00b2019c08901dd00b600d807f0066062c04888cd0a9e00b2048c033012202e47054091803601fc46283c5006602440ce8e92812302cc019809100fe231400d843f1c2203b406a82091d35035605a843503ae0354228887900fe231400d89cf0c4a183c406812f03ca247449189530412057c71c82a1023a04146e540ed812200cc06a80b300fe231400d89cf0c1e090439d843f1c22203467b8d1102be03b468b85610a5d03b6665831705420f4c2288645104a054c41189d313b2275c4bd8bbd075e088c6528353272903560c5807f003603c41258e76816700cc057c18b119d00ce03f88c50036273c01980478ac203e2019c07f003623140218033005201fc00d809101e223140218033015e114440683fd147e0a144e7843f1c22011c6b88ea11d36) (ReplayFast.packedGroup 6 0x157a03bc0c30ac602340854071841a083c2918c0480d317542e58c5880970d94066804b030e01da025c04b04a601da025c04b004a01dc1b28071007a035c31f80a10cbe05040b1812900d20e6c2a380f115322b0a078c67513de23ac4f689d70542050c3a084df190a1d845de83fd101a22d43b882231e7901a603b8a99012e0ff42fa81d106ca01c401e85a103a604dc0c48069004a01dc00d810906a220340f14077809600941b28071007a035c31f80a1015201dc1cd803102c603c4025802506ca01c401e863f01ae02a40508077073600c40b181c5149a273433a884d070d01de0258025015201dc07883e5012e0d9403880a108aa012c012803d0c7e197c0a082a102c604a427c8763017606945258ac3019225740f782ef017e05bc12481c900de09da06bc5c5019e076a03bc7bb009600941b28071007a0714525895d149223a452389d70152031c41280a108aa197c0a082a102c604a43b181a301760bbc0648ac303de04fc31d80ab03b63ddc166873b074201dc16084351909031e6af820d190501c641e81170096009406781db03960ff40388163018e0e6c2e781c7050a05a2063c33b012e15aca3f80c680e3012c01280cf0396197c0a0807109b902a60c98d7480e3076c1fe81ad012a0ccc02781d303a20e6c09d85470b9e4c9c0e389ed02d226ec25680d7015202ac561874100e1076e645820d1ad9072e02580250b8617ac2fa8169022e071e1cd81ad038a29344e686750a7e151c29b8162838b2ba41068f588383155478341ad8c8252040c9c20d1925031e19d80970ad6074c0c981108037006c00b92f1018d035e0e8810901ae12b20c9c0d704ed05861b280cc823b050c0bc40cd83f200ba025c1e70096033421f82070402190c32f88cf101a0f5c34488b51532094c0c380d307fa183c679811d158633e46708cf50a8a05642e2867513d62744166881b10de3194450411982922b0a066c365094e22ec1fa92f902b9012e01282070402079c32f88cf028233ec0678cf3019a04e467080f10cbe079c012814106ca233c103820119f6033c67980cd0272338408b80a10542203421f83fd06b20e4c111864319f204641dd873b170e025427c87630632152c52381a50a7e275c064804a8273056404f4119840e08040128cf90cbe079c46780cf19e6050467d80cd0b8a190c1b28ac301de15140508675022e27ac4ce8ce0819b081c1008cf308ae197c0f388cf07fa203421f864306ca04e467a85770bd60a1467c819302c204641dd8547264e1d344f581fd035a4ab443986f30199064e103820119f2197c0f388cf19e62b0c3a081930373173c0d9c39b009e13720c9c207040233e40f38ac30a8a197c46785eb19e6115c1fe86430cea27ac4f692ad255226ec0df83bd0ec2206c0728515019a21cc1cd8071092e02ac919807b0325018e21f88c5101a222c308888910de1bdc031411787fa10fc0d98116823315dc406843f02c20eec3a681ad03fa04620d9c35911c609dc0f082c6835f31cc4588c58835330642e58c12833f305c2e28c1881530aa406b84fd017e02a20b0c69d0d3e05820cec55109e1065621f868882f718ac3148bfa82db3d14170828d05921572069c8b50481014e19d88111006034c1098052820b041462f415d805e02c618383f7119205b2042c085040a08045ff40859832082c646403d82720574042813901f200bc01e8205040200941658bfe807b36440588d83007a05ec1658d4082f705ec1fa85450e8232340a186610a96129c6c9417b915622b49da845f1b2505e663e8c931922115405d416d890a0d0c0124085827205b41fa88c9101a021401241758a8e324c6458641092905b609c80b102f9054e19a8c1c827300bc0438164807b00f460c40878272021c142817c82a3136c3f14139909a021a045c62b0c4e322a043c02f010e05440b6808b02fa05d4103813882a322cc0a881531add0546045817d02ea05f41fe88ad116620340a88177840233ea0bac3fd11561614406811c82db3a8c1038d90810f021c017816582ca05a66b7820d191905961038153840233d2043c02f010e054c103816382a6083464841539ae604e61008cf8810f03e401780870272081c0be85eb07fa203417a8151041a2b0c6458c9301961904030839b149a2734257408781f200bc0438153040205f42f583fd0c86197c40682f502a200a46798cfb0a8a4e1452689cd0196057e993839a82a700bc09cc65f119e067c2aa863b0386037c0d940878cbe2034183819f05ea0ff42f58c611ada357c2268139005205446ba80610176293469d89cd0ed6007ca4084af034e021c1cd4151916a047209cca99290204e20a1c4350e8202d42b641398386076c4fe80c91aea04a469d876308b504be02e8c58825304a418d83171a8904a66b983191a7503e601780a11a8e081c71381711b550286050802f01f20b2c012c171004904867668df0823f3b34663411d8bd606a208cc2fb10e503e607c82070402330207ccd49041a31fa050c02f0142351c1028c3a814300bc05085690162017207bc84101e10286017830680ff32ac18e8ccc808f10fc3f3402f805e011c07b80f9059e01fc0508cc11c5a38dc3158db71c7a046407f80af1c7503fe31f88ad01fe010602083b8823301fc71b83fd0b86172c2e28e3102f238d207fc5450406)))) (q (q (ReplayFast.packedGroup 6 0x5041038163041a045c63f8127088e0c74045842d00b602a40d6817510f201843b186750aaa0e6c5238a4f021e025c4eb88ef015604440b3838503e20d443cd8ecb0e4e3f72093c20713d64aa40308121848602a208bc03b0227070426e40998e8227244dd811280e301c404c8d050076009432f814100b62b0c07984310b8604240ec8643040233cc67c87410a8a19d44f689bb139213740278cc106320a842298581015608fc1cd811381ce125c303860b0656161a027c07b009e08b2084cc8503b6058c3a081430a8a192c0d98d4880e301c407fc03b01e7158405840718076081c012865f02820264561820d1a0a170c0b1854500e220f463f80f10cea18fc2f5816481e3111c103805b13ea23bc1c283cf02b6031a074d46d02c901c632f803b02820264561820702c61d042a281db041a34142e18071035a05e42ad867518fe0e6c4f684971376145c055807b09b901962b180648133090c04c40e1a8ba1c8c2a4407d918a01f204cc0ad013200ec070820101d1038607880e119f103c610380e982c603862a38ed4813300ec04c80d78ace02c627284dc8133170c2aa803b004a016c0388341290219d44f589ed2552247c26e80951e0e042c055808d040233ec67c9385198102366428ee703b501c6103820d011606b405481630cea27ac95484f918fe019678384dc80b7016c6aa820119a5016e103820d1901015640589a480a715c42f184bf096900ee6db80550be2016c01d820300a601940388ecd041a37fa038c2030076014c03280550be2016c10681f900e2023422a80bb01ae3b3473c408d9d9a38b2038c22f1ce1019602a85f100b632b4038808c80b7016c032408d9d9a3382038c0550be2112c0fc8065197e339405d80d719d5014e01d80550be202c416d806519da3b341068e7a8077015401d805300e23b347868e0880e308347868cb480a700ec0298641019a0d5422880550be210c403881d7041a07e403f801d0a9a291c44c881b186e17c476682811d4501fe2bd8f0d07d638da038c03b00aa01c47668f0d19e901c601d8053019a10c41aa839d00aa17c41e781f900e20abc4c992a905ce206c1408f0d01d101c67868cc880a700ec0298f0d1c3d014e02a803b00a601c405880e1006a0854752407180760834029cf0d1a3500ee101805500fe0b6c226802f007620940468053041a0b3c06b862b0c7e01547028e0d0ec615142a985cb1c06025c07182e90ab610540889325062a1cec5214053877229244ba882506aa11347668caf085601c41e7809900a60eb4124808e811b00ec1dc8a4710f2015403f82db005e0d5422685f108623b2c04681d701e200d44628fe50b9619bc677856b1fb103c603f844d05b600bc1aa803b0772291c43c8ecb03ae10c40468203059e03ba01dc055007632ec766820d1c1d00ee02a807f040600ec06b80e185b600bc2188355089a080c10682cf019f18ac0eb8e971d5602d43a085450432049c4aa860b0ea500ee16d802f0be234347668cfb079e0abc4ca899913ae27340678d21118a0a0401d8303080a32a2067c6290c7e1d042a2946b0cea02ac2e580e3047e340a03fc1f900aa15ec03f8cab024208346f6407f816207e41018521019a0154012807f019e035e4628112819f02c41dc80cd041a10c40fc8355149225d4523891f104a114402a85f104060acc167814d1c6602741d780b5012e0f340ff407f88620ee45248975104a17c42bd811f198201c44f1831500fe05347848c97039e3bd4a2e406587e20192058c05503f23b3471e820d199d02662158071041a0262052c44d06aa10ac1e7809900e24d2c0cd8cba814310ac038409d9c7a38ec71885cb01fd020667d83b919c10196231808080ab36dc02a809d041a01941678f0d1d31019604e820d00aa028416781d7004a39440fc8f031c6a39cc032893481430b3c74f409d80aa34547868d0f013a0b3c679409d804a335c659843103f23c0c6638ce7011b0c5c038c3cf01e501561018d0500aa0834167802500e2023443c809d03f20ba47868f0308863a447048e3709e639d204ec02f0f2a394a046c0711e1a3a92038c1d70c7e17142b7807110f203340998f030566053404f8e711bfe490448e8921123e18344e589ed0a5619d2038c56f0b8a18fc2d081d7004a3a5c7078e59248204cc48e8921123e272c4f680710cea12bc28285451d1a183475585f5045101561678f0303f2080c682805501c60ba478684431a36341c65a8cc9017634642b084e519450156066863f0b8a038c17482b3088605340508055132627ac33a809f195a14fc04e8545011a139464d408d886233ac67c808d199901562d092a9077206fc65f876100aa03a2050c5c50c7e343465d8ced19f6333c1e782af1332273433a84af0a7e151468180a51a4102762188cc519e23394046c317079e4d2a040c16b039a07441e3808906be0b12038ce9f1b6a3a92025c1ef021e14fc02540659c0e15347394053862e3252025c675264e3d3a012c02501620d94046802586ca0194017804b0c4e18ac02980cf009600941a04053840e014a032c04b1aee07e4313862b00a6081c067834080a7033c6454051841a01c402b8c04807f03841db846706760ecc3608081007e0194028856b013a0fec2cb8053072e060c1388308811b07e40ae404b86ca012c0ae80250cbe) (ReplayFast.packedGroup 6 0x39463f404b815a012a027c34d01c251ea025c03b040e012c12181ac8097197c01d8141040e058c18e80010192039463f82a10872090c6494001807603cc000402b88aa17c414088c51036034444c81eb018d001e66080ef19f500060008007009600ec1008057009e014c66080ef19f600ac1cd80970ab604441a8880b03c5013e01d804f00af001c00082010076012c0298ac300ae33040778cfb09ba22d4202804c80af080467c85450c5220f4321867513d64aa41008cfb077a206c02b81650ca6061202bc20119f6190c040837309b9014e00380010402012c08b805319f619642aa942f022a106c0d5826d0eb203ea029c65f00760504003800104023304150845319f20c64556802500b610c432181d900961d8c030801d00ae292c1aa853f0a8e2574670810f07360bbc0b7806b012e092403740018002170c01d8007190a00946aa84330c5635cc69d804b00a6352402c8ac3016a08644aa88ed03ca048c06e40598076001c0298d49025200043378661190a00946aa843303ae35cc69d8ae70096019402bc2a10ec61154030801d0a960694525835506ae1cfc39e895d11d60bbc3da80590dca10344a2930c80a700ec000804f809606cc015c5c30b960f640b240018076001c6b98d3b190a012c0008d4902862b0c31b802b0cb21554a178115083606ac136875928c100ae6b98c8502862b0c31580a9035a00c403b40018076001c64280251aaa10cc3158d731a76012c015804f15861d042a280b509ba0ccc03d8001002e015c4f68675094a51cc31f86fd00a6059202bc62b123e07940918054809f0524015c03b000e32143158d731a76012c05481ad022e2b0c3a08545016a0ffc33a8a4d13da18e44dd84dd0a320ccc78384f50002156c342816506e6071a003c02b009600ec32f8141040e08343378163009e2b0c3a0800718fe05e402b8995132e275c475946b09be02ac3b0823f0736172c26b816480af197c01d8141040e058c18e842d004a016c9a583cf09ba031c41c82ff02ca172c1cd818d0679001e32f803b02821d0418e866f040e009402d804b00be001c4c98997255223ac3db80710146015c0fd80a881471c042e1881b07e20b62038c66f063a001c4cb88eb0f6e1c043d98761132625c495482070b86031c1aa83cf00e211a445a86891ed6106440d831280e3081c05481c500ae059440d865327b60dc440581b710e5017e103844b088a02a40fd80c6800f081c1c283cf09ba031c2c580950666526c1cd8199000d013e01d820702c600ac330820d004a016c32f81410096013c63f805f13264aa427c8065831e02a202fc31d085a081c2e1934b079a0f3c26e80c7012a0734190816f02ca07bc2e5839a809f00ec02580650736172c027402b809600ec012865f0282016c103820d02c6017c561807118fe05e40518447040e180c302863f02ca0bfc0638355079e00aa051c5450e8218a418e867513de27d447588ef0f6e0abc38083cd116a0c0a038c03b0cbe050418e804b00e205942f183d880e300ec56185450cbe05043a086290096168431f867513de23ac3db870109ba17c42028095066601ec0e8949b0035017e01d8207041a0094025863700e217f42ff8669022e31fc2aa84fb00be043c0b280c31de6000c012803b00b6197c0a0822509ba08340c585f1031e202c20280a509a501c601d804b00e201de1cd80970bde158c2754071807608341038163022e31fc025805f02ca18fc0188120809f03ac0b2404b81fe02c401d80250cbe050402d80770c82012c10081db1ae6013c6a48061017e291c5268ac3123e273404680ab021e07bc29f815e809f00ec058804b040235cc0ed802500b6197c0a080710b9e0e6c0328ac30e82490449189bd009d01c6012803b00b6012c10080b10cbe050408481131585012e03b86410cbe00ec0a0802500b610c4058834100e233cc6428cf903b2028c6608319054203bc0308763003a29340d28355139a07a40e18ce1009605940b785c5222207341a840a380ee00ec0588cf30c82197c0a08341022e2b0c0dc8cf90a8a1d04093867480ef009401d805b0cbe0504058834100e201dc0ec8643040233cc67c8cfb01ae330422980e9158603c42e785c50736028c0b240f18a8a0a8418c84310b0219d405589ed047e02641cd40e9816201dc10080e7848633ea06bc0b100ee080441e8cfa80ef00ec054803b0cbe0504012805b016232140ed8d7301ae352405f8ac300e2039c2e785c50736059432a883700ed02fe920871b043101de25881ef00ee02fc09284ad2851039e01d80b10cbe0504012805b01ae35246b98c850286090c56140d783b6035c2e280e881af042408c40b180e200ec10381db01ae2b0c07386610b8a173c3378165073603c42b580b081e30834103803b0cbe05040b180f118fe05e4051c837014503c63a0831d040e51b428a80a90ec2112c52140e781fe00ec06b8ac3040e076c045865f028210b4106802500b601c40b187410a8a04dc63f81790542111c2c080f1015619d408786010c06181431f855b02ca0e6c0f980e7018e498c4dc4137840e00ec0b18545026e19d431f80e9035904de32f803b02821d04093c9ed1376013e02784dc81af00ec10381db00e2035c2e285cf02ca0e6c04b81ef00ee137405f84ad1dd1035e01d80d70486009401d80710cbe)) (q (ReplayFast.packedGroup 6 0x16002810d00010016003801900262b0c67c8cfb290232140028cf5003e330403085450c5229344e686750b86032c012401f80020cb40728101190a115c00f8025873612bc25e8cf2803f012c4f5400599f6115c2a286290002007c66080610ec629344e686750b86172c2e28cef19e6156c04b8441264a1cec5218315193a02440888289000a00aa00fc5450c52000419680e5003e19d42e5810119dd007e4f592a90afa0202003c01900262b0c1038163192606b4012803b191a007c63f831b00c2293c477800709ba320c04a8190803f009c2e180e50002197c00f82fc80974aa4022401f80f61014144802b0182046c00f404581ca00041968899037e206c3b084e7061a04ac12c8210804f0394000832d08961514314867513d64aa444c81bf10361d8401384dc8077151410381ad192618a400085a1007631fc030827d149a1cec4e684410cea4c94025403b840e000419680e50076172c0808c868077151410381ad0c5219d44f592a90afa0712012c0010026081c0b180191586197c6408025191a021c14e82fc804b151410381ad192618a400080250cea27ac95481c509f2065c63f40258b42172c025813f190d004e0008073067e327400081f70112038c060810b0a7e08fc039833f062a3c347818db7002600640128d211a32028467540258002004c022803b0c52328c31f806f0b9619d44f589f5255223bc01284f9192d00ee00080131a0e00ec68683b919c901be6718d0319860c6c05040198a060062035c32d27c10196132815280bf05f4097405d9ec63bfa02cc8c506e9001e2158006808714440214057803a05ea029c36502b900f61b2803c807302f40d3401d8316017200cc65f0032083401c8029000201cc19f8dc68033000432f8019003a00e40148cf11a160114662803b00c236dc686403b80020114662831b0856293c47780071e06339201cc02d0001009667d842b199e33b418d8006803b004c02d401980020d94009802d1585004e022802e800300047668013003200040b88201192900660098001007605c46914013800200d400c80130072000463080230806190c0ec843b02e245c41008ca7086232a464d81a1192d006600c81d7002600e4000843b086200ec201802318c205c48b88d371eb634a46928355003a34d200cc03b000205c463d40138002004c01d8025087605c40da80191ba9012e64685c5191500e6012803b0002015c01c4013800200d400080130046012c00980590862190c0ec80010876009420188c902e217ac8b88c27241a45bc1b3820100a501660258057800200940b882011931012e0098001004600ec0008013004a00e42188001087600ec0128403119205c42f59171184e3f948b7920d06ce34d46928d371eb60072009c001006a004a01cc1711a4d004e01c800100260094025817100ae08046514057800210ec20184e302e206d425391710886015c02c82011a2501661008ceb0272348202bc6430c52151433a89ed123e015c100811f0176345202bd241193604e4654404b8876100c0da84a70402012a01cc0010876004c01d80250072000420184a7000210ec009803b004a100c27181b522e2110c00c8057191636340a18d4e80af015c6488d991ace14a46a940578e82151408e8c7f0c96352a01ccc811ab6050c201917101f1006620180790bea025c00c81d102360622009c001006a00ec0008403094e3d4c21d8025119205c46139171036a00e40ec820100960164009855500ae017c1cd85471a42344c68c813919d5017e2fa80970e2a13ba02ccd0b19ca343468382731989015e2188003240a0d9c029cc9719520074653404b99be335c66c813919a100e620184a7087645c40da81711192022c01c8d270096100c21d81711192004c69a854713e217d404b8715033900e67a9867513d64aa402980390aaa012e6448d831b12361c6b18d4d03ae09ca01cc43100063f6490283671a6a34dc00e8d24805702547744007888a3db2000c0570ac20004072805f000e012c01d80250cbe050402d82011a9200e413d820103ae520401580a880732b0c11080b50402023448f89ed1242272c48e92a903b604cc150862b03ae520405484af10f211541cd81471136357c3b0805902ca17142b780390ce9017e05680578076000402580070402058c0728d490cbe050406c80df004a016c02b8ac3017e35b409e805480af00ec00080c90096001c100816301ca3524094865f02820a841219481087235d2003c0070442012c02b8cfa80b317a40b986e080af012c657800101ca330415080070ac2009401d8c850192016426e40078096015c6788cf90a8a000406c80df000e017c04a804b19e218a401d8c850c860004064840502b622d41228ce1020e33cc0b2844f0b8a24a202fc03b09b9001e072800680b3114c047804f04921d8417b92b525f9015e056803b0096000465780c9190a190c0728cc119f20c64150843901cd012e106804a80a7356c6ae806101f1012e103804b00a61dd402b4053809600ec63e8001019206b4054805318fe0c5c15081a50ec2015e2b0803b004a013c26e405381ca0002025c04b007632246488c7d004a3204000805301ca31fc06f831d088e0a842a2874102b6031c1e78385132a265c45a89d711d607545de87b725ee13741118701012a101414c405382f2) (q (ReplayFast.packedGroup 6 0xc00688ad005e36dc00880070b3233ec1aa84350406033a006c0031cf20034039833f1b9900360018e3b089a33e401788ab1c1a0a846db820305d23aac276841510f238440a3800e8007000c01a800d0672014a006c0b900061ff42b088ab000600d404981b11ec60d3c2008723029e1f8c06d86fb15be036c10d8247001a4bda001c8ab0006011c2d0865f01ee21040098053007e233a009c0031156011c99883fd101a28fc1108013005a22c405b8063108203dc32f8673040205840148037073635b46af80b5092e15842d09085244647a429b8017003621549c7911b244a46140aa851e805b080405780a88027158445580032662004c4588cf3008e33c400e8bf7101a0ff451f8cef092e150403185c501ee33849118855015e32140ac911b037a04d2009c003044233ec1b28207019a02a2001c003116208844558673041e0834602856119520d34202809a8007000c00988ab1c22105432f82e9119d004e11080310ad602e439084b70006197c0a28789115619cc467802d1e763cdc87e80330eaa053c64e820b002500ce2d0865f02060d0431f801d18aa2fdc62f8a73188e315c61880410ade247401989d10c1a127478182b309ee31340a68411059900c62d0865f000617dc08181450ce600b42b090fa805b120c01680fc800700c42f888ab0c7206042d0822102ae0a04784880b0b2a15cc23e808f00921d2430b87511c22106c30e82510e1e0c0c20a865f0ce219cc2b0818b248e49a4001807505fa3bbc82b4031815a1eec2b08031115602e401c8095069a101403e872302a2139201cc0b70682088429b8dc90ade010c6ce803b0072371a021c02f00b500ee1cd8e851c9a3a3471892d91e1621e415081471cdd00ce0998032807304cc24b803389d24902018c56101723274047807d09ca1a84027402d825a04c467940279a6a22b469b401f89960254202902a801f3a744568e9e800f164473c40058406001c46488d5000a000478c4007800200140f38306800b00740008005000e0d241678c06800f000418381f9000200740be8057000e003c0218307003e36dc01d400780020c1c0fc8001003a010c52284d1000e007c0138033005a11540768038805b000400e817d006200b41834043800a0d34000801d00272fb41068c24800b0014000801d0026010c0be8045182a306460b819f17d618fc0258c1d0a8a19d44f589ed01ea4aa448f8c1f077213e46078c0b20de15f460692411811012e000801d008a05f4009819f183200143fe8beb182e014c0038145026603d417c88cd183e116424291031ebe21644129108808b0b3c002c0010cbe233c0fc80048083315c5fb9241186100160098db7000200740be800f003e010c002803b803a05f4018863f09a229142548032801f00c432f81030b8a08345fe40058002001429f8059001d004e7668001060e004c1678db7000200742688a450a8a001201ccc31041a2fba018cc59041a2ffa016c44100020074268801f1e060acc992814d0e7618fc0198455003a00c462e8bf7189a15143b193d503ae10cc69f82dd005900c610680310a8a300a019c01d01aa317a018c20d09a900b60be801d0062083462f805f189a20940164031980a2fd4291802d86aa34f2009c0131182004c013c0011b6e0c1a00fcbf1041a30fa009cecd00260004002800f8a7e05f418380e31e060adc1594005801e0012009c0130ad6009a007c001003a0c1c00f820d01c6003c612401f80020074071800f17d9004e00e80010026007c143854107dd007e00f820d18aa1504298401f97f615045fc40138002015c0be801d000a0c3c4698301010a06a460f8f5300823d7a003c053005e3032002c00100ae05f400e8307000a0834298805f291201a433a89eb25523c0c082400580020c1c02b817d003a30145ff8bf917ee19042e5867513d64aa47818050800300049ae800704020012003c001021a004c000801f000e00b46b54007803e004c0188d6d2902000400383471ae60cb46a48d7509f229344e68a4b11d61d8c18a8545095e1ed46b487010e6d00c6009801f2902000400383471ae60cb46a48d7509f2292c4758763062a110401693251ad61cec2a287b280270004003832d067e0d1c0028db71e060acc0198f0d029a14fc2ad820d002652243158039007601147528e891d32173c0184045a91218ac05b867513d64aa40308dce80773aac7518e79013e3a7201cce371c5a38f404f8e3480273c346db8005000e0c54000833f065a3c0c1748443006614fc10694890ab610541a3862b264a1cec0098dcd27aa373a009c07f013a38b2003c001000e004c00380e50202007c00080731ad6001ca2794811aea35a401c8d6d095e27ac954857d1abe2ba422880451add00e6000800701ca17c4220880b092218e49928ed70a121e0c9a14007800200b40008073003e35246b5800100e600e4002862b088204346ba948100ce35cc27c8545149a273433a85c3007635b499385c51ad2001c6b7403b89f2292c4758763264a1cec3d68d2b0e020254202829b005601b4122401f841a0012008c4b91c7a113473d4007800e004400f403383ee030401940278eae18e40598527102a08ec10b8710804b08040b14005800a02e4000400580024d74002401f8af2131a00ccdb719f5004e062855500d5001e04880830375) (ReplayFast.packedGroup 5 0x33100160004002865f000e233a000c0030001001e0b8805c800b0014001c0071156235400380030cbe0b3c02e4003800e08bc0048003004e080465488ad0025002600380350ab1000e0038023000600240108084801305fc003c00d001222c44598007014d00360068243021a00540be4009800e002400883630416003a008c00d0012001c0078f0d0021003e00788ad19f50046100858480130034004824302f9002600688ab0622105441b84d70bd6004410e86f3001221d4277840502da371200ac8ab020d004600688ab021a041a006c0070006121c6db8164800f16340068007015a05f2006c00d1156001c2f584dd011e10143918421005500367868007815a000c11080071162083468d40078006059400182211d2200740d780b9000608844558e371d4a115443c803d1ca6382415085611e060ba40718cf51cea105427281471c223722001c8ab000e4be400188b3115a003400381f90021000e001800d001e001c0fc8024801f34844588cf8801b1a5c003c00d000e003c00b88ad002a082c003800d001e005c45682cf0aad005660282051926117400a8ca8802f000c0068007059e0192007c00708be00540078f63001b001c455800d002e469400182cf115a009c1008ca8802f001c45591a50006003c009cca7040234d2007c2cf000d00360bf8007800e000c32f88cf001a22cc4568019041636dc1b1400d948a082c1078cf8800f000c00388b31162083410381631b6e3482003c8ab000e0034456800f28fa00460bb80a8801f3c2c003400d800e000c67c8f0b0049001e339866b0ce2000c4558007040233e44568cfb021a0804670815903ce197c01b8659048600a40068cd307ae034c0ca880d07fa10fc679856f001e1d84450877110361074166836f15f2274c091869313923764677400f87fa330467c831902b2003c064801102021a4c1a8401199e633bc24b893f0ade1dec632875f10de1b6440d8397059a048c213400f88a6052a006c201048600340268405193900361008ce106aa330422981e70cb205640ec8cf3001a1d84450881b059a2764497897b089e0bac1d8400d806e10c46708355198233e418c82a10b4200342fa855b1fa64494182801b0192043a006ccf30cbe00a43a08319054233bc24b809912b2274c51082ef04f20b343d882fd0746007a003c6730cd6000c0038585018e3524086844d190a075c0b1865f006e10d41508243005202d410c874112aa254c476899103ca1464091860b00aa2444046835306de016a003c00d115a001c6db8e3c800f00344568007021a01cc19f8dce800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37411 : (runProg 6 (evenMask 217) (s37411,get4 s37411 0) p37411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h72 h78 h80 h98 h99 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2975 124),Z6753,(R u1 Z3 1)⟩,⟨(R u16 Z781 16),Z3793,(R Z7704 u99 99),(R u16 Z781 16)⟩,⟨(R u124 Z1457 124),(R Z4916 u78 78),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2303 45),Z5449,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u72 Z173 72),(R u126 Z3198 126),Z6991,(R u72 Z173 72)⟩,⟨Z1027,Z4102,Z7822,Z1027⟩,⟨(R Z1655 u80 80),(R Z5060 u78 78),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2478,Z5698,Z2478,Z2478⟩⟩,⟨⟨(R u72 Z391 72),Z3375,Z7272,(R u72 Z391 72)⟩,⟨Z1187,Z4250,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5152 u78 78),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,(R Z6062 u98 98),Z2628,Z2628⟩⟩,⟨⟨Z560,Z3585,Z7587,Z560⟩,⟨Z1335,Z4496,Z1335,Z1335⟩,⟨Z2150,Z5276,Z2150,Z2150⟩,⟨Z2831,Z6450,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3016,(R Z6820 u99 99),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3827,(R (R Z7740 u98 98) u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),(R Z4937 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z5499,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3258 u125 125),Z7030,(R u1 Z206 1)⟩,⟨(R u29 Z1044 29),(R Z4135 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1734,(R (R Z5079 u20 20) u78 78),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z5738,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z455,Z3454,(R Z7363 u99 99),Z455⟩,⟨(R Z1223 u20 20),(R Z4288 u20 20),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1970,(R Z5189 u78 78),Z1970,Z1970⟩,⟨(R u124 Z2671 124),(R Z6134 u99 99),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z576 16),Z3633,Z7616,(R u16 Z576 16)⟩,⟨Z1368,Z4539,Z1368,Z1368⟩,⟨Z2189,(R Z5318 u20 20),Z2189,Z2189⟩,⟨Z2855,Z6506,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3038,(R Z6843 u98 98),(R u65 Z63 65)⟩,⟨Z931,Z3875,(R Z7761 u98 98),Z931⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4969,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2385 45),Z5566,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3299,(R Z7144 u99 99),(R u72 Z285 72)⟩,⟨Z1119,(R Z4167 u78 78),Z1119,Z1119⟩,⟨Z1823,(R Z5104 u78 78),Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z5859,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3496,(R (R Z7522 u98 98) u99 99),(R Z506 u78 78)⟩,⟨Z1240,Z4352,Z1240,Z1240⟩,⟨Z2041,Z5216,Z2041,Z2041⟩,⟨Z2750,Z6214,Z2750,Z2750⟩⟩,⟨⟨Z605,Z3689,(R Z7651 u98 98),Z605⟩,⟨Z1406,Z4604,Z1406,Z1406⟩,⟨(R Z2241 u99 99),(R Z5351 u20 20),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2871,(R Z6570 u99 99),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3093 124),Z6864,(R u1 Z104 1)⟩,⟨Z979,Z4055,(R Z7788 u99 99),Z979⟩,⟨(R u93 Z1590 93),Z5012,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2442 16),Z5618,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u72 Z334 72),Z3324,(R Z7238 u98 98),(R u72 Z334 72)⟩,⟨Z1155,Z4199,Z1155,Z1155⟩,⟨Z1861,(R Z5127 u78 78),Z1861,Z1861⟩,⟨(R u49 Z2577 49),Z6001,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z537,Z3545,Z7544,Z537⟩,⟨(R u93 Z1293 93),Z4426,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u72 Z2066 72) 103),Z5248,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2787,Z6370,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3732,Z7672,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),Z4706,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 Z2271 124),(R Z5397 u20 20),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2890,Z6634,Z2890,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R u124 Z2983 124) 126),Z6758,(R u1 Z12 1)⟩,⟨(R u16 Z789 16),Z3799,Z7713,(R u16 Z789 16)⟩,⟨(R u29 Z1469 29),Z4922,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2308 45),Z5458,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u72 Z178 72),(R u126 (R Z3206 u125 125) 126),(R Z6995 u98 98),(R u72 Z178 72)⟩,⟨Z1031,Z4108,Z7826,Z1031⟩,⟨Z1659,(R Z5064 u78 78),Z1659,Z1659⟩,⟨(R Z2485 u80 80),Z5711,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3384,Z7292,(R (R u72 Z400 72) u80 80)⟩,⟨Z1195,(R Z4256 u20 20),Z1195,Z1195⟩,⟨Z1935,(R Z5160 u78 78),Z1935,Z1935⟩,⟨(R (R Z2652 u20 20) u60 60),Z6078,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z564,Z3593,(R Z7591 u98 98),Z564⟩,⟨Z1348,Z4519,Z1348,Z1348⟩,⟨Z2158,Z5284,Z2158,Z2158⟩,⟨Z2840,Z6462,Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z35,(R Z3020 u60 60),Z6828,Z35⟩,⟨(R Z905 u20 20),Z3843,(R Z7744 u98 98),(R Z905 u20 20)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4943 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2331 45),Z5514,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z244,(R Z3263 u125 125),Z7100,Z244⟩,⟨(R u93 Z1082 93),(R Z4142 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1773,(R (R Z5087 u20 20) u78 78),Z1773,Z1773⟩,⟨(R u113 Z2512 113),Z5746,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z466,Z3460,Z7390,Z466⟩,⟨Z1228,(R Z4296 u20 20),Z1228,Z1228⟩,⟨Z1974,(R Z5196 u20 20),Z1974,Z1974⟩,⟨Z2677,Z6182,Z2677,Z2677⟩⟩,⟨⟨Z580,Z3641,(R Z7634 u99 99),Z580⟩,⟨Z1380,Z4552,Z1380,Z1380⟩,⟨Z2203,(R Z5323 u20 20),Z2203,Z2203⟩,⟨Z2859,Z6530,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3079 124),(R Z6848 u99 99),(R u65 Z69 65)⟩,⟨Z936,Z3883,(R Z7770 u99 99),Z936⟩,⟨(R u29 Z1556 29),Z4981,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z5580,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z300,(R u126 (R u124 Z3303 124) 126),Z7154,Z300⟩,⟨Z1133,(R Z4171 u78 78),Z1133,Z1133⟩,⟨Z1827,(R Z5109 u78 78),Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z5954,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3503,(R Z7526 u98 98),(R Z510 u78 78)⟩,⟨(R u72 Z1244 72),Z4378,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5224,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u126 Z2762 126),Z6246,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z612 u80 80),Z3708,(R Z7656 u99 99),(R Z612 u80 80)⟩,⟨Z1410,Z4655,Z1410,Z1410⟩,⟨Z2246,(R Z5366 u20 20),Z2246,Z2246⟩,⟨Z2875,(R Z6586 u99 99),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3097 124),Z6868,(R u65 Z125 65)⟩,⟨Z986,(R Z4060 u20 20),Z7797,Z986⟩,⟨(R u93 Z1594 93),Z5017,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2450 16),Z5638,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u103 Z341 103),Z3333,Z7245,(R u103 Z341 103)⟩,⟨Z1165,Z4210,Z1165,Z1165⟩,⟨(R (R Z1865 u98 98) u99 99),(R Z5133 u78 78),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u49 Z2587 49),Z6010,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z543,Z3563,Z7548,Z543⟩,⟨Z1310,Z4450,Z1310,Z1310⟩,⟨(R u72 Z2074 72),Z5258,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2815,Z6386,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z729 16),Z3756,(R Z7689 u98 98),(R u16 Z729 16)⟩,⟨Z1445,Z4720,Z1445,Z1445⟩,⟨Z2277,(R Z5408 u20 20),Z2277,Z2277⟩,⟨(R u49 Z2895 49),Z6651,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z2987 124),(R Z6797 u99 99),(R u65 Z21 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z3816,Z7726,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1478 29),Z4926,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),Z5464,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z182,Z3211,(R Z7003 u99 99),Z182⟩,⟨Z1035,(R Z4123 u78 78),Z7835,Z1035⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5069 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),Z5719,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3403,Z7336,(R (R u72 Z404 72) u80 80)⟩,⟨Z1199,(R Z4262 u20 20),Z1199,Z1199⟩,⟨Z1943,(R Z5173 u78 78),Z1943,Z1943⟩,⟨Z2660,Z6094,Z2660,Z2660⟩⟩,⟨⟨Z568,Z3613,(R Z7604 u99 99),Z568⟩,⟨Z1354,Z4530,Z1354,Z1354⟩,⟨Z2162,Z5299,Z2162,Z2162⟩,⟨Z2844,Z6478,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3028 124),Z6833,(R u1 Z39 1)⟩,⟨Z920,Z3852,(R Z7748 u98 98),Z920⟩,⟨(R u29 Z1505 29),Z4955,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z5532,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z265,Z3274,(R Z7119 u99 99),Z265⟩,⟨Z1101,(R Z4147 u78 78),Z1101,Z1101⟩,⟨(R Z1788 u39 39),(R Z5093 u78 78),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),Z5782,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z475,Z3470,(R Z7503 u99 99),Z475⟩,⟨Z1232,Z4314,Z1232,Z1232⟩,⟨(R u103 Z2013 103),(R Z5202 u20 20),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2693 49),Z6191,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u16 Z584 16),Z3647,Z7642,(R u16 Z584 16)⟩,⟨Z1386,Z4570,Z1386,Z1386⟩,⟨Z2211,(R Z5335 u20 20),Z2211,Z2211⟩,⟨Z2863,(R Z6538 u98 98),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3083 124),(R Z6853 u99 99),(R u1 Z90 1)⟩,⟨(R Z959 u20 20),(R Z3902 u78 78),(R Z7775 u99 99),(R Z959 u20 20)⟩,⟨(R u29 Z1566 29),Z4997,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),Z5601,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R u124 Z3307 124),Z7177,(R (R Z324 u8 8) u39 39)⟩,⟨Z1142,(R Z4176 u78 78),Z1142,Z1142⟩,⟨Z1831,(R Z5115 u78 78),Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z5974,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z519,Z3528,(R Z7533 u99 99),Z519⟩,⟨Z1249,Z4386,Z1249,Z1249⟩,⟨(R u103 Z2057 103),Z5230,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z2771 126),Z6270,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z616 u80 80),Z3716,Z7660,(R Z616 u80 80)⟩,⟨Z1416,Z4674,Z1416,Z1416⟩,⟨Z2255,(R Z5373 u20 20),Z2255,Z2255⟩,⟨Z2879,Z6602,Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z3101 124),Z6909,Z141⟩,⟨Z1018,Z4070,Z7801,Z1018⟩,⟨(R u16 Z1623 16),Z5042,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u16 Z2454 16),Z5654,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3351,(R Z7250 u98 98),(R u103 Z345 103)⟩,⟨Z1171,Z4216,Z1171,Z1171⟩,⟨(R Z1869 u99 99),(R Z5139 u78 78),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u49 Z2591 49),Z6026,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z547,Z3572,Z7559,Z547⟩,⟨Z1322,Z4468,Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z5263,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2819 103),Z6407,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z769,Z3762,(R Z7694 u98 98),Z769⟩,⟨(R u124 Z1449 124),(R Z4907 u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2284 124),Z5424,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z2942 u125 125),Z6666,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z2991 126),(R Z6808 u98 98),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3821,(R (R Z7734 u98 98) u99 99),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z4931,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z5477,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3234,Z7016,(R u72 Z186 72)⟩,⟨Z1039,(R Z4130 u78 78),Z7848,Z1039⟩,⟨Z1725,(R (R Z5075 u20 20) u78 78),Z1725,Z1725⟩,⟨(R u49 Z2499 49),Z5732,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z429,Z3427,(R (R Z7353 u98 98) u99 99),Z429⟩,⟨Z1205,(R Z4274 u20 20),Z1205,Z1205⟩,⟨Z1948,(R Z5179 u78 78),Z1948,Z1948⟩,⟨(R u124 Z2665 124),Z6118,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 Z572 16),Z3618,Z7612,(R u16 Z572 16)⟩,⟨Z1358,Z4534,Z1358,Z1358⟩,⟨Z2185,Z5309,Z2185,Z2185⟩,⟨Z2850,Z6491,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3032 124),(R (R Z6839 u98 98) u99 99),(R u1 Z43 1)⟩,⟨Z926,Z3857,(R Z7752 u98 98),Z926⟩,⟨(R u93 Z1528 93),Z4961,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5537,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z269 u8 8),(R u126 Z3293 126),(R Z7131 u98 98),(R Z269 u8 8)⟩,⟨Z1114,(R Z4155 u78 78),Z1114,Z1114⟩,⟨Z1819,(R Z5098 u78 78),Z1819,Z1819⟩,⟨(R u113 Z2520 113),Z5810,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z489,Z3489,(R Z7513 u99 99),Z489⟩,⟨Z1236,Z4332,Z1236,Z1236⟩,⟨(R u103 Z2027 103),Z5208,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2731 u125 125),Z6202,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z595,Z3671,(R Z7646 u98 98),Z595⟩,⟨Z1394,Z4596,Z1394,Z1394⟩,⟨(R Z2237 u99 99),(R Z5345 u20 20),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2867,(R Z6554 u98 98),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3088 124),Z6857,(R u1 Z100 1)⟩,⟨Z968,(R Z4050 u78 78),(R Z7779 u99 99),Z968⟩,⟨(R u93 Z1580 93),Z5006,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5607,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3318,Z7227,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1147,(R Z4190 u20 20),Z1147,Z1147⟩,⟨Z1835,(R Z5121 u78 78),Z1835,Z1835⟩,⟨(R u113 Z2555 113),Z5987,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z531,Z3538,Z7540,Z531⟩,⟨(R u93 Z1281 93),Z4403,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2062 103),Z5242,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u126 Z2777 126),Z6354,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3724,Z7668,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1435 u20 20) u60 60),Z4692,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2266 u60 60),(R Z5378 u20 20),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2885,Z6625,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u45 (R u29 Z3121 29) 45),(R Z6973 u99 99),(R Z165 u20 20)⟩,⟨Z1022,Z4080,Z7808,Z1022⟩,⟨Z1628,Z5053,Z1628,Z1628⟩,⟨Z2467,Z5659,Z2467,Z2467⟩⟩,⟨⟨(R u72 Z383 72),Z3357,(R Z7259 u99 99),(R u72 Z383 72)⟩,⟨Z1175,Z4236,Z1175,Z1175⟩,⟨(R Z1894 u39 39),(R Z5144 u78 78),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2612 113),Z6046,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z555,Z3578,Z7571,Z555⟩,⟨Z1329,Z4476,Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z5270,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2823 103),Z6426,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z774 u80 80),Z3767,(R Z7699 u99 99),(R Z774 u80 80)⟩,⟨Z1453,(R Z4911 u78 78),Z1453,Z1453⟩,⟨(R u45 Z2298 45),Z5436,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z2969 u60 60) u62 62),Z6698,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z2976 124),(R Z6754 u98 98),(R u1 Z5 1)⟩,⟨(R u16 Z783 16),Z3794,Z7705,(R u16 Z783 16)⟩,⟨(R u124 Z1458 124),(R Z4917 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2304 45),Z5454,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u72 Z174 72),(R u126 Z3201 126),(R (R Z6992 u98 98) u99 99),(R u72 Z174 72)⟩,⟨Z1028,Z4103,Z7823,Z1028⟩,⟨(R Z1656 u80 80),(R Z5061 u78 78),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2482,Z5701,Z2482,Z2482⟩⟩,⟨⟨(R u72 Z392 72),Z3376,Z7277,(R u72 Z392 72)⟩,⟨Z1190,Z4251,Z1190,Z1190⟩,⟨Z1924,(R Z5156 u78 78),Z1924,Z1924⟩,⟨(R Z2649 u60 60),(R Z6066 u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z561,Z3587,(R (R Z7588 u98 98) u99 99),Z561⟩,⟨Z1342,Z4500,Z1342,Z1342⟩,⟨Z2151,Z5279,Z2151,Z2151⟩,⟨(R u103 Z2832 103),Z6451,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3017,Z6822,(R u65 Z31 65)⟩,⟨Z883,Z3829,(R Z7741 u98 98),Z883⟩,⟨(R u93 Z1493 93),(R Z4938 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5502,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3259 u125 125),Z7045,(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R Z4136 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,(R (R Z5082 u20 20) u78 78),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z5739,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z459,Z3455,(R Z7364 u99 99),Z459⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4290 u20 20),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z1971 u98 98),(R Z5193 u20 20),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u124 Z2672 124),Z6146,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u16 Z577 16),Z3635,Z7617,(R u16 Z577 16)⟩,⟨Z1369,Z4540,Z1369,Z1369⟩,⟨Z2197,(R Z5320 u20 20),Z2197,Z2197⟩,⟨Z2856,Z6510,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3043,(R Z6845 u98 98),(R u65 Z64 65)⟩,⟨Z932,Z3880,(R Z7762 u98 98),Z932⟩,⟨Z1553,Z4973,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z5567,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z286 72),Z3300,Z7151,(R u72 Z286 72)⟩,⟨Z1120,(R Z4168 u78 78),Z1120,Z1120⟩,⟨Z1824,(R Z5105 u78 78),Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z5865,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3498,(R Z7523 u98 98),(R Z507 u78 78)⟩,⟨(R u72 Z1241 72),Z4354,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2042,Z5217,Z2042,Z2042⟩,⟨(R Z2756 u62 62),Z6218,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z606,Z3690,(R Z7652 u99 99),Z606⟩,⟨Z1407,Z4608,Z1407,Z1407⟩,⟨Z2242,(R Z5358 u20 20),Z2242,Z2242⟩,⟨Z2872,(R Z6574 u99 99),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3094 124),Z6865,(R u65 Z115 65)⟩,⟨Z983,Z4056,(R Z7789 u99 99),Z983⟩,⟨(R u93 Z1591 93),Z5014,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2444 16),Z5620,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3325,(R Z7239 u99 99),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1158,Z4200,Z1158,Z1158⟩,⟨Z1862,(R Z5128 u78 78),Z1862,Z1862⟩,⟨(R u49 Z2578 49),Z6002,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z539,Z3546,Z7545,Z539⟩,⟨Z1304,Z4428,Z1304,Z1304⟩,⟨(R u72 Z2069 72),Z5249,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2796,Z6374,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z682 16),Z3733,Z7680,(R u16 Z682 16)⟩,⟨Z1440,Z4707,Z1440,Z1440⟩,⟨Z2272,(R Z5398 u20 20),Z2272,Z2272⟩,⟨Z2891,Z6638,Z2891,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R u124 Z2984 124) 126),Z6761,(R u1 Z18 1)⟩,⟨(R u16 Z790 16),Z3800,Z7714,(R u16 Z790 16)⟩,⟨(R u29 Z1470 29),Z4923,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2309 45),Z5459,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u72 Z179 72),(R u126 (R Z3207 u125 125) 126),(R Z6996 u98 98),(R u72 Z179 72)⟩,⟨Z1032,Z4119,Z7828,Z1032⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2486 u80 80),Z5712,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3385,Z7312,(R (R u72 Z401 72) u80 80)⟩,⟨Z1196,(R Z4257 u20 20),Z1196,Z1196⟩,⟨Z1936,(R Z5161 u78 78),Z1936,Z1936⟩,⟨(R (R Z2653 u20 20) u60 60),Z6082,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z565,Z3594,(R Z7596 u98 98),Z565⟩,⟨Z1349,Z4520,Z1349,Z1349⟩,⟨Z2159,Z5293,Z2159,Z2159⟩,⟨Z2841,Z6466,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3021 u60 60),(R Z6829 u98 98),(R u1 Z36 1)⟩,⟨(R Z906 u20 20),Z3847,(R Z7745 u98 98),(R Z906 u20 20)⟩,⟨(R u29 Z1501 29),(R Z4946 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z5516,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z247,Z3264,Z7111,Z247⟩,⟨(R u93 Z1083 93),(R Z4143 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1774,(R Z5088 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z5749,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z469,Z3462,Z7493,Z469⟩,⟨Z1229,(R Z4300 u20 20),Z1229,Z1229⟩,⟨(R Z1975 u98 98),(R Z5197 u20 20),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2681,Z6185,Z2681,Z2681⟩⟩,⟨⟨Z581,Z3642,Z7635,Z581⟩,⟨Z1381,Z4556,Z1381,Z1381⟩,⟨Z2206,(R Z5327 u20 20),Z2206,Z2206⟩,⟨Z2860,Z6531,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u124 Z3080 124),(R Z6849 u99 99),(R Z87 u98 98)⟩,⟨Z953,Z3884,(R Z7771 u99 99),Z953⟩,⟨(R u29 Z1557 29),Z4986,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z5593,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z321 u8 8),(R u126 Z3304 126),Z7156,(R Z321 u8 8)⟩,⟨Z1134,(R Z4172 u78 78),Z1134,Z1134⟩,⟨Z1828,(R Z5110 u78 78),Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z5958,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3505,(R Z7530 u98 98),(R Z511 u78 78)⟩,⟨Z1245,Z4380,Z1245,Z1245⟩,⟨(R (R Z2053 u8 8) u39 39),Z5225,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2764,(R Z6254 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R Z613 u80 80),Z3710,(R Z7657 u99 99),(R Z613 u80 80)⟩,⟨Z1411,Z4656,Z1411,Z1411⟩,⟨Z2247,(R Z5368 u20 20),Z2247,Z2247⟩,⟨Z2876,(R Z6590 u99 99),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3098 124),Z6873,(R u65 Z126 65)⟩,⟨Z988,Z4062,Z7798,Z988⟩,⟨(R u93 Z1595 93),Z5022,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u16 Z2451 16),Z5643,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u103 Z342 103),Z3335,Z7246,(R u103 Z342 103)⟩,⟨Z1167,Z4211,Z1167,Z1167⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z5134 u78 78),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u49 Z2588 49),Z6014,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z544,Z3564,Z7549,Z544⟩,⟨Z1315,Z4451,Z1315,Z1315⟩,⟨(R u72 Z2075 72),Z5259,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u103 Z2816 103),Z6394,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z732 16),Z3758,(R Z7690 u98 98),(R u16 Z732 16)⟩,⟨(R u124 Z1446 124),(R Z4904 u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2278 124),(R Z5411 u20 20),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u113 Z2921 113),Z6654,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2988 124),Z6798,(R u65 Z22 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z3817,Z7729,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1483 29),Z4927,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z5468,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z183,Z3216,Z7009,Z183⟩,⟨Z1036,(R Z4124 u78 78),Z7844,Z1036⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),Z5720,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3412,(R Z7344 u99 99),(R (R u72 Z405 72) u80 80)⟩,⟨Z1200,(R Z4266 u20 20),Z1200,Z1200⟩,⟨Z1945,(R Z5174 u78 78),Z1945,Z1945⟩,⟨Z2661,Z6098,Z2661,Z2661⟩⟩,⟨⟨Z569,Z3614,Z7605,Z569⟩,⟨Z1355,Z4531,Z1355,Z1355⟩,⟨Z2178,Z5302,Z2178,Z2178⟩,⟨Z2846,Z6482,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3029 124),Z6834,(R u1 Z40 1)⟩,⟨Z921,Z3854,(R Z7749 u98 98),Z921⟩,⟨(R u29 Z1506 29),Z4956,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z5533,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z266,Z3284,Z7121,Z266⟩,⟨Z1107,(R Z4148 u78 78),Z1107,Z1107⟩,⟨Z1789,(R Z5095 u78 78),Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z5797,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z478,Z3471,Z7504,Z478⟩,⟨(R u72 Z1233 72),Z4316,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5203 u20 20),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2708 113),(R Z6194 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z585,Z3649,(R (R Z7643 u98 98) u99 99),Z585⟩,⟨Z1388,Z4572,Z1388,Z1388⟩,⟨Z2212,(R Z5341 u20 20),Z2212,Z2212⟩,⟨Z2864,(R Z6542 u98 98),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3084 124),(R Z6854 u99 99),(R u1 Z91 1)⟩,⟨(R Z960 u20 20),(R Z3910 u20 20),(R Z7776 u99 99),(R Z960 u20 20)⟩,⟨(R u29 Z1567 29),Z5002,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5602,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R u124 Z3308 124),Z7207,(R (R Z325 u8 8) u39 39)⟩,⟨Z1143,(R Z4186 u78 78),Z1143,Z1143⟩,⟨Z1832,(R Z5116 u78 78),Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z5978,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z522,Z3531,(R Z7534 u99 99),Z522⟩,⟨Z1254,Z4388,Z1254,Z1254⟩,⟨(R u103 Z2059 103),Z5231,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2773,Z6274,Z2773,Z2773⟩⟩,⟨⟨(R Z617 u80 80),Z3718,Z7662,(R Z617 u80 80)⟩,⟨Z1419,Z4675,Z1419,Z1419⟩,⟨Z2257,(R Z5375 u20 20),Z2257,Z2257⟩,⟨Z2880,Z6603,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R u124 Z3102 124),Z6951,(R (R Z162 u8 8) u20 20)⟩,⟨Z1019,Z4077,Z7802,Z1019⟩,⟨Z1624,Z5046,Z1624,Z1624⟩,⟨(R u16 Z2455 16),Z5656,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u103 Z346 103),Z3352,(R Z7251 u98 98),(R u103 Z346 103)⟩,⟨Z1172,Z4220,Z1172,Z1172⟩,⟨(R Z1870 u98 98),(R Z5141 u78 78),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2602 113),Z6030,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z548,Z3574,Z7563,Z548⟩,⟨Z1323,Z4470,Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z5264,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,(R Z6410 u98 98),Z2820,Z2820⟩⟩,⟨⟨(R Z771 u80 80),Z3763,(R Z7696 u98 98),(R Z771 u80 80)⟩,⟨Z1450,(R Z4908 u78 78),Z1450,Z1450⟩,⟨(R u124 Z2287 124),Z5426,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z2946,Z6674,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2999,(R Z6809 u99 99),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3823,(R (R Z7735 u98 98) u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),Z4932,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z5489,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z187,Z3235,Z7017,Z187⟩,⟨Z1040,(R Z4131 u78 78),Z7850,Z1040⟩,⟨Z1727,(R (R Z5076 u20 20) u78 78),Z1727,Z1727⟩,⟨(R u49 Z2505 49),Z5733,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3430,(R Z7354 u98 98),(R u65 Z434 65)⟩,⟨Z1210,(R Z4276 u20 20),Z1210,Z1210⟩,⟨Z1949,(R Z5182 u78 78),Z1949,Z1949⟩,⟨Z2667,Z6122,Z2667,Z2667⟩⟩,⟨⟨Z573,Z3619,Z7613,Z573⟩,⟨Z1359,Z4535,Z1359,Z1359⟩,⟨(R Z2186 u98 98),(R Z5313 u20 20),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2852,(R Z6494 u98 98),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3033 124),(R Z6840 u98 98),(R u1 Z44 1)⟩,⟨Z927,Z3861,(R Z7753 u98 98),Z927⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4966,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5538,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z270 u8 8),(R u126 Z3294 126),(R Z7136 u98 98),(R Z270 u8 8)⟩,⟨Z1116,(R Z4156 u78 78),Z1116,Z1116⟩,⟨Z1820,(R Z5101 u78 78),Z1820,Z1820⟩,⟨(R u113 Z2521 113),Z5843,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z499,Z3491,Z7514,Z499⟩,⟨(R u72 Z1237 72),Z4334,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5211,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2734,Z6203,Z2734,Z2734⟩⟩,⟨⟨Z599,Z3672,(R Z7647 u98 98),Z599⟩,⟨Z1395,Z4600,Z1395,Z1395⟩,⟨Z2238,(R Z5346 u20 20),Z2238,Z2238⟩,⟨Z2868,(R Z6558 u98 98),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3089 124),Z6858,(R u1 Z101 1)⟩,⟨Z969,(R Z4051 u78 78),(R Z7780 u99 99),Z969⟩,⟨(R u93 Z1581 93),Z5007,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5608,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u72 Z331 72),Z3319,(R Z7228 u98 98),(R u72 Z331 72)⟩,⟨Z1148,(R Z4192 u20 20),Z1148,Z1148⟩,⟨Z1836,(R Z5122 u78 78),Z1836,Z1836⟩,⟨(R u113 Z2557 113),(R Z5990 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z533,Z3539,Z7541,Z533⟩,⟨(R u93 Z1286 93),Z4404,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u72 Z2063 72) 103),Z5243,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R u126 Z2778 126),Z6358,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3725,Z7669,(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1436 u60 60),Z4694,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2267 u60 60),(R Z5383 u20 20),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2886,Z6626,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R u45 (R u29 Z3124 29) 45),Z6975,(R (R Z166 u8 8) u20 20)⟩,⟨Z1023,Z4088,Z7810,Z1023⟩,⟨Z1650,(R (R Z5057 u20 20) u78 78),Z1650,Z1650⟩,⟨Z2469,Z5662,Z2469,Z2469⟩⟩,⟨⟨(R u72 Z385 72),Z3359,Z7265,(R u72 Z385 72)⟩,⟨Z1179,Z4238,Z1179,Z1179⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5147 u78 78),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2614 113),Z6050,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z556,Z3579,(R Z7578 u98 98),Z556⟩,⟨Z1330,Z4488,Z1330,Z1330⟩,⟨Z2136,Z5271,Z2136,Z2136⟩,⟨(R u103 Z2827 103),Z6430,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z776,Z3771,(R Z7700 u99 99),Z776⟩,⟨(R u124 Z1454 124),(R Z4912 u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2299 45),Z5438,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2970 u60 60),(R Z6721 u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z2978 126),(R Z6755 u99 99),(R u1 Z8 1)⟩,⟨(R u16 Z784 16),Z3795,Z7711,(R u16 Z784 16)⟩,⟨(R u124 Z1459 124),(R Z4920 u78 78),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2305 45),Z5455,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z175,(R u126 Z3202 126),(R Z6993 u98 98),Z175⟩,⟨Z1029,Z4104,Z7824,Z1029⟩,⟨(R Z1657 u80 80),(R Z5062 u78 78),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2483 u80 80),Z5708,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z395 72),Z3378,Z7285,(R u72 Z395 72)⟩,⟨Z1192,Z4252,Z1192,Z1192⟩,⟨Z1925,(R Z5158 u78 78),Z1925,Z1925⟩,⟨(R (R Z2650 u20 20) u60 60),Z6070,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z562,Z3589,(R Z7589 u98 98),Z562⟩,⟨Z1344,Z4514,Z1344,Z1344⟩,⟨Z2156,Z5280,Z2156,Z2156⟩,⟨(R u103 Z2833 103),(R Z6454 u98 98),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3018,Z6823,(R u65 Z32 65)⟩,⟨Z900,Z3830,(R Z7742 u98 98),Z900⟩,⟨(R u93 Z1494 93),(R Z4941 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z5505,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z226 65),(R Z3260 u125 125),Z7087,(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R Z4138 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1736,(R (R Z5083 u20 20) u78 78),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z5742,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z462,Z3456,Z7370,Z462⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4292 u20 20),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z1972 u98 98),(R Z5194 u20 20),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2673,Z6150,Z2673,Z2673⟩⟩,⟨⟨(R u16 Z578 16),Z3637,Z7625,(R u16 Z578 16)⟩,⟨Z1370,Z4550,Z1370,Z1370⟩,⟨Z2198,(R Z5321 u20 20),Z2198,Z2198⟩,⟨Z2857,Z6514,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3044,(R Z6846 u98 98),(R u65 Z66 65)⟩,⟨Z933,Z3881,(R Z7767 u98 98),Z933⟩,⟨(R u29 Z1554 29),Z4974,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z5572,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u72 Z289 72),(R u126 (R u124 Z3301 124) 126),Z7152,(R u72 Z289 72)⟩,⟨Z1121,(R Z4169 u78 78),Z1121,Z1121⟩,⟨Z1825,(R Z5106 u78 78),Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z5935,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3500,(R Z7524 u98 98),(R Z508 u78 78)⟩,⟨Z1242,Z4356,Z1242,Z1242⟩,⟨Z2044,Z5218,Z2044,Z2044⟩,⟨Z2757,Z6238,Z2757,Z2757⟩⟩,⟨⟨Z607,Z3691,(R Z7653 u99 99),Z607⟩,⟨Z1408,Z4620,Z1408,Z1408⟩,⟨Z2243,(R Z5363 u20 20),Z2243,Z2243⟩,⟨Z2873,(R Z6578 u99 99),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3095 124),Z6866,(R u65 Z116 65)⟩,⟨Z984,(R Z4057 u20 20),(R Z7790 u99 99),Z984⟩,⟨(R u93 Z1592 93),Z5015,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2445 16),Z5632,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3326,Z7240,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1160,Z4202,Z1160,Z1160⟩,⟨Z1863,(R Z5129 u78 78),Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6003,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z541,Z3547,Z7546,Z541⟩,⟨Z1307,Z4442,Z1307,Z1307⟩,⟨(R u72 Z2071 72),Z5253,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2809,Z6378,Z2809,Z2809⟩⟩,⟨⟨Z696,Z3735,Z7683,Z696⟩,⟨Z1442,Z4708,Z1442,Z1442⟩,⟨(R u124 Z2274 124),(R Z5399 u20 20),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2892,Z6649,Z2892,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R u124 Z2985 124) 126),Z6768,(R u65 Z19 65)⟩,⟨(R u16 Z793 16),Z3811,Z7717,(R u16 Z793 16)⟩,⟨(R u29 Z1474 29),Z4924,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2312 45),Z5460,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u72 Z180 72),(R u126 (R Z3208 u125 125) 126),(R Z7001 u99 99),(R u72 Z180 72)⟩,⟨Z1033,Z4120,Z7829,Z1033⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5067 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2487 u80 80),Z5716,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u72 Z402 72),Z3386,Z7313,(R u72 Z402 72)⟩,⟨Z1197,(R Z4258 u20 20),Z1197,Z1197⟩,⟨Z1937,(R Z5164 u78 78),Z1937,Z1937⟩,⟨(R (R Z2654 u20 20) u60 60),Z6086,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z566 16),Z3595,(R Z7598 u99 99),(R u16 Z566 16)⟩,⟨Z1350,Z4527,Z1350,Z1350⟩,⟨Z2160,Z5294,Z2160,Z2160⟩,⟨Z2842,Z6470,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3023 u60 60),(R Z6830 u99 99),(R u1 Z37 1)⟩,⟨(R Z907 u20 20),Z3848,(R Z7746 u98 98),(R Z907 u20 20)⟩,⟨(R u29 Z1502 29),(R Z4947 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z5521,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z256,Z3272,Z7117,Z256⟩,⟨Z1091,(R Z4145 u78 78),Z1091,Z1091⟩,⟨(R Z1786 u39 39),(R Z5090 u78 78),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),Z5757,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,Z3465,Z7494,Z471⟩,⟨(R u72 Z1230 72),(R Z4310 u20 20),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z1976 u98 98),(R Z5198 u20 20),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u49 Z2682 49),Z6186,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3644,Z7636,(R u16 Z582 16)⟩,⟨Z1382,Z4566,Z1382,Z1382⟩,⟨Z2209,(R Z5330 u20 20),Z2209,Z2209⟩,⟨Z2861,(R (R Z6533 u98 98) u99 99),Z2861,Z2861⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3081 124),(R Z6850 u99 99),Z88⟩,⟨Z954,Z3885,(R Z7773 u99 99),Z954⟩,⟨(R u29 Z1564 29),Z4991,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5598,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R u126 Z3305 126),Z7157,(R (R Z322 u8 8) u39 39)⟩,⟨Z1138,(R Z4174 u78 78),Z1138,Z1138⟩,⟨Z1829,(R Z5111 u78 78),Z1829,Z1829⟩,⟨(R u49 Z2531 49),Z5962,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z512,Z3506,(R Z7531 u99 99),Z512⟩,⟨(R u72 Z1246 72),Z4382,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5226,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u126 Z2768 126),(R Z6258 u99 99),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z614 u80 80),Z3713,(R Z7658 u99 99),(R Z614 u80 80)⟩,⟨Z1413,Z4660,Z1413,Z1413⟩,⟨Z2249,(R Z5369 u20 20),Z2249,Z2249⟩,⟨Z2877,(R Z6594 u99 99),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3099 124),Z6875,(R u65 Z128 65)⟩,⟨Z1016,Z4064,Z7799,Z1016⟩,⟨Z1606,Z5024,Z1606,Z1606⟩,⟨Z2452,Z5646,Z2452,Z2452⟩⟩,⟨⟨Z343,Z3337,Z7247,Z343⟩,⟨Z1169,Z4212,Z1169,Z1169⟩,⟨(R (R Z1867 u98 98) u99 99),(R Z5137 u78 78),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u49 Z2589 49),Z6018,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z545,Z3566,Z7550,Z545⟩,⟨Z1316,Z4452,Z1316,Z1316⟩,⟨(R u72 Z2076 72),Z5261,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2817,Z6398,Z2817,Z2817⟩⟩,⟨⟨Z750,Z3759,(R Z7691 u98 98),Z750⟩,⟨Z1447,(R (R Z4905 u20 20) u78 78),Z1447,Z1447⟩,⟨(R u124 Z2282 124),Z5420,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u113 Z2933 113),Z6658,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z2989 126),Z6799,(R u65 Z23 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z3818,Z7731,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1484 93),Z4928,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z5474,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u72 Z184 72),Z3232,Z7010,(R u72 Z184 72)⟩,⟨Z1037,(R (R Z4126 u20 20) u78 78),Z7846,Z1037⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5073 u20 20) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z5721,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z406,Z3422,Z7345,Z406⟩,⟨Z1201,(R Z4270 u20 20),Z1201,Z1201⟩,⟨Z1946,(R Z5177 u78 78),Z1946,Z1946⟩,⟨(R u124 Z2662 124),Z6106,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z570 16),Z3615,Z7607,(R u16 Z570 16)⟩,⟨Z1356,Z4532,Z1356,Z1356⟩,⟨(R Z2183 u98 98),Z5303,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2847,Z6486,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3030 124),Z6836,(R u1 Z41 1)⟩,⟨Z922,Z3855,(R Z7750 u98 98),Z922⟩,⟨(R u29 Z1508 29),Z4957,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5535,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z267,(R u126 (R u124 Z3291 124) 126),(R (R Z7128 u98 98) u99 99),Z267⟩,⟨Z1108,(R Z4150 u78 78),Z1108,Z1108⟩,⟨(R Z1791 u39 39),(R Z5096 u78 78),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2518 113),Z5802,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z481,Z3472,Z7505,Z481⟩,⟨Z1234,Z4326,Z1234,Z1234⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z5204 u20 20),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2719 113),(R Z6198 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z593,Z3651,(R Z7644 u98 98),Z593⟩,⟨Z1389,Z4576,Z1389,Z1389⟩,⟨Z2215,(R Z5342 u20 20),Z2215,Z2215⟩,⟨Z2865,(R Z6546 u98 98),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3086 124),(R Z6855 u99 99),(R u1 Z92 1)⟩,⟨Z962,Z3922,(R Z7777 u99 99),Z962⟩,⟨(R u29 Z1568 29),Z5003,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z5603,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z328 72),(R u124 Z3309 124),Z7213,(R u72 Z328 72)⟩,⟨Z1144,(R Z4187 u78 78),Z1144,Z1144⟩,⟨Z1833,(R Z5118 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z5982,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z528,Z3533,(R Z7538 u99 99),Z528⟩,⟨(R u29 Z1255 29),Z4396,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R u72 Z2060 72) 103),Z5236,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u126 Z2774 126),Z6278,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z618,Z3719,Z7666,Z618⟩,⟨Z1425,Z4676,Z1425,Z1425⟩,⟨Z2260,(R Z5376 u20 20),Z2260,Z2260⟩,⟨Z2883,Z6606,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u124 Z3103 124),Z6971,(R Z163 u8 8)⟩,⟨Z1020,Z4078,Z7803,Z1020⟩,⟨(R u16 Z1625 16),Z5047,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2456,Z5657,Z2456,Z2456⟩⟩,⟨⟨(R u72 Z380 72),Z3353,(R Z7253 u98 98),(R u72 Z380 72)⟩,⟨Z1173,Z4234,Z1173,Z1173⟩,⟨Z1871,(R Z5142 u78 78),Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6034,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z550,Z3575,(R Z7568 u98 98),Z550⟩,⟨Z1327,Z4471,Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z5267,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2821 103),(R Z6414 u99 99),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z772 u80 80),Z3764,(R Z7697 u99 99),(R Z772 u80 80)⟩,⟨Z1451,(R Z4909 u78 78),Z1451,Z1451⟩,⟨(R u124 Z2288 124),Z5432,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6678,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3011,Z6811,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3825,(R (R Z7736 u98 98) u99 99),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z4933,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z5494,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z191,Z3237,Z7021,Z191⟩,⟨Z1041,(R Z4132 u78 78),Z1041,Z1041⟩,⟨Z1729,(R (R Z5077 u20 20) u78 78),Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z5734,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3451,(R Z7355 u98 98),(R u65 Z440 65)⟩,⟨Z1216,(R Z4278 u20 20),Z1216,Z1216⟩,⟨Z1950,(R Z5183 u78 78),Z1950,Z1950⟩,⟨(R u124 Z2668 124),Z6126,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z574,Z3620,Z7614,Z574⟩,⟨Z1360,Z4536,Z1360,Z1360⟩,⟨(R Z2187 u98 98),(R Z5316 u20 20),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2853,(R Z6498 u99 99),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3034 124),(R Z6841 u98 98),(R u1 Z45 1)⟩,⟨Z928,Z3866,(R Z7758 u98 98),Z928⟩,⟨(R u93 Z1531 93),Z4967,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z5541,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z276 72),(R u124 Z3295 124),(R Z7138 u99 99),(R u72 Z276 72)⟩,⟨Z1117,(R Z4163 u78 78),Z1117,Z1117⟩,⟨Z1821,(R Z5102 u78 78),Z1821,Z1821⟩,⟨Z2522,Z5846,Z2522,Z2522⟩⟩,⟨⟨Z500,Z3493,Z7515,Z500⟩,⟨Z1238,Z4336,Z1238,Z1238⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5212,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2738,Z6206,Z2738,Z2738⟩⟩,⟨⟨Z600,Z3675,(R Z7649 u98 98),Z600⟩,⟨Z1396,Z4602,Z1396,Z1396⟩,⟨(R Z2239 u99 99),(R Z5347 u20 20),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2869,(R Z6562 u98 98),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3090 124),Z6862,(R u1 Z102 1)⟩,⟨Z971,(R Z4052 u78 78),(R Z7781 u99 99),Z971⟩,⟨(R u93 Z1582 93),Z5008,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),Z5611,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z332 72),Z3320,Z7230,(R u72 Z332 72)⟩,⟨Z1149,Z4194,Z1149,Z1149⟩,⟨Z1837,(R Z5123 u78 78),Z1837,Z1837⟩,⟨Z2575,(R Z5994 u99 99),Z2575,Z2575⟩⟩,⟨⟨Z534,Z3540,Z7542,Z534⟩,⟨(R u93 Z1287 93),Z4408,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2064 103),Z5246,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u126 Z2780 126),(R Z6362 u98 98),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3726,Z7670,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4695,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2268 u60 60),(R Z5385 u20 20),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2888,Z6629,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R u45 (R u29 Z3125 29) 45),(R Z6982 u98 98),(R (R Z167 u8 8) u20 20)⟩,⟨Z1024,Z4094,Z7818,Z1024⟩,⟨(R Z1653 u80 80),(R Z5058 u78 78),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2472,Z5675,Z2472,Z2472⟩⟩,⟨⟨(R u72 Z386 72),Z3372,Z7266,(R u72 Z386 72)⟩,⟨Z1180,Z4239,Z1180,Z1180⟩,⟨(R u109 Z1906 109),(R Z5148 u78 78),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z6054,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z557,Z3581,(R Z7579 u99 99),Z557⟩,⟨Z1332,Z4494,Z1332,Z1332⟩,⟨Z2144,Z5272,Z2144,Z2144⟩,⟨Z2828,Z6434,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z778 16),Z3773,(R Z7702 u99 99),(R u16 Z778 16)⟩,⟨(R u124 Z1455 124),(R Z4914 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2300 45),Z5439,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6724,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u126 Z2979 126),Z6757,(R u1 Z11 1)⟩,⟨(R u16 Z787 16),Z3797,Z7712,(R u16 Z787 16)⟩,⟨Z1460,(R Z4921 u20 20),Z1460,Z1460⟩,⟨(R u45 Z2306 45),Z5457,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z176,(R u126 (R Z3205 u125 125) 126),(R Z6994 u98 98),Z176⟩,⟨Z1030,Z4107,Z7825,Z1030⟩,⟨(R Z1658 u80 80),(R Z5063 u78 78),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2484 u80 80),Z5710,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u72 Z398 72),Z3382,Z7290,(R u72 Z398 72)⟩,⟨Z1193,(R Z4254 u20 20),Z1193,Z1193⟩,⟨Z1931,(R Z5159 u78 78),Z1931,Z1931⟩,⟨(R Z2651 u20 20),Z6074,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z563,Z3591,(R Z7590 u98 98),Z563⟩,⟨Z1347,Z4516,Z1347,Z1347⟩,⟨Z2157,Z5281,Z2157,Z2157⟩,⟨Z2835,(R Z6458 u99 99),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3019,Z6825,(R u65 Z34 65)⟩,⟨Z901,Z3842,(R Z7743 u98 98),Z901⟩,⟨(R u93 Z1496 93),(R Z4942 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z5510,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3261 u125 125),Z7088,(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),(R Z4139 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1737,(R (R Z5084 u20 20) u78 78),Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z5743,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z465,Z3458,Z7377,Z465⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4294 u20 20),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z1973 u98 98),(R Z5195 u20 20),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u124 Z2674 124),Z6154,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z579,Z3639,(R Z7633 u98 98),Z579⟩,⟨Z1375,Z4551,Z1375,Z1375⟩,⟨Z2199,(R Z5322 u20 20),Z2199,Z2199⟩,⟨Z2858,Z6518,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3051,(R Z6847 u98 98),(R u65 Z67 65)⟩,⟨Z934,Z3882,(R Z7769 u99 99),Z934⟩,⟨(R u29 Z1555 29),Z4980,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z5577,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z298 u78 78),(R u126 (R u124 Z3302 124) 126),Z7153,(R Z298 u78 78)⟩,⟨Z1127,(R Z4170 u78 78),Z1127,Z1127⟩,⟨Z1826,(R Z5108 u78 78),Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z5939,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z509,Z3501,(R Z7525 u98 98),Z509⟩,⟨(R u72 Z1243 72),Z4368,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2047,Z5222,Z2047,Z2047⟩,⟨(R Z2759 u62 62),Z6242,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z611,Z3707,(R Z7654 u99 99),Z611⟩,⟨Z1409,Z4652,Z1409,Z1409⟩,⟨Z2244,(R Z5364 u20 20),Z2244,Z2244⟩,⟨Z2874,(R Z6582 u99 99),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3096 124),Z6867,(R u65 Z117 65)⟩,⟨Z985,(R Z4058 u20 20),(R Z7795 u99 99),Z985⟩,⟨(R u93 Z1593 93),Z5016,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2448 16),Z5637,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z340,Z3328,Z7241,Z340⟩,⟨Z1161,Z4209,Z1161,Z1161⟩,⟨Z1864,(R Z5131 u78 78),Z1864,Z1864⟩,⟨(R u49 Z2586 49),Z6006,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z542,Z3550,Z7547,Z542⟩,⟨Z1309,Z4444,Z1309,Z1309⟩,⟨(R u72 Z2072 72),Z5254,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2810 u39 39),Z6382,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z724,Z3739,(R (R Z7688 u98 98) u99 99),Z724⟩,⟨(R u124 Z1443 124),Z4718,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2276 124),(R Z5403 u20 20),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2893,Z6650,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z2986 124),(R Z6796 u98 98),(R u65 Z20 65)⟩,⟨(R u16 Z796 16),Z3813,Z7725,(R u16 Z796 16)⟩,⟨(R u29 Z1477 29),Z4925,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z5463,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z181,(R u126 (R Z3209 u125 125) 126),(R Z7002 u99 99),Z181⟩,⟨Z1034,(R Z4122 u78 78),Z7831,Z1034⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z5718,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3388,Z7318,(R (R u72 Z403 72) u80 80)⟩,⟨Z1198,(R Z4260 u20 20),Z1198,Z1198⟩,⟨Z1940,(R Z5172 u78 78),Z1940,Z1940⟩,⟨(R u124 Z2659 124),Z6090,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z567,Z3596,(R Z7599 u99 99),Z567⟩,⟨Z1353,Z4528,Z1353,Z1353⟩,⟨Z2161,Z5298,Z2161,Z2161⟩,⟨Z2843,Z6474,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3026 124),Z6832,(R u1 Z38 1)⟩,⟨Z908,Z3850,(R Z7747 u98 98),Z908⟩,⟨(R u29 Z1503 29),(R Z4948 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z5527,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z257,Z3273,(R Z7118 u98 98),Z257⟩,⟨Z1095,(R Z4146 u78 78),Z1095,Z1095⟩,⟨(R Z1787 u39 39),(R Z5091 u78 78),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2515 113),Z5770,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3467,(R Z7502 u98 98),Z472⟩,⟨Z1231,(R Z4312 u20 20),Z1231,Z1231⟩,⟨(R u103 Z2011 103),(R Z5199 u20 20),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2687 49),Z6187,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z583 16),Z3645,Z7641,(R u16 Z583 16)⟩,⟨Z1383,Z4568,Z1383,Z1383⟩,⟨Z2210,(R Z5333 u20 20),Z2210,Z2210⟩,⟨Z2862,(R (R Z6534 u98 98) u99 99),Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3082 124),(R Z6851 u99 99),(R u1 Z89 1)⟩,⟨(R Z958 u20 20),Z3886,(R Z7774 u99 99),(R Z958 u20 20)⟩,⟨(R u29 Z1565 29),Z4992,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z5599,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R u126 Z3306 126),Z7165,(R (R Z323 u8 8) u39 39)⟩,⟨Z1140,(R Z4175 u78 78),Z1140,Z1140⟩,⟨Z1830,(R Z5114 u78 78),Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z5966,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z513,Z3527,(R Z7532 u99 99),Z513⟩,⟨(R u72 Z1247 72),Z4384,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2056 u8 8),Z5228,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u126 Z2769 126),Z6262,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z615,Z3715,(R Z7659 u99 99),Z615⟩,⟨Z1414,Z4672,Z1414,Z1414⟩,⟨Z2253,(R Z5372 u20 20),Z2253,Z2253⟩,⟨Z2878,(R Z6598 u99 99),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R u124 Z3100 124),Z6876,(R Z139 u99 99)⟩,⟨Z1017,Z4068,Z7800,Z1017⟩,⟨(R u16 Z1616 16),Z5037,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u16 Z2453 16),Z5653,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u103 Z344 103),Z3339,(R (R Z7248 u98 98) u99 99),(R u103 Z344 103)⟩,⟨Z1170,Z4214,Z1170,Z1170⟩,⟨(R (R Z1868 u98 98) u99 99),(R Z5138 u78 78),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u49 Z2590 49),Z6022,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z546,Z3569,Z7551,Z546⟩,⟨Z1321,Z4456,Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z5262,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2818,Z6402,Z2818,Z2818⟩⟩,⟨⟨Z767,Z3761,(R Z7692 u98 98),Z767⟩,⟨(R u124 Z1448 124),(R Z4906 u78 78),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2283,Z5422,Z2283,Z2283⟩,⟨(R u113 Z2934 113),Z6662,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z2990 126),Z6801,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3820,(R (R Z7733 u98 98) u99 99),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z4930,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z5476,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3233,Z7011,(R u72 Z185 72)⟩,⟨Z1038,(R (R Z4128 u20 20) u78 78),Z7847,Z1038⟩,⟨Z1723,(R (R Z5074 u20 20) u78 78),Z1723,Z1723⟩,⟨(R u49 Z2498 49),Z5724,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3424,Z7352,(R u1 Z408 1)⟩,⟨Z1203,(R Z4272 u20 20),Z1203,Z1203⟩,⟨Z1947,(R Z5178 u78 78),Z1947,Z1947⟩,⟨(R u124 Z2663 124),Z6114,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u16 Z571 16),Z3617,Z7611,(R u16 Z571 16)⟩,⟨Z1357,Z4533,Z1357,Z1357⟩,⟨(R Z2184 u98 98),Z5306,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2849,Z6490,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3031 124),Z6838,(R u1 Z42 1)⟩,⟨Z923,Z3856,(R Z7751 u98 98),Z923⟩,⟨(R u93 Z1527 93),Z4960,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z5536,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z268 u8 8),(R u126 Z3292 126),(R Z7130 u98 98),(R Z268 u8 8)⟩,⟨Z1111,(R Z4151 u78 78),Z1111,Z1111⟩,⟨Z1818,(R Z5097 u78 78),Z1818,Z1818⟩,⟨(R u113 Z2519 113),Z5807,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z488,Z3488,(R Z7512 u98 98),Z488⟩,⟨(R u72 Z1235 72),Z4328,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5207 u20 20),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2720 113),Z6201,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z594,Z3668,(R Z7645 u98 98),Z594⟩,⟨Z1391,Z4588,Z1391,Z1391⟩,⟨(R Z2236 u99 99),(R Z5343 u20 20),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2866,(R Z6550 u98 98),Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3087 124),Z6856,(R u1 Z99 1)⟩,⟨Z967,Z3950,(R Z7778 u99 99),Z967⟩,⟨(R u29 Z1569 29),Z5005,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z5604,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3317,Z7219,(R u72 Z329 72)⟩,⟨Z1145,(R Z4188 u78 78),Z1145,Z1145⟩,⟨Z1834,(R Z5120 u78 78),Z1834,Z1834⟩,⟨(R u113 Z2553 113),Z5986,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z530,Z3536,Z7539,Z530⟩,⟨(R u29 Z1261 29),Z4402,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2061 103),Z5237,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u126 Z2775 126),Z6350,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3722,Z7667,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1434 u20 20),Z4680,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2263 u60 60),(R Z5377 u20 20),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2884,Z6610,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R u124 Z3104 124),(R Z6972 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1021,Z4079,Z7807,Z1021⟩,⟨(R u16 Z1626 16),Z5050,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2466,Z5658,Z2466,Z2466⟩⟩,⟨⟨(R u72 Z382 72),Z3355,(R Z7258 u99 99),(R u72 Z382 72)⟩,⟨Z1174,Z4235,Z1174,Z1174⟩,⟨(R u45 Z1879 45),(R Z5143 u78 78),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2605 113),Z6038,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z551,Z3577,(R Z7569 u99 99),Z551⟩,⟨Z1328,Z4472,Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z5268,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2822,Z6418,Z2822,Z2822⟩⟩,⟨⟨(R Z773 u80 80),Z3765,(R Z7698 u99 99),(R Z773 u80 80)⟩,⟨(R u124 Z1452 124),(R Z4910 u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2290,Z5434,Z2290,Z2290⟩,⟨(R (R Z2968 u60 60) u62 62),Z6682,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3012,(R Z6819 u98 98),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3826,(R (R Z7738 u98 98) u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z4936,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z5498,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3242,Z7029,(R u1 Z195 1)⟩,⟨Z1042,(R Z4134 u78 78),Z1042,Z1042⟩,⟨Z1733,(R (R Z5078 u20 20) u78 78),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z5737,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3452,(R Z7356 u98 98),(R u65 Z446 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4280 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1966,(R Z5186 u78 78),Z1966,Z1966⟩,⟨(R u124 Z2669 124),(R Z6130 u98 98),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z575,Z3632,Z7615,Z575⟩,⟨Z1362,Z4538,Z1362,Z1362⟩,⟨(R Z2188 u98 98),(R Z5317 u20 20),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2854,Z6502,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3035 124),(R Z6842 u98 98),(R u65 Z62 65)⟩,⟨Z930,Z3868,(R Z7760 u98 98),Z930⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4968,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2383 45),Z5554,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u72 Z277 72),(R u124 Z3297 124),(R Z7139 u99 99),(R u72 Z277 72)⟩,⟨Z1118,(R Z4166 u78 78),Z1118,Z1118⟩,⟨Z1822,(R Z5103 u78 78),Z1822,Z1822⟩,⟨(R u49 Z2523 49),Z5853,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z501,Z3495,Z7521,Z501⟩,⟨(R u72 Z1239 72),Z4351,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2030,Z5213,Z2030,Z2030⟩,⟨Z2747,Z6210,Z2747,Z2747⟩⟩,⟨⟨Z601,Z3677,(R Z7650 u98 98),Z601⟩,⟨Z1403,Z4603,Z1403,Z1403⟩,⟨(R Z2240 u99 99),(R Z5348 u20 20),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2870,(R Z6566 u98 98),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3092 124),Z6863,(R u1 Z103 1)⟩,⟨Z972,Z4054,(R Z7786 u99 99),Z972⟩,⟨(R u93 Z1583 93),Z5011,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z5612,Z2435,Z2435⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3323,Z7237,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1154,Z4196,Z1154,Z1154⟩,⟨Z1838,(R Z5126 u78 78),Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z5998,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z536,Z3542,Z7543,Z536⟩,⟨(R u93 Z1292 93),Z4422,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 (R u72 Z2065 72) 103),Z5247,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨Z2783,(R Z6366 u99 99),Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3729,Z7671,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1438 u20 20) u60 60),Z4696,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2270,(R Z5386 u20 20),Z2270,Z2270⟩,⟨Z2889,Z6630,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R u126 Z3195 126),(R Z6983 u99 99),(R u72 Z172 72)⟩,⟨Z1025,Z4096,Z7819,Z1025⟩,⟨Z1654,(R Z5059 u78 78),Z1654,Z1654⟩,⟨Z2475,Z5693,Z2475,Z2475⟩⟩,⟨⟨(R u72 Z389 72),Z3373,Z7271,(R u72 Z389 72)⟩,⟨Z1181,Z4240,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5151 u78 78),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2626 u99 99),Z6058,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z559,Z3582,Z7581,Z559⟩,⟨Z1333,Z4495,Z1333,Z1333⟩,⟨Z2145,Z5273,Z2145,Z2145⟩,⟨(R u103 Z2830 103),Z6438,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z780 16),Z3774,(R Z7703 u99 99),(R u16 Z780 16)⟩,⟨Z1456,(R Z4915 u78 78),Z1456,Z1456⟩,⟨(R u45 Z2301 45),Z5443,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6750,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37411 ok37411)
