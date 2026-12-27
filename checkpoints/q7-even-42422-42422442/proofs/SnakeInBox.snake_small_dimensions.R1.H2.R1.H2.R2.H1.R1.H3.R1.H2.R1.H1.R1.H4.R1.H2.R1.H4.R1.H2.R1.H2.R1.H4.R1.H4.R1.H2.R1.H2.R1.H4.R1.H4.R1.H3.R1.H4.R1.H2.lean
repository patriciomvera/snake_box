import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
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
private def s28420 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 89620667432988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 1080949679992782876) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 85221546852364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980549875) (lf 7231916400593078714404) (lf 16980549875) (lf 16980549875))) (node (node (lf 112711552966797) (lf 107214464090164) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 7527082324569524437036) (lf 132503030833297) (lf 132503030833297)) (node (lf 2056413) (lf 1130512369932877872) (lf 2056413) (lf 2056413)) (node (lf 3244303) (lf 1108015258624950328) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044238822162438) (lf 9297861653864642740240) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499763) (lf 1080959575597432878) (lf 499763) (lf 499763)) (node (lf 15906676901) (lf 1107962482066030600) (lf 15906676901) (lf 15906676901)) (lf 3162439)) (node (node (lf 127005875298439) (lf 1080943082922999824) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806208975238779568176) (lf 1135019264605519944) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9298226494919463764140) (lf 792710503452540940) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3219847))) (node (node (node (lf 1089541) (lf 107212987498526) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 7084333437505344225310) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 1130494775464869902) (lf 16040648847) (lf 16040648847)) (node (lf 16577896681) (lf 8707755005684329529380) (lf 16577896681) (lf 16577896681))) (node (node (lf 9961448974183116652550) (lf 1080969474624847936) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 1080958476085690412) (lf 16308953267) (lf 16308953267)) (node (lf 6241820749) (lf 138004279394360) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 9076870070726705397868) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651873420) (lf 7527046280379342618640) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 98962489540660) (lf 1466523) (lf 1466523)) (node (lf 16577847527) (lf 90163711868936) (lf 16577847527) (lf 16577847527)) (lf 3211601)) (node (node (lf 3825606693) (lf 711654509474201628) (lf 3825606693) (lf 3825606693)) (node (lf 46734412128261) (lf 131948912312404) (lf 46734412128261) (lf 46734412128261)) (node (lf 1974385) (lf 7231916387398939181068) (lf 1974385) (lf 1974385)) (lf 13087014947))) (node (node (node (lf 1543626759) (lf 918828887084392492) (lf 1543626759) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 864777994706092062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843385361) (lf 138001997414422) (lf 62127843385361) (lf 62127843385361)) (node (lf 9335178535360133824700) (lf 1062940778772758566) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26939175837705) (lf 1080976068271767619) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025196665124454420) (lf 9298239971626505338924) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826975) (lf 1071964473856475204) (lf 1826975) (lf 1826975)) (lf 3359023)) (node (node (lf 1581201) (lf 810727102596153360) (lf 1581201) (lf 1581201)) (node (lf 8389107741) (lf 1135007169977581622) (lf 8389107741) (lf 8389107741)) (node (lf 16040960235) (lf 1044931877552914440) (lf 16040960235) (lf 16040960235)) (lf 3408225)) (node (node (lf 3020251147) (lf 783712103512260636) (lf 3020251147) (lf 3020251147)) (node (lf 57729259987013) (lf 91269867290632) (lf 57729259987013) (lf 57729259987013)) (node (lf 111225344864161882050265136) (lf 6494001589552452780046) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 918841536031588368))) (node (node (node (lf 24740152582155) (lf 107214061240366) (lf 24740152582155) (lf 24740152582155)) (node (lf 3288702993) (lf 1134993975838146590) (lf 3288702993) (lf 3288702993)) (node (lf 12544308438262509879316) (lf 137999849816102) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3195139) (lf 1107982273275691056) (lf 3195139) (lf 3195139))) (node (node (lf 114910844559501) (lf 138546787385411) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424633159703) (lf 864786792409727022) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990891) (lf 1130533264412213352) (lf 1990891) (lf 1990891)) (lf 3473723)) (node (node (lf 29140078338053) (lf 864770298930003984) (lf 29140078338053) (lf 29140078338053)) (node (lf 532543) (lf 918839883542921280) (lf 532543) (lf 532543)) (node (lf 132507057873069) (lf 936857579513495560) (lf 132507057873069) (lf 132507057873069)) (lf 3309933)) (node (node (lf 59926403964941) (lf 864776896805077020) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925323) (lf 130852286480392) (lf 1925323) (lf 1925323)) (node (lf 1085497268139327664) (lf 127550328602644) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 878296495806578716)))) (node (node (node (node (lf 1335429) (lf 1080953531236483100) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 9298239962830412316700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 891797947766325260) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547829) (lf 8707655926492527198244) (lf 16443547829) (lf 16443547829))) (node (node (lf 7527046286980976582794) (lf 107214598307894) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8855301943827497320592) (lf 7084369473998944649260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2056415) (lf 1130531061630828592) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 8560226106682844512324) (lf 3457297) (lf 3457297))) (node (node (lf 1286299) (lf 711647910793822224) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 9298239972726016966702) (lf 417835) (lf 417835)) (node (lf 1892455) (lf 792711602964119560) (lf 1892455) (lf 1892455)) (lf 3424585)) (node (node (lf 1035927981061849222) (lf 1134986279256768528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1597507) (lf 138546787303496) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 6125057699778824273932) (lf 7584210991) (lf 7584210991)) (lf 3441021))) (node (node (node (lf 2483134469) (lf 1134996726899245086) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 783713202352799774) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074081079438) (lf 936833944174329870) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16510779624) (lf 9076734923155465437220) (lf 16510779624) (lf 16510779624))) (node (node (lf 11745222795) (lf 1135012667535679552) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 918828888426643500) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241755165) (lf 138004682096696) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 10551960982613777399830) (lf 8855211853688846254096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056347) (lf 8855355988668131672116) (lf 2056347) (lf 2056347)) (node (lf 16577781927) (lf 792724797103849480) (lf 16577781927) (lf 16577781927)) (lf 3391829)) (node (node (lf 7046897701) (lf 7084324429206577840156) (lf 7046897701) (lf 7046897701)) (node (lf 97926681115943859833552900) (lf 138546787385430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129856946225) (lf 882782497342423052) (lf 62129856946225) (lf 62129856946225)) (lf 774708755769425936))) (node (node (node (lf 4765048839) (lf 94568939520044) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 864777996316704798) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 747687708499165220) (lf 16174948557) (lf 16174948557)) (node (lf 1024113) (lf 8707745999584586399782) (lf 1024113) (lf 1024113))) (node (node (lf 10035244958226898321416) (lf 13087014996) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098981675319574692) (lf 810743596210094126) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 827459) (lf 1130517868967493702) (lf 827459) (lf 827459)) (lf 3506479)) (node (node (lf 352291) (lf 8855247882485865283600) (lf 352291) (lf 352291)) (node (lf 16980123837) (lf 100062001266742) (lf 16980123837) (lf 16980123837)) (node (lf 68726792478765) (lf 1107982273275625480) (lf 68726792478765) (lf 68726792478765)) (lf 3162467)) (node (node (lf 90068884478223274941366282) (lf 7527082315773431414812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 10402332680) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192074449) (lf 792711603501269006) (lf 132507192074449) (lf 132507192074449)) (lf 79171279937552))) (node (node (node (lf 42333143965709) (lf 107214061436974) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695672337) (lf 1080950779504492574) (lf 62125695672337) (lf 62125695672337)) (node (lf 12617996332616565440534) (lf 936839992360697894) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3326211) (lf 9076680886557006659632) (lf 3326211) (lf 3326211))) (node (node (lf 3422740499) (lf 5829873768000938803216) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 95663954657326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990819) (lf 1130538761970434152) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 1026919682631049378) (lf 9298023783451228373008) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228243487) (lf 105559559405632) (lf 4228243487) (lf 4228243487)) (node (lf 132507057823949) (lf 1044949469739221000) (lf 132507057823949) (lf 132507057823949)) (lf 3342703)) (node (node (lf 59926403915789) (lf 85768350007324) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921869) (lf 135250333057032) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577896691) (lf 792724797103849494) (lf 16577896691) (lf 16577896691)) (lf 810737553593761820)))) (node (node (node (node (lf 1335431) (lf 1135014318951071772) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 774706002158518302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 1130531059214909452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986896951) (lf 882795691481956388) (lf 7986896951) (lf 7986896951))) (node (node (lf 17043571204107) (lf 918841539252813888) (lf 17043571204107) (lf 17043571204107)) (node (lf 3691421747) (lf 864785692092792876) (lf 3691421747) (lf 3691421747)) (node (lf 2056395) (lf 1130534360165761072) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 8560226107782356140102) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 711647912404434960) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 864790090139303988) (lf 1548459) (lf 1548459)) (node (lf 7047274535) (lf 90162369560584) (lf 7047274535) (lf 7047274535)) (lf 3293515)) (node (node (lf 2617548809) (lf 6346391615862070296604) (lf 2617548809) (lf 2617548809)) (node (lf 680003) (lf 112155958083660) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 8707601870102859120652) (lf 16175194347) (lf 16175194347)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 878297596391964716) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 7084360459103108497438) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1130533258372415502) (lf 1712209) (lf 1712209)) (node (lf 2072701) (lf 7674638259462424887334) (lf 2072701) (lf 2072701))) (node (node (lf 6420178585566483398790) (lf 13087014984) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412501) (lf 94564443127852) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353181) (lf 1130512371275055172) (lf 16980353181) (lf 16980353181)) (lf 3457321)) (node (node (lf 14966579343) (lf 783705504831881232) (lf 14966579343) (lf 14966579343)) (node (lf 4362575917) (lf 1080962874132398132) (lf 4362575917) (lf 4362575917)) (node (lf 13282160193960349040712) (lf 936839987327189000) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408215)) (node (node (lf 7046832137) (lf 8855211860285916020764) (lf 7046832137) (lf 7046832137)) (node (lf 125357547602052) (lf 137998104625160) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584210993) (lf 7674728317161321299980) (lf 7584210993) (lf 7584210993)) (lf 810737552788455440))) (node (node (node (lf 108862792384647) (lf 1080971124496269356) (lf 108862792384647) (lf 108862792384647)) (node (lf 62125695688749) (lf 1080950779504295966) (lf 62125695688749) (lf 62125695688749)) (node (lf 131955422757008) (lf 882795697320525860) (lf 131955422757008) (lf 131955422757008)) (node (lf 925761) (lf 9076861025044543668262) (lf 925761) (lf 925761))) (node (node (lf 10035389090457605750792) (lf 6443155523) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134153036538020) (lf 7084369475098456277038) (lf 134153036538020) (lf 134153036538020)) (node (lf 1925349) (lf 1130533262130511942) (lf 1925349) (lf 1925349)) (lf 3473717)) (node (node (lf 1400995) (lf 7527091316375616405520) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 918839882200711232) (lf 12684992669) (lf 12684992669)) (node (lf 62129722466349) (lf 127550328602632) (lf 62129722466349) (lf 62129722466349)) (lf 3342691)) (node (node (lf 11745452171) (lf 7084369465202851627036) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 108862053597192) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057856689) (lf 7674728318260832927758) (lf 132507057856689) (lf 132507057856689)) (lf 1080953530431176720))) (node (node (node (lf 95117487743115) (lf 1135014320159031342) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751783085) (lf 6715398563727063498796) (lf 106114751783085) (lf 106114751783085)) (node (lf 778323) (lf 1062940781927301158) (lf 778323) (lf 778323)) (node (lf 3178761) (lf 9076843016143592292400) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122323) (lf 6715317483540607893520) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974220161190) (lf 918829987267182638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047258181) (lf 1130538762238869612) (lf 7047258181) (lf 7047258181)) (lf 3506497)) (node (node (lf 1368103) (lf 1134986279256653840) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 1080969471202082880) (lf 12953575599) (lf 12953575599)) (node (lf 132507057627309) (lf 1071984262045827080) (lf 132507057627309) (lf 132507057627309)) (lf 3539313)) (node (node (lf 90673421238059478307651596) (lf 918820091662532636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 738667307118845964) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 936856480001851414) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 864776894858919964)))) (node (node (node (node (lf 1597579) (lf 810737553727979550) (lf 1597579) (lf 1597579)) (node (lf 61026184060967) (lf 774706003769131038) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040730823) (lf 1130534357749841932) (lf 16040730823) (lf 16040730823)) (node (lf 13798700558169410289718) (lf 1071946878650089508) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 25840603766799) (lf 105559559241763) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 9298023798844391161900) (lf 12282405043) (lf 12282405043)) (node (lf 6510321749) (lf 138001863180344) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 8707908152260916215888) (lf 3440925) (lf 3440925))) (node (node (lf 10478164998020038606868) (lf 6641602564839673528336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 9298023803242437673012) (lf 1564843) (lf 1564843)) (node (lf 16040927463) (lf 108856348950536) (lf 16040927463) (lf 16040927463)) (lf 3457357)) (node (node (lf 7046832167) (lf 7084261378811794538524) (lf 7046832167) (lf 7046832167)) (node (lf 1728707) (lf 1080976068271849548) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 747674507715854348) (lf 16175194287) (lf 16175194287)) (lf 3473791))) (node (node (node (lf 1006706695) (lf 878307491996762156) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 9297969747952281223198) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 96767425511444) (lf 53331750395921) (lf 53331750395921)) (node (lf 1139548161054703836) (lf 9076590809066900946982) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 44531361898509) (lf 112155823800387) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 1080958476085805100) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510338079) (lf 1044942876092203076) (lf 6510338079) (lf 6510338079)) (lf 3440941)) (node (node (lf 1302673) (lf 783705506442493968) (lf 1302673) (lf 1302673)) (node (lf 4094074909) (lf 7527136373262611120182) (lf 4094074909) (lf 4094074909)) (node (lf 7449976939) (lf 96760781733896) (lf 7449976939) (lf 7449976939)) (lf 3440987)) (node (node (lf 10920940892388130586632) (lf 7084333436405832597532) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 98531217821732469624815622) (lf 16844488712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194609) (lf 78069083832334) (lf 7584194609) (lf 7584194609)) (lf 864770297789153296))) (node (node (node (lf 9597722763) (lf 810743601377476654) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622097) (lf 8855355976573503766558) (lf 35737416622097) (lf 35737416622097)) (node (lf 133055068520594) (lf 792724804284579878) (lf 133055068520594) (lf 133055068520594)) (node (lf 7584096321) (lf 1044931877552980016) (lf 7584096321) (lf 7584096321))) (node (node (lf 11879456911) (lf 131948912312387) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 864786790799114286) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925351) (lf 1130531063778312272) (lf 1925351) (lf 1925351)) (lf 3522871)) (node (node (lf 3020201989) (lf 8855256889685120040976) (lf 3020201989) (lf 3020201989)) (node (lf 1564735) (lf 1080969471201968192) (lf 1564735) (lf 1564735)) (node (lf 110016382146554406048989228) (lf 936856480001851400) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359083)) (node (node (lf 26941055131685) (lf 864776895194464284) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996939) (lf 127553751547912) (lf 5167996939) (lf 5167996939)) (node (lf 1085498367919587504) (lf 936838887815544852) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1134986279256612880))) (node (node (node (lf 112710479126669) (lf 878307492533633076) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607919) (lf 783720899605282860) (lf 132504104607919) (lf 132504104607919)) (node (lf 12765570287955020955674) (lf 96767425577008) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195149) (lf 1044942872669356088) (lf 3195149) (lf 3195149))) (node (node (lf 30238650327059) (lf 702640712344371216) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 95663954755630) (lf 35737953558581) (lf 35737953558581)) (node (lf 15638241477) (lf 792710503452475400) (lf 15638241477) (lf 15638241477)) (lf 3227973)) (node (node (lf 6912663591) (lf 8855355968876922372112) (lf 6912663591) (lf 6912663591)) (node (lf 12819226783) (lf 9298239982621621616704) (lf 12819226783) (lf 12819226783)) (node (lf 9298240007368016167116) (lf 6124958620587021942796) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309943)) (node (node (lf 130303739125925) (lf 85768350105628) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 1130494775330652172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329300565) (lf 7674593222366639472676) (lf 68727329300565) (lf 68727329300565)) (lf 918841536836894748))))) (node (node (node (node (node (lf 1106053) (lf 85768349966364) (lf 1106053) (lf 1106053)) (node (lf 130304812916909) (lf 1134992876326535196) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 137998104985612) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662517) (lf 7305703376888051138596) (lf 16443662517) (lf 16443662517))) (node (node (lf 6346382602072256233604) (lf 1080962874132160564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607889) (lf 810742497369554988) (lf 132504104607889) (lf 132504104607889)) (node (lf 1810587) (lf 936845489918836784) (lf 1810587) (lf 1810587)) (node (lf 3375377) (lf 7674737355146901635140) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 6346391609265000529936) (lf 1269787) (lf 1269787)) (node (lf 499755) (lf 1135002771931185198) (lf 499755) (lf 499755)) (node (lf 16443547845) (lf 78066802081800) (lf 16443547845) (lf 16443547845)) (lf 3211591)) (node (node (lf 819750800901554310) (lf 1134986279256752144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575601) (lf 6443139144) (lf 12953575601) (lf 12953575601)) (node (lf 9298240007367613317292) (lf 76969572204556) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485))) (node (node (node (lf 872488965) (lf 86867861594142) (lf 872488965) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 783713201413275678) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040845455) (lf 792718756098211854) (lf 16040845455) (lf 16040845455)) (node (lf 2023669) (lf 8560226089090658467876) (lf 2023669) (lf 2023669))) (node (node (lf 10671497359) (lf 1080969471201927232) (lf 10671497359) (lf 10671497359)) (node (lf 8929043885775664726162) (lf 1135001672419442732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369941) (lf 129752774836280) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 1302559) (lf 774698306382430224) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 1080962874132201524) (lf 2056371) (lf 2056371)) (node (lf 16040911047) (lf 936838887815544840) (lf 16040911047) (lf 16040911047)) (lf 3244369)) (node (node (lf 3288637449) (lf 8855148809891132719132) (lf 3288637449) (lf 3288637449)) (node (lf 97926090784102505085681668) (lf 138546787385428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856946281) (lf 7674638245168773726220) (lf 62129856946281) (lf 62129856946281)) (lf 734172510832263184))) (node (node (node (lf 4764852231) (lf 918841537910636588) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 7527136360068471586846) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192721) (lf 138004279394326) (lf 62128917192721) (lf 62128917192721)) (node (lf 974959) (lf 1071947978161717286) (lf 974959) (lf 974959))) (node (node (lf 44531361882121) (lf 1080976073842098252) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 6715425586424339398702) (lf 134702322573477) (lf 134702322573477)) (node (lf 1585320401457348688) (lf 1130534361507938372) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408175)) (node (node (lf 105563720745104) (lf 7527082309176361648144) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953559221) (lf 918834385984782390) (lf 12953559221) (lf 12953559221)) (node (lf 9224444023324234301610) (lf 1062946276330831880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473761)) (node (node (lf 7181017131) (lf 8855220867485170778140) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 137999849668616) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192107241) (lf 747675607227482126) (lf 132507192107241) (lf 132507192107241)) (lf 89619862028304))) (node (node (node (lf 24740957888523) (lf 95668451049518) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583703085) (lf 86867861749790) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726246480931749908) (lf 882796796832153638) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3219847) (lf 7305793455477668479024) (lf 3219847) (lf 3219847))) (node (node (lf 14027202705) (lf 138551552344160) (lf 14027202705) (lf 14027202705)) (node (lf 93694038668630720082395158) (lf 8855301942174068244526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925315) (lf 1071984265065775208) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 99517413499013) (lf 864770299064221712) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 8855355995265201438784) (lf 4228309039) (lf 4228309039)) (node (lf 139104127639757) (lf 1044943972181000200) (lf 139104127639757) (lf 139104127639757)) (lf 3162479)) (node (node (lf 26941055082509) (lf 8855301932278463594524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 138004682096648) (lf 1663115) (lf 1663115)) (node (lf 1990771) (lf 130849266139156) (lf 1990771) (lf 1990771)) (lf 783712100156727324)))) (node (node (node (node (lf 1597573) (lf 1080949679992627228) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 6420241643651337650206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 1130512367516958732) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135041812513980596) (lf 8781442902787499622436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7527046286980775231620) (lf 107215269199936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880016) (lf 819749696624312364) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1826971) (lf 1062946279485440048) (lf 1826971) (lf 1826971)) (node (lf 3490065) (lf 8707800059272789360708) (lf 3490065) (lf 3490065))) (node (node (lf 1302683) (lf 7526983229984559317008) (lf 1302683) (lf 1302683)) (node (lf 11584834534455200006170) (lf 819754094670823476) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7449944167) (lf 78069083783176) (lf 7449944167) (lf 7449944167)) (lf 3162443)) (node (node (lf 8486322024707295297670) (lf 1080943082923098128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 131948912312392) (lf 565315) (lf 565315)) (node (lf 7449960495) (lf 6493992581253686394892) (lf 7449960495) (lf 7449960495)) (lf 3473789))) (node (node (node (lf 4630618117) (lf 1134993975838007326) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 783713203023888414) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159822) (lf 1044920335231418382) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2072827) (lf 9076861023945032040484) (lf 2072827) (lf 2072827))) (node (node (lf 10671480967) (lf 1135014321366990912) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864371) (lf 8855355984270085161004) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369885) (lf 138005084799032) (lf 8389369885) (lf 8389369885)) (lf 3522847)) (node (node (lf 10551960982613777399822) (lf 9297933711458680799248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150015983770) (lf 98962489638964) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15503777959) (lf 91263223513096) (lf 15503777959) (lf 15503777959)) (lf 3424597)) (node (node (lf 7046733833) (lf 7527046286976412385308) (lf 7046733833) (lf 7046733833)) (node (lf 125358017388738) (lf 1135039055815114838) (lf 125358017388738) (lf 125358017388738)) (node (lf 7584211049) (lf 936825693676175372) (lf 7584211049) (lf 7584211049)) (lf 774698305241579536))) (node (node (node (lf 11208351879) (lf 94564442988588) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 8855301933377975222302) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 792723697592205339) (lf 14027432081) (lf 14027432081)) (node (lf 1024097) (lf 8707800042780114944038) (lf 1024097) (lf 1024097))) (node (node (lf 10035389073414974177288) (lf 131948912214083) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134153036538034) (lf 810743596881182766) (lf 134153036538034) (lf 134153036538034)) (node (lf 843811) (lf 1044943975603830854) (lf 843811) (lf 843811)) (lf 3375413)) (node (node (lf 417827) (lf 9297969740255699828752) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 100062001283126) (lf 12685058221) (lf 12685058221)) (node (lf 59930564993069) (lf 107756703383560) (lf 59930564993069) (lf 59930564993069)) (lf 3195235)) (node (node (lf 11745468587) (lf 810733701276532764) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 16844783624) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192074417) (lf 7674638246268285353998) (lf 132507192074417) (lf 132507192074417)) (lf 89619862126608))) (node (node (node (lf 42334217707533) (lf 1080971124630487086) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362477585) (lf 1134993975838244894) (lf 4362477585) (lf 4362477585)) (node (lf 12618104422856248672278) (lf 1130517866820010022) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 8560181059691454447664) (lf 3449251) (lf 3449251))) (node (node (lf 115460667555987) (lf 6346382602065745772560) (lf 115460667555987) (lf 115460667555987)) (node (lf 135801968418983) (lf 1080959575597318190) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 1071986464089030764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 1026915284114751620) (lf 918813493921644560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 516143) (lf 1080969471202066496) (lf 516143) (lf 516143)) (node (lf 132507057823917) (lf 1062963868517138440) (lf 132507057823917) (lf 132507057823917)) (lf 3408241)) (node (node (lf 90671650296583557193433100) (lf 1080949679992668188) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710789) (lf 138005219033096) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 891803990382395414) (lf 16443662547) (lf 16443662547)) (lf 819744752848519196)))) (node (node (node (node (lf 1597575) (lf 774708756708950046) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 7527046288075924013086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 1062934733606715404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798679) (lf 936838887815708708) (lf 7986798679) (lf 7986798679))) (node (node (lf 25839664226315) (lf 105558753960000) (lf 25839664226315) (lf 25839664226315)) (node (lf 3557187603) (lf 864785692227010604) (lf 3557187603) (lf 3557187603)) (node (lf 1663131) (lf 1098975076504469552) (lf 1663131) (lf 1663131)) (node (lf 3326231) (lf 8707800060372300988486) (lf 3326231) (lf 3326231))) (node (node (lf 33537050976269) (lf 8855148803294062952464) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548443) (lf 864790090273521716) (lf 1548443) (lf 1548443)) (node (lf 7449927751) (lf 3758260232) (lf 7449927751) (lf 7449927751)) (lf 3342667)) (node (node (lf 7046750245) (lf 6420178592157042720796) (lf 7046750245) (lf 7046750245)) (node (lf 1614019) (lf 112156629172300) (lf 1614019) (lf 1614019)) (node (lf 132507192090799) (lf 8781388846397831544844) (lf 132507192090799) (lf 132507192090799)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 810742501865848876) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221927) (lf 7527082316872943042590) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395977) (lf 1071941932995690510) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566573) (lf 8560081975002093977638) (lf 8389566573) (lf 8389566573))) (node (node (lf 1187857) (lf 131954482479176) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1080958476085788716) (lf 31339638464533) (lf 31339638464533)) (node (lf 138553297830044) (lf 936856480001851419) (lf 138553297830044) (lf 138553297830044)) (lf 3326251)) (node (node (lf 14966841503) (lf 7527055287578597376016) (lf 14966841503) (lf 14966841503)) (node (lf 4362575901) (lf 1135006070466150452) (lf 4362575901) (lf 4362575901)) (node (lf 16175145191) (lf 1044926379994693640) (lf 16175145191) (lf 16175145191)) (lf 3424599)) (node (node (lf 7046897673) (lf 9297933718055750565916) (lf 7046897673) (lf 7046897673)) (node (lf 1630279) (lf 85221680726024) (lf 1630279) (lf 1630279)) (node (lf 7584194665) (lf 8560226075896518934540) (lf 7584194665) (lf 7584194665)) (lf 819734300642795536))) (node (node (node (lf 4899086345) (lf 1135001675037114412) (lf 4899086345) (lf 4899086345)) (node (lf 4362477615) (lf 1134993975838048286) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 891802896575283236) (lf 5839167571) (lf 5839167571)) (node (lf 794689) (lf 882802288551723056) (lf 794689) (lf 794689))) (node (node (lf 10035389090457605734408) (lf 13087014998) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 819750796135940142) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 1130534361642156102) (lf 1990885) (lf 1990885)) (lf 3506485)) (node (node (lf 1466531) (lf 819734302656217104) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 105558754000960) (lf 16980091053) (lf 16980091053)) (node (lf 68726792429613) (lf 129749620293640) (lf 68726792429613) (lf 68726792429613)) (lf 3178857)) (node (node (lf 15772016811) (lf 819740900531290140) (lf 15772016811) (lf 15772016811)) (node (lf 12101424440460528091144) (lf 138001997414408) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507057660081) (lf 9076861011850404134926) (lf 132507057660081) (lf 132507057660081)) (lf 1080943082922860560))) (node (node (node (lf 95118293049483) (lf 819754099167117364) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524526737) (lf 7084333445201925619756) (lf 97318524526737) (lf 97318524526737)) (node (lf 778315) (lf 1130533259983028262) (lf 778315) (lf 778315)) (node (lf 3211529) (lf 9076861030542101807152) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 7084252365015470014480) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252682399922) (lf 918829987938271278) (lf 135252682399922) (lf 135252682399922)) (node (lf 7315693637) (lf 639588113840177160) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 3691372583) (lf 918813494458548240) (lf 3691372583) (lf 3691372583)) (node (lf 12953575583) (lf 1135012667535835200) (lf 12953575583) (lf 12953575583)) (node (lf 139104127590605) (lf 1108013059601661960) (lf 139104127590605) (lf 139104127590605)) (lf 3539315)) (node (node (lf 90673421238057828838834188) (lf 918820092333621276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 738675560435449868) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 1108015258624950294) (lf 2007157) (lf 2007157)) (lf 878307490923020316)))) (node (node (node (node (lf 1335443) (lf 819744752982736926) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 8855211861385427648542) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027382927) (lf 1098963530625744908) (lf 14027382927) (lf 14027382927)) (node (lf 16577880247) (lf 1107975676205924388) (lf 16577880247) (lf 16577880247))) (node (node (lf 25840603750411) (lf 105564055797824) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 918828887084433452) (lf 12148170899) (lf 12148170899)) (node (lf 6510321741) (lf 138001997414456) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 8781713142954398154832) (lf 3473693) (lf 3473693))) (node (node (lf 10478164998020038606860) (lf 6715389541134645952528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564827) (lf 918833285130944564) (lf 1564827) (lf 1564827)) (node (lf 16577798375) (lf 114354578178056) (lf 16577798375) (lf 16577798375)) (lf 3490125)) (node (node (lf 3825524745) (lf 7526983236581629083676) (lf 3825524745) (lf 3825524745)) (node (lf 1613893) (lf 1135019264605601868) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 7231871351402665394188) (lf 16040943791) (lf 16040943791)) (lf 3506559))) (node (node (node (lf 1543577607) (lf 107213927022636) (lf 1543577607) (lf 1543577607)) (node (lf 131404458745999) (lf 7527091324072197799966) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418129) (lf 127553751547924) (lf 62127843418129) (lf 62127843418129)) (node (lf 1139548161054703804) (lf 882796790993584166) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 26939175854089) (lf 112161125564492) (lf 26939175854089) (lf 26939175854089)) (node (lf 93089501971846011145191444) (lf 1135001672419557420) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778327) (lf 1130531062973005892) (lf 778327) (lf 778327)) (lf 3457325)) (node (node (lf 1581215) (lf 8855220860888101011472) (lf 1581215) (lf 1581215)) (node (lf 8389107765) (lf 864791190456238134) (lf 8389107765) (lf 8389107765)) (node (lf 7315742795) (lf 882802288551657480) (lf 7315742795) (lf 7315742795)) (lf 3539291)) (node (node (lf 10920940896786848186376) (lf 7527055294175667142684) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 12027736550504384708614) (lf 10402054152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722499121) (lf 78069083848718) (lf 62129722499121) (lf 62129722499121)) (lf 878307490117713936))) (node (node (node (lf 11476787339) (lf 819750800632234030) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446959) (lf 9298077834343338311710) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 1130500274633703462) (lf 64327135043605) (lf 64327135043605)) (node (lf 1729450434148171840) (lf 1062946276330897456) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 14026940559) (lf 131954482479200) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508503) (lf 7527136368864564609070) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990887) (lf 1062963871671484496) (lf 1990887) (lf 1990887)) (lf 3359035)) (node (node (lf 6778363941) (lf 9297978747454954586128) (lf 6778363941) (lf 6778363941)) (node (lf 4362592311) (lf 1135012667535720512) (lf 4362592311) (lf 4362592311)) (node (lf 110016824881924623630434348) (lf 1044942872669356040) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3178861)) (node (node (lf 59926672416811) (lf 7527136358968959959068) (lf 59926672416811) (lf 59926672416811)) (node (lf 12175328511995280900106) (lf 138004279394312) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8892402629997261095088) (lf 91263223513108) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1135014318145765392))) (node (node (node (lf 112711552868493) (lf 98961684193332) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849681) (lf 8855220876281263800364) (lf 132503030849681) (lf 132503030849681)) (node (lf 1827037) (lf 138000520904752) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 1107993268392067128) (lf 3244301) (lf 3244301))) (node (node (lf 47830836371475) (lf 702640712478588944) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655861) (lf 1080959575597416494) (lf 3825655861) (lf 3825655861)) (node (lf 15638241445) (lf 76969572139016) (lf 15638241445) (lf 15638241445)) (lf 3260741)) (node (node (lf 88859811120685952352403462) (lf 9298077826646756917264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 864796144030826654) (lf 112155823800392) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9298240007368016167084) (lf 6493893502061884063756) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342711)) (node (node (lf 130303739125901) (lf 1080949679992766492) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 792710503452598284) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727329169461) (lf 8560036937906308562980) (lf 68727329169461) (lf 68727329169461)) (lf 85767544659996))))) (node (node (node (node (node (lf 1138821) (lf 107212853477404) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 1080949679992864796) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 882790748511567884) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549861) (lf 7674638258362913259556) (lf 16980549861) (lf 16980549861))) (node (node (lf 7526974222789667537028) (lf 864791194952532022) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 8855247897879028072492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1827027) (lf 1130517867491098672) (lf 1827027) (lf 1827027)) (node (lf 3408145) (lf 8560181070686570725444) (lf 3408145) (lf 3408145))) (node (node (lf 237595) (lf 6641539514444890226704) (lf 237595) (lf 237595)) (node (lf 516147) (lf 1080959575597514798) (lf 516147) (lf 516147)) (node (lf 16443547813) (lf 738668406630367240) (lf 16443547813) (lf 16443547813)) (lf 3227975)) (node (node (lf 1035927981531652258) (lf 79171280355344) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953559217) (lf 131948912214088) (lf 12953559217) (lf 12953559217)) (node (lf 1957999) (lf 1071933684510261260) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 107212987695134) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169894) (lf 7527055295275178770462) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065159878) (lf 1130500273023090702) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023657) (lf 8781587017975575740452) (lf 2023657) (lf 2023657))) (node (node (lf 11745239183) (lf 1080971125838446656) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 918828887621337132) (lf 1482805) (lf 1482805)) (node (lf 6241820701) (lf 138004547862584) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 34636696838159) (lf 774698306516647952) (lf 34636696838159) (lf 34636696838159)) (node (lf 1400987) (lf 1135006070465953844) (lf 1400987) (lf 1400987)) (node (lf 16040911015) (lf 1044925280483049480) (lf 16040911015) (lf 16040911015)) (lf 3342673)) (node (node (lf 7046832165) (lf 9297870667660967264284) (lf 7046832165) (lf 7046832165)) (node (lf 97926681079912863791333380) (lf 1135039055815114836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584211053) (lf 8560081960708442816524) (lf 7584211053) (lf 7584211053)) (lf 702640711203520528))) (node (node (node (lf 2617434119) (lf 94568939421740) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 864777995511398430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226405969936) (lf 129752774836246) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 909407) (lf 1098969576328593446) (lf 909407) (lf 909407))) (node (node (lf 44533509398541) (lf 1135019269370642508) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702859460773) (lf 7084360467899201519662) (lf 134702859460773) (lf 134702859460773)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (lf 3440943)) (node (node (lf 303139) (lf 810727103535677456) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 8855355989767643299894) (lf 12953559213) (lf 12953559213)) (node (lf 1941613) (lf 1071953475719790600) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 3154468875) (lf 9297942725255005323292) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874311) (lf 96767425511432) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192107217) (lf 7674593210272011567118) (lf 132507192107217) (lf 132507192107217)) (lf 79170474893328))) (node (node (node (lf 24740152582149) (lf 95663954444323) (lf 24740152582149) (lf 24740152582149)) (node (lf 35737416605713) (lf 1080950779504410654) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 7674728336952530599984) (lf 3227907) (lf 3227907))) (node (node (lf 936845489248256140) (lf 1135039058432458864) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730989123407855654) (lf 9298023799943902789678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925283) (lf 1130534363923857512) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 125906229502117) (lf 864770299735310352) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 9298077853035035983936) (lf 4228309023) (lf 4228309023)) (node (lf 139104127639725) (lf 1071965570347876360) (lf 139104127639725) (lf 139104127639725)) (lf 3211631)) (node (node (lf 59926672416805) (lf 9298023790048298139676) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 134150821412872) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 936856480001851412) (lf 7986913395) (lf 7986913395)) (lf 783715955829489692)))) (node (node (node (node (lf 1138823) (lf 1080971123422527516) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 6641602572536254922782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 936833944040112140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 9002803831672416895012) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582788) (lf 918839888039215168) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1080969475564863632) (lf 864785691287486508) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728715) (lf 1130533260654116912) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 8781695121958818873412) (lf 3522833) (lf 3522833))) (node (node (lf 1269907) (lf 711647911599128592) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 864790089333997620) (lf 1564861) (lf 1564861)) (node (lf 7986815079) (lf 936826793187459080) (lf 7986815079) (lf 7986815079)) (lf 3195211)) (node (node (lf 3288653861) (lf 1134986279256850448) (lf 3288653861) (lf 3288653861)) (node (lf 581699) (lf 138546787385416) (lf 581699) (lf 581699)) (node (lf 7449927727) (lf 738667308461096972) (lf 7449927727) (lf 7449927727)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 1135014319085289502) (lf 2483200005) (lf 2483200005)) (node (lf 97318524510375) (lf 8855220868584682405918) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978771065127054) (lf 1130531059349127182) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056435) (lf 792724797640802342) (lf 2056435) (lf 2056435))) (node (node (lf 11745222791) (lf 112155286896675) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 9298077842039919706156) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353229) (lf 138005219033144) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 86441664369572064459407374) (lf 6641611572038928285712) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 1080962874132299828) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 882796790993436680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539285)) (node (node (lf 3825606665) (lf 774704903586414620) (lf 3825606665) (lf 3825606665)) (node (lf 112163408068740) (lf 1135039055815114848) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129856913457) (lf 1098955282677432332) (lf 62129856913457) (lf 62129856913457)) (lf 878296495001272336))) (node (node (node (lf 13355835527) (lf 107213927219244) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 9298023791147809767454) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948497) (lf 792723704772952100) (lf 16174948497) (lf 16174948497)) (node (lf 1024065) (lf 8707908129171172032550) (lf 1024065) (lf 1024065))) (node (node (lf 82209907429028706310520840) (lf 138546787287107) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 134152566751396) (lf 8855247898978539700270) (lf 134152566751396) (lf 134152566751396)) (node (lf 106994141370981130044981282) (lf 1130531063107223622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797)) (node (node (lf 1351843) (lf 7084369458605781860368) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 1080963973644025910) (lf 12685058205) (lf 12685058205)) (node (lf 68727060930637) (lf 108856349229064) (lf 68727060930637) (lf 68727060930637)) (lf 3228003)) (node (node (lf 11611234443) (lf 8855247889082935050268) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 107762541953032) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507191877809) (lf 8560081961807954444302) (lf 132507191877809) (lf 132507191877809)) (lf 79171280199696))) (node (node (node (lf 42334217805837) (lf 1135002774548742190) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 9298239963929923944478) (lf 7583703057) (lf 7583703057)) (node (lf 778333) (lf 1044926383417786406) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 8707800048277673082928) (lf 3482023) (lf 3482023))) (node (node (lf 29139004465171) (lf 6420169578360718196752) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505322663) (lf 1135002771931070510) (lf 135802505322663) (lf 135802505322663)) (node (lf 7315726437) (lf 1130534364192292972) (lf 7315726437) (lf 7315726437)) (lf 3440961)) (node (node (lf 1026919682161262724) (lf 79171280240656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 516127) (lf 1135012667535818816) (lf 516127) (lf 516127)) (node (lf 139104396091597) (lf 1107999865461932040) (lf 139104396091597) (lf 139104396091597)) (lf 3457393)) (node (node (lf 90673421238059478307651620) (lf 1134992876326420508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 698136016963354636) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 107756703383574) (lf 16443662515) (lf 16443662515)) (lf 819740898585133084)))) (node (node (node (node (lf 1204363) (lf 783713199668355102) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 774706002963824670) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1130533258238197772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 1044925280483213348) (lf 7986798647) (lf 7986798647))) (node (node (lf 17043571204103) (lf 107215269298240) (lf 17043571204103) (lf 17043571204103)) (node (lf 7717953587) (lf 864785692898099244) (lf 7717953587) (lf 7717953587)) (node (lf 9224371956932425629850) (lf 1107982275759226928) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375389) (lf 8781695123058330501190) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 9297870661063897497616) (lf 51129237020685) (lf 51129237020685)) (node (lf 2056381) (lf 864790090944610356) (lf 2056381) (lf 2056381)) (node (lf 7986798663) (lf 91262015422472) (lf 7986798663) (lf 7986798663)) (lf 3375437)) (node (node (lf 3825606695) (lf 6641539521041959993372) (lf 3825606695) (lf 3825606695)) (node (lf 1630403) (lf 1080976068271833164) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 9076536751577721241612) (lf 16175194343) (lf 16175194343)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 819749701120606252) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221903) (lf 810734800788160542) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388905489) (lf 1130534357884059662) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389501021) (lf 8707655927592038826022) (lf 8389501021) (lf 8389501021))) (node (node (lf 9346855575561) (lf 138546787188803) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 1135001672419541036) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510338135) (lf 936856485035114564) (lf 6510338135) (lf 6510338135)) (lf 3375405)) (node (node (lf 999903581552459918) (lf 783705505637187600) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389140541) (lf 9298239976024551850036) (lf 8389140541) (lf 8389140541)) (node (lf 16175145189) (lf 1062940778772611080) (lf 16175145189) (lf 16175145189)) (lf 3359067)) (node (node (lf 10920724719606016802824) (lf 6641611578635998052380) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 12027664485213765386246) (lf 137998238859272) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129722695761) (lf 8707800028486463782924) (lf 62129722695761) (lf 62129722695761)) (lf 819744752043212816))) (node (node (node (lf 9740205138888510980100) (lf 1135001672419401772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719377) (lf 918821191174160414) (lf 3288719377) (lf 3288719377)) (node (lf 5704933395) (lf 1044925283906158628) (lf 5704933395) (lf 5704933395)) (node (lf 8389533793) (lf 891809487940681776) (lf 8389533793) (lf 8389533793))) (node (node (lf 9731956877) (lf 138551552344150) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796951) (lf 8855256906177794457646) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876163) (lf 1130538759688732742) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 1351717) (lf 819734302790434832) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 105558888218688) (lf 16980091037) (lf 16980091037)) (node (lf 59930162339885) (lf 135247849521160) (lf 59930162339885) (lf 59930162339885)) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 8855256896282189807644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 114359611817992) (lf 1663051) (lf 1663051)) (node (lf 132506789224625) (lf 792723697592205332) (lf 132506789224625) (lf 132506789224625)) (lf 1080971122617221136))) (node (node (node (lf 95117487743109) (lf 864790095440904244) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030849709) (lf 7527055302971760164908) (lf 132503030849709) (lf 132503030849709)) (node (lf 680011) (lf 1071947981182058534) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 891820483057057848) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122309) (lf 702640711539064848) (lf 46732801122309) (lf 46732801122309)) (node (lf 135252212596902) (lf 8855355985369596788782) (lf 135252212596902) (lf 135252212596902)) (node (lf 7852564549) (lf 738667307118723080) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 3154436103) (lf 918813494592765968) (lf 3154436103) (lf 3154436103)) (node (lf 12819292335) (lf 1080969471202164800) (lf 12819292335) (lf 12819292335)) (node (lf 139104127590573) (lf 1108015258624950280) (lf 139104127590573) (lf 139104127590573)) (lf 3277173)) (node (node (lf 90673421238059478307602444) (lf 8855355975473992138780) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 1130493675819008012) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415253) (lf 6494001601647080685604) (lf 68727329415253) (lf 68727329415253)) (lf 107212853280796)))) (node (node (node (node (lf 1597587) (lf 864777994370547742) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 9297933719155262193694) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040845521) (lf 1107970729880502284) (lf 16040845521) (lf 16040845521)) (node (lf 16577781943) (lf 7674728330355460833316) (lf 16577781943) (lf 16577781943))) (node (node (lf 25840603750407) (lf 105559559266368) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 94563771940908) (lf 16308936883) (lf 16308936883)) (node (lf 8389402717) (lf 138002668585016) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 9076861048134287851600) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663780156267462668) (lf 7084324422609508073488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 98961684234292) (lf 2056383) (lf 2056383)) (node (lf 15638257863) (lf 747687700647411720) (lf 15638257863) (lf 15638257863)) (lf 3539277)) (node (node (lf 7046897703) (lf 711654508668895260) (lf 7046897703) (lf 7046897703)) (node (lf 46734412161093) (lf 1080976068271931468) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911023) (lf 7674593209172499939340) (lf 16040911023) (lf 16040911023)) (lf 3539327))) (node (node (node (lf 2617319431) (lf 918828887084204067) (lf 2617319431) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 819742000042917918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192777) (lf 138004279394324) (lf 62128917192777) (lf 62128917192777)) (node (lf 1139548161054572732) (lf 936839987327336486) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 44531361898505) (lf 112156629106755) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 1080958476085887020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054815) (lf 1062957274601717828) (lf 6376054815) (lf 6376054815)) (lf 3506477)) (node (node (lf 1286289) (lf 9297942718657935556624) (lf 1286289) (lf 1286289)) (node (lf 4094009373) (lf 8855301946572114755638) (lf 4094009373) (lf 4094009373)) (node (lf 7449960491) (lf 891809487940616200) (lf 7449960491) (lf 7449960491)) (lf 3318163)) (node (node (lf 1400875) (lf 783712102706954268) (lf 1400875) (lf 1400875)) (node (lf 126457193447558) (lf 16844505096) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584161873) (lf 1044913185855029262) (lf 7584161873) (lf 7584161873)) (lf 107212047974416))) (node (node (node (lf 7453250302387237781643) (lf 864786796906020910) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 86867861733406) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308438262509879364) (lf 91263223513115) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3162371) (lf 1071953475719856176) (lf 3162371) (lf 3162371))) (node (node (lf 114910844559503) (lf 138546787385379) (lf 114910844559503) (lf 114910844559503)) (node (lf 30239992635415) (lf 864786791604420654) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892547) (lf 1071971070926241872) (lf 1892547) (lf 1892547)) (lf 3391803)) (node (node (lf 3557072901) (lf 864770298124697616) (lf 3557072901) (lf 3557072901)) (node (lf 4362592303) (lf 918839882737614912) (lf 4362592303) (lf 4362592303)) (node (lf 139104396091627) (lf 1071964470836232200) (lf 139104396091627) (lf 139104396091627)) (lf 3195245)) (node (node (lf 24741897609229) (lf 864776895999770652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679563) (lf 129752774836232) (lf 1679563) (lf 1679563)) (node (lf 1085498367919390896) (lf 96760781733908) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 711654507528044572))) (node (node (node (lf 112710479093893) (lf 98966986031156) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 9297942734051098345516) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810643) (lf 882802294390292528) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 1044943972181000248) (lf 3162383) (lf 3162383))) (node (node (lf 47830836371463) (lf 702640713149677584) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543159) (lf 1135002771931168814) (lf 4362543159) (lf 4362543159)) (node (lf 16443613413) (lf 936825693675814920) (lf 16443613413) (lf 16443613413)) (lf 3293509)) (node (node (lf 100617059360903) (lf 79170609250320) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 112156629106760) (lf 1581121) (lf 1581121)) (node (lf 8855504637150434525356) (lf 7674485122781442850828) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251)) (node (node (lf 103915728511141) (lf 1134992876326518812) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 792718755963994124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 64328208916533) (lf 8707610890496253411364) (lf 64328208916533) (lf 64328208916533)) (lf 85767678877724))))) (node (node (node (node (node (lf 1204357) (lf 1080949679992365084) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 1134992876326617116) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 1130511268005314572) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980549813) (lf 8560081973902582349860) (lf 16980549813) (lf 16980549813))) (node (node (lf 7527046280383705464964) (lf 864791188510081078) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 9297969755648862617644) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1827019) (lf 1044931880975925296) (lf 1827019) (lf 1827019)) (node (lf 3440913) (lf 8781541999571487998020) (lf 3440913) (lf 3440913))) (node (node (lf 253979) (lf 7084261372214724771856) (lf 253979) (lf 253979)) (node (lf 516139) (lf 1135002771931267118) (lf 516139) (lf 516139)) (node (lf 15369543845) (lf 747675606019325960) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 1035923583015338118) (lf 1080943082923016208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624304816) (lf 6443155528) (lf 106115624304816) (lf 106115624304816)) (node (lf 62129856929839) (lf 1107962482066096140) (lf 62129856929839) (lf 62129856929839)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 1080971123556745246) (lf 1409392645) (lf 1409392645)) (node (lf 91277957880799342247591950) (lf 783713202218582046) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 999913480043151502) (lf 85221681070094) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007273) (lf 9002947946860493013028) (lf 2007273) (lf 2007273))) (node (node (lf 10671480971) (lf 1135012670153392192) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 918828887755554860) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369933) (lf 130852286480440) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 10551816850382935736334) (lf 774698307187736592) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056363) (lf 918833286473154612) (lf 2056363) (lf 2056363)) (node (lf 16577781959) (lf 1062939679260966920) (lf 16577781959) (lf 16577781959)) (lf 3375445)) (node (node (lf 3825508361) (lf 6420241642551826022428) (lf 3825508361) (lf 3825508361)) (node (lf 97926681115941660810297348) (lf 131948912312406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856946257) (lf 8707655913298387664908) (lf 62129856946257) (lf 62129856946257)) (lf 711647908310794256))) (node (node (node (lf 4764917767) (lf 94563637682220) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 864777995645616158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078755344) (lf 138004682096662) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1720439936224313406) (lf 1107976775717552166) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 44533509398537) (lf 6443139139) (lf 44533509398537) (lf 44533509398537)) (node (lf 103366241173668) (lf 7527082325669036064814) (lf 103366241173668) (lf 103366241173668)) (node (lf 942181) (lf 1130538759554515012) (lf 942181) (lf 942181)) (lf 3457327)) (node (node (lf 319523) (lf 810727104206766096) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 9298077847537477845046) (lf 12953559197) (lf 12953559197)) (node (lf 62129722712141) (lf 1098975073886666760) (lf 62129722712141) (lf 62129722712141)) (lf 3539297)) (node (node (lf 7181033515) (lf 7084360458003596869660) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 138000520839176) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192107185) (lf 8560036925811680657422) (lf 132507192107185) (lf 132507192107185)) (lf 79170608848912))) (node (node (node (lf 24740957921293) (lf 95668451147822) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446957) (lf 1134993975838162974) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672326) (lf 1130512369261789222) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293443) (lf 8560172052492199690288) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 1135039060579942512) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 918829986596061230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990851) (lf 1130537662458789992) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 810742502000967812) (lf 8855301925681393827856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 516151) (lf 105558888316992) (lf 516151) (lf 516151)) (node (lf 139104396091621) (lf 1107994367903711240) (lf 139104396091621) (lf 139104396091621)) (lf 3285391)) (node (node (lf 59926672416781) (lf 918820090991411228) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 138005084798984) (lf 44535388921925) (lf 44535388921925)) (node (lf 13651122103080490516530) (lf 936838887815544854) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 783712101566103580)))) (node (node (node (node (lf 1204359) (lf 1134996726765027356) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 7084324430306089467934) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 1044920335097200652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986896983) (lf 9076590807967389319204) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171471) (lf 918839882200670272) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 7527136367765052981292) (lf 1466419) (lf 1466419)) (node (lf 1728667) (lf 1071953478740197424) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 9076861041537218084932) (lf 3277077) (lf 3277077))) (node (node (lf 1269899) (lf 711647911733346320) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 7527136372163099492404) (lf 1548467) (lf 1548467)) (node (lf 7047274567) (lf 1044913185854963720) (lf 7047274567) (lf 7047274567)) (lf 3244363)) (node (node (lf 3825524773) (lf 9298239956233342550032) (lf 3825524773) (lf 3825524773)) (node (lf 614467) (lf 1135039055815114824) (lf 614467) (lf 614467)) (node (lf 13503521126143666995246) (lf 8560027917512914272268) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 783720904101576748) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155303) (lf 9297942726354516951070) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978770662473870) (lf 1062934733740933134) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2056427) (lf 7231916401692590342182) (lf 2056427) (lf 2056427))) (node (node (lf 11745353871) (lf 112163272884296) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412517) (lf 94563772039212) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832738461) (lf 891820488761327684) (lf 14832738461) (lf 14832738461)) (lf 3424553)) (node (node (lf 12819095695) (lf 7084333429808762830864) (lf 12819095695) (lf 12819095695)) (node (lf 4362575925) (lf 98962489655348) (lf 4362575925) (lf 4362575925)) (node (lf 1908841) (lf 891803990382395400) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 7046897713) (lf 774704904257503260) (lf 7046897713) (lf 7046897713)) (node (lf 1026932878448541828) (lf 85221546491912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211025) (lf 1107962482066391052) (lf 7584211025) (lf 7584211025)) (lf 783715955024183312))) (node (node (node (lf 13356032135) (lf 1080958479508570156) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365777) (lf 86867861635102) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178579089) (lf 90170355810340) (lf 132505178579089) (lf 132505178579089)) (node (lf 925793) (lf 9076843010646034153510) (lf 925793) (lf 925793))) (node (node (lf 10035389090457605750796) (lf 138551552344148) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098981675319574692) (lf 9297969756748374245422) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1892581) (lf 1062958374113345606) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 1368227) (lf 819734301850910736) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 1135007169977778230) (lf 16980091061) (lf 16980091061)) (node (lf 68727060930605) (lf 114354578456584) (lf 68727060930605) (lf 68727060930605)) (lf 3309923)) (node (node (lf 15772000427) (lf 9297969746852769595420) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 138001863180296) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057856721) (lf 9002803819577788989454) (lf 132507057856721) (lf 132507057856721)) (lf 107212048171024))) (node (node (node (lf 81000834017446539126980612) (lf 1135002771931029550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 6641611587432091074604) (lf 62126769446929) (lf 62126769446929)) (node (lf 761931) (lf 1130531060959739942) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 8781695110963702595632) (lf 3514795) (lf 3514795))) (node (node (lf 46731190509587) (lf 6641530507245635469328) (lf 46731190509587) (lf 46731190509587)) (node (lf 104465887019174) (lf 918829987132964910) (lf 104465887019174) (lf 104465887019174)) (node (lf 7852597349) (lf 1108015261108060268) (lf 7852597349) (lf 7852597349)) (lf 3473729)) (node (node (lf 8412526040113556504708) (lf 1080943082922901520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 105559559422016) (lf 12953575607) (lf 12953575607)) (node (lf 139104396091565) (lf 1062977062656868360) (lf 139104396091565) (lf 139104396091565)) (lf 3482023)) (node (node (lf 90673421184014633310388236) (lf 918820091528314908) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162629) (lf 1130481581190922252) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880243) (lf 108856349229078) (lf 16577880243) (lf 16577880243)) (lf 864780749122306076)))) (node (node (node (node (lf 1335435) (lf 783715955963707422) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 774706003098042398) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1071941932861472780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986667575) (lf 1062939679261130788) (lf 7986667575) (lf 7986667575))) (node (node (lf 25839664226311) (lf 105558888177728) (lf 25839664226311) (lf 25839664226311)) (node (lf 7717969971) (lf 8855301941074556616748) (lf 7717969971) (lf 7717969971)) (node (lf 1810525) (lf 107762541953080) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 9076861042636729712710) (lf 3391773) (lf 3391773))) (node (node (lf 10478020865789331144716) (lf 6420241635954756255760) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564851) (lf 8855301945472603127860) (lf 1564851) (lf 1564851)) (node (lf 6912794663) (lf 3758276616) (lf 6912794663) (lf 6912794663)) (lf 3391821)) (node (node (lf 3288653833) (lf 6715326497336932417564) (lf 3288653833) (lf 3288653833)) (node (lf 1663171) (lf 112156629188684) (lf 1663171) (lf 1663171)) (node (lf 132507192058031) (lf 6494001588452941152268) (lf 132507192058031) (lf 132507192058031)) (lf 3441023))) (node (node (node (lf 1105927) (lf 864785697394393132) (lf 1105927) (lf 1105927)) (node (lf 131404458746023) (lf 8855247890182446678046) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 1098963530759962638) (lf 62128917192781) (lf 62128917192781)) (node (lf 14020088509751603462204) (lf 9002803832771928522790) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 26939175854093) (lf 138551552344136) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864341) (lf 94564443144236) (lf 64325255864341) (lf 64325255864341)) (node (lf 794719) (lf 1130517868833275972) (lf 794719) (lf 794719)) (lf 3391789)) (node (node (lf 1302685) (lf 783705505771405328) (lf 1302685) (lf 1302685)) (node (lf 4094074925) (lf 864791188845625398) (lf 4094074925) (lf 4094074925)) (node (lf 131957033582820) (lf 1107976775717404680) (lf 131957033582820) (lf 131957033582820)) (lf 3391835)) (node (node (lf 10920940896786848202788) (lf 6715398554930970476572) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 12027736542807803314182) (lf 10402037768) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194641) (lf 9076861010750892507148) (lf 7584194641) (lf 7584194641)) (lf 864780748316999696))) (node (node (node (lf 1006739467) (lf 1135014320024813612) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 918821191845249054) (lf 7583703087) (lf 7583703087)) (node (lf 16309182611) (lf 1062939682415673380) (lf 16309182611) (lf 16309182611)) (node (lf 8389402689) (lf 936845484885475376) (lf 8389402689) (lf 8389402689))) (node (node (lf 97316511015053) (lf 131952334995552) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508531) (lf 9297978763947629002798) (lf 65424767508531) (lf 65424767508531)) (node (lf 1876131) (lf 1044949473161969744) (lf 1876131) (lf 1876131)) (lf 3424567)) (node (node (lf 3557138469) (lf 819734303461523472) (lf 3557138469) (lf 3557138469)) (node (lf 9298023808193998979228) (lf 105559559307328) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68726792233005) (lf 891820483057057800) (lf 68726792233005) (lf 68726792233005)) (lf 3309929)) (node (node (lf 1417261) (lf 9297978754052024352796) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 138002668584968) (lf 7181279307) (lf 7181279307)) (node (lf 1085498367919587536) (lf 90163711868948) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1134996725959720976))) (node (node (node (lf 112709673787525) (lf 864790088998453300) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751783057) (lf 783720898934194220) (lf 106114751783057) (lf 106114751783057)) (node (lf 614427) (lf 96760781733915) (lf 614427) (lf 614427)) (node (lf 3178765) (lf 936856480001851448) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931262867980292) (lf 7526974222785304559632) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135252682399910) (lf 9298077843139431333934) (lf 135252682399910) (lf 135252682399910)) (node (lf 15906709733) (lf 747674506507681800) (lf 15906709733) (lf 15906709733)) (lf 3195205)) (node (node (lf 6912598055) (lf 918813495263854608) (lf 6912598055) (lf 6912598055)) (node (lf 12819292319) (lf 1135012667535917120) (lf 12819292319) (lf 12819292319)) (node (lf 139104127393965) (lf 6051171644292049518604) (lf 139104127393965) (lf 139104127393965)) (lf 3252619)) (node (node (lf 97318390292645) (lf 9298077833243826683932) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 747682759690207244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 64329148440629) (lf 747687701855387684) (lf 64329148440629) (lf 64329148440629)) (lf 918823944650850332)))) (node (node (node (node (lf 7158066364012550996100) (lf 878307491057238046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 6641611579735509680158) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040730767) (lf 747682759824424974) (lf 16040730767) (lf 16040730767)) (node (lf 135805928259766) (lf 7674737337554715590692) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9961376916589078724614) (lf 107215269396544) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282388627) (lf 94564443029548) (lf 12282388627) (lf 12282388627)) (node (lf 6510321693) (lf 127553751547960) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 9076861061328427384936) (lf 3522845) (lf 3522845))) (node (node (lf 12684861581) (lf 774698305577123856) (lf 12684861581) (lf 12684861581)) (node (lf 1466539) (lf 98961818452020) (lf 1466539) (lf 1466539)) (node (lf 15638257831) (lf 792723697592205320) (lf 15638257831) (lf 15638257831)) (lf 3178833)) (node (node (lf 7046750217) (lf 711654508803112988) (lf 7046750217) (lf 7046750217)) (node (lf 55531042086981) (lf 1135019264605683788) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080995317913796782) (lf 792710503989641228) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3211649))) (node (node (node (lf 4764803079) (lf 918828892922937388) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 9297978755151535980574) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 96767425511446) (lf 53331750363153) (lf 53331750363153)) (node (lf 1139548160517701820) (lf 1044926379994841126) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 44533509398543) (lf 112163273048140) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 1135001672419639340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778271) (lf 1130533261996294212) (lf 778271) (lf 778271)) (lf 3522861)) (node (node (lf 1581213) (lf 7084360451406527102992) (lf 1581213) (lf 1581213)) (node (lf 8389107757) (lf 9298023804341949300790) (lf 8389107757) (lf 8389107757)) (node (lf 13355938164705535279146) (lf 936845484885409800) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375457)) (node (node (lf 3154485291) (lf 783712102841171996) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 90170355646472) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161841) (lf 6125057700878335901710) (lf 7584161841) (lf 7584161841)) (lf 918813493921603600))) (node (node (node (lf 1155085) (lf 864786790463569966) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 1080950779504394270) (lf 4362477613) (lf 4362477613)) (node (lf 12544200348022960848916) (lf 91269867438118) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3187075) (lf 1098975073886732336) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 138549404860512) (lf 11879456909) (lf 11879456909)) (node (lf 65424633258023) (lf 864786791738638382) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892515) (lf 1062977065811017832) (lf 1892515) (lf 1892515)) (lf 3440955)) (node (node (lf 6778429477) (lf 7527136352371890192400) (lf 6778429477) (lf 6778429477)) (node (lf 4362592287) (lf 918839882871832640) (lf 4362592287) (lf 4362592287)) (node (lf 132507057873101) (lf 1107993268392067080) (lf 132507057873101) (lf 132507057873101)) (lf 3244397)) (node (node (lf 59926403964965) (lf 864776896133988380) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 138004547862536) (lf 15772262603) (lf 15772262603)) (node (lf 1085498367650955440) (lf 114354578456596) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 774708756574732316))) (node (node (node (lf 112711552835717) (lf 98962489499700) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 7084360466799689891884) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810635) (lf 1130511270421233712) (lf 1810635) (lf 1810635)) (node (lf 3211535) (lf 1062977062656868408) (lf 3211535) (lf 3211535))) (node (node (lf 47832447049751) (lf 8855139796094808195088) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 95663954772014) (lf 4362543157) (lf 4362543157)) (node (lf 15906676933) (lf 1044912086343319560) (lf 15906676933) (lf 15906676933)) (lf 3342661)) (node (node (lf 127005875364007) (lf 79171280338960) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 1080976068271767624) (lf 4362543153) (lf 4362543153)) (node (lf 9298240007368015970476) (lf 738667307118788620) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3187075)) (node (node (lf 97318390243469) (lf 85768350122012) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 1130500272888872972) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13724936101522781798484) (lf 792723698129174564) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 85768349704220))))))
set_option maxRecDepth 524288 in
private def p28420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103a262c4c507491d4629183bc88df0fc4237474f8e9e381c0ca8dfa8e9f06740d78df48e9b08cc3a4c525030d1cee23d873a8e8b14ac1de473d8a3a0ef239dc47f084d131e02384c68e7318bc7514737867e3ae2202c39308091c6e2d48de685ef0e3417b4119820a0462093c107024d04ae083812a8237041408d411d820a047208bc105022d0e8e1c583a287530e2c1d446f385f21d22096c107025904a6083812882f7051c0bd43bb871a0eea36cc6f30db11aae37986aa8d3f1bcc34f468d8de61a32373c7450e35072637381c88cd31b9c33446758dce19d236fc73d0dbd199e39e86668e0f1cf438347198ede1c62358c76f0d611a263b786888e131df438446cf8efa1b3a357c77d0d5d1c363c3870c8ccb1e1c33247178f0e1c5a29fc7930a7d1c3e3c9870e8dab1e4c36a470b8eee1c2a391c7770e451b8e3c086e28cf31e0433c46e18efe1b8232ec77f0cb9179e3b985e68a7f1d6429f44cd8ea2133239ac74f09991c4e3a684cc88f31cec23c47118e7211e2387c73508f11c3639b847887b71c4c1ed470b8e1e0f6a371c70d07b51b8638583da8dbf1c441ed430b8dc60c2a36ec6df06151ace370830a8ccb1b7418541c98d660722000c6650001197632e80008ccf199c00046698cd20002176c04305d93bae0a68f188c7f18ac31f4edf87263bda31ec51f1de903ae08680ea8be318b42f841d582a207520c3c14f030d06160a7818482430424090416f829a05ba0b6c14d02d905a60a6816882d705340b54183829e060a1d6c3930759150e31785428c7718ac31e46398c5618ea22cc62b0c710ef61ca83bc8547054c1514399873211620b3c14d02cd04d608581348c8318ac32043af87260eba1d5c393075538960258e249da7013c76f4ec387263baa75bc4ad1d85101620283ae9c270c7c18c82f08427007c26e8186841b083418882129a4711fc215477b86ea3ada34ec69d06161d1437146ad8dce1ab2349c3dd082518662f2846505c2040430c877b0d250ec61d88d230366384a714c2150141388e26083dd0849387e3a087298f0e1ca270ec123028537e634b8380874f0e2c1d34dd98a1e0eda58fc0a9003d0ec66ec83b11c4614743aec395009e0ef21d8cd231bf2000c0098e1f163e388c1e18e1d09f20ec2216c7810eb910a621484870859389e050867d8efe19f26f3c1e709e60fd42ac46db8f261b6c1854b1f9bf22c7c0278dd99e4e348a58fcb1f1c45131626283b6963f379c70f8e130c4e389c6ec82cd056e18947148465163d37e66fc8d228ef3053c7694775868a082237bc3b701420b4438244c98dee1e040248774898f132426384c508ca0bdc16d87070ef21862795c2150b1d3c861ee842a8ab314e42ac4e2584623bca702c3950a360ef2176c513076d0bae17582ed065537e67118e130c4a38a40cd81ad1bf238147908e248ef71b9c3bd474b8f021d2c26647798e7a1de20c4c14f03113ca633980549e4f37e40cd8e128eeb1c0c3ba4e258c863892792c68b0d453c8e0e9832a9dfb3bf437b4f2184663bca1dcc3b90a611a06243840c87730edc2f58752876b0e341da42f78a2a11941dc42f585ea0c5c17b42d18eee1a02166c2d1061e0b32769c04f1da53c7e19a832f06622a1a2c1c14d0062059a2bfc3dd084d13462c184d10afd3c763c586bb8ede1aea35fc6f30d7d3c6e0df82289e33141c0b74f1780b2020a78ac06b1b693c4e1ba82ee9e231a341fd86f30e393c3e03589f29e1b01640584f0b80b2021a372c30b0de61b92784c7970daf1df436b41cd8416084c0e680849e0f043c08480849e0b05440e6801e9e07004427547758a2e0ede1c683b68ecf1d9c3ba4f0185320caa77fc14f0a4a13aa77ec7810ce51c06380877f0ce11cae3be872a874b0e2c1d245eb8efe1c02046c62d011911be1c584f107960e92046c5eb0929022604480050119100621c80ce87f70fec23784009df711ac33586a49df3192453446638cc62dd43248b768cc719443268bac8c7f12b431f46618002198c3304ef789f20eaa77ac4fb0a6d3bce0a7851f030d3bc6150832a9ddf0a641784eed87260ec261ac393029a00d400f42c585860b1419547638efe1d8a619cc3518661252775c507006a0eba37ec73d0df90176087805c9dcb08bc116832a9547192c5514ac18c9e192c5604ee188363b92350cee10d413ba6090848106553b9e1b88edc9dcb1064121418b829e062a771c0af04853b863c9873e9dbf053c295818a9dbb0d141c34edb8a8a07b276cc6f90cf71ddc33d468f8ece1a3a3afc7770ebd3b5e315863e9dab1e0437b4ed38a560622397c7930e5d1cce34587408d6f1e1c35b466b8cd61cca768c6cf0efa1a62767c6f70f021d52766c1cb047d1db6755878c8cdb19b43b64ecb863e091a764c15102a60caa763c1cb041d3ac6758896f04ca2a82762c311047d3b0e31583530aee19023a4c35b0e913b063368689019d1a5e375868b8f0e1a5a337c66f0d153afe37586cd8f0e1b3275ec3970732125275dc45308d53ae62a781f09d6f0a6475ac1cb06960caa759c10509560462758c26704de247a3a4c29105cd197e32f874909991b1e3b786c68d831e4c36047858f0e1e12757c6e91d5b1e4c35046a98e8a1aa23c8c7930f213aae337869c9d53033c753c6970f0e1a12752c3df08193a8e2a183250929) (q (ReplayFast.packedGroup 6 0x109a7cfc10d021e3e7a7d2cf9506260c941078f910926120c20f84131f423e8e5fb818d03322fcc79b8c0e9f43043408781e71f3a3e6c1f98c3518d206341d84f9f82d6053426a801e9f3b0434087883f1086007a7cdcf9b07e60fbc6024f9b981a0fd465a4f999f3206340d18bc09f3331240cb8bbe9f2f3e5c0d2819918913e5e62a818d18d93e561898325041e3e44086810f18e23e5400f814d1f2d3e561898325041e3e446388f951f2f063462b4f9589aa05aa7c8c10d021e053c00f84d51f223e4c0b58c569f27068c5ee4f918906124c1c984151f2207944218f951f2606946074f938906124c1c9841503ca210c7ca8c0507de3e4c6064f9583ca0e4c1fa83f3196a069465c8f938b9216e44284f9189aa0e4c7c881e710860fd40b58c509f1f0c4c192820f17fa04340878f8f029e007c0d284d51f2305ac5f94f8f97fa06645fb4831821a043c418882f003d3e360f28bf285bf06fc0f88cf10d6a1e44360864705be08922b4c06d0235157e2af856909d53e2e1aa84b11ef23b5c3008f848ddb1b5c3764f89896e041424f870c9f0f07441214f858ace15742754f838ada10527c0c49f1d111d1e067868d0e8d3dfe130805301a507d603e812083df07d418181ee9e4311247904e89867a019c08d4d699d1235a41e18e909efb13341d086689ef30d5431d4f4d89623d32122c331049a3de2120c245063209027bdc0a50b3209ec1214f79837e07c27bbc56d08193dd67ba896f04ee2baa7bac28304f224c27b9c50502d53dc629481849edf0d2476b4f6d8096060a7b5c77908513d167a2878887c71b3c15e405d87c601727b4c50102d53d9e19e8db70bf61a7c3c78f509ecb076415d4f638db61ad40f64f619eba08a27afc50102d13d7635486c89eb705cc1114f5986120af27abc6bd1d5604727aac5050a0219027a9c1bf04a207c27a8c557094e18da7a6c3551dad3d2e36786b89e9311342cc80a508553d1e303863a9e8b1cac2304f4382e2183417a4f418cce1cd203ac56b0ac213aa038c07500e2007a79cc2990595121e24384129e6b1b5c3524ea18a4a061274fc1911c651cb634f872c9d3b05cc1724e97862e0b2a747c04b003d3a062b78ed68d670a440b986b31ce71b1c11246d3867617ec07982bf0da61b3c7558789023a18dc02f8545041d394618c820a9c5711cc1fe4df38e5611726f5c3710485374e14886da855f0abc0f94db7866e12840368d7581e60472697c50502d1346630682f29a2b13ec0b4478782d2059c2678003030d10060358099049e04ac20080458d121a9a01ec03d008a01240238d14808b00f469780451a3100f601d803d007e37aa1dac70f0e4e118a1d3c5c90a6d0b1622d83a680b7001402d82c502d90bb61da82ed0f0e115e025845699e31b6c35a81f0876b0ed43c3ce511e9635d233ec03102d513e628384f88cf3000c0b646738bda0a8a338c73108cd0ed61da8cf11ce50ede2cc8186876b0bb46e98d75076a172c7a943b585da08cc2928187009e000c6ba8f531d2e0e346f98d75007219e474081a71c563d046db802300ae02d404fc0550ce619c42f5867d076e0ed404f84cb0f0d19e66ba83c30cf214da06ec23101b913e601a8eec880b13e401984049c530a3c79c4e2787be150a712c51d0a6d33be14c82f281bb0374143467989f23a3a176cd7505da19e474f8e2519de36dc0188f469c4b000c00380051aea33c47398e271d1e0f3471285d51d39389e6ba8c351e8d38966ba83c31d2e147429b8e8109f6069c7154cf199e235d2677cd7519de39cc678c1ad1d0133be33c8e9f0042000c6ba8f4d1aea38947798dd3042a00e402b80b500aa389c33846799ea235d2176cea11aea3d0c6db82ed1ea619e47158d7519e233bc74081ad033639cc7288f350c7a013c2ea8e97078e3a7233ccf451ae90bb66ba802305da3a5c7a48dd3007202d402a86730ce219e433e8f531aea02d402b80391eaa38ac0c88e51009e38a47794f558a3a35d40118cf119de13ec0b581d700de0f941d78e8f07e23a7429b85d51ce6065c728804f1e693d266ba8f551e923a7a7aac04d1aea067c0d88e511ce608c47a7c52b030d0bb66ba82ed1ba63d3c7a9ce9f1ea306cc7404f4f9aea3d267a48e731c4a3d367288f4b83363a027a4cd7519e233bc0cb81a31ca238ac0258f3485db008c05a82ec8e031c041db4f439aea3d0c7a3ce2b1e8b069c74042ed80720bb27a1ce811e8335d40d681b31ce63a7c0ff8f3685db0bb4380c70100a93cfe230872b0e213cf6282816c9e770a6479cc37505e53cde27d816a9e6b147c27d8189030e05b43bd816a9e67141c0b647498a0e05aa20bc1ff02d51046208847f082d17be3ac83dd08f6109222bc2390e9103ae22b85ef01d53cc630084ea9e5f0dbc1c344c580560fc4262471f8d761aca262c4450e421c7c76a85eb09893cb61d984289e4f0a641634f198a52061a246c1d309d51216242848d08553bde2458493084d3bd626081349db30f9c3874eb99d9e14c2751c4f300ae00ac0f3806f1db20e926f3c3dd08192c762db84448f2713b42da85308f0f03ec33047818b321772237c02b08dd13d61c3830f05dd0e9e27a83a68eff13041bb81348edf1dbc050477d856e116c58e477792b203fc4c34773829e007a3a7c74f1c2a37dc0cc8dfe8edf0b44000475987ba) (ReplayFast.packedGroup 6 0x306e189831b070e306a60fc31306360e1a60ec1ad18bd306e01d80210b9e03dc225826784ce096c48e825112cd096e126825b1251099e48b8267127500ee01085cf0626120c01d426784ce24ba60bc1a3035a313a604cbc10eb706545e445b181ee26ac01084f70b9e2ebc2d8857b09b214da2d8c5b106260c8468a8607059516c65f085cf177e078c5e4831306360e1c2d8875a935726ac60480210a82171427b857b042f0c4c2418216981319dc07b8aab97e62f624d5c67701ee26ac5558bf3835a327a555c313064a082401085c50a82146431e83250636167c20f823c935719dc0108313064a08245ec85190a02171429b483d8a3214da32ec4190ee60f3c1e4865c8ee72f441e08bcc8ec31d841e783d119691d865ea83cb17991c6e03689168cef03dc0d886768dff13842c046e1818e0304606468f817603045f6467b8626042418d810b01b60e1c0a1467781ee06bc5e44675834a2efa32ec419195d178e2a08efe81ef03dc6438bc5036631e22d4c4ff08060eba10bc6270c7503de5e280210b52178c07b82168bc7124c24585190a3a10922d4c4f70b9e14dc63c851f03363162210c4d90b01085e64786250c86325207bc4f70b8614da037c3130906173c201803b8c4e18ec2684021842e01bc0108c7d006a31345e281a718f100860378bfd1916085c1898325041e124c241839b09e60fd420a842103d2313461c8bc50042042407b85a9074a1bfc33a81690a0a324c22d89ef00ce00ea2d4c3cf1a2a321a07bcbc506260c8407b83cf190e14ee31382ca81ef0a9461c8bc500420e9437d86ff0d1e19d401d806701ee039c61f403b80aa00ec61f44218906124c1cd841500de2ff464583f506260c941078bc5084231e40d98627190d108661c871b192501be037842117b911560478ef6884301bc1d4c1ad194501be1898325041e085c2d485e3175e079c249848300de104c5ea83f3018a24840728bf303ce0fcc54d8421077e2f42037c5e306260c9410782170b522ebc0f380210926040c0848483021610c43b9839b071613cc1fa8415107a26ac509841f15522ecc25c849f0986015c05b873f00de19dc33d84190df22f441d487610cba1154387853b0dc11dce10b85e317e51d86021841f17650ede29283b68bc7178c0d68c008bc716a410b85e30ec21dcc55581b1083e30aa555c1b1155632e401a8c0583463152555c0c10786197a3b9c4190362332a3b0c4930906104c2f181e706260c9410787730ec216ec2f08aaa8ee70fcc3b0c1b119ad178e0d185e28eb70dfc54b45e38bc61bf60d686fc8e37116c55246fd832e317a2f1c1ad0b52146410b8313064a083c0c38c4f0bc6164c31e465f87ea3a8a2f1c00b06260c8427d8d151dfe176e30182ca8b5316a40d68c01194e120c24982170916123c39c83250636176c11f85a9034606c40d68c05082a090c010800900160c4c10780c10bc6197c1fa87728cbf079c05289208bc7178c65c84f30e360fd41e187610dfa0e922f1c513071a079c29c851f189e325c27d84f30e360fd4275875b107a178c32f4c05806a313a2d4c2170b520e6c5f9cbf30ec706845e445a9975e079c1898325041e0c6c2ed824317c216a429c82150926120c20a8bcd0e360fd43ad8763014a24842c78513064a0c6c5d78bd1018a3b845ea4bf3979a00d45df47e1980a0f0c6028c09079a106c6064773995e106c7cd45db8bb61dcc3f0483198a20f0c62947e1977e3e640d881870a3e31523b9c5db1f32068c0d281870a3e2f622edc5db17c2065c0d88c751de6338a2edc4830926043c0868c35082a085c0108313064a083c2ed8baf032e2fdc0c3851f0362303a2edc5a903ce1dcc1fa84f30e3629d455587610432095437e8921074a176c5e083cd089a31a22edc1870a3e11342ed4773979a065c63181870a3e06c465c421786260c941078f9f1f220c4c192820f021a0c6c241810f1f2e2fcc60f8f9d042e090c11f814f003e0e4c3b98f9b0fc2305c7c78c0f1dae215c3218633183a188460d47e182121f8403480db0f591dce7c98c56842f307c7ce810d021e20c4619821719d608646388213829e084a10bc8311f3a124c086848b021e0fcc1fa8217198233742128219072a1dcc634421789260434245810f042e053c00f8395085d3306086810f021602c42268f8d003e135c42783af19813e361c98851198316a46604c3390620434087810b1826305c2d4821904362fdc5f6814f0162007c1c98851089a3e6a60fcc1f1f1a304a5f9cf971f220c4c192820f0926043418d8483021e104c20a8393003e053c11f8f95042e20c460f8bf31825307e0f181e718ad085e60f821b042e31d260fc4930916120c2478c1f043230ca7cac10f02163e527cbcf9106260c941078493021a0c6c241810f0216322c5fe8c8f189a3e5c0f48413082a0e4c00f814f047e3164418822118463e5622580b09f230c4c192820f09260434241810f1f22322c5fe8f95189a3e5c20984150726007c0a78c5909be135c0c983a7190d3e5e62681e9021a043c7ce83f518fa0e4c00f814f18b206445e24f9586260c941078f9e9f230c4c192820f06363e447ca8fa5047a3e5a5f9cbf717da2fcc10b81e510613e5e7c88493021a120c0878fa303ce20c412b8f9f1f2e3e9c00f884f0b92104c7d04fa78926122c1ca88510b92))) (q (q (ReplayFast.packedGroup 6 0x1b8639f84c28cef1124349467580d2046a32fc35b049a06fc1c0830b0bd30b4c11145b189fa178a2d6c25506d608a21d4c10d021e0ea22d4c571010915860098f0287530534018801e807b17a4275402989e20e92013c021007a0ea40148027178a2f641d18674875300a41d481b3036231e21d4cbf3190d00a631280290746009c1d4851f0ac2307462c4561832e066c63c43a980520e8c01d80031e6e004c0a684f70642123c31385f109d6158403743a3806216a2014c3a300522f121d1c3a3182e31321d1c1a7034631e201ec03d004101361028409011100f61898321007a0ea4280820102d20b2c31385ad074601322d6c67717b22f040ce8bc8809b124c01e83a901aa000c245804c8b5730ac0d98c26875303742d88bc90cbe16b45ec40dd8e022efc5e0818f179100f607185d30b562eec5db80e701ba2f6427b85370c4e0ea42d685090a362f945e88bc1007a18645f440dd8b562f242e984930916197c0ce80d504022f0400180dd0e9a1d1421745ab8ba616c428080d5040200c4001803502d20a1c10a828d06260c8416586270cee03743a686e1193e325c6008ca7184e0f3c05a85ab1ee91b86249848b0dc210ba33bc6770ded16c62d885ad0e031c040d3819b18911c0662f8191189d16c62d88c9f0356313a2d8c1b30b611bde64f819f18bd1b860d9819b18da1a3e295875c8cf7332c1e18cb88cef06cc0cd8c6c8cbf06a40d98bbe8b632f640d38c548b5b174428f806e8b531404103816a899703cc40244558ba213dc2be43a98ba213dc71240d584023da2010c02119160ea45ee402197ba328c2658c710042336c0d981a719be315c2ea863c813f140c1d54039864a0c4c084810f010a0224018820a804300e4010848b092610c4213403997ba008401c8c570862124c24581a30322322c638804f009b1d3421540218072315c0108c13021e042c06a8c8b01ae027c02680b104621154638409f8042304c06a8c8b01ae00e462b84310b522f74025809e8b53124c245810f021602c411a842481ab00e40108c1308620c9418982490416035424981090906043c04480830066103202bc08f084d00e65ee803918e2008460984310b5207fc0cb8c8a807310c4249848b0072012c02b45a98062124c0848483021e022c3a4840c807300846098031029a10c4249810d0916043c00f8395084e0084609810f006210c42418493021a30d420680d51e0d0086218805f007230bc2d48c7100960e8c01045a989962f721d1c23100961d341d1445583222f7204fc19118e100e65ee808f0862124c02f848b0b5200e401d8057809e109a01cc08f0862124c245842b0b52008c05c805700be115411980390296333c622838d013d16a663884cb8336328a22ac4310926120c20983d1079a337c76f8cbc877712fc09543a38926122c0a5842485a314c4767846e83c7064c1d8414b809e3d3a092c6eb0701044e0898125016a02e45ea4125975e02f4606411397662fb40618c2882070424028c10b0285009e01d80271766012c5e0875b1789009e5e2803b004e2f440278c08804f2f1401483b3011e124c245842700a22f14013821b17c20854750811317b214941d98baf01ee040c5e68773024a197c5ee85410b3d044e01d800300260c941898f3703c6083a081cbc50076000c19283130b52083c3a480298ec62efa013c03b01ee2ebc0288bbb020605f408980370052009a092cbcd0b8a17245ee8bd90ee6197a014cbbb071a015c01b832506363dec22580a10cfe0494014866101ce2eda014c02900562efc7618bcc824b0ecc26581450dee2efc761863d022b1dcc5ec4027871a015c0858bb701ce009c050867f05a2198438284cb0f4e1ecc07f83ba82270ecc22a41038766023c249848b084e10c401d8bbb071a2ebc02b80f7006e2edc07380270ede040c084810b0292052c3f18865102a044c08a84b90986049436d873e80a30ecc04780510075078e2a0831b064213dc77f861b05e503de07b81e3016e02ec5d741e381ee00ec0f18baf17da012c0cb8bf683c703dc0608bb301ee0304062867b17a903de5fe80f7184602d45e240f7978a030c33d8c8281df16b445940558b3208fa01dc68f0076124c245842501ee008433b803b0d1e015427b85c310790156249810d0212120c0878c0f17b2335c66580230dc20f1c1c6803f0b6201540f18c55186a103c65c89e7115a018c61d8f291daa198407783a280ab303c5ec8cd719961b842d8803f078e008c249810d0212120c08781a318aa053461a840f1972279c54d88af003e058c61d8b1b01e6015477e83a28b63043408783f10b6232e2347c0f70cee1a3c55546fd8c0217c2347c68f0ef20c6c1908e0505e51a3e3478bc10eb603da347c6fd01ed144e300863a807703dc33b803b17b2144c19289ab0636106c12181971e9e31b2289c67700762f6407b8c0f1356043408785b119c6332c2898bd90182008c65c83c3007e1c022d8cc35180900ee01d89ab0926122c2d8851d085d16c601085cf00df13dc29b403b821e0c4c192803b041200842e789ab0636042c06d80b10c7a08fa01dc0210b9e13dc4d580f7064a0c6c2d8803b00de1a3c7ca823f0a3e14da037c9ab004201bc2d885cf01ee0c9418d8c1b047e090c60f80db083618f461987e11062078c493891d0cb224a2619ceb112b9) (ReplayFast.packedGroup 6 0x3c945fe405186c2193446f88e300a204241a682d7157e0cc41328f8f178a0a640e482c70c12180c0aa8ce3160e0dd45e6862f09b21232671c1bf05aa1ad40f543e99d5a0fa25e2c64d169e014416b8abf06c20bf441e86e91d5a04dc53584bf07d304a407f8ba885af09ac0288cb90c9a0d3408488e311be0d8416b829919ba07245d18a6b0c06041c25f8645160e2ff404c86a30d4e1a243828b9f07d2114c5d443e989421c347ce80c907d20342322c2990ef60dd43178bcc85af19340288663169e32e41a68705173e238c46f82fd05ae072c13a8645058e3b0c5d18e53073a2e32322c317053a1e9c72e823f1826190c2948e6085af2d3c17e8361160e3bac09b8a6b17fa02643538ead0d8e1ba4111830307010146758805085a72afc16681550e9207bc2a282d31e6e2e340188f731efe2e7c218841085a718a43068b8d17523dfc25d84310c8e16142eb40518c9a281c0288abf04ca0d8458381bf05a60a645e282d59d5a1b045fe8ce314d50b4e3268051160e2d3c5d18abf037e281c1328333020a0d8441886950d161b0439786db0dd63c0c16982d505ae08945d486451d752f165d1869510611f8e4188ba280a3193447188df01660d2c712866304d62f1413a864d169e281c1998361016601442b88b9f0cea1a2c3758c5680a32d3c0e5834b11c6237c1058ec702c60bf40288c7b02862ea41bc86171d6a398414e87e31f47148430f4bc58696193447188df01662f14712c2991c493e863068f9f8b0a191a5e2c64d169e2c1c12c8a0706660d845e28c5785fa0e025e2c64d140e198c19986eb0d1619d45cf8571178a046c2528ba2978b1bbc35886e90d822d3c583825906c2017c77582fd178a05540da80b50456190c62b4bc586962f141634f9d80a62e327cdc5450c713e6634d86418d7638ac0f7420789620b3409082070c813e5e3038f95869e0b2a7c9c60715553e4635a80cf0b6e3d4a7c7c05f00d604842578b9e9f1b019c1a782c51df63bf42a28c6c9f0715c41064f7988762e5a7bac45301fe1f827b9c4351efd1d1621d84a10e893da62b78f4c9eb304dc5354ceb816633aa7a8c15505913d3e6fc86749e532a2c4188b489e0f2af44188ba09e0b014c06441278132049a781c381107a0ccc4d74efd86662fcc33a883115513bee2b6863e9def0ccc33a4eeb82e62c1a767cae90132293a762c78b16353b0621a839d07f51f8e18b831f0fc502b61a684af024201f46248317063e0a6c05684290ef2091a758c0b31c093a8e2cc84490bbd3a3e3b981429c9707ac715c155059932be65789fe9c4b327c66e81429c0b20540a1448788f6121a6d3c78d1d5619d2675c1030ef5338e1bb877302e2088c66fc08f1de93376085837705e62f0466dc62f039e0caa093c1071d5a1b0409386da99af0e7437383fa97fb12fc5fe4ccf957a2f445024ccb8d8e08aa61dcc3b16091c1604087049983268404c89c0963f017c58f45db853a176a65ec34b06560b1c0b18f049973059430482cc996b3b043534caf97a22ada653ca1917a22682631ca7917a22702055cc631515029e05580a6994703fc25e83811d5e04a264fc609187d315e36a86c102e60bf462b4c97934231c44ff4c958166050a649c3690255323e09b8a48963f0d3438240ad815a2c7a645c10d05363ad2643c22306120ba2641c163059931f66e48f6d1c5931e6111817105dd31d635186b70cca07ac1478155058d31c604c836917c11b6636c878e98db0914634c6bb0d35318e5e889d298af3a74184822298ab274c33a8b4298a7270433a8af298a3155c0358da6989f396c3198e5e989b1d241634c49869a072409082c700fa3dca622c35d06be28aa61fc34b059530ee04c8a68814f029c00f4c39960a29a45a68ba701322fda61ac25904de2c12619c05f01c130be0b982fd1c5930ae251863698530a742f84c27909221342754c2391ae236c2754c1f894e12ac4f943e187c2150a60ec2fd1111306e0848142982f0d2c75a8ec9053a13aa093c22305ba049a609c23f1812090a246cec9091a0caa607c25904ca29e2606c0311e6d30161ae8c049813012c0c44c0586b62b4a600c29d06552ff604c812a97ef03fc0934bf393f219d45c942cf978a0b3a0f1c1e31c952fa65ce808114092f962ab8bbe97c312f40954bdd86a202041074bd9839e150a20bc031082d2f5607f84bd02512f462558e88979b13ac5e08bc982fe0bc25e2c31f04212f0630d861d09d52efe03581f0977716442ca84ea976f0d2c13a8165175f072c10547a78b26165c275405b821e016a200c369080113161df84c48ec30dc43d3465d8cba1d8212dc25904b51dbe2568f8283930d34165414982920722385c38f0e151b8e1c786e287b70e3c1ed46df871e1b7a3b1c33d0ad10b161a7876e81c30d043b1404d81c20132017c02f05892c6e19f8f5085ef011c17b4815898220523a4c0350e912aae2588f78935700d477549299eb207aa2b4c4a90ad122b62548df90ad1219630d861d0abd20f61988265070120c62528e888ceb12a433a481586f202bc09a47e3853601623f0cefb02511ece095804501a11e9e13c8ec5070d1dce1bb82ee8edf181c31c4059847e090c02c8e8e8ec712ac08d475d8ae2083a3adc43b019d1d1606786830d0a3ab438b8e2b02551c1625781208e0315dc31f46f79d5a)) (q (ReplayFast.packedGroup 6 0xd6418c842d069605245698a3d17fa1a8c345813f0b27274c1a080e10b2631520bcc4490bb905262b5803906e6016c0a48c1706b20c64216834b027e05e43aeca2b0eba163e25f86951d5a04a429ec0ff15fd0b7603a83e109d505e612a8dc10a42014c767414980b600e41b98359063210b41a5817302f228ac09f84bf020e16840eb89c10eba0d0434a8eab1d5a1e441dd812901220b8416e8647061614f42c781490ed1305e047803900b615ac1b78c1702e6095463e825502e600e41b9808f00b60d6418b834b18720eec35386c70456190c71c8521036638cc31082ca987314840298a4e982f023c01c837306b20c64216834b14560eec351868b027e1d764e0834101c2314c2c9c05f0eb915ae216803906e60dbc6de8ee902e609547748c391b79016e1c180399a16164c7da8c171136227c02d8d4702fa05fc01c856b0cc5351e7da8c171676351c52484bf06da2dbc5b486171ee9351e685805b03963b8c60b86628b570a3c77245939f6a305c02d80b31a1616ac2c9866298370d2c38245939d9a226c44f8c1b0b2516ae02d85ab1a17305c02d8cbd84ea198a01cc0390c5a18bc2754c598782358260bc05b04e23f3a2d5c1cb182d16a66aa8d1705c234aa290c25502e634a20c0c78f0c6d03ae6a386331a85029e2d4820880b716ac7da8fd1014e00f6570889b113e0d2c059825501d60a642908a490286026408481c919b60b1c0b2805b030200f4179405b830e147c7de805b1a1514867e0829903f3061c29482f281d72b8412a81851eda147c68580991dea2922053cfb51fa23f1c7da8fd115c216ac0b98255014e29247df8de8814f3ed47e88ae102e616ac12a8e2d1136227c0fc80eb001e000c05341f99c720b6c6f440eb8b563ed47e88ae104aa316462d889b113e0d2c7ea832b19b632f464f80eb09d6198c163851b0a4207e42ec4fd59f6a2b8412a889b113e10b414e8fd30c42146c71b86331c6a01d40374fd39c5a38cc0d98d289fa316ac7e7c34b070d372e6848d7b0186372a7e6cfbd179606bc5ed4fcb88f611fc2174d0b9a12342c6e44fbd978e31ec0d98c889b9b342467c80b91a7d36ee248842e9a1f342463e8d0b83663732682cd291b8202d46cb4c83990631ea643c19b1a1208846a2405b80b602c2641cc5b03362f1a61bcdc11a12066c6e445ab885a320c13f8fcb029e321c14c8dbb05e614a40c38013009616aa5d9cd051a1606a468745ab8b560a641a58bb30c42336c0138ee91df218cc04c8c368b570a641a585ab19b62ece14c8fbc8b573ba477c80990b562eca7e5c55b190d3f261cc8494990f36ec641827f190e10b27e1c0e11d4e0322643c24918773ba46de8173187319241b18c3b18722e9c53486a70d4a185c07f86c70dae321a774c649160936f63248b4c9b7704ec641cfb50166320c5248fc31b760a640a1834b02120b1c0ff81f71dd136ee5708099167606147b6851f1f7e340e6818dbb036636f27e1cfb51f863f1e2ad8b3a9f873ed46418a4915c205cc04c836904923ed45fe86a70d4a1b1c36b822b1f7e190c6434fbf81fe2dba641cc8305323f0c3b94c839f7e3ed45708b3b02e6042c059828b1136227c124834b190605940b181f71f92226c44f8fc69f93336c195862d1786318427581b30a6631ba641c34b058e13047da813713c2226c44f842d06960c7c7e38c830be6369c108805f00fe03845b0869b0d1204d404780cf086a2d5a7e3c29b014f130405381349f8b14bc0dc4da789560d042a285710c6e369c5b04fc385e614a40c38fc180963bd27dfcf6d1de93ef664f8bc09f630d2c0b182c6982f02bc11e442d9f6a2ddc1a58c1714d610b414c836f070e0924138827f160e2eb41b484bf17fa03dc2c486a902e21e6c3cfc2f10cb71834323455b85320bba216cc1714d63ed45bb834b03ae2d3c1b28fbd070e0dc45838eeb17fa026412a86a30d4e03dc34586c7175a196c7d882230f3e0c0c09f842d140e19d45cf855b1f3a15c46a14fbd982e29ac5a783651f6a2ddc124827104fe2c1c7758ccb975a03de04c8bfd0b12332c353403981661dec645810f004e03dc00f854500fe00e27ddc08f1f7316641214c179f6a04ec5bb45938ad6164c2cb87a70c5a305a7dbcf3505d13ed61be8050976f09d40e58ee28ad715ac5db4ee386f23b8a7d9cfb30612088c04781349f670b943218135011e08aa114c58504513b4e7508ed29f63071c2c582249f5f02047d6c4af0d253b4e7698f6d0851191614c8c9f0ef618b43224fab97fa29aa775ceeb169d337604781710481014666e8f9300a13ea635d86a69ec316247b04fa794322ff453c4207869e081a7d2c0c90336088a66ec26b19b93bf633a8e891551337666e80511dfa19441628abd140a181c2a280671f323c1a7c7c08f07752efe0df8bbe9e8f0d3c7a34efd9d623bf2771c5991dc53e361a78efa9dfb33740288efd069e3bec4e089f3135e27e403582c50a8a09144f486bd19af10d466b4efd869e3bec77e869b0e320b142a28eb500ce3e3457c8af31d822ba275acaa915622a7c712c0691d8133ae14782c699c728644188a5c99bb09ac028834f0c560d843038eb7178a19441628a05173a15d419986750d2a1a2c75686eb070233745348bfd160a33ac6714cdd91b6235c66e8ce385fa2d3266ec29919b92f162b782c485af) (ReplayFast.packedGroup 6 0x14f60df833d020a1b6c33286950d462f447d542d38a7a0d0c0fc803902763c84165836b194e0a3c14c8de902e62ecc0df8067067a041401c86db0dca1a5435a879d17a20b4a5d9cabf1766286229ecb070072318c34a8ead068607e409d8a2b097e0db409482cb053214f45694f2186861cde124822e83f307e439b8f0d80a22782782c03900a22a5277ac05115c11cde30381f90e6d3b9678680031e2d1f8e5e887e29dc72b843268b068e6f00e40288b7715c22a5419f8bd1049e06fc033869b0d761cdc0f88b750a8a17cc54a8ae1049e06fc74f8b611136227c05986090c062eec2248ecf850a17726dac5511b693a7e19f8b1b1e3a2f920fcc60703f13a5e2a2863e9cdf0cf44188bf285ab0e0c6cf4127807239841b58e6f024e329c0df8de905323a5c5038a6b05aa2eb461b833d01323e4274bce6f06d63be416b8e718c922812093ce6f06d6329c7308127140e29ac5d68c37020a0cf42c484bf0132033c2db82de824f39bc0df836b067e3be473081270d2a19246674e6f957e39a63248abc9cc309741278abc9c6717a45fe4dbf98d207aa2f4c6a30d4e199436385e89af702646bd824f1431366e0d48e3283031a7c0c0458f9dd22c1a0fcc13b03f20d0c793858e85af0b5c5e84d55819e03440298a9f00ce27a2657cb8d1e0a30de55f8067140d2ece1b18bfd17661a8c30b868b195d163e0fc8343058e0a3c01c858f011e30dc6f48f6d02e6189c6838053170e293c30b8bb31f39341e6958d1d035234ca681ca1900ce26825d9c36317fa1a8c352868b0dae32bc07f82e88b1f07e401c83430b1e30dc6f48ceb030a147c5d98d0300a62e1c07f8a4e99d705cc6758d069a931124215859509d6157c281840c99d705cc6e181a71b7d329e3418ead1f561a1434586831d5a2ff46534c3795a60d9c61b458f9982041401c858f1bd202641b18a6b1432329c1a081bf0d2a33ac36d458f95a60d9c2c74c37960e28ac6318f250775163e01c8b0715a628ac2c78c6283f304ec0fc4be9960e29e472e855715e507e65f48505007205ac00280030062352416181f90ab52fa60598505007205ac0028003016200c43a481550be6060c0598c37050e314c6aa8be90a8a39726aacd7b1bd205cc6e18d550baa366a72ecb07138229e46318e5180ce38e634d86bb03dd37a65a780ab147a371e34a8dc586d637067568bfc9b3705cc6e381b31a0d35ee660809914d6329c50c83411af31a6c03381bf0d7607aa6aacd791b8a030c6834d4981660dbc1b9818301620e0c61bcc531a0a30dc4e08a7900ce367c0cd8cf8986f314c6828173186d351e0338d7a986f28f404c8c3697d32c1c53c8c630d3e1e3c58d8be915e5314e12a826114f130fe2a28f4c8fc314a4314477988a612f43f0447384d609b45ba42378ef210ba103c2071c0e3a7c6a0420798a6067c0d58df4807b3abc5fe4039807200f41038473046e3ac2103c237007202cc01e8bc5051500f611b803d007202cc30382071c0900f661f82371a5a00e4059805115c200f42ad8b3b02e6181c5e28eb716ea2d8421d84511c61351605a8d389a5b09ac12a8ae09a1f026463e4c3f80720c5c3038c3e9a170dc41c34d019ca20e1a629cd1f032634a261cc3710cb709c41c34473869630e21fec607058a15142e083fd0a5e11cc32d8628987312c47a68c17840a04823b4c5250b3d08de11b80390c0e0b1410082cc8ad70614750851f1a8a39740d98e6e863705cc07b423780720d2c303822f9d2e0e1a0b2ca050b12270202dc25504da2c1201cc03900b60dc41bc80b3028600e402d831b046e08bc7da837106320c5c1a58c1b03920b1c331816516c22d5c761805316ae226c44f860305ba2da428f839d1a96356c0d78d3a885b0d0433a431b80b63ed401c837106f202cc0a18c1b16c20d2c18b82c7197a3b0c18d43eb835a06c40cb8e3e86372da45ab8053073a34ec0b1c053073a352c099c1951a59016e059805b06360a2c7da816300720fac1bb812f026604dc59d8ea11ee2060c4f0800d00062dbc30b8f2116c202145ab806900a634021f5c039062e3ed402d8ae104aa058c0b88359085a02cc5248143020e026425f8bfd1836072435186a70d562d842f98b690e521e143638b6f094e114c1118479060618dc1bdc3eb08b90c6e7da805b15c209540b1803906360ddc59d81851ee2147c5b786171cc235240d98e70863700e418b8c9f1f6a016c570825502c605c41ac831d06360c64216834b016629241bd8143020e026425f8bfd05d6306c7d881c90d461a9c3558b61075e17cc5b487850d8e2dbc253822b0446114c18184790c6e0fac3218e688a430d0475941638a423ed402d8ae100720c5c216834b01660a2c2b58377167605cc09b89e102c608046d385f30591058e01c8317193e0c647da8c17069608440b18768982f00e418b834b03fe0b1a3b4cb6916ae3bb43b48b6117d31124208476980d20e746cd452180b63ed401c856b06ee2cec57085210ebb014c5ab456b80b600e418b80b306f6050c0e4862305e905263248be880b715ac01c836f029205c402d842d069606147508f6d0306147c006800306de0dcc3b4835906321d723b4cad3147a026460b475d827e17642b880b3010a1d743b48c1784aa343a3b4ccc10132095452b8a4f00d2014c67c41498ad6016c01c837306de)))) (q (q (ReplayFast.packedGroup 6 0xb1a11bc33103d900e66cf8d451b9100860108f93016600e47d841c98032002c0414127897e0db409440ad86da0eea01cc0ad027e04ec093837100420d3c30382cb063e0a640e48039027e00841a786070c7612b46e680b30112125c1628545015a3e1c16d82371b5a38ac01c8d8d03de1d2435e8da91b063aac22d8e8913f108de0938371015a04ec01c813f05b63e1c01c8021069e181c31d84ad1b9a0b2c14c831f092e11fc23d823705890b6e01c8053153d072601c8021069e181c31d84ad1b9a02cc0448cfb007200841a786070c7612b46e681c9092e11fc23d82c51f0e08de09382370f321a6c3538e8913a626841b384bf077604a404782db1f3e016211bc5450c810726010834f0c0e18ec256849708fe11ec162854500723e1c0938a19157a2ac4554836d08761d14069808f0d061a1434680590f221c5c3b8858507f902b6093837100420d3c13c838680b308dc123402180423f740108127015a0d0c47188df06ea0a641658fc71e46123c241848b0926009c2a2859b0e7100867d5802080a32f9c3198bde8043049c0568375053202cc010814303920144084834d113e226c7918fc68043049c02c8279015a0d0c14c80210596180c304812706ea0a642688f2307be049c0e984e509c6009c2a28fc10a8513463018609053219241ba88db11ae2f32010c059024e09e4056834300721344734875d0042153c2ab8b9c8ebb192414c83751e46236c46b8fc705950fa621d806b01a50b0e1ad8380815b0b0c05680510eb902b61618663024e0164161824901663814093859900a200e454a8b771136227c5b487e1015a0fa23f0c44907d32d8463a8b56858704ec09f803905862afc5a78a0714d61f8c1b284bf07d21a52161c13b024e016413c813f0585101e3a4841085873be46de8365007212fc3248ccf0d2a3ab409480ff174d077e13581de83eb3dac12041e184c22afa02ccf991fba3e640288fb31f3201640f0812700722a541a6837502120a647918f05058e31247ec858116c200c462841e1807201440efc2611529016602c8f990cc501667cc8fdd1f32014459d8fb3026e29241b28039152a101c18f8fbf024e12fc02c8599047e304c0edc5330fc1016614d829d063e0a3c0a982c30be6041c19f889f0c122da43d384a30486023c09586a30f0a199458d863716c2077c0f081db03ea01646c544079f32101c7eec05116ed101e7d981c91f32049c3048603080e3f6c20487a69fb7193444d44079f663e64093834d1f7e04247918039080e1026326889e880f3f6c3018609069a13ac29985d90bbe1604204840702413efe7cc8fb3024e0c5c1ac837900a229240288b7700723efc35187851fb93efe25f8b3b1f7e04a27eec1c9152a17cc58d8b61189312bc6244fdb82a2053c11f42e39e6a0b8a7ecc2c71e0a05aa7ebc4bf0f653f56280857a9fa3185c3234fcf86220b2a7e3c2990c12180c5e64f238c5e3c8a7e0c59b0b3a13aa7dac1bd04853ece0598f991f63050c7d5c815024d3e660938f918686342a600c62d18013e1e130826d15791496292824283a33c5c041800d03a23e1c292c23d0a4a06227bacf071409102e31d840b0111373678789af00d22aa26e5c64d13c1368e6e68dcb016a02f46d14f0f80ce3c3a0fac4af069a07d27b0c64d16753d463268a9498f31b0463c4f1d917622fc00f4f11889215fa33ecf050cfa0b1a786c5f31ea13c161638505059531d60358557086a0e7478880d2824f31d47c9812698eb31d409b81269cc31c5c39483f908ea11726a4c3dd089210ac2c88d48994f3c7431b4c75807239840938ca706d63a7c63a8f0500a22922782c107037e01440e48b77051e0cfc77ac30b17f9329e7308ef4981f303c6538ae098eb39842f98c749d3f2a54737c64d157d31d6093834d007201445bb8ae1152a0cfc65381bf06d63a7c5b084af026e0484524805f020e31d45fe4e61827e049a39bc0991ec22ff2185c6a9061508be035855703dd07e62578676824f1cdc7868737024e07e41a7863b095a27cc1178a05007226bc03586390a8a27e44e0824f06d63dd409d89a0845f049c0fc834f0c721cdc31d8805100208bc2e385d30ba20b2c14e8f850c5211fc23d8527084908be09381f9069e08ba653c259049e2a5239bcca70e6e049c1a781f90c7218ec2a284ad1cde3c12653cef50e6f00e439b8ca71cc2049c1a781f90c7218ec2a284ad1cde2af4554806900722ac41b58f75027628627bac0990e89329e01c8a790e6e2c141348067024e0d3c0fc863915f215147cc88308e6f049c1a781f90c723bec2a28737194e39be19e8067049e06fc7378eb598d207c2653c73703f2049c1a786390a8a3bec01c836b194e1a8c09d8fa6994f00e438b8eb48e6f049c1a78efb007229e40338e6f0d2a1a6c75686bb027607e4093834f0c7618e42a2803914f221a4433847f08f6159c51584bf06da04ac0478ca70592055439b81ee994f0c5c14e83871776174c2154127824e329c7864f2182e20bc2725c36b0d821b547d94ca7824e27041b58343140e00e44d7833f037e07e409d89a1020e2ff43518665051e0b2a093cfb5024d2ece033879d837e07aa2c7c3630d821b542608fb285a71a4c20680331e2d049e0fc8039024e2ddc5708a95067e2f44033824f037e1a6c35d8e4a824f0b4c2c7813b024d) (q (ReplayFast.packedGroup 6 0xcec60283810dd61a2c75980f316910016010800709a234b40598005005a0a1472f863300b6077e01081df159500b6010800709a234b400280970e3e05cc01646d38c663902016c0b3000e0a2c01084d1000a17b434686d300591c7e696802115962704570833b180a0e04375868b1d6619ce0798af88b3700d4799409789a23b8c02dc1730b3638b2003c021000e2ccc5838a07169e0a4417d825506c6041419c809700b609fc55f8c3702ae06fc1ddc71f03d5016e09d805a812f3bac583838718fa0dcc1dd40078042001c629809716162a2c56980ab13a60cec29e4097800e001404b8c53091e04ec33946d18d321b3c15d467389ee02cc14385930c2a17ec059828718a61a340b9836318ba15040df8ab08c2b314c31981de8b270afc2b5c68d1c89025e629838706b20dcc04b84f71cbe31dc31981df043f05cc2a08c7d1c5a087c2b541df94f2055c72e4007800e077c13f8dbc83bf2b4c1c3831906b20dcc6de8a3d17fa3c942c94007800a185400381df0bf619cc368827f0e711d7607f84bd05ce3cd409447399dd205cc2cd86d38c6639041008df70572376a368c38706e61b447748ef902e6343a368caf902e638b4346c1db030919ce12a8af883bf0084565825502e6077c565838718fa0dcc04c8a348c2b001400386150ce6397c13f8ee88ce72704255802115960a44124838706321b4c57c461582e639142cdcf71030a147c314400780420bec09d89cb159628d412a836302e6001c0ef802115960954319848b17fa1a8c590868b00a610b46a18571164d001e0108acb146a026400381df84fe122a003ce371eda373a002c007000a17cc01081df16162a2c5a780ab13a60cec0ab826100ce1a6c34c81810d761b3c2a78929169a13442c7c2791a15077e0108005000e17cc2cd81df09a2163c5998abf16ee0a440ab833706b60e0475f82bc8b1f008426885f30bda372c19d82910b1e3d422f6c02109c1166e2f98371070e092413c859b05220bec2f68abf186e2eb40ab8337057a1b44308c6890d7607bc2db8f7f171917b62f98371070e09e473885a98b360cec17d82911cd2163e0ab858f17a1166e0108b3313962cc454180670a9e0602003c0050be600840598c53000e0a1426886411c5a3bac15f80ab16761a2c60286eb1e050afe010817315960a442cd4007800a314c15f8383091e04ec003453d82ae35e2003c005004203b432084f70522001c55f8b07140e0dac29e40078522314c2f980210b3605cc6308c5f000e19cc19581bd18ba0dac2a0c33b002b0a4436e85410d65001e0b980b3002a001c0078167010602c46cc8ceb0132340a2cdc33b14f2318c0ab858f87c61a6227bc0211666272c5658a3515060b5e1b582d6891f04ec01080ed012e0bec1b18aca857f00146298021070e0d641b9864101da025c7168173159629e44e0815700ce37fc2c182d481db37a4569409780420bec4e58acb146a2a0c082833d013206fc7194005816600140a180970396008426880ed1666281c5a78b77067209ac1ad83810dd61a2c33a8b9f197a0ff42b8866281db008426881cb01da32f41bc81cb02160ff463d84fd065617b430540ed8be60084124847304d60ff46d389e0812f00840028641091e17cc016c02d00421344059828b1a5a050c04b8b33160e281c5a78eeb16ee0ce41b583810b1e1ba204bc02109a23b8c1b58f610c9a05cc01084e105220cec059814313c2024c6e181311c961a5475980f316d1024e0b98c5d09ed00b601084d101660a2c696814306b204bc2d48b3311ba23845838a07169e3bac5bb8339020a0a446e18381012e024c2cd86e90dd61acc36a86cd038e3a7415f82bd0c22185401680ed02be3d022d4c02109a213847718f6106760a442d44641830a136c267860a8b5305cc0598143025e0d6462e8dc309ef166c27b8e428b37087c36e85418dae190c74e44f782e6173471e80bd1a5513863268b14891f001433185f31a5a00842688ee3091e38b477581731ec1123e771836b030a3db4750851f0bb2151469680211dc613443318571091e2ccc5038b4f16ee0ce41c084930dd113462688b0b05fe2cea268c2fb05fa2c52247cc1f091e0cec31b87830f1a3aac62a849382e60bec1488dc918ee38b42b5821f0db5123e01089cb164e01a40c04005987204ec00241499da20afa002c005070e09fc0a4448b8042081e3248b30829309240a441638b6e033a0a4cc3b00b72c1c1b5848a800b17cc010831906b20dcc1c1816300b60ff42a2820707ca122c6de80050412017c0a4818189560d040c080e0800b02cc1d18f3d000a000c0c180b11a0a00e40b982fb1595122e02d8b071dd6332c53543fd841e082c0188f3c840f016c059848b000a000c0c180b1040e082410785050af2341401c85411dd6321c77442078916000c0c1805b0062081c10584f707f9122e0108f3d041613f41fec57909c2008430543bb813229aa0b1c02102c615c4107820b00fe3cf20b1c0b300420eec104820f1e7a00140018035030602c40b18d050072368c2e7819d033635021ddc6230776000c019803103060ff40b1c25515e62ba40b18af8877702cc01080851e7a00340c183bb07fb189c10343bb8306008479e83bb0c4e09543a78ad3034616a21ddc0211e7a060c31383ba87bf005c0048084877706843a742db8062) (ReplayFast.packedGroup 6 0x19921abc0ad06ae3eea156c117055a07aa247ceaf0b51122e75680ac86af0c442c742f18c922e9a153c5fb16d108e61ad883c84531a5434c86db0d9e3d920ecc1d90db5089e34a869b0db61aec0f0421f85e205c411241e186120a9c0f541d18be618a2002c13b000906e60be823c82c70a7c19540ab83963b1c049c20b00b700c4016c4fb02d90016016805b000a02ac5d68a6b02c609c461b8093175903b61168e12812700845998abf02ae09b404980ed03dd024e1b6826d0d6a1ae435e87910d5e19bc7ce80d30b7a16bc04981b881db00845998abf02ae09b42d285b70b6607447ce836d01da024e0b8809283a31e64344871e82c7016c002836f070e0c3c1888345186e00845998abf02ae09b40e880ad0d461a9c35b868902c607ba0e8c36d097e00845998abf02ae09b4047823d048605c42c281d103de1ad43c88d190c8d07460108b33157e055c13685b70b663e74076c0d303721abc34340ab805a016c07682711ce209247348bd10d321b3c34d86bb00ce0d0401080aa81db00b4002836f070e0cb41a28e711f0e0084734806717a21a6c34c86bb0d9e02ae1038157015607ac2a7863306120b040798ba0805b016c002802d14d609e41b7838706220d140f08fbb015a1a9c3448cae805b016c13c800506de008410f80ed13960e1c1a2802d135d03b6002805b06de09e41c38345062208a41b78279070e0d14188822717a20744076421f84f20dbc010821f1396268425f836d070e0c441a289af04c2055c11586a70d521a24358879b1f7608e402989e884730dbc13c8387061e03442188d0906ae161411c879e86af09e43b085df02e23f12115cfbb0159087e13c836f070e0c441a2821f0453014c1148bd1153d08a602986951d5a3ee404780ad149d087e07683410956089c7598efd056e3ee4047821f0d461e1431b85450261089e34a8ead1f76087e0568d03143209847e140ed80422a0c51a8bd1012f0db434a8ead01d9016e09d805a81270bd43068ba90976191a02dc05b160e281c535836900422ccc5fe80970d45016e02d80931ce1080e1158307044d024e02d848b1dd219241b58a6917fa1a8c34587391741016e010805b049209fc0498b33160e281c55f833902ae05e435a86bd1d5a3aac744846d027629ac6bd8c928127016c13f813b0492008404989cb1382200c3ff89af198226841b48107037e055c19d8bfd0d461a9c35b86650d8e07ac0f68295052616b4111806500c2154c2a4858d02ea3d020efc5450821024e12484f70682024c0ef836b0682092410181d083bf14f45e8409389ee0d046318a7903be1a6c34c815700ce1aec36781eb061219cc31982c080b700141b7802100b6314c0498b33160e281c55f833902ae06fc0bc86b502760e1c5358d7b061e0da463c40938276008404989cb0676016c00289c113420da466089af037e00844e5815718a60dbc1c3830f18f21ad40f6854518a627041b489af037e31e43418d5517fa10c435385dd0d8e08a2049c13b00b600141b78387061e314c27b809318a60dac1a0835704071a5434d8ead0d763e9c0bcc1571765024e27b886710d229e40ef81570a8a2fa422485dd0bc20bcc2c885351781016e002836f1db900160598093000a3812003c6cd057900160028021068a0e1410f8005070a0d1401080071396274c4d782fb005b09840ab8dff1a5e3d7c6274007800a0e141a2809306220c34003805b151609840ab802d015615142ab8b43026316640bc405b827600141c2830d0622024c1a2800704060d1402d813106af2f440e8413185220bec19686950d323ab4367813102ae02ac31982bc826304c450c4203800a0c341888093068a0e140038f8702760d141308385143209841a281310d461a2c0e8c739156104c61b28311061a03b2003c02101662a0c130806717a21a5475680071b3e160c0e88dff0006149469c81ab03223964716851f1811001e0108a8304c22c2c003813b146a0d94076c5991f1e090a049c005065a00840768d2d09a2024c5998b07140e2d3c5bb836307021bac04bc68b0e722e8a049c0ed1b96001401080ed09a234b419685ed01262cec60283810dd61a2c39c8b488127001419680ed0166050c186802106ae025c2f6820301660a2c01084d11dc605cc049868d0da604c2049c64d012504c6268856a81273b8c0b9836b052202cc145802109a234b432080931b8604c472582bf8d2a1ce45b44097804234b47b084d1012e190471681731dc503b60028021068a0e14076821f96662d3c17d861081db00141a28c53070a008407689cb1382274c4d7836305f606fc63b854081db04ec002834518a6123c082838509ee03b4629805b18a60afc30a8363043d0afe62980210b260afc3208e2c8e730ce425280f30231184659981e1157e30dc0ab8d9f0b0637fa2d4c36517a900162d480b30286205400245a9800a0dc42c78387049209c42d48bad157e30dc50387e300422ccc0ab86110d351c7e7ce80d28b5300141b8838704e209242c7802d00b6122a055c0671c722f4202dce6902ae39c473485a900ce2f443198e38800f001c016c0211616274c5a68a8b0156153c0ab8e50800f008417d8206800b00840038d2d09a200145998b07140e2d3c5bb829106c60ccc1c086e90daa3a7430b8ba8800b008400384d11a5a001458589d31676))) (q (q (ReplayFast.packedGroup 6 0xdb4534804d068a2ff46858b048293281419c804d068a00143808b9d0cea1a547568271160a0dac5fe82ac809b0084026837d0ad20134197836106fa3e1c3288663157a055c17f83810dd61a2c35b86cd02922aac7a685f30a8a0af41848236829319447ba40ed9a5e3d7c31c404d809a0084076813f0ad103b60268f87004202cc076813f051a2a543318157155634bc0a484d11bfd052609b8a491e9a151455586010c0a0d542588a9502920dd46ff8c7706da312c19b889b113e07bc35a8dd51d5a3f0415480ad1ec6023c7da4149952a2b840df85ad191d03b6026813f16e901662f98f9a809b0a247c3802105aa01342b4805900422c2c4e58a83165620c434a8ead0276008451a85a9165d0166010864916660d2454184f71396019c59588310d361aec0f7868900b2069c069844116410166010864916662a0c1a484f713960cf40338b2b10621a6c35d81f1037a07bc3368689004e18ac43e8881016616940448b2707d210ec0d581910b82366432182eb1b5d013614482d50c92008402682df00b227842688a951676055c1488b69067203cc368883080b33e1c1b8834901da26bc5458ab1020a0ce414882fb06ce03cc39c81490d2a1a6c34c85f30db61a2433686cf0c7218ec0de82bb0a8a11ec23f84ad1b9a2aa42f6843b011e034c0d580590b0a1702076c3491f0e00840598157066e03b44e9829105f608b478784ad0c7617cc15e86cb1d5a04ec4d085a913fd08b617d8291069214f419b815706e216440f78f5f0d721b3c15e85f308163632076c33702ae0d241b88f87004202cc03385910a8a07bc35c86bd0d9e3aac08d8f29092e0a4417d863b0be60af2026c28905aa1494758862b1f0e008405983490d6601344d7884d10922ac419c80f30e721a6c34c86890cda1b3c2d28dcd01122aa421d80d301da069c0cd81b30b5615147af8027045916ae1a4862b1ede18e424185f31a5e0b042d58d8881db03cc6c1404d9f0e04ec0ab804d01da201440086730b4a3c3a339c3490a7a009c40088050d6618ac1ba8f87004202cc2c881ef1ebe1af435b866f0ed6169404489f307d210ec0cd81b3045b17046c48643045a0bac6ca45a5869219ca076c1571f0e04ec1a486b30c560dd401080b300ce16442a2802703de3b2435a86bd1d5a3aac4188ce30f1a23240764591869218ac31f8f6f0c7202242418d2f0c0a18047648d910b4a15446c988bf1f8101361a486b306ea013440288011342164478786738ce616f42d7c17f05e916461a4853d100220143598375004202cc2c881ef1ebe1ad46c68ead011203b605686730b7a023c076817f0b3a091a026c62b004202cc03385910a8a3d7c0138d8d1d92022402681c90ae616f41d884db0b5e3f0470c45918c7e18e40448d2f1b19149616a864905bf00145bb42d59f0e00845028b3116ea2af40ab8005157a019c0108b3106720d245d08f0701e61a6c34c86bb0d9e07bc0f5854506121f82156c13b14d10a2605982871f0e008463c8649051215a45658a8313962ccc1a486b30b120dac27b82df16150a267c38c790c9202cc143859105123254359852505aa0bec54589d315a60ab451e42d586920e1c01082d50c7e12b47af863b1bfe17cc0ab8c7c85ab02cc6e6808905a91ace1a48f2e85133e1c059828718f219242c882890a4a04ec4f08a9515c22cec08283390b1206fc3594c7d935e2a2c5588c7b85220522144c3770c220a2454a461186920e1a2c8c021140e2afc58381bf06d616443084c79804228145988abd160a0ce40bc86bd1d563dd263bc05f024131d62d48ba698c70b840944c35865e0cc4541403d986a0d840108b31026e0cbc5828a69007a0e02382c3510e09087e3ca86c30c8e183410f4c5f837e0cdc3324bdd8ae22f7262ec33b0c6d315635186a70cca1b1c1478f210445144e1a9851298a714042bc41498672052439c4c5195c22dd45248b61013201a433a8ea70eb5313e00b8011016131261b18dd28d3b0a4434e4c3b95e60da452b4c378b0a080a60fc56f07fa18e2602c2711dcd2fce14882bc97d319345354bd588f6348a5d9c89f0ca2236a46ec9cb00d22c9a3f1cb3b0ca22d323adc25d0eb51f8631c879f8be60b023c6c3390e722fca3b8c4bb1fa11dbe2f0841f0bb11cde1a987008e3f0ddc01089e1162a2dd45b0833900d219d421d869b0d12337c06746dd9fb6237a270c4e11665102620488e2843f0c24147821e829303cc0a446d38ada04c2346c56d08b10f8e1f186dc8d0f0e4c1cb81c90edd15ce25685728b23019c08285908ce718742de464182aa0b0230ac5451edd17b60108a83135e0ce46e68aa90cea10ec75445738ae6181422c45bd895a18fc31d85630ae63cc2156c067037e0ab43518bfc8b5b0da439b451d8a3a13aa2c9c4ad0ada19da169c4ad0ada0f741694591844e019c19e81050566045a2b4cb150ca22cc2144c2890777281432889e085130a24570865116090a260598289181e06fc1b58591106215a2159c2b305520eea2c8c067020a0cdc34d868b0d761bac0f5859101e60acc41e8b688b23089c6ee456b96c219445ce4227866e089a2b4cb690ca23c1a2a0cf5318d215a229ec5450aa218fc4f9452586d60d9c56942df837e019c19e810503e20b7c35e846d1d563a2227bc5450aa218fc59342ad867a041434586b7055a) (ReplayFast.packedGroup 6 0x38bc0cd8e528857122421340bf8d1e10a205dc099192502de6d180bb016e02fc67e40c78912124421540c5818e03146794b81801a000c0414b2b8a5613aa573cd4b078235321d6ce67078639aa16ece79078639f201ac0350759073e27581cf05b927f66a08d3b078234f2483c33d0231240e18b830d059123760c681a31a611e560a687948b3b16747de48d78912124421248cf86822a623f1c439087e279a3f0c7c108661ef22cecfcd035a06c465041af835e16723d9c33302351e560a8820a8b83126c24c8b5c8a83150413585c08f1b127424c88ce8ee314042c0476b89f210423aec545004d1d6e3ad89a904b2269a3adc265049e26e23a2c52b0abd1c7e24d849912e51c0676183ab0a060b3237fcd3f033638c2368c49d09322db2167c49f093612644f74035806a0b3a2b0c33d04be22b21f5c47b0ac106be1f586d1033206bc69546d187d634cc0ca8d508d4312b4206429b85361a82269c4d30dfd1b2e2b3856d075d1a86191829d1f9119ce257840c8cdb01a44c8461589ae13942c04421899e10822f6c49d093e126c4fb45c19206097c2a045af88722d422d6c49d093e12644fe45ab8d161d8a27fc4ff075516963508128855b01ac033899a83570ab42d585a5032606ac68345ab855a06cc0ce8d068b4b34840cf8df6855b1694156818f034e341a2d2ce151bf6066c69242cf869600cc167459d9fa616462c88d41033a34e22c8c19f033639622bac04b0ab515a621f8b808acb15c42248fae8ac311fc2124541941e0984483453d887e10e4573452586c63a7227bc4b508cd124e39c8f250b5111ce03685511c721d8a220ce190c86386a21dc4bf0f221b043238f430449102e03685510a8108a608280f304521ce21f4c24b07d103de09f814101ed0fa60df82248637055c1318dd486071d247af82eb8b06104216fc4830c2a009a0afc17f0b3a09020aec44b0eb103de002894711fa04ec48880f705f6255c0af800513161f3c3e5894704920574138892702ae0c0c4bf87390d361aec2d289770aa201b40f7415d84920dbc25f836d06720414002898b0f921f3414389390b122614324898d0e6e25fc4bb80f3094a1ce422986950d320c6c75687910e5607140e380ad0252191c04e80fb0c26183c230845f0bfa3df207bc005128e262c0ae82eb12ae0a4407b837105bd03de0028957131603dc49c42eb82ba00140afc36f070e0d24175415d800a23f44a3815d12ae0a440af8271124e055c19c897f043f03cc368873882bf00144ab8939128e0a444c580f78b1203dc4c2415d800a23f44c5894702ba09c449381570c9226341a480ed12fe03cc6eb415d86de0924002891111fa262c49c8589127212fc1b68339020a1f243e6898512fe03cc39c86950d321a2c18d8ead0f221b3c10f81c5038e02b409486470576027407d86130c1e057c0ae8f408777162425f810705220d9c1288c5f037e1e5435183ba85bf0e1c1a482de87771b0c3238c6304490c6e1b586950d16087c36d4303800a0bae4c582df8c92263216ac29118bd0a8e62782a309d50ace79e816d0a0218e2113ce2d044e37fa156ce3f03223542151c561003202c2144c2a3065508de2ba86050c71089e0c88d38840f365c67c819f1b49080e148814986ca1d7207bc3670c2e1dc47848e9c816b0ce42528d74809b041408389a0808b3d2c0f7403d820a089c159811c800f2f042d7400580420014598804d0ad2081c5998737027604fc0108a35164e0d1446e800718722b2a003c36d17fa02640224005809a00141be826b06c20cbc32886631766235c17f8ba107021ba43758ead0d161ce41dd84b115563d3428986050aca13ac00381cb026e29a4056808f0b3a03dc121837518ea1f8a003c2ff0079001602680b30292001444f889b08e6198c39b835316c22da405a84b115563d3428986050a8a15942758007039604dc524836d01ee048402f8745011e1674121837508a207d207bcf4d09620d4c60b40078be62d8421d847315c20dac09b8a49097e16b45fe809901ee0c0c18486a30f6606440cd8006816b013439b80b31c0a02d20b2c3670ee102d65b0843b13c201a423983390cea1a6c34480cf011e1a540598ae118a20a2c1b5871f09262cea002c13f0009016604c87b2800b013400280b5068a1c0413686b302760e1c1ac837102ca080c19c878d046e1a5434d86990d8219b436780591bb902d602680b50009016617d81a7033606cc02c8ad282cb09b44e089d30636268205ac3450e0209c409d820304da02d40d3819b03660594101805304da0ce43c682370d2a1a6c34c86c10cda1b3c02c8ae8840709b4144878d05aa1a5434d8ead0d12034c21d8c3b15e62ff452b4165938226841b580f680b316241b5822504060c2405e82c100b2170205ac271068a04ec380826d055a02d411b89f302ca27044fc89a113fe325c16f843b09420dac2298107097e03dc35386ab08f2067c33683ed0b810b7e4f989c11982325c022c0450eb502d638082df1b06030c05a82d51bbe36e40b2841f1bc50b7e0ff82051bae18e40d586271bc10b563c680690d2a30ec5798dc114ad0ab66898289046f1e340798236851309b44f989c11342330421d836b1fad08de34a8af91b8a2972116c36b17f905265ba813f009a0d145028339000a1c045ce86750d2a3ab40a4813b14d2)) (q (ReplayFast.packedGroup 6 0xecc24884891822035e01881ff01ae109a168c5a107e600fc01483b3005a124424483b9008e0b446708c6f09e6104e264802a85a300fc01682d0877300fc2d083b907e600a4663802d00a20b446448219185a115c63742d18a1e13c416843b9808602e426240db8c5e18ac629403f8052331c1d9862f0c56036c65d84fb077200fc65f43b981b632ec0148cb7076618bc2488489077216842d385bb198631fc28c859f046a109a1dcc3b907e70ecc01488d687730ee42a280db197613ec0148cb7198e18bc193862d062a053428c84eb001605ac2098c07041e0fcc2e588c28827036c65d84fb08ae319420b8c7f032e2f3a1dcc029074f0ecc248842a84030fcc05c844480a318bc315850104021602024c0431bb1011e22b8426805700ac681403f8af2170c46b402980520e9c277850f009200b42ce8d0100a216cc29887530bd600fc0238bbc807f0e9c016803f1bb10e9e0148049197600b465085f3062a0c8c165877d187900a60148049074e339c3118ce8874f0e9c01483b90c4632b21dcc1b30c462faa1d3ccab03662f9a17bccc50a1e1c1c3ab853080530bdc01480490b3a17343218ce485ef00a402482f7036616742e6841485ef190c65485cd0b39036e64c81b3179d00a632180490052339406d8c89028e342c5ed40db809232ec06d8ce1005a18bc316862b0b720bdc63788b3171e3bfc319850519cd0bde0248219832e2f6a06dc02d0c5e18ac1d185010af230441f2802b0432036c1d24219805a32842638c4281b700b437a85eb05ee310a014c6430a2a00b4317862b0052330c27880db19da0e8c2808d010af2306464883e5005616fc75c83a481b713c428a802d0b6614c43a985eb05ee311a014c515005a107c20987030e0e3b543ab802901b616fc29884ed0771036e20f84130e0e1d5c28a802d01b60864298819f0b66039a014c02d0c5e18ac1d185011a0215e41d383e50b7e2ffc0148c7e882700b46ec803f00862ed21dccc31197e010c27883b8874f00b43158b8f0c962e2a10cc02d0c5e18ac06d821918fe30940218dd90e061c1c76a87570a6216cc64683a30a0215e45ff83e5005108660168d01028e308463980430b660ee20a3c62f04661da2073cbdf1a022f1a06dc4f109da2f2a028cca503662f7a024c05101b60124073851f1906147c0cb81ad18c1039e27d802d0c5e18b418a831d0c56053427588b7070e193444540498baa012422840db81b6039a028c0510b9e34045e384fb005a0c9c18e862b00b618f45f18bc3047e0864575864915d901460288bde81cf12241d984fb00b636ea028cbcf09e6189c028862517d501465f38bcf005a17945dc8be7005e116c37d876700a217fa016c1470a0e13ec0168ec30c4a31041d3841300b6039c20ac64317c5039e0168ec3074e141c0a3841309f6016c31280e71881104e20983c7078632da209cbd7077e2f3a1d3c02d1d86051c28384fb0c4a31045e98cb1079a332402d82d98c86334a073c3c30c86330a02dc519074d012666384910902340466f8414805b141c0a384f909f618943138c410c5e1244316831509020c8c0a682cb005a016c0058413082a13ac31e8ce30a12146456882d90d5a2ee45de8be701ce0122663c4910902103c1d1840c8d5b0f0c0cb8c7e8827124424084130e92103c2e7841488270c9c2488315090215c420985d5041d141e283814709f233aa283c14709f2331c5e983c1179d051e35681470a3a05346848cbb0a0e2cac685cd0b18dd344e5958d0f98de065c6444d0b83363282684c1470366067c64c814d0a0e2cac6304bcb997e340463f46ad829a051c5e7850716562f0c28e84cd17b5051e0a68147165634241e78bc3099b06745e542e1978605ee0cc8bc6828f34241e583cf17ae00de282850109e20e2c18e83230836342c01b804f177a2f0c5ef8be7176a144420c8be30a7208840a38beb05de33ca0a3c1470bca0b8426686ad02f5342e26783bc9a1314746838bda8a3b053427d851c9a0f3284347819b18dd33ce3168cf2965718bc3168395165500a60158028808f011c6ec451d8c5e18b41ca851c9a0b00c40ff80d781ae3c2a680c5d31a01340e1fa83a49a0318bc31582011fa933f620c8be299e7149c30f4cc787920f3c65842d9862a0c741c3832305de0b6464d4c4197d633541e18cc695a32f0c63383c318c90b66193831d047e32046338c4119a60b6410c837f15a133ae6668cbb07862f6a662c4f109de3312671c4fb040205a266fc1ff1819333e12f838099970c341878cc18d1e0bba65ecd31031e353a4b7ccbd12de10cc4bc4cbd887e10e45bf4caf995e349c6a9818f1a6932be65781a7033637f2657ce17032239024b5c1ad034e382221ec43d088625aa64bc3451a01325607180df0821324e39984c2991f0d2431c4c878a423c940944c7d86923bea63cc49f093223e263bc65311e5318e2b18e268097012c7794bf786da04b21d6c3ad079e0f247314679830a060c26786789253059c0b48003099e0622467c333119d08de1a982368d930d945fb4325864a009c2a28313041d197e364865e8c330cdc494404980921862456c33d115931461b38ad08e8b0e540a7874498970cf408d4c3b85320b2c60bc30d05e5233e19e88ce95131d8c5444bfd9a7e06447184133826638ec0cb8d4a826706b40994bb39a76) (ReplayFast.packedGroup 6 0x213407b832710d206fc0d888e3069206644408339020a31f41c388bf06b20dbc3b1869d111106c61938869007e0b8429086951d5a06c418682b487131a5475681b1870e0dcc412822d03610b861c4827d04fe0b821c4c631064e066427184dd09aa004c00584e7109a05bc1c480670f9e0a0c0c38c230af6153c6574389864e21a40df8249095606644408339007e04741bfc69b0d76055c0f5432786e20c9c15ac1410332220419c8111007e135400587cf070e0d241a288e3109a05bc0e484ab0a42019c34f878f1b0636046bf82b503ca18da193c27704f20b8218ec56f175d0666152819885ef0d5409042ef895a3d1a01fc03f05de0e541c9813d0272201441288d311622324079888105ee0c7444480ff1bda345c1e18dee863b0a647cb840885ef227c2048607069e0b2c14c8c1c812b2b9c1e483cf1ce900fe177889f005e0bfc177889f0f9e00bc17b8137104a0d7c083831d109a099401084d5001605bc19787a107120e4c1c086e90dd63ab435b86cd0f0a234c46484bd01e203d4229812b012a0244334832711c60d54258812100be0dfc22d803e86ff055c30c4327894617ec31b8b1b0e1e15241ed431d805e0bbc44f88b105ee1c1445f88c9073a0bfc45887cf0726014c6a542f7805e201407988c885df23240a0813f099600ba170c0050f9d0b66315810909623af2168c25510e108c614c836f05dd08663fa88af00da20ea100c4430f8107fe00281b182821f3a0ccc141005d05ee32787d4828f0e5c1c98f768267209c04c886a81cf039c461855710a1039e2a6854f1085036e32588aa81af192c3ed40a391220e7444a405b8c9e194c452405789c6137426a84e700a2308c32488e280a3193c32588e680930f3c62c40478686163a01fc2b70572384201bc395072e13040518426805f1f3c0108880805b04cc5d9402b899e13642be4029875a27f2012c4f9005610c401480250296013c01b80290a3a1672012c02f005214740128d0f033e06c462d4025807e00a428e802f005600b40238cbb004a13cc1f783a50df21c8c58e80290a3a00bc0158431198e02f40618c2d1a0a3042023c02f033e06cc630403f80521474017802b0862331c0a6803f19c214040288d12807f00bc0158431198e00fc0d98051194900fe01f80290a3a00bc0a68c89191a067c2808b2b18b500fe014851d072a00bc0158431198e18b40a681b1032e338463780db007e14ac03a40298052011c66680e7005d011e0178029196200940158431198e00b40a684fb008e334427983ef074a1be43af805703ae016c0248cd280b7169c2ac4057805200bc27d862f0c5a053479b800b09d6147c633819b19350126317862d0a3222bc27540478052147465884fb005610c4663802d0c5e18b40a683a30092302c66983f1115e13ac28d864319a900be0178029008d00be0148bd3005610c4663814d005e2f6c5ef850100a22cac17040378e9a08c4063402f806e0e54015802d0c5e18b40a68bdb17c62f3c29184eb0a0a2f9c02b87930eaa3b540178bb880af2f6c2888bc3009e1d342ce4037805600b45ed8bcf006e2f1c02b8bb108de1be4391805b176a13345e182310295016e2d3820080af00ac2c28431198e3414063403784921672015c029005600dc5ed80478a3a2f4a01bc02b008e00a401b8ccd09f600a4312805b05b2335201bc02b0a3a341a015c02b008e00dc0148cfd17a500de01b802901cd00de0158047083206cc654402b8a5e167402381470a16015c2d1803702f63b540d9805709da00b418a8323193200ac06b8c0282f7142c2d185390eca067c0d9817b18c100de02b84ed005a00dc3aa8530806f2f3c02b84ed005a3b540158bb1006e105a0bdcf2b0295051e0148bd301cf06cc64d40d783fe19f42c140578052015c6688bd301ae333468081b11901035e6808c810b9e2f4c0cb863d18cd015e0a6851d00ae33842808d011656322410c8c6e80af106418e832300ae3404676864305da33046794057864e0c7402b80d718b6067c07340d783320ee202bcee10295011e0148cc90a3a015a01fc62f0c561dc2014c029007e011c02bccd9193a06cc5eb404780520ecc46b803f005213ec1d9802d0c5e18b418a831d029a146427580470b96321464e838706fe222a023c62f0a321244244859f084e115c11a8c6b190a065464e403f807e00a466383b3005a18bc248862d091205341f9804709f61464275804901ae167c2138457046a051c02b8c8c828f0fbc2db88c281af035c1f788ae81af172c64683a708ae015e639819717bd0126317862b0b8615e2023c03f008e0fbc1f8804919c20e8c608404980ae0fcc01f804707de0fc406b85a10052331c016805119c2305420b8d050a0a30c417b804881af00a466383b30922122406d8ce1182a035c215404787e600fc0148cc7005a011c06d817b19c2051c64485bb16fd051e06d8ce109e600b40a38c6f074e34142098c1082f7011c0148cc7005a2dfc1f9804700ae051c0148cc701b616d4639819f17bd015e014841507e5011e1f98029198e0b4402383a300a2304402b817b17dd10ae014841587661244244842702f7115c0bd8c5b077306c45e1417b833e05ea023c2d107e600a466383b3092212242f080470772015c20a8d0517f2067c5d844159842067c5da40578766124424480568773))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4017801d02f60454428880d096e019c040405799263a2200ec057069204ec0a0858f003900fe3a78193007e063c6cd401d89ba138c27384d50546004c00e800b0032084c0b58029072a3f2c31d86270355015e00584d502d600dc00e80130032015c05781c904f2175410981aa815f00dc2188141027600bc02b802909ba004c0c487610f1a12dc261873f1d5a192c05741c9806e0dbc797830f05e6015c01484e309aa11242c086250bb103be083836d1de9039e0528240806f05040148393006e0e5409f81c90bdd00de01780370282109a01bc02909ba13541ca839301ce00dc0778e931d1614dc1e283ef078635aa077c03709c613542c0834900520e5431383eb0c7500de27184d5003a004c005801901de15f4200828304f204fc06a808704260ec420a8219006d03be0738029072a0e4c7498e9b1d163a641e083ef03c610040778e6c83c7135400e80130016006413b821302d6078a1f7c8af1076002c00c80871e2a1ef2073c0290a8a039c2eb84150845039e2a2802907de17742a28029072a103c07343ef8a8a0fbc23280e687df15141f784658c4e323a1f7c00b09aa05ac1d88013003a006413c8213050600bc1f782d900a632f2211c83b115e1544459440f87d63dba200c0290bbd0fbe3e087db0aae1eb21e2c2830bb90ee61e283d11aad06961d888dd17f900a6014802e83330c541c34193834606340d28d3280a337dc6ff81971a4100fe71681931cb100de6ce81931b6500a6329803f0052103c01b819907de014400c800b010a0e4c44887f300d2028c6d84051833200dc028817982f2036a0ccc0510b3204fc3258037081e00a41ca8013003206643ed8349027602c43de873b0c76189c20a4199807e00dc00c800b010a192c028840f00520e54009813b01621cec1dc819910e22314408882d00d202646be43b9805201441ca8013003200dc09d80b10e76192c20784b7007e10047b785c3082a0ee2200c871118a215c200882c806f194c014840f007e0e5401b808f0e76050406d8f470146225409e83db90f20e4c3f980f31bc900de014840f007e00dc1c98dd10282028a01bc03f08460f6c01b8ead0e7e103c21ec4b7098500de0148037015a050440f40a38146222a207c03f081e109e3f08439087e22ba20ec3ef08722242207c653007e0504448843311150e5e1a18f2e8053014401480db0b8a0b1421880db1e9a0e5a1f9c4b708010e5e25b8653072d0fbe32987ba872f1fcc1f98878805301442e685c909ba004c0148349072e0e1c1b7818b035d0e5e2cc805085a309840ab8d8a80530144226805105b217342e4839507261664014864b05a21f6a01fc051089200fa11ac3450b1d00fe028803f01b608d416c864b072a23540a087db082a014c3128d611ada119468d42d98c9622da06dc65301b508d6028864b086200fc32988ab116e10fc21e42178fe620e43b1889081cf039c47388570aa22312057c82d098a1f6a040c80d067a127c10b405180a202bc040802f046a12240a0805a846b08d4017408189ba138c2cf8051015e020411d80a508dd08ee0408395072e0e4c39d840f00f611ba11ac13f00b5085e649811a822b193c01740af80ae138c26e80af005e11ec2cf805b09c613541b883491ede196c2be40af89ba138c2cf8051072e0e5421380a5046a08ec16c80af0c22050a028c3ef083a00bc26384c908a201441ca8393095a3af410b865d0cf60452264c02f0c9e22ca263c02f0c5601421f7c14100b600ba1edc3db0c560fba205c33d0815131646a8c7110e102061cb8393095e020420740af872a0e5c26080af084d124665a812a8913138c26a8397072607242078411095a15ea237c3970726015c25687370392103a100c2010faa10e4461413382661f52100c43704010a261a1838683ab075414443db892e0f6c0848ebc888b324c39c443d82821f6a215c0ff0ef110664b78437087910561ca8393082a35a41e084178792356220ac39507263a0c0248e9082f30d540bc4413898607fe38c8742828f051c0ff44098e8e130a1f9c49f09861d04345873911290fbe24e849b11890f6e24f849b0ff101661b4805887731ef441d88af1042100443043a78ada3d321d2c3530ade18e21c4c3531d010b861ae8380856b055c12f8dfe82f33bec7a6856f02f107fe39b8686828f113c01fc4ad028d00be17081ff003a004c0058019007e22040178f93069e2f144028efb109a23242528f1d0ec61cb41c4403f85c207fc01f83551e9a3bec2b7813d02f30d54258800b0032021c090403f82f2232446984530be600fc40282b505bb1ce4396846082f323241708aab100a0ce401f82b502321a2c37586990e5605e444f836107120bfc4028179113e0b741c0438985c207fc01f8397072622c4469845308be0e7445f856d089e1a8216ec249100a05e444f82e103fe138c26e84d50016139c00c87cf04b220f44348c2703961cdc1a9856f010a083a04ac09505ba3542170c2e108110c9e375883c85c305e409f880483ff07fc4028005027a1f3a15ac4a5119107fe46d81790ca2227a0d8cf250e7106662b78f6e82f307fc15a82490362238c19388690332220419c803f050609fc63e87cf109a22fc0bc806709523d5a15ac1b111c60d2419388690332220419c803f056a07fc2b78f6f092e0e2408c42b58332) (q (ReplayFast.packedGroup 6 0x197a0b5c37502d506e61ba81b8806b13fc01a400b8326002a14dc3210535078618081e088030cfc5f2439980d63dca1cac2a10be10c760e58bdc85ef093c1b9421186a608420d1c07b1f050636200840e80a3053c0a68051031a068c69542118ade1e52104c3530421047e1a9831c803705440a683530ade0842008c0b30c5600441a9801b1d92040c2448422822701a41b9401b8166006c1c18209027e0f1200dc01106a602cc0a8814d003615bc10880879e9a0f12008c0b30012005c0088083072a021c1c1803a810f02cc00480170022021c041811f1df6006e1d480b3042d004600884ad0166044c08182f7098218ac1ee8495003613a41cc42f781661234089c48904110046059862b09ca135c17b8011069210741c18ec909063dbc2be85d304f2313c089448d8482050a1d4c6530c9e2282008c01105ee02cc31582850482050c08583791d920d3c1a383a90ca622321d4c0b3051a10e40a78153029a1dcc0d583a90baa36aa008c2f704920024008801b002e00844248f1d10fa01ac2448241113620043b1869b0d760cdc0ab82ff03d60c1c456448982a2054c1a4805b8706016a237c3390ce90f6e1c182df1d910ea61d4887505fa21ca17bc03b07b60bdc258846e85ef00ec1ed82f708df0d1c0d243db84d6098441b4347868e0f6a213c1571b1908260a8814d0692082401d441d821618ac20e43738152026465a40a78282029a1a3c06700d220fa0f2c4530431077608286e90dd61b6c34581dd189507661268380833312b434640558c96229a01dc05500760c340a9814d058d030e325886681631924611405580760dcc02a8371102e204c40c836f1036053c0a6824b02e6055c6fa4055820e05040cc803b06e2004400b837301620dbc004813f0106076402a88350f6a030c3f541d98012005c04188330f621fa4061c24f0132351a02ac141020e00ec1ac829100aa1a8c11687a901861f0a02ac03b06b2317c02a419980760dc400b836f06b200240a6882f10b2216c3d78337052204fc43187e5010620c403380f30d2a35fc0ec8d8081870a440838337037e317c36d86a30d2a08b439c81410f45015601d837106e620cc409882f108a1f7c39c86951d5a08b40a087a88077066400481510022054c00b805506920e5419580270076151431f808a80ab015406181e510a6192c42441e5868e002400b81e703ca050404141e7829e05340f481e708dd07960a7814d034a079402881951b1106960a7814d0349030e0a88153065605042134055804e3b2402a8343018605340a7803f09ca135c0a88caf0af6170c11f81410f521ebc0ab824b08df347c028819b1be9030e0a087b080ab009c764805509ca135c237857b0c2a11241a38009002e02cc041814f029a030c0d2cd8b1b2e063c6cf40c3829e05340d280c308eb34e468f818f1a5111be0a7814d1c1238d40c78e5a884f002400880170212020c01d442382a2054c1a287950eba0caa20ec37306923b22053c345001205440a6801704fe029c3ca44018c9a100220ac80f0c922022207c8a70c922282200c65111c90fbe04c821287bf185c0a443db8fbe01ac3fb43c58012005c041873707bd0ea617d82ff110904963328124863b09d418e4395821218ac1aa8ec880ab09840a7815104d609541368837105e213c1b8805484070be410140c588fe150a060c2f918f502de6d180b7018a34340608d7c8727090c0bc823c864700844b64085801a000c042431589461c3216ec3f908ea117a16dc1d318c50b662258692848312c417b423b969a04fc3298b3c815312e405d407380ce3ad47c0401d88a6130c70f84608033072c00e8273047a3b1c00c820880bb072c03980a900b9086625280f305b9085e00287ca84270324753811a840310444d583b083c7114c25a8468839f0c8c3158315004a0b1c30541cd89721694261400b8016073a003c00b000d072600585bc8373002c7e341a1801635220c9c00b1775062e005848c8313002c322417b801621920bcc00b0bc505b600585b080eb002c03a416b80162f320a3c00b0f4d04ce0058bc0822b002c7c5410f80163e1206dc00b0abd01c6005807081af002c275401f8016007a051cf1905e6060a02dc62b05be0caa017c00b06ea072c14c877b1916043c19282db003e15d40dc402982ae07ba00cc00b0a02178a009c00b075200ea005c02f0ca600bc009888b022a1fcc014800b0726006406d80d700b62244051843302662f1441c808b00da11346d841338026222c08a80d7112210cc44a80a300b600a422683da822b04f4014c013005200bc0bc805a805300a401780d78026016c0a380da8053004c3f98895094a00bc02d80db083a12dc26187410d161ce410b8bc510f100760e582730485004e0a0813b003a004c1388028802700bc00980d70c9e21aa06bc4dd09c6139c26a82a3005e004c00e80d7086208ec10040d7802604fc0178115104e0da425b813302563ab439f880d015f127c261408186de33ba009c01318fa00742b7813f04fe0d1426a800b02822f140b681cc802700bc00e827f068a137426a801300160504797802901ae0e1c0c5831705b206bc21f8627059605b464b85cf034900a600e83451e5e00a426e83710396304a01bc0371c12385c0d68d26806f00dc6a981a31cb500de4b581a11a85007609f8141006e) (ReplayFast.packedGroup 6 0xe4407984628313063443f4121820e0e441c781a0822b048408a8189027e225a0c4c653031204820c6c02102821f320c4c13f113a04dc41184bf020e0e2c1c8838f118e19344708651155623642f983a706460622090c7fd022b048410487f1022a04ec3ee4115824208243f8818d100612d408381e7034a045407f860d0d461fb41b782f3061e193c0a08f2f10161e9413c8c710fcd0826090865310050636090880309321fea090c18d027a084410b87cd064622f409081371046041c104412189620e2c1c78715024230fc1ff4217831a085c09f8653111d085e0c6813d042e12d4108843909360e2c1c7828b0481085e329813f0f710846108813f042e0d1c25a83790cae223c21c8391071e04dc261881d0e7e041c387421784221f3409b80211046041c25e82168243017c035812106a2212a108c7d911c204dc466821110550de624e84a711790c8e19188c7094222f2191c499093622e210bc8c7064621fa0c6c13d042e06321a3c6570f7106361a3818d06f204fc09b865710390de609b882a831b0d1c0c688cd0fb208460838499096a0e441c7870d0e82130c21f88b4831b041c25a849d031a069407f860d0422195c09f8893064621da108c107071e0e4424e84790d5604fc32b87b9110e02a4108434791c204fc326889c86470e2c1c8838f094617ec0c44217874e085c55585f3074e0e2c1c884b5027e0c8c24c845d0e521d0432987b91146110c26143239126196432b88cb074e2332151c1ff07f10a7e32587d88517017c20983f8842f00143e642119e76217a104c391071e12ec38741a587220e340d241e7897606361c8838d031907262ee81b98c0201420d2c1150ce1068625f870e83271a2c619418d822a1cc4234400984e600220c4cdf30e2105ee14c8f05007633ba0b5c96904aa2b920a9c021131904961b081bf06620492008c1cb061e0a7c105810d006200420a8c569173d053e03480bb0132097465a414d85323e520a3c1cb04ea0ff2099c36302e609541114115871e0e44386410f9206156a071c65314e503762b785dc81b70c8c59040d7862e3b2a00cc64f0c922e32004c009003100be004802e8017002400540078012001a058c0090391029e00481b8811700240d040878012064a041c009031101d6004817a80b7002403a4055801205aa028c009028d00ee0048132806f002408a401f8012043a00dc00901b5005e00480d68023007c004c055001202c409f814107890026151801b00aa084401d808300360154108803b0022021c028801b027a00240d2815300aa3e5c0a6801b00aa084401d81e7006e15b4071805a8013002400d84d700aa3bb41088017011612b42b6844f1bcd014602a801b0422029c12f801b00aa084401d81531f2e21d40ab80dd032a014206ec14f029a34740d68050814f006c01d8083906e194c424405580aa006c01d813f014e020a061c1dd070102c600d8151029a1dd401d401b8036139426b80c3016203742bd827d03190376058862b01ba0a8c1c183851d9103763ae80c28163002406180b10d96037400d40c38036037c06182d9095a020c061801b01be0b6425680dc818702c426b8009075d02c6061801b016203761418054818703747a6801b01620a0c140827b04923254061832d069e038c44687ef106e016c42e88750ec606fc1bf40e386c2194c071418f85fe1582071c87d05fe063a061c0dd00360364058844d1dae2f542e5814f029a06aa058c0dd0036020c64a80b107060e141458f6e8163006c06f80c301c602c2061c151029a0822058cf4d042e2284446883700b6030c6da40838106139426f84d709d202c446f40dd8036038c00d80dd050209f4151c2171142193c44d42178752135c27284df09d2194461140dd8036037c00d80d901ba05340a784e508aa06aa0c7c801109222b445d410380da31b43b140dd89ca135c3ac84ad17aa171c2bd4079889601e47d640c39142226c21b888c80b720dc3f7806d1119006e00d805b04f2030a00dc01b042d016e02d821700b6006e00d808280b7016c13f80c38036015602a86dc80b70a1409f805a8107192c32788e480b7006c142838501860e0c06e84e509be002400b808300b610542cf81031d92063c42988e500ce162460c418f80b6031c06e41038036135c272805b0012005c04180dd09be13a408582a30206031e325800480b70a141c28383029e053402d82850012005c0418383070a0a2c06e818f0ba6171c063813b189d063e0a78677068e2fe420e818f18050a2e24084831d91030e061886c820721b4429880f1052019c04c8bec81bb006c3eb864b0f95016e06e8ec88037123402d862b0036040c244828b06f23b2202dc62b07b5006e246815102a6016c246862b02063b2400d8488891b00441c280878f6e194c3e5401b86f20a1400d856f010d122600887cb029e05340a184891e9a17440d544898022193c3e840558ca60152192c6e50bcd08f630d82a105e5058e25280f308c1043613a8ec680e3166c208401986ea072c11e817d0c560d4c00c8071021a058a00cc3530c560dd40e583251de2006221dc375063e0a841c94051849201420e7c62d039d01261e5804883470a040d14423897e2fda11dc23b13a910760128bf4800f133c0034229867a08a2207c36b087500f619e803c86430d8c2f443018de2))) (q (q (ReplayFast.packedGroup 6 0xd245e2838706320ff202bc09700660d2461c80e906ae025c39b838b05e212dc0e8805706e6031a02bc73700ae0d1c0a7807e871704ec0194357827e00ca1a3c64f173101fe3278b0080af10741a38ba680670d5c04b805700660e9c0a1403380ae0d5c04b856d095a19dc2248de70066042c260807f074e3c5c045845880af015c5cb838b08aa050a0a3c3530ade051c1d2445580ae27fc0748b6f08aa205457f44559dee1a2c3758021165e0d8434d868900d20cbc12c838105f22d2c3bf808f019e10d45c3438b80ae2dbc0748021165e0d5c04b813714c63da455b82650716015c5cb80e9156e01ac5b78265012e3d342a2802887170d7c19786b70dd60bfc1c0408d9f5208b202bc35700ae025c77d8313065a12b42b68459074e1cdc07484490cee379c02f8b8100663c5c04584c1011a1664214873d0bad023632989df148e2b7c24f811b1e4a02a2045c3dd011a022a02bc65301d2025c1ab8b5f0716277c25b84390422115402b8a9288ab10e45e28b130827324c237438b8ca60e2a0ffc49b073a130c0ff83fa8717025c258838901d22d7c549843900d604dc52384b90936104c1c5444b8c02021a1c5cf4d16ce15141fd839d16a90d5e0748113000909b6047877e846b017c1204211893e126c4f841138ca60e2a063cb0114022e640898a64812f03a406380970902084455d8ba90492093c5818371027e280c1348bab1f021a5475683568423025c24080e9018e08441a2858f04da2eaa108c2551605025e32580c704920844074823508960dc455b813f13fe09a45d3858f02760c445e8809714c5112e3258ab7049e2bfa11ac211018e03a41a282350c9627fc22a8aff0b1e112c5d3445584ba2e9c09d8a63045a00843518b2f0d1611bc23c8b9686e709541368b00846b04fc108c64d08a9031e0638235157603a45d48481042212345018f810d2a3ab41b9837104f20d5e09d835714cd0dce55d8a031f021a547568b0301520dca108c0c704222ea2246c13f09010dce09d8a66846b08d424083450b1e0dca244c33902350dce11a848104fe0d140638ba901d22c0c09d8a67027e0e1c501831902262e6c2b8820f1712017c21f8372822710e40894481818e085c5d442d789360a7a11ac235068a30e40638ba901d208d409f8a03093e2eac2218b0305ae299c234c4b90dee02a211ac0c704690b5e063813b046b2ea45d5865916e508ae2f98462818f193407482d708aa031c3258235156e04fc4ff8bd10d2a3ab413c83710b1e0c4409d822b14c508d611a80c7818e03a21ffc6df07fd0f6e1ed83fe85e3193c50042d788d20bc422a80e90c962bfc09d8a6308f22adc09f82d713fd11e61a2857104fe04fc1c389ff0632064e1078193045905ee1a5810b05320ddc66d817a85e3192c17841fd9e4a3e020fbc1f703fa0caa234c455027604fc074864b15fe2e5c4ff8a63085b371c21644558c962dba225c655000910762218f78822b18b47784001822a000220ac1150cd1100608a871287ff045439a43f7822a1d2a1edc1150ccd0f1608a86608327064c351418d868a06321d7c4a30bf631721d4c06b037e093c0f84391849e06fc200438f8c061824043438d8736117218ec27506390e2e3278b70870b0a44292437984e23e421a3c44308722e62191c64f1571032e069821b01950b2613f8288853f10e426142178ca62dca108c64f175507463278a64834b285c1278a288023016c008410183a218da074c9850ca6258c09d821711f608444c489850ca6258c4be83490c9e261c0748925178a09fc2b783a5128a1acc1c385f306720694079895506321a64148820b0d9e1902074c90f06da085c47d8105130a194c4b182111312193c4c38c7d12ea0d2419e806d0ec61a5434d8ead0d76049c05680e90b1e24da074c11500821f1c0df809b0db60a3c074829f128a0a444aa81010d661a44124866102c207aa14fc349058a181c145c545059205540f94217930a194c09f89628423192c4c2407f8ade3adc2c983dd08921a84281807f1dd906962b78f4d11f61ce44be418d84fe3cba090c533003d04560d28121031a04541c8838f0c963e2410886a30d3e050414f8f8110aa04ec602882b015221ba0d2c1a50d3e084608a8121093e04141c8838f096e11e20d2c18d022a04840d2864f119631f445c8763108e2f1443d846f02821f120d2c1150e720634090849f020a0e2c1c8838f096e193c3878715034a220c1628f470a8a12b446083f7087205043e941a5831a31f408a8121093e0e3c1c884b7020a1c3c3938f890e820e2c261845d0be60e940d2884102823a243df41a5824204543b1843902821eaa0c6c18d022a048424f8105096e192c4548897112608440d28617110d084608a8121093e0e3c1c881050e1e1c9c34a838b0e72117443b85f30299068615086fc831b194c090c1a10242227408a810507160e441c7864d0ca2238446c8211117a12a438786950e2a1c9c0c6887f058a2f142a2884b00da0ffa0c6c1150952085c42583a50be606344634217822a36dc46342118242227432888d90c9a23840d08115020a0e441c784ad0ada231c7a38459094a21fc2f9870f0421068625d88d08313017c2c94121918e045425281210d2a1ce40c4412182420682108c7270319082600f85dc83cf0c441f041a18276208a0c6c1150716) (ReplayFast.packedGroup 6 0x6f62268780829326bc4fc89cb02ae097c17f8dff0e9234bc6ee8e5308b6397a093c361031d040e07c8103037a2b4c0938acb058a151457f8af915d2185c1ce844d05fa1c0473d8e770c4a39e41e883d6824f2b4c17c829115fe185c0a48126837b06f40a68aca837b0d8453c813d031e2702081c103037a07045458a83156e2ac454f8701073a0bf45458139143203fc6f641c1820606f40e28333020a0d7412681bf00da070416285450cbe33c20e0c1c5049a04441ae81c0838b071409e89cb02e627fc4fc89e90e02185c1ce82fd1cf63dc471d41bd820606f412bca8b05f204e450c863d156d06f6152810306ba09340de8139027a013412b4159820e056212bc13d02b1071609e89d2820703e40e2825702060534541410382060534110c1391469040e0df824d06660d743b188ad020618b434a85451d5a103c05685850c860884047844d08522f540d385d7029611643108d3684af095c131c35d1562094c2a3425786ba093430a41c5838a04f40e3c139134107160e2813d029a272a0e2c1c5027a26ba0e2c13d05fe27fc4fc84a108a612fc0df824d065e041c1ae83810dd21bac38786b702ae07b41f681ea8383272c0dec4d11159056609289d2824f04e451540f98ad600260048510804f03cc0e34009816604e409e83df16ea29244f0836d038a009c5b4800916762dbc050c0ff0bc500261398009005e023c3228b14804f08544f084a9097e0db444c862b152a196c2a88c4b04c60cf40138695055e11cc75681bd0382055c0ac812702562c54020834f0af6028459d867f01f20f120e2c13d07be278409c8a4916ea2b842c481c51676099c5b741c595c22da412b889916de07140e3c14d162907162298589095212fc1b6873901e61a5434c8ead0f22071c207872b024e191c0e280fb01fa183c309839f08bd0f7e09e813906c2161c3288a69140a18bc5d0865d169a0bf429f8b31174e0f7c32fc28f1f2d19761398009005e023c5988645836202b2317cabd0ac2063c17e8b31029a2d322c3c361027204f43288a69140a2c1419982531742151c598814d169a19143748ead18e9151e199862e8a7f2e842498ba682eb05d40bb83da87af352c27f8d52838f0f5c2c38547038e14fa32dca9500da278205ac0b50e5a058a049c53300b6024a32cc5330bb100a66348028830306fc0c0465784d6315a133c2670b5119161ae825318ad19062fd8218899b021c266432780520bfc35b83268c7b0a441ef462f8e720bfc6fc42038c2e080a30ac1bf0c290e461168fa9072118b60368dbf0ec518667a3847b08fe3d2230ac4a900da00f44564125849a0be414881248c1712a43d945ff92a2110c5a245f189ca24ca2f7c05f005117ae32985008bd3192c52d45e78c9627da0ecc33106ba07622f2c64f11fd178e30b87788b9f192c50445cd951a1d8c4ec45c98682155c0df82ae8b7f10e423445bd84961e722ddc36b18bd16e63258b7284cf1aa43cd816484b7096c13345b791f21d8c49145b5863e3f3a2d9c309057507860f08c5e829b181c0a6432994ee1d8c4df408384c600a2017c083065200ba2d8c35b06be28ea2d7c65312cd169e329864b153116961308028804b161401245a38c9624522cfc6530c9e2a5a2cec65312391606325894a8afb192c4ad457b86ea3c020fac599004b09ec05281f48023009400845798ca6193c52543738ca60dca2bac64b13c915a632789a28abf193c5044559837a3dea0fac44d03e91536052859903e914e61a4858e8a6f0d8c0b983e88a63192c480452f886e10e449d452b8c96193c58445238ec610cc649451f82ae06fc125806d03d50abe3b1806d1d69060619f85570ec601b434a869b03021b6c35d82ae81bb113406e444b886610e448f40dd874a08dc22580dc8a3b10cc21c89708a3710cc27142d586d60b5228ac06b0cd909a6134806900d6269a134c71b11d9007625a801c84b709a4059825a8a23135c331410d86a604320a3cbc5028d068630d81a0800f136400341dd867a0772180c3310601007624c801c80e70cf4039402f869600ba287c49b09322e52285c64b167d0e8624f849b13750e7e1d0839f07b514263278b3c8a0f2a244e845058c962b92281c64f162d14063278b6284d31404571826914e5140612e824f152d13ee539806b15b5096e137825b04ca29ea0b7c16f00620902008c1cb002113ce325897089e30e1c18c8c1e8657193c48942a1830a3a8428f85d882fb193c5ca401386ca0732008c17d0022004c1954011854205fc008419788f61a02049c093041d06560cb86ff035a065200cc0190c962e3a277c64f0c962e92276c64b145d13ae3258a5289d3192c57e44e78c962bb20cac1951a61127624e849b15ed1396221843915e9138e24f844489bf192c58c44dd8c962d9226bc6530c96193c5bc44d595c602a452544cd8bbe1774299805a8757253c2198950806b0eac28180348997110c21c89f48993127c24c89dc898f2d4c4ec8739161910961ee8449084913163258b6c892b192c5ad448d8c9e26020cbcd4f1c7a065c72b4481888610e45b144798c0e3ada20bcd690092105c741445586c20dac628441d8ba611421fec43f0b5d0e2e2218b28821b15bc08643738c9629321a3c64b0c9e29b2063c64b0c9e263a03fc6530c9625a202bc09700ae0e94019827f0ade)) (q (ReplayFast.packedGroup 6 0x161406583b3053610bc64f82cb039e0b1c04f812f02d6189c0fb83ad16b508fe5e2817b167e1124769817316b610fc0298d308383041411f891d00fe0cf40df82ef0c0e0b144af89610a8a01b44ae8433073a0fec38a871d0db61afc0e0423f847e0d3c77d82c50a8a095c1048a9084af0ff405787410d161c5c7c08a8f1c4a2a3211fc5a71f021a2c3a080af087e2d6a115c13b026e23cc2ba864f05de0b144f189db13ba2f144ec87010fc626a4044875b073a01ac6d0841d1b61086e20382cc8413093c0e44201887e130a0f9cf270af901ce0df854500e5076e03d85710ed6068a0ecc5f3071907260df807280e3113c03d857100e2068a04ec4bf06d206fc19b87630d2a3ab43c886db015a0a3c14a829305e61834323858d0b16086c04e41bd86be151a0dbc44f0605067e7af8d150bb105de3c381ae81f3329c0f6401581f200520afc3b11ebe0802073c29102e616a407f82e280f30cec2fd84a300f2114c7a24083810631a408d401580121444004801509c101e62fd8c2a802b04e40af8a49020e12fc1408a9504f62b840df836b02ae00245bb80e7089e16841f28249016600545b7817703b20ec40cf86350c66152422380790e42278401e806300be1b8c208839b16d203cc22983b4833f32bc693814b02b20f1c7104177866e09242a281ed1ec61aec155878b18562da200ac00904920a0413d815f1492041c25f8a9515c206fc1b5833702ae2ddc44c80e7089e16841f280b3002a07641d88e170c6615242a983e3052a111c39083f702ee16341f486c50d8e1abc3cc81b70a1a191a00ac00904920a0413d801502be2a540ab80e70b8e3d7c03a844082bf0bfc00482811d3e055c32681bd0b96039c227828100123a7c13d8b07033e07640af41bd81ce113c14080091d3e09ec583819f03b2175c3128440833f06fc78f82490a8a07b435b81c88313002428840e781ce002407b851081cf04e407341259aca35c41e08d5c81cf0a040738d150ba2175413d8283049200242708e9f02ae06241d88e17024a34841e68edf1c21039e13d82830502092400484e11d3e039c0c4c157066e0bfc5b08ae116ee29241b581bf0aae041c7b181ed05561aec76240e7889a0024140828304f6138474f815702be26ac7af81670f0e175c00180e70ea20254092415f9c2a34841d883d102b3057c5ab401589a213840ac83611e3e39bc3268a6b160e00545a74159952a0cdc0ac415f8c9a2e320acca9515c22c545248b3b06d600560df81070029049654f8b8d0aae2df2073c0e7024a06740d98d34824b39340cd8d6e81f30a0c07b40e79cfe354c0cf8e4081bb055c50c40259432055c51a400980120094013c28101b900960048025028203e2012c07b0aee12b416c40098012009c1a78efb0272009c0a6814101ce0d9c0128a57172602845cb4025804e05340a080e706ce00945248b6f01422da2073cb3b004a2d0a061c0a502bd015613d859901cd009e004814101862a5409283a700aa009a092c14101862a540128aa881870024061812500ef15b42568573089e164c6f380771dd904960a08b15004a2c9a061c139066e00240a080c3095a0e9c2b68055009a11642f9818908aa13440928b3b15c20a440df815707c504960a0845502b2097c0928ad301822be2092c04d024a151c5a44159934205644e04189818612b4004856d08b2180477d8311074e01542b9844f028207640ed8b691492278457084a506da06fc0ab824b037a062401e41db889e07640ab82ff037b021c1f0803b0881030e0a080c316d22d8409e89e11b6e03cc34c872b094205045ab839d08be114c5b740c3837a0cdc0a080250b622d0c5c982f9052204f44f984a5043e08a406141bd866e00240a0813d03b62da45b089e10cb636dc34d86bb02ae16f4570827b06ea07cc2a281bc83e70cdc2ac81f283b704f40a0802506c22e4c4f9825f0a8d07664d582ea82c31a8c1548c5e813b06fc19b82af0c5a02b42aa8161013a026c1ed41c98dd6076202ac27b095a15b4227857303921162013ca8314f2098c4d740098012009c0a08b74804f04e4004802702822a52013c02702820bbc07c40278012076c104814100122c540138b3b09a218f45b74027801203e42568055004e3d7c2c182d8804f2c5409e89e116d2009c18d405581f208ac18783750ae608f4789805504660b6a115c0070161088607f8fb70b5108260048141162a2b8409e8251037e27841dd85891676103c15f41db82822922004c65100122e742568f470ca22af459882ff027a28141b0833117421ce434586eb199d071e739879882df0a3c68c4149895a158c7528459073608aa093cf5d1e3500261be800882070d542588f5502dd009607c81030292009409386191505049e093827b0442181c1628f970ace0c5c18f829d003e01440ed823e824f049c13d87630d2a3ab4056808f038e13441628f970ace0c5c18f829d0725071e09381c586c21582093c13d0c32272a012c14904ae049c09e89af038e049c0a4810301f204f44e989ff0c2e03fc37986d70f2e00940b241c1851e0c241a7828b0c71052607c810304f604e41ba813d029a05240e08a83146a01b40e2860a838309ec09e814d029204e41ba81c114322ac439c81c58d2a3ab4056808f047a057e13d844d02be166410441c184f604f40a681270291) (ReplayFast.packedGroup 6 0x16640fa80a502620e2c16b848500ea0e5206fc13d04e6233c2d381ad054a00d409c8373096a07dc1b6853d0d2a1a6c75686bb0256023c06f844f01ca017c2de81550355037e0d6803501be147229ec13906e604f41398035035a169c46782a503ee127c625805f06da113c28e824b037e12d4072808f02561a8c35386b70d8e077c11182cd0c4e164228ec44f01b206ac27c87590822171c5ea41ab859a0e3c30186270852175c3a281aa83bf055427c81df03d906b61da803500e2169c26f813d04e6127c25a84530e7203cc34c868b0e561d0422f84c3036e055c1c683cd1a2100d609e827309ba14f428e87630b4e0a0422683b5071a00d4219839d1cca39dc0d68d588a3b1a2c3a0813d04e6127c25a851c8a7b04f413984df076a127c08284b508a61ce407986950d321a2c39587410a5f117c76c84c28a3b130c219838c8a2b114c32043e38e7e1d04756868b0b520f8a286c43316a5141e0ff8a408a0b17ec79f42d58c962b9416a8b3e89cb193c5b54495839611347bd83750929131624c8200843f0ce410f418f86be063a259c33d0c59125613d854c855f0d8c15741db889e076a0dbc071036d11e60fb8aca829f0a940a7447186a6307a225c9b308de2a1a21dc44b124210fc54d4437837e03ba20ec64f14a1101e19b80e911da23dc229815707f5058e238816287f706fc39f87410e1e1adc0f683ed0b790fa619b815707d10fde2d981ea85bb1c5c39482dc87d30bec5f942d388920b4a171c449095a15b477d84590bae15cc36983110c020b8a185c291061616a20c5c3750876062a15ac2ff0569030e11e80c284230844548873914fd08463b1821116ba03cc58743e38a0e2ce20a8c51d02a225ea1f0c1570b790f7e0ab89a687af3e4c0a1434f869e16b20fec1fd18e10d362d58950814f0d34084829906ea029c79c434f827e1b42090c34f0c0e18ec23e86390c5230a409043d5869e163a156c515055a284a1e8c3c308b90f162db89728777174c31c43b58ca613121d6c43f04550e7e19e8eb518950e363298494845708ac057438b8c12180c02882d684e7194c2ba4251869e300400f82c4814f3c8c0534197832e15fa108c33d093e04620e4c603071e0b5a0d2c64b147d053e1398251029e09cc0fb8073071a04fc0a08c7d01d2084425b81a501761a8c756868b0e7e07247c08201153907264d683f313e1069650b899f034a072412ec5450589053e139814f04a3050402b414f83ee01cc139825d04a2053c1cf8ab8829f04fc25c8437073e26b40a7838a873f0fcc1c5425183ee09cc1c6813f05de27c45cc8aa704a20b142a281c907150e360a0809687170504074425d868629940a0835701d2025c4cf825d00ae285c20581c91d2e29521b3c64b12550d6634a87630a610ca632789788637157c32a85ce85d7021c16b42e38a66172c2e882d99c4e005a16bc5dd0bbe14cc00d42c78c9e286a139c07302260b1c3298a4716be12e42dc834f0c0e2f147c986391526277c5b3854504e62d52163c65305de16e2157c1bf04963d6a14dc01b0bad098e21f8468847f17345a841f780e607dc50f84b90ca62b140a0892d04c608fc16b8ac6847f07dc3298ac5047e31f43258ace84c707dc3298ac5047e05044968ac900e6287c39f87411d5a1a2c2d48ac3031a04fc5378f81136908fe0fb864f159907de03981f7047e098c0a08bc5031a0b2402b83590c9628bc56b80a115f9098e157823f058e127c131814100ae0db4295864f12760a6c0e6814d01fe2b52163c52b0c9e3e4c4e1423f8c9608fa157c6310a550a2e29785f0847f0a2c157823f14fa050449e849f1d121a2c3a08141127a12e426182bf887e139a11fc2af027e050416282ef029a15141b682bf047e24d215fc4b9047e245c4998273126108fe24f84b90a7a073405787410d163e0411f80ff14e10abe09f89c51f2605344de89bf136e0aa61b680a08537139422182ef16110a2e5178a0b1f260b1417784b7132615145138a2500da07fc51142638c9e28b212dc36501fe073212bc0ff093207320fbc64b04ae096c5e281f684af01cc131825704b612e41a786070c760b14256854501c6194c56e89b915b609cc56c41f78ca607da139c06d03ff10cc0ff42639f26096e3298ae484af194c510423f86522bc20ecc6530a0901ce09c80730ca6076409d8ac483b304ec0ec864b15ca2f140fb41d9925e076456d8a7309f604dc4dc864b0ec62b9434d82c50e32151456e8ec115b1076609d81d884571ccc7c041f78c9e2b8a0ecc2ef0a0901ce09c80730ca608ac0ec80730ca607dc09d84df162612dc39b83a51ed213245888b0f0be6271c2298439015e1d04394845d073a2c320ecc0730ca60764115c13b127d07de09d850283b301cc3298137027629fc4e3824f1f020724082849f0d2a1a64345854509be1cac3a084b716222c4c22980af0e1e10c421c83d5161e12b435081d908b1073e21c838a8383192c59a416b8c962c92097c64b139d042e3258a8680e704e409d8653021608ac25b807309ae193c162847912ce2dac2a285eb090201a40ff8b5880e708ac12d84d70c9e167c162807312cd042e329822b093e0444082810b096e0dac260864b03820d2c0bd8bc500662cfc03f84c50c2e114c11f84dd096601a421c84c30e7e1d0c3c8872f0e1e1a240b284f707aa)))) (q (q (q (ReplayFast.packedGroup 6 0x12dc3298039028a0cdc12781bf04d20b4c4ed8439093601ac1f9899913ba0dfc4e886e1189211dc4ec839d054613121bfc77f011e1022169c03904d209cc32980270ada18fc0cc8313055a022c4cc42ad804e3872134c1bf028a093c19b849f1d12019c1bf408b895a022a05fc43f0719022e26082d3011500e61528039017e06c613f83cb063211c205fc13f007202fc0d883a1004e02241a48145054a03b4156843904d20f8c1ef89a705a2052467a43e3887211bc345874108790f8621c84b704550ab653a89bb15de019c0ab80f31afd084621c822a82930ec46c685d50366363a05fc03906920a9405f80e584fe13c205fc13f004e06c404482cf00720d2415280ed028a04ec10880e5055a052405f899705f636320a4c2550672122434d86890d76052421c80d307c2014c50843e1837e055c25942bf88de0afa072c145097206c407242bf9f020f8a108c0390276009c0d88089059e0d2415280ed028a1acc12484b701ca0ab4108899b132202fc4cf899d08720cdc5f8845307f6130a108c33909121a6c34586bb0e820a7c0a4c3e11425039616780e5029210e4215414981523ab439f89ef098a279a072c0a90d461a2c1f38148807304fc01c8027027613b40728057031a084417d863c81cb00e4203802701ca025a108c64b15ad039601c82bf028a06c424e8e890d161d0410084e6807304ec0d88145004e112c13f8057031a04fc07281a504aa05cc17d8e2d03063db4042803881cb02a4351868b0c96084423780e5168d112e09f8027028a06c4225824f090a025a225c083054a02a4351868b0c96112c55644858bda0cdc0df848502c20ab41bf8e88890b07f41f985e6857f192c53e41b1827e04ec63e8027012e31f40d882bf080f192c4e242bf98fa06c40a2849f09d20afc22241b198fa05142d681b102c231c4756873f040231f432589ec836331f42d68407096a192c0d88a1d075a294a0d8c1fd18e206c455a4407868a09fc1e585710632083c02f84890d2a1a2c7568741015208862758201896a080210ec21d044105160a281370a3e051409d802718f213dc08284f30e7203cc34a86990d161cac3a08653096e257c019816f88a614ba0a2c16f096e147c0a2840709e610ce7a68545004e090402f865312be07fc4ae44078586051609f851f004e12dc0a288e91216243428d8908828b147c01384b7028a24cc47689350a3624c20a2c02701d20da428f8027096e0514203843311f202844784433890a146c249894e880f23dc4a8849312e5051601384b70a3e05bc083871f031a1acc1248523028a23e44758407098610cc47a4145831a0dbc38f8145124610ec2224145820e06fc04e81450965148e013892111ee25cc19b81bf02ae079439c85f30d36323c35d8eda8a3f009c0b783a718fa06642f984f309ee14360f2803289ef009c63b44f3804e194c4b0445f804e194c4a6416f8a46147c0b74151804e192c0a8416f804e025c29e802700fe14c419c8c790a1a168c1b481070a3a145407984930e72114c2be86950d320dbc0c6872f0e5624ac22f84f3037e0efc36d816f09ed14f625b802718f214c426187410d161ce428e4523804e04ec03f451f804e04fc03f451d804e192c4c1450d804e192c49e44f3804e13ca11fc49f047d137e054809906d2049a264cea90911121649a80e512a5111625a84448617041c18544138872104a22ac44308722962215c2cf08d10f9e19c867503fa0f8e39c8aa487970d1413f838684430a441b28220872b09d476642e1865e0bfc13583808537112414d42c3804e050a158c32f05fe0b8210bc32f0585030e32789ea8107192c50e4077867201b42a88082804f0504013403580be07fa013c027006a044a013c653004e01dc0fa8375018501de01a85b8804f00d40138077042d009e3298035042e053c56f8b5f027a277c0138b1315260cdc3b1806d0d361aec1f042178c96085a0a4c73909122abc0368b90806b0504327803509ae0524158814d006a04e42bc86530717139415485088563194c58b4149827a00d415581390af2194c26b84e50926052428442ab8ca6278a11fc44516d9086632789cc8383193c0e04211934a03944eb4149893e041425a84e508a61ce40f280f30d2a1a6434585f30e1e1cac3a0845f098610c41f385eb095a15cc0a4863b007606ee1878c1681cb0bec0724035828200d20d6c1bf0965058632589a482530da4082812902c2321a0d5c64b13ad039e3258a3881cb0da407340bf82ae264201ac13d006a02fc0728653178a05347c681210356113430682cf0272015422a81ad16ba2ce42158a42835b12d421980df09860f8c50741ab847e2cdc34a8ead027216a452040e5889a04f401a80bf0ca627747c689db13b20e742198701029a274409c899901fe37c205fc653017d037e24f8522817f00d403b813d099200d405f8027096a084434a869b0d321a2c35886bb0e561d04261843100aa037c229810501ca10cc5878a8f15b60ce4079821902ae092c0df836b08be1b6c1e583cd055606ea072cb51151a2c3456c833d0a3d037e2868b5c817f04f42648035096a271c4ed89dd13b210cc1ce845309861d04394845f08ba0ae4158844d004e01541d889a9135626e465985ba814b194c26f40558b32015405280be806b194c01a81db035a00d422780df04f6) (ReplayFast.packedGroup 6 0x1adc363866b1896017c014857d01fe0abc29b81e3011e16147964029867a077c793401d803a04ec00080e6803b000400e8027006a042c02b8c05027e07dc09780a9093e3ab439f8028806b000401a813f025d00d600e80011f021a5475680a903ee09e42c783110b3237ac04780ac805308040b5401d8002009c2c040018c9e194c01a800109ae00a42cf8113096a007402087370902138c15584b10a263d34287823709861cfc09b82411d5a15e426a820503f602b41c58375011e0e4a014c64f006a0004014857900ee00747c0868b0e82194c25b80350002007402084c516b101de09b82aa8053193c014403f80760bd2014c0350002135c01483551e9a0a940eb810315560424013828d003a09840ab836d0ca600d400084d70c0213f425c81d70c5637fc17d8509007e1404240802b00d60fcc2488ae3011e062a01fc60109fa158c058803b1c1e190c705816d0a3200fa020c001006a194c272402982460004161401d800200d401385ae800304fc01a816300523014000864f13610006014808b006a04ec00e8349054a058c60280ed02de009c0ab8001099611441d8401d806a15a2000c08b069212b431d85f30c7e151401a802907ca058c1b88387049205bc327836d05e200d440381d108a612e4083803502ae0cdc24c80c3087e131400e81cd0e7e1d0411f80f501e2010438786b7012200040f681c30e1500a6045834902c60dc40b7803502760e1c6028249005201dc1638209057e1a2c3a08035097213143278aa080ef05bc602808b00520afc34c86cf0d361aec19c806700ee03cc0bec1570b4a07ac2a283090f3e323a03bc16f180a00a415f869b0d12127c01a817d073201dc5c2402981160d2401a84ad0c7617cc14f808b069218fc2a2816f00ce00a47c0416382de00d40b1813b03a2126411a84cb0c9e270c23489a2846b022c01a8163027605bc1a487370c7e15cc2b1864f1386268c05486a70d8e26c404c836b066e093c0df80ef051e0a4411d822306de00ec79041d1806a193c4fd416382de00d40138105093e04ec0b181d1046a03cc39c86950d321a2c3958741096e193c1458a1b05a62962145c7390d2a3ab424f80a9051629ec2228056846b00d425b823502fa11bc34a8ead0176193c52f417d806a05f20e8c03505aa115407181d085ab3e0434a8ead006a009c25c80a9051608aa0b1c08b069200d439b84ad0c7617cc0b1829f841207941914209806a193c559416381160d24256863b0be618fc2a2816f04123e0434c868b0e561d0411a829f02c6131214fc0350c9e2baa11ac0350c9e2bea0b7c13f006a009c11a813b0656041c25b85e518f203cc39c86950d321a2c3958741053e0ca40b780e885a705bc02b429f806a009c2f2808b004e08d41a484ad0c7617cc0f280e8846b00d4013848c811704fc01a831b027600d401380c7011630145608f810d161d041a384b909de024e2628018811700d41a384b9004e031c29580bb0d461a2c39c84ee8073166417140358126022c01c8147046a0a7c1d38f4d0a8a12dc3298a8f15222a3401a8240846b022c049829f074e3d342a282d3046a194c2e084b707fa130c3a086b70b490b4e1d384f3096e10ca14fc039012609a60138e0482bf00ec5e44093807214e4045c08b071a057c01c83b504d20424013807f054a04dc1b984b9098a1cfc3a18ead0d120a7c1a8809300ae090e2d481d88127072c2cc8375072a090c08a809302fe016c3b7429f80721664045802700fe10fc15285a7033e055c1cc83b1089205120afc03901160ed4134802700fe10fc152824904ea169c0ab8053026e0dcc25c84c50e861a24069839900be0514224815e84d3009c03f843f04e6138c25c881506e5022e013808b012d085e03382d081170a7c10b803904f204ec2c78311027e022c2d681510b3209a46f5808f047e0a8e25a84c2853f00e413c858f06220dc42cc84491d461d8416b8deb0a6608f4604426982c209a40718aa284d312d427183ad142908fe245873e842f00e413c813b0b1e0c4409f80270a62168c28e87390d2a0db47568be10b32023c6f541d98ca6142a0a2c65309b902fe3258b408117301401cc0270072022c02b80bf03b23da41d285f30ca626e40f28adc817f194c013808b00ae12d401c8145017e0e942b783890e6e17cc7a68497042e114c0f289db053e1d04394845d073a276210bc9dd16ba11bc345874104022d4a05fc08b0072051405f86d10aca137421c8469054502fe01c8273004e022c02b84b5028a192c05f823e8117194c045421185f2085a071c4b50455022e01c808b03b2051425b80e3074e3d3456e84fb15b615140ff8ad881c7051401c808b01c626e425b826904222b6a134c0390116076401381990be6143456e408b8ca600e413485a7011605141d38a8f087217042348137141d09a63298145011600e413483a71e9a15141698137096e290c522806b0a0d0b4e7a68545037e093c19b80a90d461adc11a81f084d3022c01c81450c9609a45b283f3054509a6045803904d20a8e09b837284d30dac0df8145049e00e401381070152026426f86a30d4e161416a86c70892088c0b88ecf00ea0bd2045c4b70ca600e40a282691352127c0458413151d022e01c865304d226a42d38145004e15b431f819906262a4439c86951d5a02a40458a0e84d3)) (q (ReplayFast.packedGroup 6 0x41c22985fb09460ebc18a837b0e0a2d82020c001000a000409f89648033000402e805b008200645838c45074e3d347b48af30a8a29e4037c06b04ca0c9a02ec0011272016e000801906ba016c4c6805d14d5016e00080410032016c03783a71e9a3da452b8a5d0a8a286403582450d7a335c527406f86ba01766388ead0dd20b8202dc04100320a947b481030002249c1be82850569015e00080051271010600c8039800200d6015802f8ca2262a015c0010009006609f8018803b055c5454019803a0062013c6b703c100760008b77074e004a00cc00114922ddc5b0896515c208b425886a30d6e004c7a683890a8a2a5419b83a880270004002896480230d44084805d0b3209d40e58375022a0e540bf801100b6082a000c013003a000400c802b0af1007600e801304d2010200ec1370ca60064009802f00723e3401a802714862f147c98439141e00744cc40418ca600e40a784b5000201cc0178f8d006a00640098a43178a3e4c21c8a0f0456266201cc0010056006400980010ca628c201ac02f0026009c0208bc505de3e4c2ce80330ca612d400984f7004e257c06f895c805f0004009801906e600ae40a8072805315141988bbe8033194c00080190026140c26b8f930559007607180328033004c00c8431003a10e4014802b1f1a194c1fe402b8032007421f8013071900a60098001004e02940148653161d00a639b856d033215cc01c8601010e3b3a00ec013004e01fc0208bc505de05347c9845f00660484306801c8033048c009802700560f5c329802b00323d342a280010026015c0148147005e00d425c8b0f162201ac0ff8b0c80af00ac01c8028805f004c000805680530004015803503ee00bc0148f69085500a600081f7005e00d43298028805f00ac00980010e6e00bc02bc65314fd00be01a80a90d461a2c01583a7002600047c08653138d00ae01380970056004c02b81450936000405284b900ee130c2d3873f04ea3ab401782428057004c02b814509360004015803480af004c00080a5004e00d403780830b4e015c60d82750b5a00bc12d81d8810700d40378027012e01de0098001014a00d425c822b00ee09cc1af80a703b2095c1da4077806a004c00080a5097208ac13980a703b20d3c12d406f8026000405284b903ee02a4756873f00de169c60d80af04e501be0098001014a053c0fb81fd05ee2c7c13940358026009c03f8041178a0bbc0a68f930b3a1c7c22f84f706ca00d40194041802600040138653127d00ae23481f68053004c0008b0f07e629fa00ec365004e010200cc0271c3a004e00e801900520bbc009802b02760b147c9864f096e15144d18a5f14b201a40ff841c8057004c00e802702760caa009c019005200740098379029a3e5c14e82c505de00ac303861f00de18a2009c0270052004c00c8f47092e0bbc25c801d0002053c0fb80a90d4a19ac0a68469088610e45ca85ff08a603fc30b846a8027006401482ef003a009c20c8019004e00a400e814d1e8e125c32780128033007400c813b068d00660148077003a009c063837d069e00041bc81f704c6006203bc027003a031c25c8ac1027e13bc18d88310d161d04049401392b21ddc0094029803a00a409d80010c9e28da014c01d000200a41a4807701061cdc0e7813f00020b3c2348c3903ed020e327801d00ee04fc041868b0e82000425c8b2d098a2c8a041c00104323e043278a8480ef007400080270c9e2522014c01d0002070200ec01d069200a40a68f47058a181c09084831f2e16d418b829d04a20e1c7d185270ba60faa014c01d036200a4000813b141a01dc09f899480ef007409d8029000231f451983e100520004013813b120900a600e8c7d0002009c0148047029e07dc09f8369059e05345e281210c1a01dc23487e303fa10ea03bc2cf008223c41d58035123501062d480ff0d461de434583c4806b12e426181cd0e8203fc1a64029803a06c409f8029000200741a4858f03ee31f416780350b7e2a0201ac0a90d461a2c1f98f81139100a600e81b1027e00040138919004e000400e8c7d128623bc25c80df128100761be8001003a0d0c0148035008e053c03981f7069e0104164818d04fe0c5c18c81a5027e058403b84eb096a10fc100873f0e821d0c3c8872f0d161ca434480e114c2059430b84530596032c23385f307a101de02f8069041e15c42f44041800200740238073006a04fc0418029000200740238073006a05841be834f029e3e043458741044100d609f8035003a00a41a180010b1e07dc020842b02a2010600e827f031a00a400083430b1e07dc0548ead0e7e053c1be834f04021a9c36380990ae202fc15184310bba09540b98c36806b007401480010686163c0fb80a91d5a1cfc0a7837d069e08045518029000200741a1858f03ee02a435386c701320da40a7824f037e07f41118171027e08c409981aa805300740008027008e053c03981f70b460da428e8029006a0634050857c806b009c1b34029804e0074023813f0a62000403985a303ee06fc0a78343049600a4325897b06b212cc75681550b5207ca014c0270002007402380730b46075c09f8531029e0d0c1be834f03ee0da425a844907ba00a42d4812b0afa023c793823101021d2478c804f00ea1cec20640298892009c12581bf0a3a1a8c35386a50d16) (ReplayFast.packedGroup 6 0x113c30d8075192a0b5a06ec009028200f409e81e106660594037816d094a114c08c86950d323ab439585a908c203740de407b801201ec07e8141007a04f40f0833302021a8c3458907022e125c02f815c8203161400484bf028200f409e81e106660d7c0b2806f0b5206f40b684a508a6046434a86990f221cac32384610c1a03762f98c3a803705041cd820f0432006c32680dd0b0a050409e82210a421a7c3c786990d9e1a6c35d86950f220d04255844f097e0db4323860d02021784208805f181a08742f981c901c6044c02283e90b7a0b040e08e29012108760a0844f027a0b3402a8022820315142e1810081bb171c64a401b828204f41cd82190442148434a8ead089e087432680ad011e037416b8c950036149c21440dd8c360372110c64d018d087629086951d5a050410c844f0c9a02b4047842902ce1a3c2d482f5038108660048510841f002403d851081bb059c2d481c080b704e40a0814f0012016a03dc07b0ae2113c20840018002037200ac0010029002600080088417000432d40db8002036a07bc00101ed082600084d0809b00040264205800234b2101c0010f910806000895683ff000449c41fd800229e20fdc001145507de0008b0683e700044c541e380022e7a0f0c001140d076e000896483b300044bb41d180022b4a0e7c00113a507360008b0a838700045a141c180022cea0dec001169d06c60008b82835700044bf41a580022e4a0c7c00114b9062e0008b48831300045b4416f80022be20b6c001174505ae0008b8682d300044ff416780022dba0b2c0011751058e0008a4e82c300044d041598002295a0a9c001147905460008a34829f000452441458002244209bc001113104ce0008b60825f00045ab412d80022a0a094c001164d04860008946822b0004597411380022c52085c0011665042600089268207000454540fd80022afa07dc0011431039e0008aa881c7000454a40df80022ac2065c001135d031e00089e0818700044f440bf80021ffa05ac00113e502c600089ca815f00044fc40ab800223f2054c001088d029e000898c814b0004579409580022702049c001160902460008ae081170004535408380022e3203fc00116f901f6000896c80f30004590407780022ba2038c001153d018e0008b30807b00045bb4023800201bc0048b770c92000403789e116de04e45ba803d0045017630b836906160874133403d8002002452484bd03b600045b08b77162a2da422985fb01e6041402e80b4804700040378b7513c204e45248ae1089a000458a800916ee041454a836903022d840df8b7516de12f42558015113202cc02281b7049637fc1d88d1f007a04a4223802300c603f407d84150e4901be000806f0b420622037c001001201bc3268bad00e22e7a037c0010012144400080090c9a281c037800100122ccc5d1818f037a2afc1298495160d01c600080091666005403881b7056a2afa037c13914d5016e0008be8808b000454a8157162900860108001181d00960008024806b000461a402980022a541308964804300044b28927049a24e200cc00706ad00460008158800f04fc00080050042000403c800700e60012003c0050c62022a002c001003200444a38005000e2c2c09f8b150c9a2ccc7b48137150628d4268848f0471001e0008007027e1382002c001002200144a34011827e004432680288023000401482a7000201143c586bb0f121cac0088a95002600a44b2803516c20984224805b073600045b484530946117202dc3dd095e19cc3ac85450bdd01160008011152a0064009802912ca00d45b08599000211242578b69075e151433b8de70bae01f429a8eec806b00042ab80350f1601da01ac06b0aae1aec2d24011800200a400c8351026e2924009831d16c2129c0088b3b0b320a9c00080ff0c2e0a441b68275006a02ac268854505ce1b6462e403581fe0a442ec854518ba1e0c75686d50d9233741744011803200440094029800200640148035131a00140228b4f04063d62022c00106c20dd40088abf05fe0b8437786890b3201140ab823d0882187402d8b9f0c4a0a6a02dc00107322e32022c001135605a40b38d15099e000c1de8095171900d6000802900fe00d409b808301220e9c5558f4d0be6151402d8a19147a295c2a080dd00d601141f4405b80020d8402d8a8b00de2d0a048c001000a020e00089110406255a01ac001005200640a3803480ff00040148019000e00d2017c001005d00a609b8001149200a459d805b8002134431e402980022ddc00c8013000f001c01b40198002006402d813f026e00040148019010601fc045cf9300e5020e0008947161628d458a836301fe12f404c812d0d52193400089470132041c599802b06023da45414029827e04dc000801900520534039807f8042000403cc64d12c901ce00081528053000458a864d000228d44a38b1518e21a8c35b8259166600ac1d38f691e9a2c9c0148a8280b711e40108938808300040104019826e01043268018808304fc020401d80020072020c00100820064524800115c2259404c805b152a093c1b48c7107221a8c3538b610f0a1b1c22484af1e36161403986770a8a01de1d78b6880e71adc0df824f0676017c0f885451d9d017625184530a0a0fb403c405b80022da40008ae118e21a8c3c28729097a))) (q (q (ReplayFast.packedGroup 6 0xc4159400d808202cc0068027003208240148035001e022407880d305a234544948206804f003402080b3069204fc076808901e2009c081812d01960bec2c7820f1b3d009e020800d027e03c40598089069203b413082d1025202c4254833d027e02c41a480ed1b1604ec29c8d9f02a211e40d383ee801b0924068800d0082003c01a820901a6009c09980b506c204062a381a481a7038c07380cb06c23d3a007c129004e04b2006c04101a218ac1a4827900ae03b416f838301a6060c0c2800d001e136c26c81d481a703c405980890492034c6c48173039e070c0d6810281a700740b98d99034e33da068c0b30031007600e81cc80a301ec02d80930ada31f405980410032082408387371df615cc0cc8029061a0c441b086010202014416d80170a66175c21880b3003200d41c086ef0d621a2437486d502ba05f402980d101a6023c123803302e214a430b81b505da0b940f48291025904061048101050a05740b982a11c59041e02080b3003231f408981c10522031c1048189043e1cdc0224035806a031c19c81128203074404a847903fa045c0b740f1816603c2039c0730215024e03d805b020204ec049810b037a02cc01e801903c2041c0fb825904221bac345873902d9041e04980b3007a00640f081bd06b604040858bb701fa045c0b641018166022c031813f03c206f4049810b02ca124c0b640f58276022a049c0b300e5016e04980c1014e01ec0fa813d03ee00f40de813905fa094c02d81648183024c0a080a6812701ec04980c104fe002a060c00918fa042406083d5027e02ac10e8009035612940ff81bf049609741cf40c18012042463e83490402048409f8089043a03b417d8426812701ec00481db04020bf400481db003202ac00481110126048407a83a50be603040d540f5801204241ad81170355024e0048bc501260bbc0d581d901120874380807d073a36a2014c26b005103c6034821d01cd00e610c8038819b1e1435b833f0c6e3c340f640a9867e056c2a981ec8137041c20083ff0e46026c0548423064238f203dc02b00f607ca035c5150079018e00c81428087042c2a78062804f009c05980190086044c0e280b08087084c0eb80b30032009c080811d02ae099419b86b90d7a1adc35786cf0e121b9c33786eb015e010c0f582ba808717dc2fe84a102ae02fc03580f501e2116c0618053086a3b041e981b507f203342a5851700860f641ed4213804e04040ab833703ae1ae435b86cf0dd60af40f5c3051079075e0598019004e040408e815704ca0cdc03581eb060e0b8437786890732030a08ec26506c222b2080c0b303ae0064014804500d6009c06384a9020203cc0c44101866e040408e4027804e02cc0bbc0191c09009e1f281d70166010400c8089041201ac102828504262fec0bb811306ba050c136802682ef02cc0eb828507ca022403582d11a2a05da109c47905fe0242013c06b037e009c08980b1066212a425981a70425009e0df806b004e1a143618fa4843b08740ec806d0155087603580670169085e1b0836b012101a6034806b0195083e1248255042e07f20fdc4a516f507e60ee81db015607be1b081ab0a8e0482093c127039d077610281db04a607fa052c133014a30bc0e141c9818e19340f041a3831219340b6418b827600e40ed417d81b6030c2a381b082bb073c0e685470315049e77b81c2824b0e1437682b0801715bc11b83a50c02002c0438658802704e40094049824a105c02483b8824b105c09283cd077e358a092cd5b078e3a1208cc35b0cad045e17c8291043e129411481dd042102e609280b907920f0c74640b99d2a0f3c7434093808203f4004810880af015c13c802b00ae024c13c80f68127024c166860704ee02e2049c279005609c40498d2f1ebe09e413b81f3191e19240534093812609dc02080b9814e09e432481f28127010413b824902aa0d0c049827903e609c4084863f1e9a076423980aa8127010413b827903e6024c32480728127010413b8271021209e40f983a302aa092412080ab08e60bbc0ec405780ae024c0fe405784fa09fc02b40938172075c08b8093050e153c00481f6822f02e42a28249050607fc08b805f00d6019c05281f90129045e0ff804108f20cdc08b86bd1d5604fc08c8094822f04fc0ff804108f20cdc04a811702332f4433a81f718fa029208bc04108f2045c079816e822f1a64367804108f20cdc0ab81eb06120b040be863303ed040634d86990d761b3c1fb40b982760404049827f03fa0a0c0ff824903f604640528c7d03ee02e4351868b022d02e60ff81fd0232029463e81f7008211e40ab80ad08920c0c1d880b903de1af4755811797a2045a08cc04108f20cdc0ab806b03de1af47558675022f04fc04a41018b4200ac0ff80090c9207da037c3690132049c638405b83c20ccc1ad8ca30115006e00d834b0282002465c8511050211342ed84cc8037050402d806f026604f406384a90226002401e81890bf61ce4079869900361cac231845302cd037604881730381008e09e802280b70504004820f09f2068c288401b8036016c32680dc80df04f40a0806e81bb00240f1800901060e740b6407b8282086202dc141026606241ce812e8037016c0a080090a22006c1cd8141001200f41af807b01ba183408081bd02ca03fc3bc816c8203) (ReplayFast.packedGroup 6 0x3a2005c00b025e050403e802b003e050406d807d001e00840ab82610022030c033833d01c21a6c35d85a50b7a08bc2a28077026201fa010c5a101061acc006401f801e050406d815700fa00440618067067a04ec0b18057002f02342de4011827e002c097400f807201c2005c64d0106001402d837d00120042002c6310b42003400580050ace157401d86b30ba218a42f985d30ada053400784ff05ea1a3c02480c300f206c40f2816a801f04fc005c00b00120062005c00902860534002856f001215b42ae856706ee00fc11e801f02fe3d7c142800e800b00140048021046e00dc1c4847f17b2005c299803b031a3d3401783a5028e085c00587370492027c01f868f00b201140298d671abe0f046b9405982fa04ba022c6430171008601b800b000a008463e85731df60c3c18683111c4e027400b4021801609247a6814d000a022401085d70862021c02286050076028476b8497005e03c40408057027601646c286431b0d02067a68087006e01143028017000a00842eb800b01460a14040817f0836035a051c017013a0ddc0a140a1810e00dc0228605002e002c187830d069202760af8284808b001401085d708623d340058249029a0eec22c8c8f08f611fc24b802f01e20cb4665842f011e033c34286890d161bbc022811b018e02c405780b506c20e041ce8e61056e0b72043c0050042175c00580870776116418880c4810f0014043847f0a860c7c18c862305e5016604e80a1014605a402c8160814703cc2648099031d028608a815100b3014c25d8058813b01e40d880f30185021e00281e71dad011606184c70236182c0fd4021806e002c00285350a66005c2328020806f18040d0847d08b10086142837503a6150c23f84591dae188418782f280173d340a680050d6617640058d150042002400740218a6614d400281991df6180418882d8801f02240178029001d001631885a1001200340a680050a66172c01b86b3008a002c0104045800a189c0cc4021805e00a468a8089001f03c40078d8b008a0bfc6cf4005800a00840438c8e804318c42d0800d000a3d3405085e100120084142809d046618e41878e8e804318c42d0800d001200147a683a50712188c23d814306ee0bd422b8134800b18c42d0800d0b8e1acc2b3855d007615bc2b6814d001200cc31480050c020274017808901e205e4010820681430284043c6010c0a021a050c5c51e9a18c42d08c8f0012003420f877f0285027630281b8810314cc30e859702fe14b202dc02b00f9011e020802e807304fc023802b0072016c02ec141027e00ba02dc5a1068a09fc797800d027602cc020801902c2073c058833b0b1e025402e8168807316841a2827f1e5e003409d8111028200bc020808100b605442c783cb007211e2040c11102760d1413f8f2f028200bc2d0800d031e163c1e5816f00730c6401c819280b716841a2827f1e5e00341a0813b0e72028c07985fb0d2a1a642a28ead0d9e163c64b815505820a440a9822d03a100e608885a1068a09fc797800d027615142b88039008f05040174039808200e4051818f085a069201cc151085a04a2017c0470276076c01c805b0142076c0178047010202740bd80a1028e07e2040c0a10102076a050c047013a06340bd80f6813b02740c58046813b011c055813b03b60274050814d01010286084825f03dd0276023813b00b7076c2d0864d00b5020632680a680db0dac0e38646808f02040ec81450156050c023806d014e027408480a100f6162407b80e9029a099c10040a18b420634060409d814e0414101840b01820dbc0a6809d024101b60238143015602040ec84a90c9207cc050824904fe042403681bf0aae0e7a050c0ab010207640a18047035605141b680cd1e5e080405080e8819b04141a28343021206040904047828602040ec80ab03fe015c1b88611014e19240f98047180a04840848f670355028e39c876d075d02060a1808101ee050c04080ab18fa029c09081ab0a2a025a040c0d303fe050c0a280ab06860bbc053864903e603b41b78397053206341248109037e112406686a3015a023c040855b014601d40a58b81090e3c42066c4ab0d160334070854500be313420840ed8402051417781ab0552025a072c44905d5034e0a1821506e2015c1448143042a015c05580e50d66029c069864900f5034e10a8057028a04842c780d306220c3c1b884bf06da3ab43c880ad011e0bcc7d08dea81cb050c0a280ab040203dc63e80e51d5a16a404b40e58242034e34a87390355024e3988eba810b17d414b832480a3056c2fc855301f100d61058132806338243198e0c804f0cd419f80e2801b024c02d807b00a20104006835301ca016c059807b01260144020800d003200c4013824903ba072c23840318062044c19980b080630cbc19c80c6804f016c02880410166006401381c3026602d4094835b0201009e02d80410166006401381cd022602c477b86970231009e03d805b0126014400680410166006401382750412021401a8275012a031c04280b300620492042c1c1024e074434586eb056100d614886750d2a1a2c36a86eb0232024429280b30063185c019402780f6016c049805100820824059800d003215bc013820d021a367c2cd86791cb6394c1fa80a4804f08240428027023e060c113402786a6)) (q (ReplayFast.packedGroup 6 0x4003844d001e002400181af053214ec312830d1ddd000e3a4814b003e3cdc0018ef28013002c00680170002001c0078009002606a40d38d410016001400886250c4e30ea009c00b001a0004003844d001e005c72b82271a72052c02c8e548023002c00680010046001a006c001008a001a005c00100b900160178001000e113400d800f03ea005c7698005001211d40d38226800b000400381f5089a3b4c00d800f000a06bc0008007036e1d24226800f0a6a18943138c0d01ca30a423e8758800b1d2400b8001000e003c0168195014a06bc02d83f1181a33e2000c011027600ac00280b3012e00440148041000200c400585850b3200640068009004a099c00e400d80560044014804100023d7c2c18d15007e00d42f0844901e1002e015801100520104000819f0016009c07d80250041002e0158011000200a4020819f0bba151401585a10062003400280b3012e004401480410002004c09f800900160054012801d09560db425f80ff0b52321c351868b0f0a2f4431b82b9025900c601580110052010400080130062067c0048025004e177c7978625037500c60158011000200a402080b3027e004c2cc85950062115c0c387871702002405b8027004900c61b784f4805300e4008c0110051009e013803f0015009e2268449004e00c40038039002604440788042804f11242268007004e00c6091844d00c500861308008802300bc01e80b30276004400281a30042042c3268112804305dc00380d10016001410b8007002600cc2a3806a802f00dc048824b01c5002e005802100f600140e4400b80ba00e401780cb0076085402b80410162005c2d0800d0026055c0058031001100ee01d813b02c100ee00b81cf012a010405882910042003419d8039086e032a00bc02f06de005c0c68f2f01960504003813b002601340b0804702d20db4024809518e2026401d4049831a032c0a080070026005c1b78289016216640cf8157001100ee2248169000e00140f08015019602540df804918aa161403a8ccb0075011e0038017043a010e0448034807b04e40034035801633e2018cf5f1a5e03aa00cc25504c207f2009c0b30032004400980390056001404b8261025a037c07e85150195004e059801300c500a605980d10285004e09d8205005201ec137813b002500a609d8bb7005100260048d1f1c0e06cc6ff40099a3e37546ff80090c4e383416682b7007e02c2004c035076200c470180551c02101401e8403041a38246c586271bfe375470682cd056e04b403380070012113c021403d8062380c02a8edf1c0100d601880591c0500c631286271c1e00bc01086431c16170c018800d05ea013c1db40178506001c000c13b00ae00040df803d04fe03ec04c803f04fe032c02580fa800300fc01a803d0276015c000833b0492014402380bf02c202641b4833b002e03bc056806500c20a5414986a30d4e1adc36380a903da088c2a4817480a309fc02b803d0276032c07d8099009702b4351868b0095000609d827f007a00040ab8057045a1a8c345813f0196012e39c80de808f019c2de8c6917a100f609f803500ae09fc1418047016204b45e886951d5a08b409d81508077388c21284291dca121a01ac02718fa0a0c039827f004e31f407e833702ae015c01a85bd0d7a3aac35a8ead007e0784625846d017603d201ac067007e0782013c13b006a09fc013813f00d20a0c0448279007633d46c681490366066c05e8d8f1b12012c6bb403b84f209fc141813f0112009c03480470f0e34540058cf719f6067467f403584fe009c09f824900ae01040128369013200d40c8803b019604b46e3846e807706fc0ab8223016216ac361403580ae09fc0208025013204fc0138069049203246e28682804f015c13f804101ce04a40ab8337007e03c409d801702b100561a0833f0195003e038803d00be128c0178283001209ec10b80530036009c01080b3049203740718137038202440df8051001e0f94227813d0392041400a81670976114c03680850b1a162c09c8ed3029e03fc04d83150125005630b8166801f006c017828301c600f4099855704f602440df80530012037402f84a3042e009c00a8249006a00ec00787011ee2392421084d30c3d00ee12482ed0ba2108431481850be6391c72781a9007500d607181bf0c860894361813d0d6e00d40f8405f805e0a0c038818880a704f4017827b0506006c01e8009049207240388053005e0a0c0388139029e005413d80910036038c22784bf037e00240e48217007a059c0c4806f0d2a017c07040718c9a00f202fc05f00ee171c1c7821a80df1134229801b04923ab4360872f0256023c03785850b96171c1c782250c5205c4306810f08ce1d241d98196807b04e40048015005e09ec010800d03ee006c07e8283007a0cc4124808b027a0784226807100ef0364037407182da12940df8585071e103c34a86b50ec6046c0f1805f03be0b32037c44d04f6006c214814b05ea156c30e830d077a3c9c0018f3701aa175a029c0e302661724048400b80a6002a02dc3cd001501661e3800a80ab0f0c0054049849e01ba014c0b3005101162268054807f04f400c403b867e03e201bc25f04a607f2017c07b004316840158007001214442d0802b00b9007e024800a80230104003400f873a002a003c02f000e) (ReplayFast.packedGroup 0 0xbc000800700360044005800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28420 : (runProg 6 (evenMask 217) (s28420,get4 s28420 0) p28420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h103 h108 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28420 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4170 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R Z5179 u107 107),Z1134,Z1134⟩,⟨Z1950,(R Z6058 u92 92),Z1950,Z1950⟩,⟨(R u124 Z2973 124),Z7502,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z293,(R Z4452 u112 112),Z293,Z293⟩,⟨Z1243,Z5434,Z1243,Z1243⟩,⟨(R u109 Z2316 109),Z6460,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3385,(R Z7725 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R Z536 u12 12),Z4766,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),(R Z5573 u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2555 113),(R Z6729 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3642⟩,⟨⟨Z982,(R Z4885 u106 106),Z982,Z982⟩,⟨(R Z1627 u16 16),(R Z5759 u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2785,(R Z6905 u74 74),Z2785,Z2785⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R Z4216 u100 100),Z35,Z35⟩,⟨Z1167,Z5224,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z6120,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3080 124),Z7534,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z323 u39 39),Z4538,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),(R Z5469 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2334 45),(R Z6512 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,Z7844,Z3460,Z3460⟩⟩,⟨⟨(R Z722 u74 74),Z4804,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u93 Z1494 93),(R (R Z5612 u100 100) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2612 113),(R (R Z6795 u68 68) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3690⟩,⟨⟨(R u20 Z1000 20),(R Z5068 u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1730,(R (R Z5843 u106 106) u112 112),Z1730,Z1730⟩,⟨Z2840,Z6972,Z2840,Z2840⟩,(R Z3954 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4335,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1197,(R Z5258 u100 100),Z1197,Z1197⟩,⟨Z2049,(R Z6260 u75 75),Z2049,Z2049⟩,⟨Z3209,(R Z7583 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z365,Z4607,Z365,Z365⟩,⟨Z1332,Z5504,Z1332,Z1332⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6554,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3536⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4828 u100 100),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1510 29),(R Z5670 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2708 113),(R Z6823 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3759⟩,⟨⟨(R u29 Z1050 29),(R Z5110 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1821,(R Z5978 u68 68),Z1821,Z1821⟩,⟨Z2863,Z7095,Z2863,Z2863⟩,Z4016⟩⟩,⟨⟨⟨Z250,(R Z4384 u100 100),Z250,Z250⟩,⟨(R u20 Z1213 20),(R Z5296 u106 106),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2159 u44 44),(R Z6408 u92 92),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3319,(R Z7641 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z395,(R Z4703 u112 112),Z395,Z395⟩,⟨Z1380,(R Z5537 u112 112),Z1380,Z1380⟩,⟨(R u113 Z2515 113),Z6656,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3594⟩,⟨⟨Z900,(R Z4852 u106 106),Z900,Z900⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5720 u112 112),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2764,(R Z6848 u68 68),Z2764,Z2764⟩,Z3816⟩,⟨⟨Z1105,(R Z5143 u112 112),Z1105,Z1105⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6014 u68 68),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2892 u128 128),(R (R Z7242 u74 74) u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4174,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,Z5188,Z1142,Z1142⟩,⟨Z1966,Z6066,Z1966,Z1966⟩,⟨(R u124 Z2987 124),Z7507,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z297,(R Z4496 u112 112),Z297,Z297⟩,⟨Z1251,Z5443,Z1251,Z1251⟩,⟨(R u109 Z2320 109),Z6472,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,Z7742,Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4774 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z5582,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2575,(R Z6736 u68 68),Z2575,Z2575⟩,Z3654⟩,⟨⟨(R Z986 u84 84),(R Z4892 u107 107),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1659,(R (R Z5777 u100 100) u107 107),Z1659,Z1659⟩,⟨(R u63 Z2796 63),Z6946,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4246,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1172,(R Z5229 u107 107),Z1172,Z1172⟩,⟨(R u103 Z2026 103),Z6138,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z7544,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u103 Z342 103),Z4547,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1310,(R Z5476 u112 112),Z1310,Z1310⟩,⟨(R u45 Z2338 45),(R Z6520 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3465⟩,⟨⟨(R Z747 u16 16),Z4809,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),Z5621,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2616 113),(R Z6806 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩,⟨⟨(R u20 Z1004 20),Z5091,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1737,(R (R Z5855 u107 107) u112 112),Z1737,Z1737⟩,⟨Z2844,(R Z6982 u92 92),Z2844,Z2844⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4350 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,(R Z5263 u112 112),Z1201,Z1201⟩,⟨(R u103 Z2059 103),Z6350,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7592,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4656 u106 106) u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1355 u92 92),(R Z5515 u107 107),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2493 49),Z6572,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4834,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1530 93),(R (R Z5688 u106 106) u112 112),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2743,(R Z6827 u68 68),Z2743,Z2743⟩,Z3765⟩,⟨⟨Z1065,Z5118,Z1065,Z1065⟩,⟨Z1828,(R (R Z5986 u68 68) u92 92),Z1828,Z1828⟩,⟨Z2872,(R Z7107 u92 92),Z2872,Z2872⟩,(R Z4029 u112 112)⟩⟩,⟨⟨⟨Z262,(R Z4404 u112 112),Z262,Z262⟩,⟨Z1217,(R Z5303 u112 112),Z1217,Z1217⟩,⟨(R Z2211 u44 44),Z6418,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3327,Z7650,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z420 1),Z4751,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1386,(R (R Z5546 u100 100) u112 112),Z1386,Z1386⟩,⟨(R u113 Z2519 113),Z6668,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨(R Z931 u84 84),Z4857,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5733 u106 106) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2772,(R Z6857 u68 68),Z2772,Z2772⟩,Z3825⟩,⟨⟨Z1114,(R (R Z5152 u100 100) u112 112),Z1114,Z1114⟩,⟨Z1928,(R Z6022 u68 68),Z1928,Z1928⟩,⟨(R u113 Z2921 113),(R Z7320 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4184,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,(R Z5212 u100 100),Z1146,Z1146⟩,⟨Z1973,Z6080,Z1973,Z1973⟩,⟨(R u63 Z3012 63),(R Z7512 u92 92),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z302,Z4520,Z302,Z302⟩,⟨(R u29 Z1255 29),(R Z5457 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2325 109),Z6480,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,Z7770,Z3424,Z3424⟩⟩,⟨⟨Z671,(R Z4779 u112 112),Z671,Z671⟩,⟨(R u93 Z1486 93),(R Z5601 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2579 49),(R (R Z6750 u68 68) u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3668⟩,⟨⟨(R u20 Z992 20),Z5058,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5796 u106 106) u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u103 Z2816 103),Z6954,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4316,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,Z5236,Z1180,Z1180⟩,⟨Z2030,Z6152,Z2030,Z2030⟩,⟨Z3158,Z7570,Z3158,Z3158⟩⟩,⟨⟨Z347,(R (R Z4572 u100 100) u112 112),Z347,Z347⟩,⟨Z1317,(R (R Z5489 u106 106) u112 112),Z1317,Z1317⟩,⟨(R u109 Z2365 109),Z6536,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3512⟩,⟨⟨(R u80 Z759 80),(R Z4816 u100 100),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1502 29),(R Z5643 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2649 u60 60),(R Z6810 u68 68),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3718⟩,⟨⟨(R u20 Z1008 20),Z5098,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5956 u68 68),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u64 Z2849 64),Z6993,(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z3998⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4356,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1205,(R Z5273 u100 100),Z1205,Z1205⟩,⟨(R (R Z2082 u100 100) u112 112),Z6362,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7625,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4675 u107 107) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5521,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u113 Z2507 113),Z6584,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3568⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4840,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5708 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2750,(R (R Z6833 u68 68) u92 92),Z2750,Z2750⟩,Z3774⟩,⟨⟨(R u93 Z1082 93),Z5127,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z5994 u68 68),Z1837,Z1837⟩,⟨Z2879,Z7129,Z2879,Z2879⟩,Z4034⟩⟩,⟨⟨⟨Z276,Z4416,Z276,Z276⟩,⟨Z1229,Z5419,Z1229,Z1229⟩,⟨(R u45 Z2302 45),Z6430,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3351,Z7676,Z3351,Z3351⟩⟩,⟨⟨Z469,Z4756,Z469,Z469⟩,⟨(R Z1408 u92 92),(R Z5553 u107 107),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2525 49),Z6684,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3618⟩,⟨⟨Z936,(R Z4866 u100 100),Z936,Z936⟩,⟨(R u93 Z1581 93),(R Z5739 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2776,(R Z6870 u68 68),Z2776,Z2776⟩,Z3832⟩,⟨⟨Z1119,(R Z5159 u107 107),Z1119,Z1119⟩,⟨Z1937,Z6045,Z1937,Z1937⟩,⟨Z2942,(R Z7354 u75 75),Z2942,Z2942⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,(R Z5217 u112 112),Z1155,Z1155⟩,⟨(R u103 Z2009 103),Z6088,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z3023 u60 60),(R Z7518 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z308,(R Z4533 u112 112),Z308,Z308⟩,⟨(R u93 Z1281 93),Z5462,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2330 45),(R Z6496 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,Z7803,Z3454,Z3454⟩⟩,⟨⟨(R Z694 u16 16),Z4800,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),Z5606,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2602 113),(R (R Z6770 u68 68) u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3675⟩,⟨⟨(R u20 Z996 20),Z5062,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5803 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u103 Z2823 103),(R Z6960 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4328,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,Z5245,Z1193,Z1193⟩,⟨Z2045,(R Z6186 u74 74),Z2045,Z2045⟩,⟨(R Z3205 u128 128),Z7576,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z357,(R Z4595 u106 106),Z357,Z357⟩,⟨Z1327,(R Z5495 u107 107),Z1327,Z1327⟩,⟨(R u45 Z2386 45),Z6546,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3530⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4821 u112 112),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1506 29),Z5654,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2682 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3737⟩,⟨⟨(R u20 Z1012 20),Z5104,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1789,(R (R Z5964 u68 68) u74 74),Z1789,Z1789⟩,⟨(R u64 Z2855 64),(R (R Z7042 u74 74) u92 92),(R u64 Z2855 64),(R u64 Z2855 64)⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4370,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1209,Z5281,Z1209,Z1209⟩,⟨(R (R Z2133 u106 106) u107 107),Z6402,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u64 Z3284 64),(R Z7637 u92 92),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4695 u112 112),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1368,(R Z5532 u100 100),Z1368,Z1368⟩,⟨(R u113 Z2511 113),Z6608,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3579⟩,⟨⟨(R u20 Z895 20),Z4845,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1553,(R Z5713 u100 100),Z1553,Z1553⟩,⟨Z2757,(R Z6840 u68 68),Z2757,Z2757⟩,Z3801⟩,⟨⟨Z1096,(R Z5138 u100 100),Z1096,Z1096⟩,⟨(R u45 Z1880 45),(R Z6006 u68 68),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2888 u128 128),(R Z7207 u74 74),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z4043⟩⟩,⟨⟨⟨Z288,Z4428,Z288,Z288⟩,⟨Z1236,(R Z5426 u112 112),Z1236,Z1236⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6450 u92 92),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3373,(R Z7691 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z524,(R Z4761 u106 106),Z524,Z524⟩,⟨Z1414,(R (R Z5567 u106 106) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2551 113),(R Z6719 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩,⟨⟨(R u20 Z945 20),Z4872,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u93 Z1593 93),Z5748,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2781,Z6888,Z2781,Z2781⟩,Z3856⟩,⟨⟨Z1128,(R (R Z5173 u106 106) u112 112),Z1128,Z1128⟩,⟨Z1946,Z6052,Z1946,Z1946⟩,⟨Z2963,Z7493,Z2963,Z2963⟩,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4171 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1136,(R Z5181 u107 107),Z1136,Z1136⟩,⟨Z1962,(R Z6060 u92 92),Z1962,Z1962⟩,⟨(R u124 Z2976 124),Z7503,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z294,Z4455,Z294,Z294⟩,⟨Z1247,(R Z5438 u112 112),Z1247,Z1247⟩,⟨(R u109 Z2317 109),Z6462,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3392,Z7733,Z3392,Z3392⟩⟩,⟨⟨Z618,Z4769,Z618,Z618⟩,⟨(R u29 Z1470 29),(R Z5575 u107 107),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2556 113),(R (R Z6732 u68 68) u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3644⟩,⟨⟨(R Z983 u84 84),(R Z4887 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u80 Z1640 80),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2786,(R (R Z6906 u74 74) u92 92),Z2786,Z2786⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4235 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1169,(R Z5225 u100 100),Z1169,Z1169⟩,⟨(R u103 Z2023 103),Z6122,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7540,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4539,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1304,(R Z5471 u100 100),Z1304,Z1304⟩,⟨(R u45 Z2335 45),(R Z6514 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462⟩,⟨⟨Z724,(R Z4806 u106 106),Z724,Z724⟩,⟨(R u93 Z1495 93),(R Z5613 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2613 113),(R Z6798 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3691⟩,⟨⟨(R u20 Z1001 20),Z5069,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1734,(R (R Z5845 u106 106) u112 112),Z1734,Z1734⟩,⟨Z2841,Z6974,Z2841,Z2841⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4336,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,Z5259,Z1198,Z1198⟩,⟨Z2050,(R Z6272 u75 75),Z2050,Z2050⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7584 u92 92),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z366,Z4608,Z366,Z366⟩,⟨Z1342,Z5509,Z1342,Z1342⟩,⟨(R (R Z2457 u16 16) u44 44),Z6556,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3538⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4829,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u93 Z1527 93),(R Z5675 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2731,(R Z6824 u68 68),Z2731,Z2731⟩,Z3761⟩,⟨⟨(R u29 Z1051 29),Z5111,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,(R Z5980 u68 68),Z1822,Z1822⟩,⟨Z2867,(R Z7096 u92 92),Z2867,Z2867⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨Z255,(R Z4394 u106 106),Z255,Z255⟩,⟨(R u20 Z1214 20),(R (R Z5298 u107 107) u112 112),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2161,Z6410,Z2161,Z2161⟩,⟨Z3320,Z7643,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z399 80),(R Z4704 u112 112),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1381,Z5538,Z1381,Z1381⟩,⟨(R u113 Z2516 113),Z6658,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩,⟨⟨Z926,(R Z4853 u107 107),Z926,Z926⟩,⟨(R u29 Z1564 29),Z5721,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2768,(R Z6850 u68 68),Z2768,Z2768⟩,Z3818⟩,⟨⟨Z1107,Z5144,Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6016 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2893,(R (R Z7244 u74 74) u92 92),Z2893,Z2893⟩,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4175,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1143,Z5208,Z1143,Z1143⟩,⟨Z1970,Z6068,Z1970,Z1970⟩,⟨(R Z2997 u106 106),Z7508,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z298,(R Z4516 u100 100),Z298,Z298⟩,⟨(R Z1252 u84 84),(R Z5449 u112 112),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u109 Z2321 109),Z6474,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3397,Z7743,Z3397,Z3397⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4775,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5593 u112 112),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2576 49),(R (R Z6737 u68 68) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3661⟩,⟨⟨Z988,(R Z4894 u112 112),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5779 u100 100) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2802 63),Z6947,(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1173,(R Z5230 u112 112),Z1173,Z1173⟩,⟨(R u103 Z2027 103),Z6146,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7559,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z4548,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1311,Z5477,Z1311,Z1311⟩,⟨(R u45 Z2339 45),(R Z6524 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3467⟩,⟨⟨(R Z748 u16 16),Z4811,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5633 u106 106) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2617 113),(R (R Z6807 u68 68) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩,⟨⟨(R u20 Z1005 20),Z5093,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5858 u107 107),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u64 Z2845 64),(R Z6984 u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4351 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),Z5264,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2060 103),Z6353,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7607,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4659 u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5516 u112 112),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u49 Z2498 49),Z6578,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4836,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5693 u107 107) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2744,(R (R Z6829 u68 68) u92 92),Z2744,Z2744⟩,Z3767⟩,⟨⟨(R u93 Z1070 93),(R Z5122 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R (R Z5988 u68 68) u92 92),Z1830,Z1830⟩,⟨Z2873,Z7110,Z2873,Z2873⟩,(R Z4030 u112 112)⟩⟩,⟨⟨⟨Z263,Z4408,Z263,Z263⟩,⟨(R u20 Z1218 20),(R Z5305 u112 112),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2212 u44 44),Z6420,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,Z7654,Z3333,Z3333⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4753,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1401,(R Z5547 u100 100),Z1401,Z1401⟩,⟨(R u113 Z2521 113),Z6674,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨(R Z932 u84 84),(R Z4859 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5734 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2773,(R Z6858 u68 68),Z2773,Z2773⟩,Z3827⟩,⟨⟨Z1116,(R Z5153 u100 100),Z1116,Z1116⟩,⟨Z1930,(R Z6024 u68 68),Z1930,Z1930⟩,⟨(R u113 Z2927 113),(R Z7323 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4194,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1147,Z5213,Z1147,Z1147⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨(R u63 Z3016 63),(R Z7514 u92 92),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z303,(R Z4527 u106 106),Z303,Z303⟩,⟨(R u29 Z1260 29),(R Z5458 u107 107),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2326 109),Z6482,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3430,Z7771,Z3430,Z3430⟩⟩,⟨⟨Z688,Z4780,Z688,Z688⟩,⟨(R u93 Z1487 93),(R Z5602 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z6753 u68 68) u74 74) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3670⟩,⟨⟨(R u20 Z993 20),Z5059,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5797 u106 106) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2817,Z6955,Z2817,Z2817⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,Z5238,Z1181,Z1181⟩,⟨Z2041,Z6154,Z2041,Z2041⟩,⟨(R u64 Z3169 64),Z7572,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z353,(R Z4576 u100 100),Z353,Z353⟩,⟨Z1321,(R Z5490 u106 106),Z1321,Z1321⟩,⟨(R (R Z2381 u106 106) u112 112),Z6537,(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,Z3525⟩,⟨⟨(R u80 Z760 80),Z4817,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1503 29),(R Z5645 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 Z2659 124),(R Z6812 u68 68),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3719⟩,⟨⟨(R u20 Z1009 20),Z5100,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1765,(R Z5958 u68 68),Z1765,Z1765⟩,⟨(R u64 Z2851 64),Z7010,(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z4001⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4362,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1206 20),(R Z5275 u100 100),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2084 45),Z6366,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z7633 u92 92),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4676 u107 107) u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,(R Z5527 u112 112),Z1362,Z1362⟩,⟨(R u113 Z2508 113),Z6588,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4842 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5710 u100 100) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2752,(R (R Z6834 u68 68) u92 92),Z2752,Z2752⟩,Z3793⟩,⟨⟨(R u93 Z1083 93),(R Z5133 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1840 u44 44),(R Z5996 u68 68),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2882,Z7165,Z2882,Z2882⟩,Z4035⟩⟩,⟨⟨⟨Z281,Z4422,Z281,Z281⟩,⟨Z1230,Z5420,Z1230,Z1230⟩,⟨(R u45 Z2303 45),Z6432,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3352,Z7680,Z3352,Z3352⟩⟩,⟨⟨Z478,Z4757,Z478,Z478⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5554 u112 112),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u49 Z2528 49),(R Z6713 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨(R u20 Z941 20),(R Z4869 u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1582 93),(R Z5741 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2777,(R Z6872 u68 68),Z2777,Z2777⟩,Z3841⟩,⟨⟨Z1120,(R Z5160 u112 112),Z1120,Z1120⟩,⟨Z1940,Z6046,Z1940,Z1940⟩,⟨Z2946,(R Z7390 u75 75),Z2946,Z2946⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,Z5218,Z1158,Z1158⟩,⟨(R u103 Z2010 103),Z6090,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3029 124),(R Z7520 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z314,(R Z4534 u112 112),Z314,Z314⟩,⟨(R u93 Z1286 93),(R Z5464 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2331 45),(R Z6500 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,Z7808,Z3455,Z3455⟩⟩,⟨⟨(R Z695 u16 16),Z4801,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5608 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2603 113),(R (R Z6771 u68 68) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3677⟩,⟨⟨(R u20 Z997 20),Z5064,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1712,(R Z5805 u107 107),Z1712,Z1712⟩,⟨(R u103 Z2829 103),Z6961,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4332 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1194,Z5249,Z1194,Z1194⟩,⟨Z2046,(R Z6210 u74 74),Z2046,Z2046⟩,⟨(R Z3206 u128 128),(R Z7578 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z359,(R Z4602 u112 112),Z359,Z359⟩,⟨Z1328,(R Z5497 u107 107),Z1328,Z1328⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6548,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4822,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1507 29),(R Z5658 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2687 49),(R Z6819 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3741⟩,⟨⟨(R u20 Z1015 20),Z5106,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1791 u39 39),(R (R Z5966 u68 68) u75 75),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2856,(R (R Z7057 u75 75) u92 92),Z2856,Z2856⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4374,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1210,Z5283,Z1210,Z1210⟩,⟨Z2156,Z6404,Z2156,Z2156⟩,⟨(R u64 (R Z3290 u60 60) 64),(R Z7638 u92 92),(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4696 u112 112),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1370,Z5533,Z1370,Z1370⟩,⟨(R u113 Z2512 113),Z6610,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩,⟨⟨(R u20 Z896 20),Z4847,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1554 29),(R Z5715 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2758,(R Z6842 u68 68),Z2758,Z2758⟩,Z3810⟩,⟨⟨Z1099,Z5139,Z1099,Z1099⟩,⟨(R Z1894 u39 39),(R Z6008 u68 68),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2889,(R (R Z7216 u74 74) u92 92),Z2889,Z2889⟩,Z4044⟩⟩,⟨⟨⟨Z289,(R Z4443 u106 106),Z289,Z289⟩,⟨Z1237,Z5427,Z1237,Z1237⟩,⟨(R u109 Z2313 109),(R Z6452 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R Z7695 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z525,(R Z4762 u107 107),Z525,Z525⟩,⟨(R u20 Z1415 20),(R Z5568 u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u113 Z2552 113),(R (R Z6720 u68 68) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3637⟩,⟨⟨Z962,Z4874,Z962,Z962⟩,⟨(R Z1604 u127 127),(R (R Z5754 u100 100) u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2782,Z6889,Z2782,Z2782⟩,Z3857⟩,⟨⟨Z1131,(R Z5174 u106 106),Z1131,Z1131⟩,⟨Z1947,Z6053,Z1947,Z1947⟩,⟨Z2965,Z7495,Z2965,Z2965⟩,(R Z4163 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4172 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,(R Z5183 u112 112),Z1137,Z1137⟩,⟨Z1963,Z6062,Z1963,Z1963⟩,⟨(R u124 Z2983 124),Z7504,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z295,Z4470,Z295,Z295⟩,⟨(R Z1248 u84 84),Z5439,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2318 109),Z6464,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3393,Z7735,Z3393,Z3393⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4771,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5577 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2557 113),(R Z6734 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3645⟩,⟨⟨(R Z984 u84 84),(R (R Z4889 u107 107) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u80 Z1646 80),(R (R Z5770 u100 100) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2787,(R Z6913 u74 74),Z2787,Z2787⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4236 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1170,Z5226,Z1170,Z1170⟩,⟨(R u103 Z2024 103),Z6124,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7542,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u103 Z336 103),Z4540,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1307,(R Z5474 u106 106),Z1307,Z1307⟩,⟨(R u45 Z2336 45),(R Z6516 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨Z741,(R Z4807 u107 107),Z741,Z741⟩,⟨(R u93 Z1496 93),(R Z5615 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2614 113),(R Z6800 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3696⟩,⟨⟨(R u20 Z1002 20),Z5071,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1735,(R Z5848 u106 106),Z1735,Z1735⟩,⟨(R u64 Z2842 64),Z6976,(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z3979⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4342 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1199,(R Z5261 u106 106),Z1199,Z1199⟩,⟨(R Z2053 u39 39),(R Z6274 u75 75),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u64 (R u63 Z3219 63) 64),(R Z7585 u92 92),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨Z369,Z4616,Z369,Z369⟩,⟨Z1351,Z5510,Z1351,Z1351⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3539⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4832 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5676,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2734,(R Z6825 u68 68),Z2734,Z2734⟩,Z3763⟩,⟨⟨(R u29 Z1056 29),Z5113,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1824,(R Z5982 u68 68),Z1824,Z1824⟩,⟨Z2869,Z7099,Z2869,Z2869⟩,(R Z4023 u106 106)⟩⟩,⟨⟨⟨Z259,(R Z4401 u112 112),Z259,Z259⟩,⟨Z1215,(R Z5299 u107 107),Z1215,Z1215⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨Z3321,Z7644,Z3321,Z3321⟩⟩,⟨⟨(R Z402 u68 68),Z4714,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1382,Z5540,Z1382,Z1382⟩,⟨(R u113 Z2517 113),Z6660,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩,⟨⟨Z927,(R Z4854 u112 112),Z927,Z927⟩,⟨(R u29 Z1565 29),Z5723,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2769,(R Z6852 u68 68),Z2769,Z2769⟩,Z3820⟩,⟨⟨Z1108,Z5146,Z1108,Z1108⟩,⟨Z1924,(R Z6018 u68 68),Z1924,Z1924⟩,⟨(R u49 Z2895 49),(R Z7249 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4176,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,Z5209,Z1144,Z1144⟩,⟨Z1971,Z6070,Z1971,Z1971⟩,⟨Z2999,Z7509,Z2999,Z2999⟩⟩,⟨⟨Z299,Z4518,Z299,Z299⟩,⟨(R Z1253 u84 84),(R Z5454 u100 100),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2322 109),Z6476,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,Z7755,Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4777 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5598 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2577 49),(R Z6740 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3663⟩,⟨⟨(R u20 Z990 20),(R Z4896 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5781 u100 100) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2805 63),(R Z6948 u92 92),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1175,Z5231,Z1175,Z1175⟩,⟨(R u103 Z2028 103),Z6148,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7567 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4553 u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1315,Z5479,Z1315,Z1315⟩,⟨(R u109 Z2363 109),(R Z6528 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3506⟩,⟨⟨Z750,Z4813,Z750,Z750⟩,⟨Z1500,(R Z5634 u106 106),Z1500,Z1500⟩,⟨Z2626,(R Z6808 u68 68),Z2626,Z2626⟩,Z3715⟩,⟨⟨(R u20 Z1006 20),(R Z5096 u107 107),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5864 u112 112),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2847,(R Z6989 u92 92),Z2847,Z2847⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4352 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z5266,Z1203,Z1203⟩,⟨(R u103 Z2066 103),Z6354,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7618,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨Z376,(R Z4667 u106 106),Z376,Z376⟩,⟨(R (R Z1357 u74 74) u92 92),Z5517,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u49 Z2505 49),Z6580,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4838,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5698 u112 112),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2748,(R (R Z6830 u68 68) u92 92),Z2748,Z2748⟩,Z3769⟩,⟨⟨(R u93 Z1076 93),Z5123,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,(R Z5990 u68 68),Z1831,Z1831⟩,⟨Z2876,Z7112,Z2876,Z2876⟩,(R Z4031 u112 112)⟩⟩,⟨⟨⟨Z267,Z4414,Z267,Z267⟩,⟨(R u20 Z1220 20),Z5308,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u45 Z2297 45),Z6426,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,Z7662,Z3335,Z3335⟩⟩,⟨⟨Z465,Z4754,Z465,Z465⟩,⟨Z1404,(R Z5549 u100 100),Z1404,Z1404⟩,⟨(R u49 Z2523 49),Z6676,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3616⟩,⟨⟨(R Z933 u84 84),(R (R Z4863 u100 100) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5736 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2774,(R Z6861 u68 68),Z2774,Z2774⟩,Z3829⟩,⟨⟨Z1117,(R Z5155 u100 100),Z1117,Z1117⟩,⟨Z1934,Z6030,Z1934,Z1934⟩,⟨(R u113 Z2928 113),(R (R Z7343 u75 75) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4197,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R Z5215 u106 106),Z1148,Z1148⟩,⟨Z1975,Z6084,Z1975,Z1975⟩,⟨(R u63 Z3017 63),(R Z7516 u92 92),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z305,(R Z4528 u106 106),Z305,Z305⟩,⟨(R u29 Z1261 29),(R Z5459 u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2328 109),Z6486,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3451,Z7783,Z3451,Z3451⟩⟩,⟨⟨Z689,Z4782,Z689,Z689⟩,⟨(R u93 Z1488 93),(R Z5603 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2589 49),(R (R Z6766 u68 68) u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3671⟩,⟨⟨(R u20 Z994 20),Z5060,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5798 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u103 Z2819 103),Z6957,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4322,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,(R Z5242 u112 112),Z1184,Z1184⟩,⟨Z2043,Z6156,Z2043,Z2043⟩,⟨(R u64 Z3172 64),Z7573,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z354,(R Z4583 u100 100),Z354,Z354⟩,⟨Z1322,(R Z5492 u106 106),Z1322,Z1322⟩,⟨(R u45 Z2383 45),Z6538,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3527⟩,⟨⟨(R Z776 u75 75),(R Z4819 u106 106),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 Z1504 29),Z5648,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u124 Z2665 124),(R Z6813 u68 68),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3733⟩,⟨⟨(R u20 Z1010 20),Z5102,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1787 u39 39),(R Z5960 u68 68),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2852,Z7011,Z2852,Z2852⟩,Z4002⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4363,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z1207 20),(R Z5279 u107 107),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u45 Z2090 45),Z6378,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z3278 64),(R Z7634 u92 92),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4688 u107 107),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1363,Z5528,Z1363,Z1363⟩,⟨(R u113 Z2509 113),Z6596,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩,⟨⟨Z883,(R Z4843 u107 107),Z883,Z883⟩,⟨(R u93 Z1536 93),(R (R Z5711 u100 100) u107 107),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2753,(R (R Z6837 u68 68) u92 92),Z2753,Z2753⟩,Z3794⟩,⟨⟨Z1091,Z5134,Z1091,Z1091⟩,⟨Z1871,(R Z5998 u68 68),Z1871,Z1871⟩,⟨Z2885,(R Z7203 u74 74),Z2885,Z2885⟩,Z4036⟩⟩,⟨⟨⟨Z285,Z4426,Z285,Z285⟩,⟨Z1231,Z5422,Z1231,Z1231⟩,⟨(R u45 Z2306 45),Z6434,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,(R Z7688 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z479,(R Z4758 u100 100),Z479,Z479⟩,⟨(R (R Z1410 u75 75) u92 92),Z5555,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u49 Z2530 49),(R Z6717 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩,⟨⟨(R u20 Z942 20),(R Z4870 u107 107),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u93 Z1590 93),(R Z5743 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2778,(R Z6876 u68 68),Z2778,Z2778⟩,Z3847⟩,⟨⟨Z1121,Z5161,Z1121,Z1121⟩,⟨Z1943,Z6048,Z1943,Z1943⟩,⟨Z2952,Z7489,Z2952,Z2952⟩,(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,Z5220,Z1161,Z1161⟩,⟨(R u103 Z2011 103),Z6094,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z3034 124),Z7523,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z317,(R Z4535 u112 112),Z317,Z317⟩,⟨(R u93 Z1287 93),(R (R Z5467 u100 100) u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2332 45),(R Z6504 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,Z7810,Z3456,Z3456⟩⟩,⟨⟨Z696,Z4802,Z696,Z696⟩,⟨(R u93 Z1492 93),(R (R Z5610 u100 100) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2604 113),(R Z6793 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3679⟩,⟨⟨(R u20 Z998 20),(R Z5066 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1723,(R Z5807 u112 112),Z1723,Z1723⟩,⟨(R u103 Z2832 103),Z6963,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4333,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1195,(R Z5253 u112 112),Z1195,Z1195⟩,⟨Z2047,(R Z6212 u74 74),Z2047,Z2047⟩,⟨(R Z3207 u128 128),(R Z7580 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z360,(R Z4603 u112 112),Z360,Z360⟩,⟨Z1329,(R Z5499 u112 112),Z1329,Z1329⟩,⟨(R u45 Z2395 45),Z6550,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3533⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4824,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1508 29),Z5659,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2694 49),(R Z6820 u68 68),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3756⟩,⟨⟨Z1042,(R Z5108 u106 106),Z1042,Z1042⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5968 u68 68) u75 75),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u64 Z2857 64),(R Z7062 u75 75),(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨Z244,Z4378,Z244,Z244⟩,⟨Z1211,(R (R Z5293 u106 106) u112 112),Z1211,Z1211⟩,⟨(R Z2157 u44 44),(R Z6405 u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3317,(R Z7639 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z389,(R Z4701 u112 112),Z389,Z389⟩,⟨Z1374,(R Z5535 u106 106),Z1374,Z1374⟩,⟨(R u113 Z2513 113),Z6614,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩,⟨⟨(R u20 Z897 20),(R Z4849 u100 100),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1555 29),(R Z5718 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2762,(R Z6844 u68 68),Z2762,Z2762⟩,Z3811⟩,⟨⟨Z1101,(R Z5141 u106 106),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6010 u68 68),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2890 u128 128),(R (R Z7227 u74 74) u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z4123⟩⟩,⟨⟨⟨Z291,(R Z4450 u112 112),Z291,Z291⟩,⟨Z1241,Z5429,Z1241,Z1241⟩,⟨(R u109 Z2314 109),Z6454,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,(R Z7699 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z530,(R Z4763 u112 112),Z530,Z530⟩,⟨(R u20 Z1418 20),(R Z5570 u106 106),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u113 Z2553 113),(R Z6723 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩,⟨⟨Z979,(R (R Z4883 u106 106) u107 107),Z979,Z979⟩,⟨Z1606,(R (R Z5756 u100 100) u112 112),Z1606,Z1606⟩,⟨Z2783,Z6893,Z2783,Z2783⟩,Z3861⟩,⟨⟨Z1132,(R Z5176 u106 106),Z1132,Z1132⟩,⟨Z1948,Z6054,Z1948,Z1948⟩,⟨Z2966,Z7496,Z2966,Z2966⟩,(R Z4167 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4173,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R Z5185 u112 112),Z1140,Z1140⟩,⟨Z1964,Z6064,Z1964,Z1964⟩,⟨(R u124 Z2985 124),Z7506,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z296,Z4471,Z296,Z296⟩,⟨(R Z1250 u84 84),Z5441,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u109 Z2319 109),Z6470,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3394,Z7737,Z3394,Z3394⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4773,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),(R Z5579 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2558 113),(R Z6735 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩,⟨⟨(R Z985 u84 84),(R Z4890 u107 107),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R (R Z5774 u100 100) u107 107) u112 112),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2791,(R Z6915 u74 74),Z2791,Z2791⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1171,(R Z5228 u106 106),Z1171,Z1171⟩,⟨(R u103 Z2025 103),(R Z6126 u92 92),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7543,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4546,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1309,(R Z5475 u107 107),Z1309,Z1309⟩,⟨(R u45 Z2337 45),(R Z6518 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩,⟨⟨(R Z745 u16 16),(R Z4808 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5620 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2615 113),(R Z6801 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3707⟩,⟨⟨(R u20 Z1003 20),Z5088,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1736,(R (R Z5853 u107 107) u112 112),Z1736,Z1736⟩,⟨Z2843,Z6977,Z2843,Z2843⟩,Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4343 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,(R Z5262 u107 107),Z1200,Z1200⟩,⟨(R Z2054 u39 39),(R Z6280 u75 75),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7586 u92 92),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z372,(R (R Z4655 u106 106) u112 112),Z372,Z372⟩,⟨(R (R Z1354 u74 74) u92 92),Z5512,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u49 Z2492 49),Z6564,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4833 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z5678,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2737,(R Z6826 u68 68),Z2737,Z2737⟩,Z3764⟩,⟨⟨(R u29 Z1057 29),Z5116,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,(R Z5984 u68 68),Z1825,Z1825⟩,⟨Z2870,Z7101,Z2870,Z2870⟩,(R Z4025 u107 107)⟩⟩,⟨⟨⟨Z261,(R Z4402 u112 112),Z261,Z261⟩,⟨Z1216,(R Z5301 u107 107),Z1216,Z1216⟩,⟨(R Z2210 u44 44),Z6416,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3325,Z7646,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z408 1),Z4716,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,(R Z5542 u100 100),Z1383,Z1383⟩,⟨(R u113 Z2518 113),Z6664,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩,⟨⟨(R Z930 u84 84),Z4855,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5732 u106 106) u107 107),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2771,(R Z6854 u68 68),Z2771,Z2771⟩,Z3823⟩,⟨⟨Z1111,(R Z5148 u100 100),Z1111,Z1111⟩,⟨Z1925,(R Z6020 u68 68),Z1925,Z1925⟩,⟨(R Z2916 u61 61),(R Z7312 u75 75),(R Z2916 u61 61),(R Z2916 u61 61)⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4182,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,Z5211,Z1145,Z1145⟩,⟨Z1972,Z6078,Z1972,Z1972⟩,⟨(R u63 Z3011 63),Z7510,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z300,Z4519,Z300,Z300⟩,⟨Z1254,Z5455,Z1254,Z1254⟩,⟨(R u109 Z2324 109),Z6478,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z7761,Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4778 u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5599,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2578 49),(R Z6742 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3665⟩,⟨⟨(R u20 Z991 20),Z4899,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5784 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2810 u39 39),Z6953,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4314,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1179,Z5233,Z1179,Z1179⟩,⟨(R u103 Z2029 103),Z6150,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7568,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4556 u100 100),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1316,(R (R Z5488 u106 106) u107 107),Z1316,Z1316⟩,⟨(R u109 Z2364 109),Z6534,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3510⟩,⟨⟨(R u80 Z758 80),Z4815,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1501 29),(R (R Z5638 u107 107) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2628,(R Z6809 u68 68),Z2628,Z2628⟩,Z3716⟩,⟨⟨(R u20 Z1007 20),(R Z5097 u112 112),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1761 u100 100),(R Z5954 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u64 Z2848 64),(R Z6990 u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4354,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1204,(R (R Z5272 u100 100) u112 112),Z1204,Z1204⟩,⟨Z2072,(R Z6358 u92 92),Z2072,Z2072⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7621,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4668 u106 106),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1358 u74 74),Z5519,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u113 Z2506 113),Z6582,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4839 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5700 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2749,(R (R Z6831 u68 68) u92 92),Z2749,Z2749⟩,Z3773⟩,⟨⟨(R u93 Z1077 93),Z5125,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R Z5992 u68 68),Z1834,Z1834⟩,⟨Z2878,Z7115,Z2878,Z2878⟩,(R Z4032 u112 112)⟩⟩,⟨⟨⟨Z270,Z4415,Z270,Z270⟩,⟨Z1221,Z5418,Z1221,Z1221⟩,⟨(R u45 Z2299 45),Z6428,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,Z7674,Z3337,Z3337⟩⟩,⟨⟨Z466,Z4755,Z466,Z466⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5552 u106 106),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u49 Z2524 49),Z6682,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3617⟩,⟨⟨Z934,(R Z4864 u100 100),Z934,Z934⟩,⟨(R u93 Z1580 93),(R (R Z5738 u107 107) u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2775,(R Z6869 u68 68),Z2775,Z2775⟩,Z3830⟩,⟨⟨Z1118,(R Z5158 u106 106),Z1118,Z1118⟩,⟨Z1936,Z6032,Z1936,Z1936⟩,⟨(R u113 Z2934 113),(R (R Z7344 u75 75) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4198,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1154,(R Z5216 u107 107),Z1154,Z1154⟩,⟨Z1976,Z6086,Z1976,Z1976⟩,⟨(R u63 Z3018 63),(R Z7517 u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z306,(R Z4531 u107 107),Z306,Z306⟩,⟨(R u29 Z1267 29),Z5460,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2329,(R Z6494 u92 92),Z2329,Z2329⟩,⟨Z3452,Z7789,Z3452,Z3452⟩⟩,⟨⟨(R Z692 u16 16),Z4799,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1489 93),Z5604,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2591 49),(R (R (R Z6768 u68 68) u75 75) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3672⟩,⟨⟨(R u20 Z995 20),Z5061,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5802 u107 107) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2820,Z6959,Z2820,Z2820⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4326,Z88,Z88⟩,⟨Z1192,Z5243,Z1192,Z1192⟩,⟨Z2044,Z6158,Z2044,Z2044⟩,⟨(R Z3183 u61 61),Z7575,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z356,(R Z4584 u100 100),Z356,Z356⟩,⟨Z1323,(R (R Z5494 u107 107) u112 112),Z1323,Z1323⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6540,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3528⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4820 u107 107),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1505 29),(R Z5653 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z6816 u68 68),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3735⟩,⟨⟨(R u20 Z1011 20),Z5103,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1788 u39 39),(R (R Z5962 u68 68) u74 74),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u64 Z2854 64),Z7029,(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4364,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1208 20),(R Z5280 u112 112),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z2128 109),Z6382,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z3280 64),(R Z7635 u92 92),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z382,(R Z4694 u112 112),Z382,Z382⟩,⟨Z1364,Z5530,Z1364,Z1364⟩,⟨(R u113 Z2510 113),Z6606,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3575⟩,⟨⟨(R u20 Z894 20),(R Z4844 u112 112),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1552,(R (R Z5712 u100 100) u112 112),Z1552,Z1552⟩,⟨Z2754,(R Z6839 u68 68),Z2754,Z2754⟩,Z3799⟩,⟨⟨Z1095,Z5136,Z1095,Z1095⟩,⟨(R u45 Z1879 45),(R Z6000 u68 68),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2887 u128 128),(R (R Z7204 u74 74) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z4042⟩⟩,⟨⟨⟨Z286,Z4427,Z286,Z286⟩,⟨Z1235,(R Z5425 u107 107),Z1235,Z1235⟩,⟨(R u45 Z2310 45),(R Z6449 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3372,(R Z7689 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z480 u12 12),Z4759,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5557,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u113 Z2549 113),(R Z6718 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩,⟨⟨(R u20 Z943 20),(R Z4871 u112 112),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u93 Z1591 93),(R Z5745 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2780,Z6887,Z2780,Z2780⟩,Z3854⟩,⟨⟨Z1122,Z5163,Z1122,Z1122⟩,⟨Z1945,Z6050,Z1945,Z1945⟩,⟨Z2956,(R Z7490 u92 92),Z2956,Z2956⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4212,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,Z5222,Z1164,Z1164⟩,⟨(R u103 Z2013 103),Z6118,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z3051 u107 107) u127 127),Z7531,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4536 u112 112),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z5468 u100 100) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2333 45),(R Z6510 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,Z7835,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z711 80),(R Z4803 u100 100),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1493 93),(R (R Z5611 u100 100) u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2605 113),(R Z6794 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3689⟩,⟨⟨(R u20 Z999 20),(R Z5067 u107 107),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1729,(R Z5809 u112 112),Z1729,Z1729⟩,⟨(R Z2835 u127 127),(R Z6971 u92 92),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3888⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4334,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1196,Z5256,Z1196,Z1196⟩,⟨Z2048,(R Z6246 u75 75),Z2048,Z2048⟩,⟨(R Z3208 u128 128),(R Z7582 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z363,(R Z4604 u112 112),Z363,Z363⟩,⟨Z1330,(R Z5501 u112 112),Z1330,Z1330⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6552,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3534⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4827,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1509 29),Z5661,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2705 u61 61),(R Z6821 u68 68),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3758⟩,⟨⟨(R u29 Z1044 29),(R Z5109 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,(R Z5974 u68 68),Z1819,Z1819⟩,⟨(R u64 Z2858 64),Z7082,(R u64 Z2858 64),(R u64 Z2858 64)⟩,Z4015⟩⟩,⟨⟨⟨Z247,Z4379,Z247,Z247⟩,⟨(R u20 Z1212 20),(R Z5294 u106 106),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2158 u44 44),(R Z6406 u92 92),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3318,(R Z7640 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z393 80),(R Z4702 u112 112),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1375,(R Z5536 u107 107),Z1375,Z1375⟩,⟨(R u113 Z2514 113),Z6654,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3593⟩,⟨⟨(R u20 Z898 20),Z4850,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u29 Z1556 29),(R Z5719 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2763,(R Z6846 u68 68),Z2763,Z2763⟩,Z3813⟩,⟨⟨Z1102,(R Z5142 u107 107),Z1102,Z1102⟩,⟨(R u109 Z1905 109),(R Z6012 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2891 u128 128),(R (R Z7240 u74 74) u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z4130⟩⟩,⟨⟨⟨Z292,(R Z4451 u112 112),Z292,Z292⟩,⟨Z1242,Z5432,Z1242,Z1242⟩,⟨(R u109 Z2315 109),Z6456,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3384,(R Z7718 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z531,Z4764,Z531,Z531⟩,⟨(R u20 Z1424 20),(R (R Z5572 u107 107) u112 112),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u113 Z2554 113),(R Z6725 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩,⟨⟨Z980,(R (R Z4884 u106 106) u112 112),Z980,Z980⟩,⟨(R u64 Z1624 64),(R Z5757 u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2784,(R Z6903 u74 74),Z2784,Z2784⟩,Z3866⟩,⟨⟨Z1133,(R (R Z5178 u107 107) u112 112),Z1133,Z1133⟩,⟨Z1949,Z6056,Z1949,Z1949⟩,⟨(R Z2967 u60 60),(R Z7501 u92 92),(R Z2967 u60 60),(R Z2967 u60 60)⟩,(R Z4169 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28420 ok28420)
