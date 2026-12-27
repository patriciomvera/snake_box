import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32521 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211591) (lf 6789068426640514777096) (lf 286725)) (node (lf 1351717) (lf 13087014990) (lf 1062957271447273520) (lf 1351717)) (node (lf 17114325175) (lf 9298023791147809767454) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 16912449614) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 3277175) (lf 9076861008551869251592) (lf 10268778629)) (node (lf 90673421238059478307602444) (lf 9297870665461944008728) (lf 8707908146763358076998) (lf 90673421238059478307602444)) (node (lf 128656485138570) (lf 94564443078700) (lf 128656485138570) (lf 128656485138570)) (node (lf 17248936173) (lf 747682759824424974) (lf 17248936173) (lf 17248936173))) (node (node (lf 99516071190675) (lf 1144000075715338268) (lf 828743699055116308) (lf 99516071190675)) (node (lf 101716973740197) (lf 9298113859841822457880) (lf 101716973740197) (lf 101716973740197)) (node (lf 103366625961301253300994070) (lf 864790089736650804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672658419772) (lf 90168208261156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5972893717) (lf 819754099167117364) (lf 1153011673150652452) (lf 5972893717)) (node (lf 105565532897432) (lf 7896071240443822080028) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 963875879145537600) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 891820488761327684) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3293523) (lf 9002749773083725561864) (lf 1335443)) (node (lf 127005875364007) (lf 1144030862041055299) (lf 1108013059601662000) (lf 127005875364007)) (node (lf 140750441922748) (lf 117658348077086) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 1144052852273938528) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797112474035109892) (lf 3506559) (lf 891789696731316236) (lf 9887797112474035109892)) (node (lf 25841409253391) (lf 783709903146827800) (lf 9445840970003470270552) (lf 25841409253391)) (node (lf 1728595) (lf 98967723868206) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1107970730014720014) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822122132367603810436) (lf 89620801650718) (lf 6125057705276382412822) (lf 7822122132367603810436)) (node (lf 31339772796967) (lf 7895918118056491204636) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 116560312827956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457101795695841518534718) (lf 828753601303609382) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 972878684850667668) (lf 12215148598) (lf 9002983975657512042532) (lf 972878684850667668)) (node (lf 1564827) (lf 963856087936253980) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 963875879816708160) (lf 8523620447) (lf 8523620447)) (node (lf 3309861) (lf 1130538759554515012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 891787497708060680) (lf 10000375941)) (node (lf 7046750217) (lf 16913031292) (lf 8560262128882793775160) (lf 7046750217)) (node (lf 97926681115943860034904130) (lf 95669054717996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040960235) (lf 882790748243132424) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 107212584878104) (lf 9076770938758344933388) (lf 9961593105863866925062)) (node (lf 3288719405) (lf 819738699897421848) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610133) (lf 95662746697774) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 1130531059751780372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615582834835) (lf 864785690951942188) (lf 7969822184643240591382) (lf 100615582834835)) (node (lf 135802102669463) (lf 6715398554930970476572) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564376788) (lf 9298023804341949300790) (lf 14564376788) (lf 14564376788)) (node (lf 141304291885248) (lf 101165472088112) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 990895282651873428) (lf 12885450816) (lf 7231952430489609371686) (lf 990895282651873428)) (node (lf 8389107765) (lf 138548935098396) (lf 8389107765) (lf 8389107765)) (node (lf 12987084341976450695256) (lf 14227767368) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3309873) (lf 1044953871208480856) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 8781532959386884407304) (lf 4765048839)) (node (lf 11611234443) (lf 7895909108658213191704) (lf 9002983993249698086980) (lf 11611234443)) (node (lf 117661100425350) (lf 7896071249239915102252) (lf 117661100425350) (lf 117661100425350)) (node (lf 1135037413930598572) (lf 738675560435449868) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 864776894858919964) (lf 7305793436785970806798) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 10201137176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 9298113871936450363438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310323383) (lf 972862741730230294) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7895918115861830975622) (lf 13087637548) (lf 7305658340891777351716) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 810733701276532764) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 117659958689846) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 135250333057072) (lf 3326217) (lf 3326217))) (node (node (lf 6510092319) (lf 5235114051) (lf 9445705834526858215462) (lf 6510092319)) (node (lf 4362592311) (lf 810734799445983262) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 786508) (lf 1990851) (lf 1990851)) (node (lf 3473723) (lf 1099008061853302892) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7305586267904576503816) (lf 1106053)) (node (lf 99517413499013) (lf 138551552344142) (lf 972886377069330480) (lf 99517413499013)) (node (lf 1581121) (lf 963857187447865374) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 9371909876321398472788) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3375485) (lf 9445399575458545303564) (lf 11476770955)) (node (lf 130303739076749) (lf 6715389545532692463640) (lf 9076861042636729712710) (lf 130303739076749)) (node (lf 12249052438445024641036) (lf 116559775957036) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2105583) (lf 882790748645785614) (lf 2105583) (lf 2105583))) (node (node (lf 117110136283283) (lf 878296495940796446) (lf 7305793440084505690132) (lf 117110136283283)) (node (lf 134702859493557) (lf 9298122867041077215256) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038389123694614) (lf 9371810779537410097204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664395965) (lf 891802896575283236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5973155865) (lf 98961281540148) (lf 8707691955289546227748) (lf 5973155865)) (node (lf 1007677) (lf 9371810766343270563868) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 1144019866924712000) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 972885282054144068) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3424597) (lf 6789149491433807593480) (lf 872488965)) (node (lf 1035923583015338118) (lf 1135024762163740739) (lf 1108019656671526960) (lf 1035923583015338118)) (node (lf 565315) (lf 1134993975838244894) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 698136016694919176) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 878287699444989976) (lf 8707691942095406694412) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 95667712540696) (lf 9076897092324469669996) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 819750796135940142) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1130494775867523092) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 10603749406) (lf 8560027923010472411158) (lf 1237015)) (node (lf 65424633159703) (lf 6420241642551826022428) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 12080382004) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099733975230) (lf 891803996086911014) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 237595) (lf 107215269199936) (lf 9076843009546522525732) (lf 237595)) (node (lf 2056371) (lf 7896161312436369653788) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 12885688384) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 972886381565771846) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 1107960283043069960) (lf 13221666949)) (node (lf 3825508361) (lf 1144052852273938499) (lf 8707908139066776682552) (lf 3825508361)) (node (lf 116561454579844) (lf 9371756731943835041836) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943787) (lf 972852292208517128) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 107212585041944) (lf 9445795892225754628108) (lf 11745222791)) (node (lf 1369129474381430828) (lf 100065759117336) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726248130400632852) (lf 963865983540887598) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 1153002877058244628) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171548823) (lf 94568939356204) (lf 8560172038198548529174) (lf 118208171548823)) (node (lf 105015642742935) (lf 783712102304301084) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564376728) (lf 100062001201206) (lf 14564376728) (lf 14564376728)) (node (lf 3219847) (lf 108862053597232) (lf 3219847) (lf 3219847))) (node (node (lf 2080563215) (lf 1144019866924638272) (lf 9445561719338782097446) (lf 2080563215)) (node (lf 12953559221) (lf 7084324430306089467934) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 17046683720) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 1153059507812696152) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 8560181037701221892104) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 9371648634557661675544) (lf 8781695121958818873412) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 94563235069996) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291503) (lf 828747552983023628) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 85767142006812) (lf 8707754993589701623822) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 963853888912982040) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 9371909855430677545006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050111280234678) (lf 1062934734277804054) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7896026205551422750854) (lf 864786796906020910) (lf 9002758795676143108132) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 819740898920677404) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 1144014369366736950) (lf 1827027) (lf 1827027)) (node (lf 3260685) (lf 1130511270958104632) (lf 3260685) (lf 3260685))) (node (node (lf 6510092313) (lf 117653516156995) (lf 9076861025044543668262) (lf 6510092313)) (node (lf 4228309039) (lf 9371756724247253647390) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 1144052852273938508) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 1108016360619688046) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 9076473698983914684424) (lf 1597573)) (node (lf 1026919682631049378) (lf 963886881576763476) (lf 1153030364848504880) (lf 1026919682631049378)) (node (lf 8657575993) (lf 1144001175227039774) (lf 8657575993) (lf 8657575993)) (node (lf 9003074085041038983332) (lf 139652204838996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7969732107153134878732) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 774702704026288152) (lf 9445840960107865620550) (lf 1062952877763674252)) (node (lf 12249124504285601103884) (lf 9371909854331165917228) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2105577) (lf 1130512367651176462) (lf 2105577) (lf 2105577))) (node (node (lf 99516071190661) (lf 864777994370547742) (lf 7969885233938512265236) (lf 99516071190661)) (node (lf 134702322458773) (lf 139648178307096) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 98962489573428) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513899808129212) (lf 1062939682415673380) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119307280507017) (lf 13087703092) (lf 8707745998485074772004) (lf 119307280507017)) (node (lf 94905178124558540946620442) (lf 85767142080540) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 12885540928) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 1130531062973005892) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 8560036922513145774088) (lf 2483134469)) (node (lf 3825524773) (lf 1597536) (lf 7969876246530466807864) (lf 3825524773)) (node (lf 1614019) (lf 9372080983420424912926) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 738675560167014408) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 774702703288090648) (lf 8707745985290935238668) (lf 95118293049477)) (node (lf 131403384971407) (lf 810731500911099928) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 864786791067549742) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798484) (lf 882786895388696596) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 30238650343447) (lf 1135014319085289502) (lf 7305658333195195957270) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 774704902915325980) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 139650057355316) (lf 53332287348761) (lf 53332287348761)) (node (lf 70927023841377) (lf 1044926383417786406) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1302683) (lf 107215269249088) (lf 9445831934216913190948) (lf 1302683)) (node (lf 9224227824150015983770) (lf 9371900838335818137628) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 139650862661696) (lf 17114587351) (lf 17114587351)) (node (lf 3457325) (lf 1062958374113345606) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 7969822176946659196936) (lf 1543577607)) (node (lf 7046897713) (lf 6420169582758764707864) (lf 7969885260326791331908) (lf 7046897713)) (node (lf 1630279) (lf 7896026213243641315372) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1062934733338279944) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171597) (lf 1135014318682636312) (lf 738668407435853838) (lf 1171597)) (node (lf 7717953587) (lf 864774696573861912) (lf 7717953587) (lf 7717953587)) (node (lf 119311307530389) (lf 1144009971320061998) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975260759) (lf 1130494776001740822) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488019) (lf 94563235029036) (lf 8560262110191096102934) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 9297942725255005323292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 963870381587415094) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 127553751547952) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459926) (lf 117660831105096) (lf 8781532975879558823974) (lf 999903581552459926)) (node (lf 12685058221) (lf 94568603549726) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 639052) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 1130534363923857512) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 8560262102494514708488) (lf 11208417415)) (node (lf 26941055082509) (lf 6715326495137909162008) (lf 9445795923012080205892) (lf 26941055082509)) (node (lf 48933166964745) (lf 954857684640301100) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 972862741059141644) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004497941) (lf 85768349966364) (lf 9076861011850404134926) (lf 29139004497941)) (node (lf 64325255864357) (lf 954846689524039704) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 138550143057966) (lf 65426915254343) (lf 65426915254343)) (node (lf 1024123) (lf 1107970730551590934) (lf 1024123) (lf 1024123))) (node (node (lf 31337759301653) (lf 954858784151855150) (lf 882795691481890852) (lf 31337759301653)) (node (lf 106115288719541) (lf 7896026204447548293148) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 105558351347776) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 1044936279022436408) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 1335372) (lf 972878680487821360) (lf 303139)) (node (lf 8523341871) (lf 100066161770526) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 1144030862041055310) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 1153059509691744372) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 7305649318299359805448) (lf 1597575)) (node (lf 1368103) (lf 14227767363) (lf 1108004263508508720) (lf 1368103)) (node (lf 141300197728441) (lf 10603839518) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 139652339056726) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932933) (lf 3383707) (lf 7305658327697637818380) (lf 42333143932933)) (node (lf 34637904994343) (lf 94568200896536) (lf 9076861052532334362712) (lf 34637904994343)) (node (lf 12322848423038629232654) (lf 138550008840236) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 1062934733740933134) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670533) (lf 86866519416862) (lf 8707908119275567382548) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 6641539521041959993372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 98962489589812) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186634747998) (lf 1107975678689460260) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 119309428007061) (lf 100060658950198) (lf 8707755005684329529380) (lf 119309428007061)) (node (lf 1548443) (lf 10469605404) (lf 1548443) (lf 1548443)) (node (lf 138553297895580) (lf 954868680561950784) (lf 138553297895580) (lf 138553297895580)) (node (lf 3522847) (lf 1130534361507938372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3178841) (lf 9076545756577952743432) (lf 9463472261)) (node (lf 3288653833) (lf 139646433230915) (lf 9445615772429915291704) (lf 3288653833)) (node (lf 1613893) (lf 783720898397323308) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 85221278351368) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 864774695835664408) (lf 8707754992490189996044) (lf 25840603750407)) (node (lf 1071952929991475342) (lf 98966247473176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610195) (lf 864786792409727022) (lf 64327403610195) (lf 64327403610195)) (node (lf 134706483601589) (lf 1130512368053829652) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 972859988790083606) (lf 47832447049751)) (node (lf 101717107957911) (lf 774704904257503260) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 7822284278442500816950) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067261) (lf 1130534359494672422) (lf 17249067261) (lf 17249067261))) (node (node (lf 1946329101) (lf 105564055797824) (lf 972868784883105830) (lf 1946329101)) (node (lf 4362575901) (lf 9371909845535072895004) (lf 4362575901) (lf 4362575901)) (node (lf 6510338137) (lf 139646433067080) (lf 6510338137) (lf 6510338137)) (node (lf 3440943) (lf 1130537660177088582) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 9445561702846107680776) (lf 2617368583)) (node (lf 3154485291) (lf 702645109585575960) (lf 9002902928456405270596) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 864785691287486508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 1130537656016338952) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 878296495806578716) (lf 8560036925811680657422) (lf 1204243)) (node (lf 12148170899) (lf 105563317338136) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 11677581358) (lf 119311307415701) (lf 119311307415701)) (node (lf 13798700558169410289718) (lf 882790749182656534) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532423) (lf 94568939520044) (lf 9076861016248450646038) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 810733699934355484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 116560447045686) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 130852286480432) (lf 3482023) (lf 3482023))) (node (node (lf 4362330141) (lf 1597512) (lf 8707755006783841157158) (lf 4362330141)) (node (lf 16980091053) (lf 783713203023888414) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 1144030862041055308) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 1130538761970434152) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3195253) (lf 8707908112678497615880) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 7822131139562495524888) (lf 8560262136579375169606) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 1135001672419475500) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 1071941932861472780) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 10469531676) (lf 8560027921910960783380) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 1143997876692172824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 819754093462863924) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056435) (lf 747687706351681572) (lf 2056435) (lf 2056435))) (node (node (lf 5972893719) (lf 11678277678) (lf 1062939679261065252) (lf 5972893719)) (node (lf 864792845495992472) (lf 864776895194464284) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 12885491776) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 1098979471933243419) (lf 3178773) (lf 3178773))) (node (node (lf 1351843) (lf 138551552344140) (lf 1153022668266995760) (lf 1351843)) (node (lf 12953575583) (lf 7822284265248361283614) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 1144031961552699470) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 8559919828922833928200) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 7969660047360073564168) (lf 90119)) (node (lf 3557138469) (lf 639043) (lf 1098986069003108400) (lf 3557138469)) (node (lf 12819226783) (lf 10603790366) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 17046683726) (lf 15638241445) (lf 15638241445))) (node (node (lf 83572078723204) (lf 3449251) (lf 9445804897225986129928) (lf 83572078723204)) (node (lf 95119232770189) (lf 9371657641756916432920) (lf 8781695123058330501190) (lf 95119232770189)) (node (lf 42336231399437) (lf 11543363628) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 1130494775464869902) (lf 1958125) (lf 1958125))) (node (node (lf 117108257235091) (lf 1144021518205829148) (lf 1098959680723877908) (lf 117108257235091)) (node (lf 134702591025331) (lf 9371900836136794882072) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 7896071253637961613364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658288700) (lf 137999715532836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945329673) (lf 864790088998453300) (lf 7231952429390097743908) (lf 48929945329673)) (node (lf 105565532881048) (lf 864776896805077020) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389402717) (lf 105559559340096) (lf 8389402717) (lf 8389402717)) (node (lf 3375389) (lf 891820486613844036) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3342675) (lf 9076536749378697986056) (lf 1597587)) (node (lf 127005338427527) (lf 117660831187030) (lf 1153049056546455600) (lf 127005338427527)) (node (lf 140750441922744) (lf 9298122870339612098590) (lf 140750441922744) (lf 140750441922744)) (node (lf 6912794663) (lf 139654889193596) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 972854491231944716) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 783709903281045528) (lf 8781713156148537688168) (lf 61026049777679)) (node (lf 5839167571) (lf 7084369475098456277038) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1130538755930636302) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309074) (lf 86867861594142) (lf 738672805482364950) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 711654509474201628) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 963869282746941492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358953151) (lf 1130504672680280102) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7969822186296669536392) (lf 12214362166) (lf 9445705833427346587684) (lf 7969822186296669536392)) (node (lf 2056383) (lf 85768350056476) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 117660629778496) (lf 6510338079) (lf 6510338079)) (node (lf 3326245) (lf 1153029265336860699) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 972852292208689160) (lf 11074117765)) (node (lf 3825606693) (lf 17046986878) (lf 9002983986652628320312) (lf 3825606693)) (node (lf 97926681079912863791333380) (lf 810742497369554988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 1130511267736879112) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480971) (lf 83568118751256) (lf 8707908114877520871436) (lf 10671480971)) (node (lf 35737416622125) (lf 819738700165857304) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 95663954657326) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 1062934734143586324) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118207768879251) (lf 878307491996762156) (lf 8781478923887937257494) (lf 118207768879251)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647448) (lf 9371810780636921724982) (lf 119311374647448) (lf 119311374647448)) (node (lf 3162371) (lf 138001057775664) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873420) (lf 13087801408) (lf 8560118003799113007142) (lf 990895282651873420)) (node (lf 4094009373) (lf 139648446742556) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 14362001480) (lf 942183) (lf 942183)) (node (lf 3326257) (lf 1130531064315183192) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9002893888271801679880) (lf 9597689991)) (node (lf 15772000427) (lf 702645111196188696) (lf 9076770969544670511172) (lf 15772000427)) (node (lf 126457193447558) (lf 864785692898099244) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 747682759690207244) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 878307490923020316) (lf 8560172033800502018062) (lf 14161191059)) (node (lf 1482805) (lf 1143997876692123672) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 963865984212058158) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310192311) (lf 1130522263792844822) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026205551489900690) (lf 1144008871808360492) (lf 7969741127546529169444) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 98966515908636) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 9298122883533751631926) (lf 1810635) (lf 1810635)) (node (lf 3178765) (lf 138005219033136) (lf 3178765) (lf 3178765))) (node (node (lf 4362313753) (lf 13086867532) (lf 8707908129171172032550) (lf 4362313753)) (node (lf 4362592303) (lf 810734799580200990) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 139646433230924) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 1108015261108060268) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 7969669054559328321544) (lf 1138821)) (node (lf 125906229502117) (lf 139646433083459) (lf 1044943972181000240) (lf 125906229502117)) (node (lf 8657575999) (lf 86867861667870) (lf 8657575999) (lf 8657575999)) (node (lf 16443547845) (lf 14227865684) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3391869) (lf 738667307924226060) (lf 13624254603)) (node (lf 846771849111306380) (lf 7084324427007554584600) (lf 9445804931310846591046) (lf 846771849111306380)) (node (lf 12249124496039062568972) (lf 9371900847131911159852) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248919785) (lf 882783600545136654) (lf 17248919785) (lf 17248919785))) (node (node (lf 86321931657349) (lf 783715955963707422) (lf 7969876226739257507860) (lf 86321931657349)) (node (lf 101716973625493) (lf 9371909843336049639448) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415315) (lf 12080185396) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445872513900345131228) (lf 1130512369127571492) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84122774184073) (lf 98962489499700) (lf 7305793448880598712356) (lf 84122774184073)) (node (lf 516147) (lf 963856087936204828) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 954868679756595264) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 972885279906660420) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 7231871349203642138632) (lf 1409359877)) (node (lf 1035927981061849222) (lf 786467) (lf 1153055653616320560) (lf 1035927981061849222)) (node (lf 581699) (lf 1144001175227203614) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1130481580922486792) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 734173610880778264) (lf 9445561705045130936332) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 9297942723055982067736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309199059) (lf 100067235512366) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415221) (lf 85222083657748) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 17044108140563) (lf 13087522846) (lf 8707601875600417259542) (lf 17044108140563)) (node (lf 93694038668630720082395158) (lf 6715389547731715719196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603593) (lf 1135006070466150452) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099197104318) (lf 1130512369261789222) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 253979) (lf 105558217089088) (lf 9445777891021384646692) (lf 253979)) (node (lf 1400987) (lf 954848889352650780) (lf 1400987) (lf 1400987)) (node (lf 8523604047) (lf 1135012667535917120) (lf 8523604047) (lf 8523604047)) (node (lf 3375405) (lf 1130522267014070342) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 1152996279987863560) (lf 13221798021)) (node (lf 7046897701) (lf 1144052856904466556) (lf 9445777902016500924472) (lf 7046897701)) (node (lf 125357547602052) (lf 7084369473998944649260) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234301610) (lf 1130522262853320712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745353871) (lf 10939990040) (lf 9076897039547911536652) (lf 11745353871)) (node (lf 1466419) (lf 9297978751853001097240) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 95663954690094) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298262528114529304756) (lf 1153059503249293332) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615582834823) (lf 94563100811308) (lf 8707745990788493377558) (lf 100615582834823)) (node (lf 135802505322663) (lf 7822203199355556839452) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564360344) (lf 12214435894) (lf 14564360344) (lf 14564360344)) (node (lf 3227907) (lf 138001997414448) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572064459407374) (lf 13086851144) (lf 7305793449980110340134) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 774706002426953758) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1144052852273938504) (lf 1925349) (lf 1925349)) (node (lf 3473717) (lf 1062977065811017832) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 8781541966586139164680) (lf 10134610055)) (node (lf 1417261) (lf 6346391613663047041048) (lf 9076843027138708570180) (lf 1417261)) (node (lf 57729259987013) (lf 11543314476) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438094895) (lf 882790748511567884) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 107212853329948) (lf 8560262105793049591822) (lf 1220629)) (node (lf 64324987412517) (lf 10201169944) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834291348) (lf 11677728814) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1112522164304265398) (lf 1071941933532561430) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1253401) (lf 107214061240366) (lf 9076545771971115532324) (lf 1253401)) (node (lf 35737953542169) (lf 819740899189112860) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 138550679928886) (lf 1827019) (lf 1827019)) (node (lf 3293453) (lf 891813891691561016) (lf 3293453) (lf 3293453))) (node (node (lf 1297071879068287000) (lf 10939531340) (lf 9076897053841562697766) (lf 1297071879068287000)) (node (lf 4228309023) (lf 819741998700740638) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 116554675683406) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 1130538762775740532) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 6125057697579801018376) (lf 1138823)) (node (lf 1026915284114751620) (lf 116554675683395) (lf 1044953867785797680) (lf 1026915284114751620)) (node (lf 8657575985) (lf 954849988058923038) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 9372081013107238862932) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3506557) (lf 8560027917512914272268) (lf 1155085)) (node (lf 8707709974640019669132) (lf 7822194189957278826520) (lf 8707908156658962727000) (lf 8707709974640019669132)) (node (lf 61028197556295) (lf 11543511084) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753462198504) (lf 972862741193359374) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 117108257235077) (lf 878307491057238046) (lf 8560181044298291658772) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 9372080980121890029592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 12080218164) (lf 135804116164807) (lf 135804116164807)) (node (lf 9335178535360133824700) (lf 1130533259848810532) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119309428007063) (lf 1144013269854871604) (lf 9002893903664964468772) (lf 119309428007063)) (node (lf 1564861) (lf 954848888547278876) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 1135012667535769664) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 1062957274601717828) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 8707610875103090622472) (lf 4630618117)) (node (lf 2617548809) (lf 138549404860512) (lf 8560172056890246201400) (lf 2617548809)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1130493675550572552) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 878296495538143256) (lf 9445615748240659480588) (lf 774704907278172292)) (node (lf 131403384938639) (lf 7822230218754297856024) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 864786791201767470) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724904574675183108148) (lf 882790749048438804) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836387863) (lf 1144001175226966046) (lf 7969741119849947774998) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 774704903049543708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 9372080995515052818484) (lf 48934106505241) (lf 48934106505241)) (node (lf 70927023841345) (lf 1130531060959739942) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1269907) (lf 954868679756505152) (lf 828753594659766310) (lf 1269907)) (node (lf 1548349) (lf 963856088607408156) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 9372081002112122585152) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 1130533262130511942) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 8560117987306438590472) (lf 2617319431)) (node (lf 7046832137) (lf 6641530511643681980440) (lf 8560181070686570725444) (lf 7046832137)) (node (lf 47834058006599) (lf 819749696624312364) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788191944845590572) (lf 1130533257969762312) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171593) (lf 734173611149213724) (lf 9002749776382260445198) (lf 1171593)) (node (lf 3691405331) (lf 7822284261949826400280) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 954858784151945262) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260727) (lf 85222217875478) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118208171532435) (lf 107213927071788) (lf 9076770944255903072278) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 9371729701549977747484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 100062001217590) (lf 761883) (lf 761883)) (node (lf 3326211) (lf 138004279394352) (lf 3326211) (lf 3326211))) (node (node (lf 999903581552459918) (lf 589859) (lf 9002893904764476096550) (lf 999903581552459918)) (node (lf 12685058205) (lf 6715398556030482104350) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 116554675683404) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 1099005862830047336) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3162479) (lf 9002983960264349253640) (lf 13355901063)) (node (lf 59926672416805) (lf 7084261376612771282968) (lf 9445804930211334963268) (lf 59926672416805)) (node (lf 57729259986953) (lf 963864884029259820) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718439) (lf 1044920335097200652) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190542357) (lf 107212853477404) (lf 6125057704176870785044) (lf 46731190542357)) (node (lf 64325255864341) (lf 963853888912998424) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 139649654702126) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 1130538756467507222) (lf 1040507) (lf 1040507))) (node (node (lf 48929945346069) (lf 954870335063883822) (lf 891802890870849572) (lf 48929945346069)) (node (lf 101717107974297) (lf 100066027552796) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 954868679756546112) (lf 2056403) (lf 2056403)) (node (lf 3260687) (lf 1130531062167699512) (lf 3260687) (lf 3260687))) (node (node (lf 319523) (lf 622659) (lf 1044936275599491120) (lf 319523)) (node (lf 8523341855) (lf 9297978755151535980574) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 117654187327566) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 1153056753127964699) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 7969732104954111623176) (lf 1204363)) (node (lf 3691372583) (lf 14228676692) (lf 1153040260453302320) (lf 3691372583)) (node (lf 106115624304824) (lf 1144001175227056158) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 9372081014206750490710) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217674757) (lf 3408255) (lf 8560036924712169029644) (lf 42334217674757)) (node (lf 26941189316623) (lf 9297933715856727310360) (lf 9076870059731589120088) (lf 26941189316623)) (node (lf 12322920488879339945998) (lf 139649520484396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 1130533258372415502) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136348821) (lf 107212987531294) (lf 9003056024455457079316) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 7084261378811794538524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 12080234548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634747966) (lf 1153059504323035172) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 119309428007049) (lf 100060793167926) (lf 9076689887159191650340) (lf 119309428007049)) (node (lf 2056381) (lf 1134992876326453276) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 116561118134336) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 1098986069003108379) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 9445480638052814864392) (lf 10000343173)) (node (lf 7046832167) (lf 16912449571) (lf 8560181064089500958776) (lf 7046832167)) (node (lf 46734412161093) (lf 7822203208151649861676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353597059760200) (lf 137997836484616) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43432789794823) (lf 878307490654584856) (lf 9445624755439914237964) (lf 43432789794823)) (node (lf 1071961176664260750) (lf 9297969744653746339864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 105564793733166) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 972862741596012564) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84022336846697872777953286) (lf 810742495423397932) (lf 1044917583901753366) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 94568469331996) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287234073) (lf 7896071254737473241142) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304359002305) (lf 1130537658029604902) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 85837127663780156267462668) (lf 105559559266368) (lf 1044926379994775590) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 10469769244) (lf 8389140541) (lf 8389140541)) (node (lf 8657838175) (lf 639048) (lf 8657838175) (lf 8657838175)) (node (lf 3457327) (lf 1107994370387132486) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 7305793433487435923464) (lf 4764852231)) (node (lf 3020251147) (lf 702645109854011416) (lf 9445624786226239815748) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 864785691555921964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 1130538755527983112) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 1044913185855242254) (lf 1543675923)) (node (lf 16308936883) (lf 9298023787849274884120) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771093) (lf 1144009971320078382) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310421719) (lf 1130511268676403222) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782210711) (lf 94564442988588) (lf 9445840933719586553878) (lf 118209782210711)) (node (lf 1515577) (lf 810733700068573212) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 9298113876334496874550) (lf 1007699) (lf 1007699)) (node (lf 3514795) (lf 138004682096688) (lf 3514795) (lf 3514795))) (node (node (lf 6509813789) (lf 138546787188803) (lf 8560262118987189125158) (lf 6509813789)) (node (lf 16980091037) (lf 95668115193886) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 117654187327564) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 1153059508886437992) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899151881) (lf 3277173) (lf 8781695088973470040072) (lf 4899151881)) (node (lf 90673421238059478307651620) (lf 7895918115857467949080) (lf 8707836089169320017990) (lf 90673421238059478307651620)) (node (lf 57730333745161) (lf 1144008871808434220) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452463) (lf 1152998479011733516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980732527781374738436) (lf 13087506460) (lf 747678905225494548) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 7896161310237346398232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 819754094670823476) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056427) (lf 1130494776941264932) (lf 2056427) (lf 2056427))) (node (node (lf 48932092846103) (lf 11677491246) (lf 1071946878650023972) (lf 48932092846103)) (node (lf 105565532897460) (lf 864776895462899740) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956932425629850) (lf 1144019866924679232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 1130537659237564472) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 139646433067075) (lf 891820483057057840) (lf 1368227)) (node (lf 17114341567) (lf 7896071241543333707806) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 786510) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 6124958618387998687240) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 6051207670890045292552) (lf 155659)) (node (lf 6778363941) (lf 1597518) (lf 1107993268392067120) (lf 6778363941)) (node (lf 17114325167) (lf 86866653708318) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 117661971955796) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3187075) (lf 9076897037348888281096) (lf 1006739467)) (node (lf 130303739125901) (lf 6420241640352802766872) (lf 9076843028238220197958) (lf 130303739125901)) (node (lf 59928551661581) (lf 1144008871808450604) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936169) (lf 85221681004558) (lf 17248936169) (lf 17248936169))) (node (node (lf 99516339626131) (lf 774708756708950046) (lf 7969822183543728963604) (lf 99516339626131)) (node (lf 99517816152213) (lf 963853889584152600) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 864790090944610356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 114852675792889672121417788) (lf 828752501791981604) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3825410057) (lf 107214463893556) (lf 7305739405685070168100) (lf 3825410057)) (node (lf 516157) (lf 105563585773596) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 12885524544) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 1130512371275055172) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 9445471630853560107016) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 14362001475) (lf 1108015258624950320) (lf 819750800901554310)) (node (lf 140750441906360) (lf 9371909846634584522782) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 698134917183275016) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246859) (lf 107212852977692) (lf 1098955282677366796) (lf 10537246859)) (node (lf 91276186993368266130636814) (lf 7895990173451506008088) (lf 9076861061328427384936) (lf 91276186993368266130636814)) (node (lf 5839151123) (lf 819750794927980590) (lf 5839151123) (lf 5839151123)) (node (lf 16577880243) (lf 698140415546802196) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230218758660702340) (lf 107212987695134) (lf 6789140491931134230550) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 86871887822876) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 117659824472116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 882796796832153638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 972878684850667656) (lf 13087719478) (lf 8707908128071660404772) (lf 972878684850667656)) (node (lf 1466539) (lf 10469621788) (lf 1466539) (lf 1466539)) (node (lf 6376054863) (lf 9298122889031309770816) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 1153059506470518852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 1044909887320358920) (lf 13221601413)) (node (lf 3288637449) (lf 17046683715) (lf 9076770962947600744504) (lf 3288637449)) (node (lf 97926681115941660810297348) (lf 98967589650476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 891797947497889800) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 954846689523949592) (lf 9445777877827245113356) (lf 11745222795)) (node (lf 4362477615) (lf 7896026202248525037592) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632900) (lf 11677532206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 1071941933398343700) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87421443301511) (lf 107213927022636) (lf 7305793441184017317910) (lf 87421443301511)) (node (lf 135801968418983) (lf 783712101901647900) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311374647448) (lf 12214403126) (lf 119311374647448) (lf 119311374647448)) (node (lf 3187075) (lf 107762541953072) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 1135012667535679552) (lf 8707691956389057855526) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 9372080982320913285148) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 786504) (lf 843811) (lf 843811)) (node (lf 3375413) (lf 1062968269717995608) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 9445615746041636225032) (lf 10134560903)) (node (lf 11745452171) (lf 85772107743256) (lf 9445705851019532632132) (lf 11745452171)) (node (lf 1035945575395639430) (lf 105564659515436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324303) (lf 85221546786828) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 107212853280796) (lf 8707745986390446866446) (lf 12013723795)) (node (lf 31339638579237) (lf 83568118824984) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 117659421818926) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050111280365782) (lf 1044920335768289302) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7896026202252887867526) (lf 810743594935025710) (lf 8560036937906308562980) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 9371756723147742019612) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 9371909859828724056118) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 140754333728816) (lf 3195149) (lf 3195149))) (node (node (lf 6509797401) (lf 116553870311491) (lf 9003056034351061729318) (lf 6509797401)) (node (lf 4362592287) (lf 810734800788160542) (lf 4362592287) (lf 4362592287)) (node (lf 1597603) (lf 16912449612) (lf 1597603) (lf 1597603)) (node (lf 3522875) (lf 1130538762238869612) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 8781325793804024987656) (lf 1204357)) (node (lf 125906229436549) (lf 139651063988302) (lf 1062958370958917680) (lf 125906229436549)) (node (lf 4362543153) (lf 10603823134) (lf 4362543153) (lf 4362543153)) (node (lf 16443547813) (lf 1144030862041153620) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3416479) (lf 6789140486433576091660) (lf 11476787339)) (node (lf 1062952877763674276) (lf 774702703623634968) (lf 9076897071433748742214) (lf 1062952877763674276)) (node (lf 12249124504285601153036) (lf 963864884700430380) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941737) (lf 1130511268139532302) (lf 1941737) (lf 1941737))) (node (node (lf 99516339658901) (lf 810734798842003486) (lf 8560172037099036901396) (lf 99516339658901)) (node (lf 134702591025317) (lf 10201333784) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1144013269854912564) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131196) (lf 1044925283906158628) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715094462613) (lf 12080930868) (lf 7969876235535350530084) (lf 101715094462613)) (node (lf 516123) (lf 10469572636) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 963875879145553984) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 1130522266879852612) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 7305658325498614562824) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1335392) (lf 1153056753127964720) (lf 8486322024707295297670)) (node (lf 614467) (lf 138549069316126) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 1130484879457419272) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988677) (lf 711652308504789016) (lf 7305793435686459179020) (lf 11610988677)) (node (lf 96218744414351) (lf 6715425574329711493144) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 9371765740242601426990) (lf 14295916691) (lf 14295916691)) (node (lf 68727329300533) (lf 137998641790996) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47830433718291) (lf 1134996726899245086) (lf 9002749780780306956310) (lf 47830433718291)) (node (lf 93696104730989123407855654) (lf 7084324429206577840156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 1144013269855109172) (lf 48934106603545) (lf 48934106603545)) (node (lf 9408965512754617893054) (lf 972868789379727398) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 221203) (lf 107215269232704) (lf 9076861023945032040484) (lf 221203)) (node (lf 2056363) (lf 116558702215196) (lf 2056363) (lf 2056363)) (node (lf 6375989279) (lf 1144019866924875840) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 1044943975603830854) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3375457) (lf 7231952413996934955016) (lf 1105927)) (node (lf 7046733833) (lf 5829873772398985314328) (lf 9076861034940148318264) (lf 7046733833)) (node (lf 1026937276495052932) (lf 819749695416352812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 1044920334828765192) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 10201096216) (lf 6051207674188580175886) (lf 783713206178758790)) (node (lf 3691421747) (lf 864774696171208728) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 11677564974) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135041811574325428) (lf 738675561106538518) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118207768879239) (lf 107213927055404) (lf 8560181045397803286550) (lf 118207768879239)) (node (lf 135801968320663) (lf 7895990175650529263644) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1135007169977614390) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 118757658394672) (lf 3260675) (lf 3260675))) (node (node (lf 855771350710796430) (lf 116553870278723) (lf 7969876236634862157862) (lf 855771350710796430)) (node (lf 12953559197) (lf 7822194193255813709854) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 117653516173388) (lf 1990885) (lf 1990885)) (node (lf 3506485) (lf 1130533264412213352) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 9002902895471056437256) (lf 11208351879)) (node (lf 26941055131685) (lf 6420178589958019465240) (lf 9445777908613570691140) (lf 26941055131685)) (node (lf 40136939708425) (lf 1144008871808401452) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 891797947766325260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 29138736029715) (lf 963877533110681628) (lf 9076770939857856561166) (lf 29138736029715)) (node (lf 64324987412501) (lf 1134990677303197720) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 1135002771931267118) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 1098963531296833558) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1677910037) (lf 95662612439086) (lf 9445480653445977653284) (lf 1677910037)) (node (lf 3825639449) (lf 819740899323330588) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 139650191573046) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 1130512370469748792) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471254331416) (lf 6443073603) (lf 882806686598234160) (lf 1297089471254331416)) (node (lf 8523341879) (lf 7896026205547059920926) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 14227767374) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 1153055653616320539) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 738665108900970504) (lf 1204359)) (node (lf 1026919682161262724) (lf 116561319559252) (lf 1062968266563715120) (lf 1026919682161262724)) (node (lf 96718788228421268288241712) (lf 963857187447881758) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449944167) (lf 14362083414) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 3539325) (lf 9002749775282748817420) (lf 42333143932939)) (node (lf 1062952877763625100) (lf 7895981166252251250712) (lf 9003056061838852423768) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 1135001672419639340) (lf 61028197523471) (lf 61028197523471)) (node (lf 1990771) (lf 1044920335231418382) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 107212987498526) (lf 8560262109091584475156) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 1135006070465986612) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089087) (lf 1071946881670430756) (lf 2089087) (lf 2089087))) (node (node (lf 101715094446217) (lf 878307492667850806) (lf 7969885242734605287460) (lf 101715094446217)) (node (lf 1548467) (lf 963856087936237596) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 1144019866924728384) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 1130533261996294212) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 8781397851398063046664) (lf 2483200005)) (node (lf 7046750245) (lf 138546787385411) (lf 8707746009480191049784) (lf 7046750245)) (node (lf 1663171) (lf 7084333445201925619756) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 747682759421771784) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 783709902542848024) (lf 7969885229540465754124) (lf 1171471)) (node (lf 855780147877691534) (lf 7896017195049270280216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 7822284274044454305838) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 1130511268542185492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447000599) (lf 783720904101576748) (lf 882787994900496406) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 7822194192156302082076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 864791189114060854) (lf 53332287332425) (lf 53332287332425)) (node (lf 70927023611969) (lf 1062940781927301158) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1269899) (lf 963877535526600768) (lf 882796790993518630) (lf 1269899)) (node (lf 4362575925) (lf 117658213859356) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 5235114056) (lf 17114587295) (lf 17114587295)) (node (lf 3359023) (lf 1071965573368102982) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 8707691939896383438856) (lf 4764803079)) (node (lf 7046897673) (lf 6715317487938654404632) (lf 8707755023276515573828) (lf 7046897673)) (node (lf 56630687948871) (lf 100067101294636) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429720636300764741676) (lf 1071941932593037320) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155209) (lf 711654507528044572) (lf 747675606690611214) (lf 1155209)) (node (lf 7717969971) (lf 7896071238244798824472) (lf 7717969971) (lf 7717969971)) (node (lf 121510599237781) (lf 963865983540903982) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975162423) (lf 137998776008726) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118209782145171) (lf 954857684640227372) (lf 8707908120375079010326) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 6715425576528734748700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 12214452278) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 129752774836272) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140077751713934) (lf 1335368) (lf 7969885243834116915238) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 783713201815928862) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 14227767372) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 1130537662458789992) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 9076770936559321677832) (lf 13356032135)) (node (lf 59926672416781) (lf 711652309108768792) (lf 9445831951809099235396) (lf 59926672416781)) (node (lf 57730333745221) (lf 94564443062316) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 1130531059214909452) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 10469269532) (lf 738671705970737172) (lf 46732801155093)) (node (lf 64324987297813) (lf 10201186328) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 7084369478396991160372) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072827) (lf 1153059503383511062) (lf 2072827) (lf 2072827))) (node (node (lf 1677910025) (lf 95668451147822) (lf 972867685371478052) (lf 1677910025)) (node (lf 106115288719513) (lf 9297978754052024352796) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 963875879145504832) (lf 1728667) (lf 1728667)) (node (lf 3293455) (lf 1062950677531951160) (lf 3293455) (lf 3293455))) (node (node (lf 352291) (lf 1597516) (lf 1062950674377408560) (lf 352291)) (node (lf 12953575607) (lf 864777994974527518) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 14362001486) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 1153059509825962102) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 8560027915313891016712) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1135023662652096579) (lf 1062977062656868400) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 116558836432926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 16912449632) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 3441023) (lf 9445480640251838119948) (lf 42334217805837)) (node (lf 61026184060967) (lf 9371720692151699734552) (lf 9076897081329353392216) (lf 61026184060967)) (node (lf 12322920488879339913230) (lf 9372080991117006307372) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 1071941932995690510) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136283269) (lf 86866653634590) (lf 9076861015148939018260) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 711654508132024348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1135006070466002996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186634616894) (lf 91269867372582) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 828746454143238280) (lf 954863182198366262) (lf 8560262117887677497380) (lf 828746454143238280)) (node (lf 1564851) (lf 1144000075715411996) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 9298113881832055013440) (lf 6510338135) (lf 6510338135)) (node (lf 3277089) (lf 1098986069473263684) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3277145) (lf 828737101985349640) (lf 11074084997)) (node (lf 3825524745) (lf 16912769148) (lf 8707755016679445807160) (lf 3825524745)) (node (lf 55530505183301) (lf 7895990184446622285868) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638249700) (lf 828747552714588168) (lf 15638249700) (lf 15638249700))) (node (node (lf 43433863667727) (lf 107212584845336) (lf 8560262104693537964044) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 9371756720948718764056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 9298023799943902789678) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 1130522263658627092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84023517438318590189256710) (lf 819749701120606252) (lf 1098960780235505686) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 9297933718055750565916) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691760790363645214744) (lf 864791190456238134) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067201) (lf 1130538757541249062) (lf 17249067201) (lf 17249067201))) (node (node (lf 846763051944411276) (lf 107215269396544) (lf 1098969576328527910) (lf 846763051944411276)) (node (lf 4094074925) (lf 1134992876326617116) (lf 4094074925) (lf 4094074925)) (node (lf 8657838173) (lf 138546787237960) (lf 8657838173) (lf 8657838173)) (node (lf 3506479) (lf 1130538759688732742) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 7969876220142187741192) (lf 2617434119)) (node (lf 7181033515) (lf 702645109988229144) (lf 8560262135479863541828) (lf 7181033515)) (node (lf 127008023044231) (lf 864785691690139692) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676909) (lf 1153059502443986952) (lf 15906676909) (lf 15906676909))) (node (node (lf 82814444134824463330082835) (lf 878301993364799516) (lf 1107963581577953294) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 9371810764144247308312) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 954858784957300782) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421687) (lf 891797948437413910) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145159) (lf 107213927219244) (lf 747687701318516772) (lf 118209782145159)) (node (lf 35737953558581) (lf 7822230220953321111580) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 9371900852629469298742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 134150821412912) (lf 3547567) (lf 3547567))) (node (node (lf 4362330137) (lf 138551552344136) (lf 9002983976757023670310) (lf 4362330137)) (node (lf 9298023808193998979228) (lf 9371729702649489375262) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925315) (lf 14362001484) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 1071986464089030764) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143286557491204) (lf 3309941) (lf 9076842994153359736840) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 711652310450946072) (lf 9002983994349209714758) (lf 90673421238059478307651596)) (node (lf 12101532535098123517960) (lf 954857684640317484) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1144045712696983726) (lf 698140415144149006) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840614172431630340) (lf 1134996726765027356) (lf 7305658332095684329492) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 954846690329395224) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426780905495) (lf 100067638165556) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 90163174998043) (lf 2072701) (lf 2072701))) (node (node (lf 1677893641) (lf 13087653934) (lf 1098968476816900132) (lf 1677893641)) (node (lf 864792845495992472) (lf 864776895597117468) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 105558351380544) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 1130538758749208632) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 116553870327875) (lf 972885277557686320) (lf 1400995)) (node (lf 12819292335) (lf 864777996316704798) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 138546787385422) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 639585917098639368) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 6124994647185017716744) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 138546787237955) (lf 1153029265336860720) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 954849988058906654) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 9298122900026426048596) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3219847) (lf 9445831918823750402056) (lf 9597722763)) (node (lf 103915460010125) (lf 6641602569237720039448) (lf 9445777909713082318918) (lf 103915460010125)) (node (lf 12249124504285601153092) (lf 954857685445673004) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958121) (lf 137998239137806) (lf 1958121) (lf 1958121))) (node (node (lf 117108525670547) (lf 774706001822973982) (lf 9445561709443177447444) (lf 117108525670547)) (node (lf 103916265447589) (lf 117657945423896) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 105565196386356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852565098911132447113276) (lf 882795697320525860) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972893705) (lf 98961147322420) (lf 8560118002699601379364) (lf 5972893705)) (node (lf 499739) (lf 9298023790048298139676) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 1135012667535753280) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 972885277557686299) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3391829) (lf 747672308155727880) (lf 1089541)) (node (lf 1035927981531652258) (lf 14362894422) (lf 1108016358136594480) (lf 1035927981531652258)) (node (lf 1597507) (lf 10603986974) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 1130480481410842632) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988683) (lf 734172511369134104) (lf 1152998479011119116) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 783709904489005080) (lf 9076897090125446414440) (lf 91277957943850287122169894)) (node (lf 102158438002440724053245970) (lf 7896026214343152943150) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 747682760227078164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957885309060) (lf 10940039198) (lf 7969732112650693017622) (lf 7822230220957885309060)) (node (lf 30239992635415) (lf 9297870667660967264284) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 9371909858729212428340) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106302) (lf 1130511269750145062) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 972878684850651272) (lf 1135007169977540662) (lf 9003056033251550101540) (lf 972878684850651272)) (node (lf 1466523) (lf 1144000075715428380) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 9371909865326282195008) (lf 8523604055) (lf 8523604055)) (node (lf 3309863) (lf 972886377069330459) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 1098953083654111240) (lf 11074183301)) (node (lf 7046832165) (lf 17047249022) (lf 9445705844422462865464) (lf 7046832165)) (node (lf 125358554259650) (lf 9297969755648862617644) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943819) (lf 1130512367248523272) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480967) (lf 89620398997528) (lf 9076861010750892507148) (lf 10671480967)) (node (lf 4362477613) (lf 819738701508034584) (lf 4362477613) (lf 4362477613)) (node (lf 102762089264516544363790356) (lf 954858784151928878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513849524) (lf 1130537656821645332) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985504407) (lf 94563100622883) (lf 7969876227838769135638) (lf 100615985504407)) (node (lf 135801968418967) (lf 783712102170083356) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311374647448) (lf 963870381587398710) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195139) (lf 138001863180336) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1135014321366990912) (lf 9002839861568947552294) (lf 1302559)) (node (lf 8389107741) (lf 6420241643651337650206) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 16912449608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 1130537661385048152) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 7969885227341442498568) (lf 11208302727)) (node (lf 15772016811) (lf 9297861658262689251352) (lf 8707908145663846449220) (lf 15772016811)) (node (lf 1035945575395639430) (lf 9371810775139363586092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324271) (lf 137998104920076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 107212853313564) (lf 8560181040999756775438) (lf 14161207443)) (node (lf 31339638579221) (lf 954846689524023320) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 9298122879135705120814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050111280365750) (lf 1130531059885998102) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7896026205551489900678) (lf 819750800632234030) (lf 8707610890496253411364) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 7084369465202851627036) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 12214599734) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 882806692436803640) (lf 3244301) (lf 3244301))) (node (node (lf 6510092317) (lf 116561319460940) (lf 9445777892120896274470) (lf 6510092317)) (node (lf 8523358271) (lf 98966650126366) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 17046683724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1153059509154873452) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 9002686722688942260232) (lf 1335429)) (node (lf 810742502000967812) (lf 963886874261880899) (lf 1107994367903711280) (lf 810742502000967812)) (node (lf 70922862534705) (lf 1134993975838081054) (lf 70922862534705) (lf 70922862534705)) (node (lf 15369543845) (lf 138552693194836) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3441021) (lf 7305649320498383061004) (lf 13624270987)) (node (lf 1062944631225090188) (lf 774702703892070424) (lf 9445831952908610863174) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 117659287601196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105581) (lf 891797947900542990) (lf 2105581) (lf 2105581))) (node (node (lf 117108525703317) (lf 864780749256523806) (lf 8707745989688981749780) (lf 117108525703317)) (node (lf 134702591025301) (lf 138548666662936) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 954862082686812212) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345000124) (lf 1130531060825522212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101715094462601) (lf 12080144436) (lf 8560172045895129923620) (lf 101715094462601)) (node (lf 417835) (lf 1144000075715379228) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 105559559356480) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 1044942876092203076) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 7969741112153366380552) (lf 1409392645)) (node (lf 3288653861) (lf 786499) (lf 7305793459875714990136) (lf 3288653861)) (node (lf 680003) (lf 139648580960286) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1130485978969063432) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 878288798956634136) (lf 8560172032700990390284) (lf 11611119757)) (node (lf 131403384971431) (lf 7084360455804573614104) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 864786790799114286) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1130504671472320532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17044108140551) (lf 1134993975838007326) (lf 747680004737122326) (lf 17044108140551)) (node (lf 93696104730989123407855638) (lf 774704902646890524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 138550545711156) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105473) (lf 1130522264866586662) (lf 2105473) (lf 2105473))) (node (node (lf 1286299) (lf 105558351306816) (lf 9076897052742051069988) (lf 1286299)) (node (lf 2056347) (lf 9298113862040845713436) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 138551351017536) (lf 8523603999) (lf 8523603999)) (node (lf 3440941) (lf 1130531063107223622) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 7305739390291907379208) (lf 1006706695)) (node (lf 3825606665) (lf 6346382606463792283672) (lf 9445831945212029468728) (lf 3825606665)) (node (lf 1026937276495052932) (lf 7822239236948668891180) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478797) (lf 1130531058946473992) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722761) (lf 13087473688) (lf 6789077437138304417806) (lf 9597722761)) (node (lf 3557187603) (lf 864774696439644184) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400518164) (lf 1135002771931103278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 747682760361295894) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 94568939372588) (lf 8707754997987748134934) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 95667980976156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 954863182198456374) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 138003205521456) (lf 3293443) (lf 3293443))) (node (node (lf 999886538786652302) (lf 116561319460936) (lf 8707745999584586399782) (lf 999886538786652302)) (node (lf 16980123837) (lf 774706003769131038) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 6443089996) (lf 1876163) (lf 1876163)) (node (lf 3522869) (lf 1071984265065775208) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 9445624753240890982408) (lf 13355835527)) (node (lf 24741897609229) (lf 6641539518842936737816) (lf 9076861041537218084932) (lf 24741897609229)) (node (lf 57730333745223) (lf 94563235102764) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718443) (lf 1130512367516958732) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465171) (lf 89620667432988) (lf 8707908115977032499214) (lf 29139004465171)) (node (lf 31339638464533) (lf 1143997876692156440) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 1144009971320225838) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 1130537656955863062) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 107214061289518) (lf 828752495148138532) (lf 13745439023113)) (node (lf 4362543129) (lf 7822239228152575868956) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 105558217130048) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 1130522266074546232) (lf 3211535) (lf 3211535))) (node (node (lf 1297089473536049176) (lf 13087014988) (lf 891813885987192880) (lf 1297089473536049176)) (node (lf 4228243487) (lf 819742000042917918) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 1135023662652096590) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 1153055653616377972) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 6789140484234552836104) (lf 1335431)) (node (lf 8412526040113556504708) (lf 14228414548) (lf 1098997064119550000) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 86867861684254) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986815079) (lf 138552827412566) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217674763) (lf 3359103) (lf 747674507178983436) (lf 42334217674763)) (node (lf 1433647) (lf 774702705234247704) (lf 9076843038133824847960) (lf 1433647)) (node (lf 12322920488879339946054) (lf 1144008871808598060) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986913395) (lf 1130531059349127182) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 89620801486878) (lf 9002983966861419020308) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 6420178592157042720796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1144013269854945332) (lf 135804653068487) (lf 135804653068487)) (node (lf 70927023792239) (lf 1130534359360454692) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 119307280490633) (lf 107214598111286) (lf 8560181053094384680996) (lf 119307280490633)) (node (lf 1548459) (lf 85768350040092) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 7896161332227578953792) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 1071964473856475204) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 9002758780282980319240) (lf 4630683653)) (node (lf 3825606695) (lf 138551552344160) (lf 9002893914660080746552) (lf 3825606695)) (node (lf 1728707) (lf 783720898263105580) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1130494775062216712) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750411) (lf 864780748853870616) (lf 8560181039900245147660) (lf 25840603750411)) (node (lf 1071961176664260774) (lf 810731502253277208) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369477) (lf 7896071250339426730030) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576181) (lf 891797948303196180) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327059) (lf 783720897659125804) (lf 891795194289455126) (lf 30238650327059)) (node (lf 101717107957927) (lf 7895981168451274506268) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 864791189248278582) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926889394241) (lf 1071947981182058534) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1286173) (lf 105559559241763) (lf 891803990382477350) (lf 1286173)) (node (lf 4362575917) (lf 9298122869240100470812) (lf 4362575917) (lf 4362575917)) (node (lf 139652943757470) (lf 622664) (lf 139652943757470) (lf 139652943757470)) (node (lf 3408175) (lf 1130534361642156102) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 8781478916191355863048) (lf 1543626759)) (node (lf 1400875) (lf 7084252369413516525592) (lf 8781541999571487998020) (lf 1400875)) (node (lf 47834057990151) (lf 9371765739143089799212) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484331) (lf 1130534357481406472) (lf 16980484331) (lf 16980484331))) (node (node (lf 9530605704) (lf 878288799225069596) (lf 6789149494732342476814) (lf 9530605704)) (node (lf 12282405043) (lf 864774697781821464) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771141) (lf 95663954706478) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 1130504671606538262) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488007) (lf 963864884029186092) (lf 9076843001849941131286) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 7084360458003596869660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 954863183003811894) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 138004547862576) (lf 3449251) (lf 3449251))) (node (node (lf 2080612377) (lf 589891) (lf 8560181054193896308774) (lf 2080612377)) (node (lf 12684992669) (lf 7895990176750040891422) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 1135023662652096588) (lf 1892547) (lf 1892547)) (node (lf 3473719) (lf 1108013062084804712) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 9445705818034183798792) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 711652309242986520) (lf 9445840959008353992772) (lf 59926403915789)) (node (lf 48933166948361) (lf 11543347244) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718383) (lf 1062934733606715404) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465157) (lf 10940022812) (lf 7305649324896429572116) (lf 29139004465157)) (node (lf 93089501971846011145191444) (lf 1134990677303214104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003847) (lf 819754093328646196) (lf 65426781003847) (lf 65426781003847)) (node (lf 2089211) (lf 747687708499165220) (lf 2089211) (lf 2089211))) (node (node (lf 3825410071) (lf 95663954616366) (lf 1044925280483147812) (lf 3825410071)) (node (lf 106115288703129) (lf 9371765730346996776988) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 105559559307328) (lf 2056395) (lf 2056395)) (node (lf 3391763) (lf 1071957876786708536) (lf 3391763) (lf 3391763))) (node (node (lf 417827) (lf 138546787221571) (lf 1098979471933243440) (lf 417827)) (node (lf 12953575599) (lf 864777995108745246) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1135024762163740750) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 6124949611188743929864) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 8707601867903835865096) (lf 1597579)) (node (lf 100617059360903) (lf 1135023667417153620) (lf 1099005860212703280) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 963857188119035934) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 17046683744) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887652997285959254020) (lf 3473791) (lf 828739301008605196) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 7084333434206809341976) (lf 9445831962804215513176) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 810743596881182766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 1130534357884059662) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641530511650192507012) (lf 954849988058832926) (lf 9445795896623801139220) (lf 6641530511650192507012)) (node (lf 1499191) (lf 711654508266242076) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 954862083492184116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711704186097745982) (lf 137999849750566) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972861642219094152) (lf 100062001127478) (lf 8707836070477622345764) (lf 972861642219094152)) (node (lf 1564843) (lf 954848888547295260) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 9371900858127027437632) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 1130537660042870852) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 882780298319101960) (lf 13221568645)) (node (lf 7046897703) (lf 16912449603) (lf 9445624779629170049080) (lf 7046897703)) (node (lf 42336097181701) (lf 783720899605282860) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449976939) (lf 1130504670667014152) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 83567984533528) (lf 8707836057283482812428) (lf 9961448981879698046982)) (node (lf 8781505959233624260750) (lf 7084369463003828371480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 9371810776238875213870) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664330421) (lf 1044920335634071572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301523) (lf 819749694678155308) (lf 7305739397988488773654) (lf 87421443301523)) (node (lf 135802102669479) (lf 9371720694350722990108) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764505) (lf 105565330604086) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249050817) (lf 1153059504457252902) (lf 17249050817) (lf 17249050817))) (node (node (lf 990878240020267148) (lf 12886237248) (lf 1153012772662280230) (lf 990878240020267148)) (node (lf 4094074909) (lf 1144000075715575836) (lf 4094074909) (lf 4094074909)) (node (lf 8657838169) (lf 963886874261880904) (lf 8657838169) (lf 8657838169)) (node (lf 3522863) (lf 1153059506604736582) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 8560172030501967134728) (lf 4764917767)) (node (lf 11745468587) (lf 7822122132363240767512) (lf 8707836088069808390212) (lf 11745468587)) (node (lf 126458200121538) (lf 7822284272944942678060) (lf 126458200121538) (lf 126458200121538)) (node (lf 16980484269) (lf 698136016963354636) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 9445561706144642564110) (lf 10134659219)) (node (lf 16308953267) (lf 954846689523990552) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 116559910174766) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323415) (lf 1130512368188047382) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6715326495144419672198) (lf 11544059948) (lf 6789149506826970382372) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 7896017197248293535772) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 963870382258569270) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 138005084799024) (lf 3178761) (lf 3178761))) (node (node (lf 6509813785) (lf 139651063988296) (lf 9076770953051996094502) (lf 6509813785)) (node (lf 1564735) (lf 7084360459103108497438) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1144031961552699468) (lf 1925283) (lf 1925283)) (node (lf 3440955) (lf 1130534364192292972) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10268778631) (lf 3252619) (lf 9445777875628221857800) (lf 10268778631)) (node (lf 90673421238057828838834188) (lf 86871619387416) (lf 9445705852119044259910) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 963864884029276204) (lf 5302231115) (lf 5302231115)) (node (lf 16040960233) (lf 1130493675953225742) (lf 16040960233) (lf 16040960233))) (node (node (lf 86321931657363) (lf 1135014318951071772) (lf 9002758786880050085908) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 116558433779736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 864790089602433076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926889558125) (lf 90170355744804) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3825410069) (lf 1135002771931029550) (lf 1107975676205858852) (lf 3825410069)) (node (lf 101717040857240) (lf 7822284264148849655836) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321749) (lf 954868679756578880) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 1153059505665212472) (lf 3211543) (lf 3211543))) (node (node (lf 1466531) (lf 6443089987) (lf 1044942872669356080) (lf 1466531)) (node (lf 12819292319) (lf 105563719991326) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 139646433230926) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 8559928836122088685576) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p32521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f763d485c70fce218a268c4d10af54f6e3148463886601a423153d98a6a2bfa9ebc5f709861aca3b6c8850ed94f0613a85f3090a4f029eac197275f00ec041413b8c024eba002c00502754ebe26c93ae8fb722643ed83908ee305e43b853d387f61cf421053d181b605cc25f803701f94f3e34f86e49073187c24a84588fff1ffc44288390a7921fe0fd92fe8f03139c6e044eb8316020a273c4e70ac213aa07dc03301b612fc0dc80fa8ee3016c21584f30392116c3c08803000a21fc3b880be889b10c422653cd8b2a06fa9e5c3a505694f262f382670ce20aea9e3c3f5069e0e5420d477d910a1df29e2c431008a112a9e1c30f09b61b229e0c63f0ca94efe35283b0a77b12b42bd53bb8bae1764012485d86720ec2289c5130af50d2e02a93aa868b0d141a583b08ff7221c42e85c6845707ec11547518ea21fea9dcc629276f180431e53b58dfe388a9d9c33f045500b6214802d08894ce60c69338a75f10c49d753b184ce0ec29d7c04908994eb63159346a75710ac31084f108b54ea620393a78b6a0742434c0090032182c26b844c900f201c31d884b10d14d8e21485f7097a1112291c43326c5148629085690a454e9603a931ea747182c26b9364a58710c496147818856116c09e878110094e8631084fd08b54e7e0c8846580ca020a1abc63300d211921aac355073a0d5a9cec5ff0c794e6e1fd92e8a73321fc3b85397801a00240af445f8866117a3c0c8750f010c76037846286330c741ca8318a5ff01d497f5395829216cc28f5393821e165427253918a1a117a0b3c5650abe1004394416382ce00540b1538f83f2010c107538d81be047a366c6af17591b1e36685cd0d8d4e2e44887b190ee1ec29c4c2590551134e269857aa70f1a7c36253858d3e182c362422d87fe100c116538387fa0d3a0b0c0df02c14afe15486f3257d4e0606f81248ddb1bdc37a87408dd31ba42ea86eca5bb06c496e857aa6f3041c9bc537f91461f961c887f10fc94df6197937b913a1f5644187d4889f10c4305844f0b2a137c95653798b2a4ab20e1c1af038512ae25586a690f3221c43c537783fa0984012537587ee106a9b9c62308b310ac22c53718856018422d487b90ea21ea9b7c1fb0c62179a9b6c63100ce08a23afc7ff110a1d7a81cc23b04a640e29b5c25f05694da62629367911e20a64418828a6cb10c49b1c03f08994d862f386f90d4615ea9afc3e30829110e2148442a6bb22143ff47018de21c029adc6f107821c029acc6f90d4215ea9abc6bf0e1d048606f8120a6ab11fc2c08488a6a716d4203872aa58b0ffc96253518dee16c437187288fdb1aec35a85e68aa30f1432887048923215442b87ec83a306c40e8448b89161544248534f8afe14d42e0471187f61caa093c6f50e1e1c4434f86050bcd048e091800d024d10960fc803d0c1a0c3410a4423884a0e4c2114749809211223a3c0070e921d1a9a6c6470901119e03984668a33225c4264467886614643198466a697101439653498c02111a9a3c1fb067a08aa9a2c4010e4d4d0e26d8544a6830d34998533f85be0ec299ec4330c52119299dc01b02c14cae0d7932aa673037c0b2472d8dee1cb2230c43308c14cde21881f90096009243ec25f051521ce44288728ea31d4443e4e9d9d3e3a742bd53358c1e012c225533390961fea998c69f0dd511862878460a65f18a49934adf897e2b7a3d1c0e107611d563aa87a2a65b0094048c1b5012120f643a883ca65715ec1cd81c4a65310cc23053278866118a992c637056d4c7e219931ea5830e5c15d47958eb21e5240ed2c110394c8e9818888a6431bdc11686310c6a1cb298fc63708c54c7631a822aa63707ec116531987ae070240bc8171132213298bc119020e0092089c1030226009298ac25f057507062ca81c0a62710cc2335311886618dc233530f83f618dc116530d879a1082985c65f05214c263fb876790fe1d9a983c3cf08414c162ca810f09d54be60d792f8a607226440b477b90ea1dea436c87f10d91f3e34f86c28ebb1d743e753018dea1c423fac8870fe94bfe31b822a905f226441752fd8f0a213a3acc75910391eb644687ac906f20bc44c88889067215c41b47578eae20ca97dc7d51106206a97ac1af25e94be61e681c2a5eb165c97a47278dee1c9a97bc7f5110e219a97ac3db03854bce3e48883111d4bc612f82b6a5df172437352ed912e2222975c3cb08354ba61bb92b6a5cf0d641d282bea5cb07f40ff83b0a5c7097c14852e1829e067a964c6f125914b2e1f092ca8f0b22343c252dfa5a6105296ec0e703a11f1e44687c6a5b710d421b857aa5b3128c28152d785ae4b5612f83d107614b4e44587eaa5a30f4c08692aca59f070c0df83d302494b36154838f065d4b2e166832ea593164438152c7822a069a962c1b1028e0742961c60b08991e9644287a490b7228c20a87ef8eba1fba3dfc75d0f7d1d163a2885b0b8d4afe95f871ea58321dc44f52bf913e1eee43b87ba8f6b22643da52bd81be00920e9c1b103a5222e446888a8f1f22643c752bb91421e5e42b8796912f226444b52b981260a4295bc3c908354ad644b88990fd14ace2cf85a318311d6e3ad878aa563176c2e583db0b2e4ab40e08713021a1b220e0c1af021e0702957c5db0ba606c40e88149028e1baa956c1af03814aae32583ab0af5) (ReplayFast.packedGroup 6 0x46b4952821d0c060c7c109838104d61024164511d8ed21df4926819b01a643c47f29159218e489428b8083223a00f40b681eb23593f963b49225273e00f4a1091ac8efb1df48f4823724491df6912877d04a24a927f1c829107d2a3630682148efb48947f28fe3151a090c8d6476d8abe147a3b4c76d00d21da48d6803d0efa0854937c5c9264d1df6912876d00d21df49528769235a00f40418251047649348f4837310fd1df69ed876c8ee3050c074476d81aa1df43b491ad007a431c3b6821507a250923b6d29925121dc4952846f0c321da48d6803d244a183c306926f25521db401993630fe64d749f1941f22b150963be92e305221dc49528769235a00f49129425047647a2a12c39f074a019c112808304520dcc1a985d702824dda3b8d2890ed246b494c877108d24cd493747719fc63f943b491ad151a47a401e8603042a48943b890f100c6033c0419425046e4932a12d0c70efa0f449448769235a4a64185818f223a06f48ac8521037213cc5c54771a5123f8c7f28769235a2a348f48623007a4a64912829b0ee208dc8ac924d283f01940c78082951b00f4033941e8f03180c109477da5121da48d6803d2532489410782130c1e180c306926f255211a425e876d06161e023b6d2a504a249323b4c0d3244a1da4a1091588ed304a487882012532489406a90c7051e09c40bc81c903d644743b48195048649323b4ca6b151a073c2d98a970a5e2a520f5c1c9010a09c401880570372027c3b187690eda1e7405f82c503d5001602b876d0efa001405f5423897e1112a10c247045e090c95291e9275a4932143c287041d507e3158603283b08ac11482150fc6084aa0dc60f042950661e5841b282f0e7c148471ba6fe1c6aa0ac60f04254f469f184f30ffd1f4e01e820e8ef700dc21480db000e4f4214ac7d3065d058606f829502c11356159877a89a3135426853e380be4f8a9a0c635268119161ba841a850b0a143228088a82709fca08c7b10eed503e16b8312a81b18d4114540b84ce179aa04c0e90049501e433863a982b072427e8c14a80b1924044c08904d14bde97b863aa6130fe421040a38be60214019827501464c242215403897e05cc29e540188020ec29ffc39703850ce619c8164a7fb18bc98953fb880e4e862da81d28213042407453578bee111299ec03f0c02112a996c6270c794c860e683ff08060892973c3cd25594b3e1fc81cca5970b6407452b1a33a458c11d9174a557335409c8ca4a1ef07ec318822b004a0b74074486390c6461c8af823b22dd22160e785691109226684781b921ed137e26f92c2911b01a4994488780d24cf2442c1cd039e0e741cf856b01d24cb2441c5b503a922061fe92e690ef181c2254875814a0092431c86322ee08dc8b24863847e09448ae477b8c6208a2003c77b000d2186031932690bf06bc967422d836208b207dc18101f5215e0fd932090ab1bec955484b8df64ac2424c42b274115463788550908f1bd49ab47078de21c1a103c1f1040d06ee0d481ba888310a422047f186ba4b2a0e5c1ab039508760f9821c88b710ac22d471b8de61c6a390c6f30e411c76379871c8e331bcc38c47038de21c0a382c6f10e091c7e379871e8f331fc43cc478d8fe21e323f0c8570fc1205642b88548fcf215c40a47538fce1d4a3e1c7e70f851d863f387608fbb212c3ee474f90961d3a3bac84b0ee91dae425876a902721dc409480b9106202a3e4c8830f911f7e44687de8e9b22343a640dd911a0372407c88d101d208644c88208fa322643e8484590ea22023cec8750f391d9644387648e8722143a145c790c6171a421c8610b8d210642f85c68abb21242ae483f90861572411c8450ab9208641f855c8fc3211c2ae47df90821572253c823094d1f7641084a687231f7c1c847778fc20e423a6c7dd072103763bb80dc800f1d34003474b8e96001a3a1c743000d1d3e3a780068ea71d4c00353cd835e4f329fcc62f08bd20e602d8838869711c41a5431d88660c729b6c1fb26d912ae37c84aaa6e701849b9534d886a4d323a4c4310e914fde1fb92ea8e231bdc388446180e611829a4c431269103a60d980e88d4f1be4353426983fa09a2392c6f70e491ca637b87288e571bdc395422983f608a2113c1fb044d120621a8480837b06bc0de41bf835e06fa0e2c1af0389085e0fc8216842b07e410a421183f20842109c1f9042508960fd8224889310c4224464b8df6192a387c6f50e1d1c3637a870c8e171bd438542e183fe0b82259c4370965083e0fc820e839f06c40e741d5836207520e6c1b103991c4e37a8712a5930f1c964444b8862112a223c431088d4c76038931ca75b01c49d6535188024d429a9c6f726a54c3e03a930ea66b10c499a53f5874a0e7c1a853f386fe0f241c053f1827e009214ac0c300490a3e147839705294fbe03493ed8c5e4c9a1abc4330a1a0d5a96bc60727891f8e1fe92d68f171e2c1c888570fc54fae135809ea7d3019c9d947a98fce1ea219bc337076102860dc80a0a63b07ec1a6931c845b07ec11681cca7cf07ec19f8635044d4ece0fd93b2a72318cc9c853e5909e209e4468826a7c710ac9f144dd80ea4c42269c4dd09a511162148444a7c307ec9f053e389e6116a97fc1fb067e4bfa9f0c33d25fd4f7e045857aa76718d49d94517832a4eba289c5170a25)) (q (ReplayFast.packedGroup 6 0x165c14042b9857a0e7c15c54c9821e4f32a4ac3d32a0d15462c094770aa1522e160947584b209f2915d35909650b4e33b82d29a8b1b8ca884d0b897a3702334c6c72455199e08784e285fb4fd415b42d5896e2082169c4050e550aa644e871c85030434102c3db255902e605e80b78cd60aa2018cc0305fa51d4a8e828118d619149e9803108460d6c1bb8dc91b8a371c6858731291500c6a4a864503561cbca9183df07ee37146e489d313ae371c6a28cc5078a160c12c82c1043636dc2a886511112224444b87b50fb61ec4a8782a505a60b5413d827d0cce19a405b80b900620814a6455258c6a089aa91c64508364ba41ad8d0b1b8a522e1de81db171a371c6a281c10b060b341018dc1297e1abca75428198d6522c39f842306ee0f3ca2a86450b2e4bd49569519012603ac3268d0b198a35141608280aa431cbc211551f895e03a2a8ec3cd2915546e1e68644aa330f3c98052bb8b5e0fcc36b92baaa2f01b41125515813a09f2a89d155039243baa66d4cd111d54460a78352aa1f0fcc2d7871eaa1b1f2417c550b87f61cec20f55098b621c42a83c10d0379511e1549447093554161fb92e8aa070f0ca2686af0f1a2254a6e550184b25092a7fc21f06fd53f635184b2a9f70f24a2a54f9a6f61c8295dc1390e424aec0e55475a8ea300aa7bc09329cd53d63ed87ab04f55356038822485030ef4166835f04060bdca6a8280a9e7182410854f184361ddaa4ac6f30de2372a3bbc3eb03560e443bb87d50f765252a77c21b054953b617481baa9d74bcc17c54e9891a155c2e054e781d606f2a72c527034d538e39f8422a9c30844a6fc60d0c121c4aa6ec6510b1a1c1aa6dc3db260153662c68550a9af0f6c0e054d58f921eba136c38f04da0be2a69c6af294d534607584c6a99f11fc24654cd90521322a65c21f270553263a78842a98f1b1c94f54c58cba19642f354c387ce1c72a60c36926bd19161fa8644a97f0f04357870285fb0bf460154bda886140aa5dc3d7015e06f407f810b00fe4ddca4954b9815a029c01254b78fc2224aa5ad2df0e0552ce20a92d30e0952c6a1f8486a95f0cbca56d37b0e3952ae23f8486a9530b34a53c3c128d21c0a3c9c7d50f255296305844aa94718c411354a18cee101415b949f80da0aea17ec2fd292d527625680e8a93708cc8dd5499843e032415a54979b8a07846bc42fd879651d417e83fb0836108497483750e5e1cec6a28dc5292e522ca49c0af2925525e12b8d0b07d60b346e381ab0de2160c1e087db11121c0c357948b03823702a4ac32b03920a92a49c1bd05220a2c085948ca92316b405e81caa91f0a2ca46c60904290bf617e8dc8a90f0f2ca2a54818952147217ed47507965204803842108460e7c1bb82fd2916165ca1a42fd9b8e0bf43988dc485fb0bf4a4554818e7e51d41e5948706ea0ddca4583f30e2a06aca1a80af0afa06f40c68199032a042c06b868f05224b8c1478261042a03342e685c900de1b9c2908cc51b6e52046dd5489815e4bd2a43c72f1b8e521ca44948b9b8a076c5c654898796106c1fa839f05fb07046e28d451a1637042c180af059a0f0435781bd05161c0c0758201111e1f2417e5487879637140ed8b8d021a520aa42c21b0659520e05781bca8db1644a36548188fe13ec6e1547f88fe126aa3ec115062d51ee0368024a8eb51d457054798cbe4c02a3bc893102a1702a3ac1df1b891e563ca849aa8e74e2c13d537f8de61b5c166937ea8e30f3ca2a481f8c66117a27dc0bd0b5a1bcc335849b1032207c3ac87df0f32227c0e584fb0e4151be2d5847f28cd51b616683c10d5e03e417d87cd0f921d6c44781bb0e0e024c3268290a8d719ac38f5461a8c2125aa34d2f305f5519e38f881d0935519618d83a50519518e1cf828ca8c32074390545f82364ab2a2ec82f1019516e3f388a0a8b31f844505457905213129bfd37f0e4151561fb8420a8a70fdc15d54518dae1c72a27c2cd0fb551361de8587013a512e07c81baa893032c15d54478f7e207aa22c03d0105510e41988a0a88318cc231543f8fce224aa1ec60d042150ee87581c922a150e6240857aa86f19442a8809d1122204c2465435815e070a95bc3f506e24adaa19c047041d50c63018210a263084410785c9001208a2804c0732651401e1fa8375083d0176898805d00c2017c803405da26240b402e9008a26301440298055226150be301942d807a084a95ec06b257950ae03793eca6af130c9ab44d580da1352a14c7db0f8a0beaa13c3cd083550963ed87ab04f950860218212a1e3011c87853db8b66074a9e2c009042900160e48004a68f01c49a35363808e18341888214a69b20c427f52a9808a11228f4c60f23d14a96045934ca53309a41d852898c9209a2926c5db0b961b22912c0df061604928f4c04b089946b626c8748a2b318049e244df8092137a88ec48d1026208a878c603218f0c2c10a50818c520c727f2c2d706a520e6301863c8f8318a431e477d8c6e08a23b4c76921021f048d682452449013e027877c8f831da484087c123d208e491247c18ed242049128253254a180c3d3c62b0c791df641c875f8ebe01f2143c307050d1dd603380828ed303547f29159218e1da43be924d0336489406990f1010a015c0e4911d001201a4033928923d20a6c31180bf0eea08bc11d87a70f82) (ReplayFast.packedGroup 6 0x3d7427484c31a1e2e4c0788002814711e423680a31ea1028601e8e39041a028423c846d1ea21f047a440a1808e3aac01e8e39004e110c3fb87fd0ece1d8426a800380fa000c05044d5808e3aac01e817d1c7107c604f8e651eaa12141cc83ab052231da051d32f1e91027e49a839907560a440518e770d2a3e4c26a8e51007a552c2fa954f1f6200f478885fb03e200ec7618429004e06bc042805b0372027c04087630ed6293c3a187a101da081a3e1c1b1006117d69f680a3126a1354728803d0bea3c420f5c16d03d517d61d583a1045e091c79a8fcb0c5608a443082ba89ab028c1cc83ab052224d4007801109aa094c7e544d5848a3c44301857907560e8411c824f1e6a3dd431582290bea179c32584d527911a56025803f1e22091472842c989ae111a051c0a307320eac148893505921a5413a87c3090a06c45e581af1662076c63a47c387320eac14889350592028c3e189490402035c72f82b32ab51f0e34a8275035e00fc01d87c312923acc0dc8081149e08bc121824702da3c947b38f8f275a3b623e1c2750f851a56712803d2aa23982051c0a30592094c3438e7281470b2449a869510aa028c1298e951cbe0acc11c8f308147094c0518f8f009621be1228f0c814711b40514855a7da094c7d647c3890a31da34ac6870591028e24280a28beb0e9c2ba93b318dd0b2649a800f00220e641d582910af215bc1d08567074e15d442a85f5056e1f0c1228253049e21bc1648f151f9e1a547bb486f874e15d47308e731cd21a56301862b276631ca164c5670af224d42b7857510aa0eac1d085f5056e1f0c1228253049e253415d8027001e00441cc829104ea1a5443782c9090a42047c042c985923c1c7c088718c061f02164c27503622f2c0d78b3127820b24438486f835e3c347c78047090a3a2475f46958d2a3e3c2f993c1090a11b4435c86f2666110a34ac61f085609d431f862b186e3c147b386030be64f0424285e710d6251c34a8744986f18ac1d38575275a4ecc61b860318e7179c637d5490d4d30de2b784510aea14947838ecd1e32121427e8c72929b003c00883a70aea012c786894d1e091f0e1d583a10bea0adc2b3856f0af215d442a8935001e00441d38c370f8610e44a482470486393471e894d8c5618049d985e7273a1a9a3e1cc371c4a09d41cc83ab052224d42fa894d035e06c472093c1090a21c45988bcb05931f0c14b81d9059130de1d583a10bea034c15d494d835e39e472a8275007e00ec7cb8ec5090a3a224a4c949009600fc71849499c8200f47834755867a4e5a2fac5f5036a06c432ac0cd01ad17d64a485f51cc2091c1178e73129e398a2fac93507320eac148894918de552c01f85f51e0e121461b829d129a3bda2fac03f048e08bc2fa84851f1e253c79245f5845e17d401d863f004e06bc598865510e21d54040894d040e2a3c0788ea698df3c54123822f18dd252649a839907560a440d981af036a4cdc02389491f2e39e4762848504ea3a260dc8b3098df3cdc7e7894f8c5608a24a4c1b503664cdc49a803d07320eac14889491c4a08e473182290c56094c7394949836a06c413a8949090a30dc4a680cd2a99253661b856f074208a431a872d18f619ac63749499c8208e479282290c56094c7c7493587320eac148894d129e0e641d5829103660e840da89492a9624d415b81fb12c2009249ad54b036606d449a8e891fba0a7479a81fb004a175c1144e89926a06d40d880cd036606d4aa681fb004a10c4744554baaa6552c73b555384e209d4788554daa9a0a7c14d8f36aa9b15e42b785670aea3a0414e8e9c9cbf06d40d880cc92930e641d582911eaa2524732494f87320eac148894f1eaa399472f89499dfe09dc0d981b512921214aaa8f449cbf0e641d58291129b06cc0da894c929f554c1cc83ab052206cc0da894f04e609d44a68e60929f554c1cc83ab052255340d981b52aae253c069955b129b084c0fc85cf004925260d981b512922534012494f875606cc1d081b503620ad449a8e89004a253c4828e5f12913a260d88953129a242472fc0bd1d12121472f555baab608bc1228e34aab73bdc11c8e30aab35564123823b1ded5566786822f1e61555e0da81b32aab10c401285d10895554e1cc83ab052255340d981b51e6a554c01281f92aa9554e1cc83ab0522553479a95532aab08bc78855538b9e084aaa7c0d31d3155360d981b503f600942e7954d1cee553c1098f10aa9f09c4aa786871f95553e2198fb108623e4c2358944aa9b5534139894d2a9e554634382471ce5553e2188485048e1a1c7c7554d8b9e10c4aa68275129a12141098f06aa9b084c7304935836606d449c89350049552e1398e60908f164c1ea88468fff13c43ff93aaaa930c3410855478c0e181427055458c8e15eaaa1c595011e021c2bd839b0385550697a8041040954fe0a98159004954f62d086f3035216143ef553b84ca0aeaa67c581299d54e632d86570bcd54de35b86bd0bcd54d61ff85b302b60742a99c59d0b42369aa98c5d50b921b22a97c3ff028e0732a96c5b30292073aa95c4992a531d6441a55278b6605240e8552387e219ac95f551d87fe055c0e646678a7e199aa88c1e1115d525e1ed870e806300c4a4b8c02a9b7165ca6d42058b2e0812a3ac3b7058651d2a83d2f305fd0af62ed86ca8503))) (q (q (ReplayFast.packedGroup 6 0x2840cd81b1006217d44b9486980fe02822bcc4951829159e2b38e8f1f763ed47d482a3065213d46534567874215bc39685790ace15d40d888691fd23a7419484fd03922fb2434c1b10f863a4c75084f30652329c6a8866b1ac91f0e151849525562f523afc56f07560e8415f85750a3a3b8473e8ecf1dba3bac77884f105461d7a050c3ab0742159c2ba80a11cc2018c033806900ca0ad47678ed31cfa3b7411d822f05363b94766867f21e21094775933d1d4a3bb427484951db2130c66940a18142002401c809e8f0313f466a4763aab21d8c7a8477b9a1e3a12050c5f501aa027c03380690ef6182410a830b01411dee34681b12ab200c47a88f1d0f8611ac43440a181aa027c034806701a617d41ad85670aea1824212821509d2152c1d083ab056a027c0268129035e15bc2ba851d0f0207cc0508ebb1e9a3a4c738829b037205b452840a185c602847478f811d6e39b4042877a814306c40508eb302e711a401840a189e606bc0b980a118de2982434cfad046a3c223e1cf07046a3e3a3c0c5750ace138c2b781290a3a3cb47948f251d4e028627984bf02e62bea001c00300121e047c987c301423cd44348e9900de018c7d88e5108e63f2c72f8e5490d3028479a87c30f023e4c001800907560e641d083a7016a2f1c774806500e639447d8847308e23f2c7e29159027621a47618fe11cbe3c44149831b05ea3d5415a829b2a9630ca72fd15907560e641489414978f02d40508f350f023e4c001800907560e641d081b11cbe394406a8f55056a0a4414d94150392552c5e34e5f81423cd411c8f5481431f0c3c08f93000601d40338fb11ca211cc0508fca8f0306c401887811ca211e42368fcb1f6221c400180190012397c79a8e5584663c423c0c00300120eac1cc806700d23ec42358fcb1caa1e04731c0d50521395679a8f11045e3d52001ce5500050b2630582c89cab398c7e583ab03660e640d781b503620354728803108f23e4c99b80451ca939a623684589cc7398c728932f1f6206c404f91591f2611b40184e6381aa000a730c0d5013d397e0d981b503f601d40124e55851a02ca3e0c1b3036a1f02722c1af036239145be8b1f03ba2972722ce4517ee075c5684e4583c6076453b4e418012033271ec1db17e938d603680cc9c6316441e387049c533d442398f489c4b22dc0eb890e8efb01d43be4d0f9d2a08ec7404c7398e63c741298f3098e708e41208f509873027c00483ab073230dc714806d18e6343c1488c391c71343e3468c73813e30dc714806d01fb38d471c823b1c99001e00380fc98731e04aad4c37816a035a3afc49519a9027e001875f0bea027a5e5c03112e72f2c4b9846b08ea3ea25e5cf811f1e11bc7c44973986e3eb22fac60703e300fc225409f813e17d461c875f03e200f44b9809f0bea1f0caac931f179507c64b985f5036a06cc01285cf0866027c0f8875e98df39ac7b381b906163aca0f8c23b04a207c40d8808300622f2c10a8c7308d63c946378f6698e73ca46378f6a9797091c5e5846b1e1131be1b9822a92e71d7c637894712e531be04f85f5187307e40fd955892e7000c3418972986f11a47e04973813e1d7c2fa800312e630e404f8fcf0bea0eac1d082bb1d2a0a7c61b4c3981a61d7a61bc09f1f9e39cc3af85f507560e64069877d04523a547d681f1092a00f41458f0d04e230e24b9cfcf1f1e0eac0d983a10ace15d40da8f31056e0a74aac82370c1200f410a8f71004a10941858fd309d23afc261897297973e3c1238f06929b076c4de4947836606d4218803f0049249646488f303ae24923e0c1f9007a00923d3d32d0a3d1d7e3e0875f0f4e035a3e0c7c1013e39342fa81b3036a251c7d68e4d1f1e11b43e14949849e3dc24a3d33710dd24d66318b2d03b62f22430d35d09da1d5242aca310ffb23ec0ed892a8f83000c34185f504a61f042fa87f7848e38c23e0c7c30bea0eac0d983a1036a4cdc3e08e4108d639143d382bb04761df471a47c184a617d23d3c3ab074206d40d880cd264a0c723d0c5db0cc11d7e34180028eab015422d45f5813e3d443aa8f410bea095471c45f5813e3d442fa80030f8611d43af87a08eab027c7a880030bea1d543d087c28eab17d4293809f1ea215bc2ba87551e3a1e9c3e0851f0f8611bc9888f488f83149c0d9856f0aea06c419e816927c2146a3d3c1b127d238e423d80308f4311d443b8f448ebf00fc7a24755846a090477f803d1c711a561268efe8beb027c7a88f4d0d2a1e847a487551c7200fc2fa8f448eab009c126825508e6090402a8eff1e823c7402393b31d563d843aa816b03263b4c3af88488eab015401381b10eaa3b4c424816f0ebd1e8604f8f510f421e9c71c47a18d2a027c7a8803d1dfe08d43d047a784821e8698f8f1c8ed70824145405380aa014c0288f491e3a4f84769476784aa09347a090c71dfd1a5604f8f51000621dc7a281b503661d9c34a80248ecf027c7a881f903f61d8e77f82351e391a562198f490beb11ac3e144d5924207644dc4443a76e07c60d981b52775028e2e98660813f1a34001c935013e000c7a2804b007e3bfc71c824d04663d4478e80a18c021e9a001c09f1cca3d5449a839907560a442f9848503e209dc77f80471d5600f471c8439004e06bc2b385750142028c22187f70ffa1d9c3b082110c1a) (ReplayFast.packedGroup 6 0x4b5470e4f198b2e06bca6d8f190c824d4a96ace1f0e6636a2966c5a70dae1e0429684a3026a52f2955d0db28420c4a86dc3130c1a0c5a722c2d71c8943662d29303105e435624d85590a0540463758e689fff0fe40e9415b8b66056c0ea4ffb87f24ba27f4c24b23753f8638d83529faf0fec7eb4fdda052404c12590309faf1cf420f4fd38abe138a7e7c5730aca138a7e5c5b525b53f1618782049f633ec48bb949b20893ec67d88241049a45727e0c5ab28cd3eee0a594ca9e331bd43a893530b6a18b478c4f299e5236a27dad04b237e08cc8c04fb1a02a08d48134f5d87a208247ae4fad87f2107a7b3cf671acd3ea612782530472470a7cbc6d7026a40427c9d07f048e40927c7d03b209608ec83f4f8985ae0d3a7c0c1d100d6074a7bbc3d1022e02c40de4f759112225c3c04f71864238fc1288e4e864338ec7a182551ea50a8619082a09ed71b0c18d4f419e8240ea38dc63500da08a2150c3e906460a8438d4f6786ce2c327b0c06502c93d7601c828a9eb3528ca9287269eab0aec15a86311ea3019c1154f4da09639cc8df4d458cba35127a4c52d25b114e66e285391c1539962ca8e649e8b5494987822500e214827a0d025046a41fa79bc159039d215e2da840710ad3cd62da93530ea207440e986630d9e04a405a92cc9e630eec3814f2d8dc61cb2794c36f16193c9608a83188cf719ec9a54f218c9a09f278ec6250bcd3c6696d81269e2b198c3678e689e2316aca354f0d808a138a784c19303a13c1e0ff8e9c9e0b19dc9a94eff84424bc2131c6fb04c60ec277bc14527e13bc620380b527413bb609f949c9dd714fc25493929dd306cc16c92d49dcb1cbca6c4ee184020c4a76ec3631acd3b662da92c49da716642bd4ecf9c2a14b47054ecd8d860c5a762c105022e0092761cd6706ca2c3275fc4a30e8d3aee1f183e517b13adea9f81d0860b0f441d283050515215e42b806d27413ace10d91b29d57086c1b191b2960b0e941cb83ab1d3129f6582813914f93a9e08080249abf074496e8164958f2b1c6af813317dd3a9616d86a682e705cc57d4ea18b1a16445cb4e9d85b20092728c6e11ca13a4e15b8e9305753a66972940b07613a561f283e117dd3a3e1f18e8e9d2701b41154e8f87c232a2744c2db07613a162e685c90dd53a0603888568417082c1474e7d808a113273cc01b02c939de35185e69ce7019c1124e71811a09a2736c209051d39ae18083b09cd316d4203872c9ccb046c0e24e5f86160a3a72ac67b0bcd394636e85e68f8316543e04e4d8cc64d4a722c3ff076138e63d8947492930f4c4a44e298fce1eca6a8c3d3255935161e8820b04be0a32687c6710cea179a637c77b29752026401880880fb11dc03e4c39835e550a136c3bd04d930ce30584468ebf16743af456f8c2a15ba60ac4011a89199e25486668fbb00dca11433981ca0ce2253c42f0fb906b621784a681bb06b406e47a78b5e1e9a3c0c3ed0f012fb6306954897971624a5f4bc7879e542a57dc03726ad2b7e1e294dc929b0f5ca1a49498b2a517a4a3c51126810a1e0218286910f10cc9c8484980be2122441c3cd038121be025941490d3165ca4b48098b6a4d4c3a892c50c5a1baa401c3f92a4d1fde99a92d705151f0695681c3010e4c5a3d3c3f30e391e062d394508ef702bca4a476f8e7a1c423b3c39f07260a323b1c3d30381001e042802f000d1d8639f93068ebf14a496c47518b6a101c394474788fe161c2ae4695828e0ffc1a745fd83a600c22e2c2b70576021ca3d44f7880a19dc393438b89ee1f7a199c40711050cc6199838b06610e261c48387104515d62d284a32a5614022b7c5eb0c75159e03280df0316059222cc4590ace094c12090d48acf436c11c90d888b33fec7fe823b1ffd0e9e099813517e1014e0d981b500a50e8603580cc851307646c140c183ce078452640a183b6295a03ec18315bd014e0fc80430049000e00180298d1a01f463980a10512027c03a868d00fa0284144809f0bfa31cc0368071075615bc1d0857500a6094c7d68ee51d2a0304014856705763f3c2928fd7053e1e02060cfad092a1a0c7e740538d1a01f463980a10512027c03680711e923a1402984950d063d62050c0a10d2a3d42050c25310dd01f634680a1187238e472682890fed00a6320868d074e15d463986310bfa4d1c0298253048a3eb474a8ee51e1a10ac02a86090512027c7398019001200a4042936f042a0c2c1868ebf0d4e036c9f3829701821dbc9cc87471006171473493351f1d014e34685fd1c523b4c7a48f5100a6093430c8eff08b218241448809013e39943b08009005201f43b3816f1d5517f62fe825504a63d022fec9491ea10a2602182888acf0eac1d093e7293e4eca221d55b1e3a3bfc1198e3882e71d449eb40a19cc201fc730806900ce018c1d080a10732106c3418e450d1a1dec0b98443092a3cdc11f8fce82e73dc40b98f408513182414482128a3f147c0ec81e111e5147e4a688e288873ca411b8f4882e7094411d8f20814315bc2ba81b10142066c0c7886902e607ec9d989470a3e1a349888bca82e702840c7819b0ade15d40b984430bfa1e9c443444390d205cc21987c10ec505ce069886901422bec2fe818f0ade15d40cd851d07560e841d381b1265a0d6404084430cfe0ad43af85671e523cb40b98f2495f7)) (q (ReplayFast.packedGroup 6 0x13a2b04c5c92625581e08681a6ac0307e4b004f718b2e1c4a732cfb1060e3d4c71d84ad84823c7a190cf71064112ae1e98e64821312b408442db85b612aa722c1b11c89502e32f940a9ee33dc412782531ee5581621b85e10bae1b9c28d55c59d8a4ab27d4cfa92b89580e21b85e10bae1b9c29255fdabfa49742369278ac0307f414655ff88d6419aafec47308f24942afdc5810afe35fa3b8c4af0ee157e699a84470e92182c18c55f780da4c6aafac5a10aa157ce11c825323b50cd61f68334a95b1b5c6d14335a95a0cd2af8d5f115a614c46cb55f18a6e14a456a4e07abe22c042988e06abe314dc2948b08abdf1e0469c55ed8b0a16042bf8b92abd730742948c2093cf16042bf89e6abd338642948e10abcf45d48dc823320853ea67d495e70476094481455e79f5240c411b90528f4317343d0501babce40bc117901aabcf091411c9162abcb06bc3a086ed0b2e15eaaf1d33506315786225800f0bcd0b66a2880b282130b64084477185b21dc2051c5c90145577e0ed81e1170957765ff95db83ce2c92188d33506212e6e2c185850b022e6a255c6b9095557661ce84aaab5356a4298853b1b850c46271831109c1575eaa38660abab39a4203846703a1574e48781db11bd57460f081e711a512c60a084b09d4f160c2c2857f175d38f60208ea6963b2c7471e8b7a963b07840f38b1ca8cb0b047d84a73858a3ec2060c3d128c9028606080a1018229cc0f28b1a818307a406040a183be0282ae7c607088d39f63038e7cab9b0e741c9831aa80300ec75380829cd70b6418d4b3d87720edc1dd8b3c860f0c1c73551878dee0b5ca0047cf9d0a1f3a7eed1872b9e573411a824d1fb9573e8c38255047e3f72ae6d0170482457a8c3d1872b9a08c41248fdcab9b470c1199052a30f461c8b2823d2039572eae595cd046a093481755cda03609048b155cba33a41c411991daab935694583852915fd571e1d2839706355716ae291b32376095481355c5ab8a411411f903cab8b090411e91f2ab8756b46d155c18a6e14ec6e055bfa3d20c6a7c4c06b00da3e22adec3d3035e3a769728e9d076156ee53f8537183956e60ef88b6ab6f222ca6c50a3a14609dc8ba55b587a606bc2ed8e711d1156ce6cd85351af156c656c85371b35242648d890929b224c2a42c3e9290956be2c185810afe375aad6c5291b3556ae3a48610ab532c1c2978ae0ab4f0c5c34f8ecda1b63b32ad2c5310a6e3812ad1c59d09fd56862988da29cf3004c73c559f8bc2175c375559d8b2a2532acdc5a90272072aaccc5e10b9e1b22acbcbbb03ae2c32a46c291008e5232acacbcf03ae2a5aac9c5930fda1c3a883c1b9220d56469768704ab1f0b34ab04ac7a71e50cc0de4a7d94fa2b1aac6c60d0d89562e22584e68ccf165433355898b2a070a9d0c347076129f69d08a7cab0f101c0d786f707b64b9478c5585816255ee08581bc868f0d1cabd5583831e0742ac0c5b10e5539de96d8e770af555fea1e94f30e1555f69628382aaf7039435282e0a897164c980458b877e162ca255579844a39cc038819caaef06a40d58b22aaeb02d4a97485b90b61e02ab9c3bb06ba2f2cab8d2d326bd55be1ba84229d6f04e43f247938f26072a1c7c5b31d6d0b9e0d4838f05ce06ea999cbcb1bd52eae1b48da88e0309048df42f187da4cca172c0f1175509be1de826f05e20b94380556da87a53cc386556b81264bd2ab4c0150249559e1da82faa8d351a4aaf5565a08641142379040a6c318cc9b055518b925542ab1c3eb07e635a2ab0c259077a1d32aafc3c10e0d5576005801b0249556e1ed930885d71eb43a682eb04f555661e69308aaaf0fecaa4535b911e4d6aa27c3e9289d555632f946b0e19554e07582f685f30b3417c537d87da4ccc36b813526f953e61f694f9066912c625880e8a84350846b354a78d5e162407a94a69be7169c2d58df2a667169c9994bab81ea2eaaaa8c5cb0cf9553e09a87e4aa9b0b741a9554b87f255261e58420aa1b0f841f38d68872354341c84f2d88023cb2a5dc6290bcd504635494ba85df0e541a9415b87fe056a173c2ef05ce504413c438f877a0e3aaa1c3f90ec10ba61748278a513086405a82b485630ac4944438f8f061e243ed87b1071d4f1e1cb841a871f0e3c17282789fc3051c9e347e587da1b5c9be87808e031f9444a87008d2b54bc0a38fe10d2952f61458609297954ae10f82b4aa170a34a6ec0432997180c10a54bf82825272a5ec03d042952ee10082f8a93f00ec08f549b8b921b12a4bd52529461cb2a0dc04b283551ee3c387c905ed0d8e1b18cfb06d234f21b1c35f06c63412a35c291051a519e0218a8ca8bf10dc21884e0a8a3010c0208312a86b1ce478254239ace387ca10c6d71c2939561fb87608cf319e472a5415862e011c18a540b87aa1afc2c98712a7e30f4c95553e7a6ae00f418952ab821a4aaca4a45398a722c32761cec31b514f86245943f29b14f5e1e49374a793396437f8e52a77714cc6d053b18e66325a9d0c1350262307a9cbc5db0ba61baa106c20d06314e4e03882b8a72307f40fd82b6a71716c4396536f8f260caa9abc31321b6084a9a0d38b04fd4cce36b8720a64b1bec9d8415782ae0544012531fa62201c415a4e898df23a22988c2bb056a18c411552d987924f4a7e2cfc510d14a260469288a5ab) (q (ReplayFast.packedGroup 6 0x75606a860e800f001c031806500ce01341d6839b0c3603543d481d508d60ebcb1b886e875f3c9c11d8f4683ab0134003806300ce019430d80d5075a00641cd81d51dce50bc346829083ab1ea41d1856d03aa1bec37c857303f20ebc7998e830c06179c31386250a4a3cf42bc8f38875f1ea41d183ad056a1bec37c856d075215cc0fc83af1d2e3a1c30185e70c4e18941ac85251d4658ec74f43af8df61be40fc81c9075e0a6c1518f531eb6180c78e43af8f520e8c1d682b50ada075453683af1ea605dc3e143af874615b40ea85650736070c58b82370f8639d41d781b906163b023e1c6f7074615b40ea8bdd0df61be41d4857303f2180c2f3862706b214945e98bd70f860c9c9be47a98aca0e6c0e183a3075a0ad42b681d51d223cac76f8e6f1e960a6c0e48b1714da06e40bb823b1d723db48788fae8c3701fc00343af9e6608dc7b94007807a01341d6839b0106001c21885cf042608543bd80d505220ebcb1a868d1f863ebc2348f90875f020c1d185d725d2034c06a839b07524e7c9ea819b0f521a3c9ce83af0c3611ac368cf6d04a23d2a30dc56d0746074c2188e8d1e8e3da476d81c9081a244a1d7c56d0746074c7ed8ec11ee63b9c73a8e971ea6103c0e481b91635001e1d68577000e0afe06a964a800f00f4041816b009a0eb41cd83a3075215cc0fc802501b20ebc06a80d30c1e0b8ca0080e9031e05049f39311052255e42fa80071e9e3dbc11b8f2e800f0afc7958e6f1d223e1475c81f300b210a425f8006857f11a47938f47046e3da2026c04d057e00f4034808308660eb42bb81f901aa034c04880250c1e1dc4446460f875a0e6c10782150c120a421d7d39f27aa03a2026c04d29760ebc99a8f90875f01341298241075e4e9479343af83f2183c31b8f1e857f593c026c4330df60eb42bb86f9075e15b41d185650dee0ea40fc84290ff617bc23c861b0c6e4d842f386130c5e49bc026807300de01a422e8e2f06b20afc7158e371cb6395c19482a303e6329c6528cad043a199436893dca4df1fec23c81f90c3618dc23a926f1c6e08ec71d526f83f210cc31b83ad0aee0ea42b9803d042649bc9cf93d501d20094a5c964b81a60242937cf4f04763cba3d4d3d503360c5a30dc7fb08ea11e403ac60d0c1217242f78429063a49bc026807300ea01a47178e371c96394c72c8e2b0c36591c72b863f05461ea4b258e5a8f5307cc34b83290b8e1ea410e565f88660eb42bb839b03f203540418091052200943b8820e8ff752ec3fd8e4f00d249bca5d87fb1c9e01a401e843303f218dc10a8f332cbb07cc171808302d610a41d68577075215cc06980d51d2e39d40488059004a500406c80e91d82001c9cf84bf1f8552ee0fc860329751fee23b8fc308c21fec43f965b9e66596611c8f528ff7592c1d183a9274a0d6231bc6fb0df210cc31b40018c9e00043fd5657a66a519ab2ac39b0746106c37656538a22594637c86f70c6a1b92912c0472449592e37c86f72c95593e99a8e42ac9b11ac57d564b8c66143437256498bde11e4016558d8df21bd4186958cac8f1bec1d683a30dee18bca1582b50cf952ee37d86f9086652eab21c47308f23e12b1dc32909fa58ea191c3232c8559167d2846d1cb9590e37a86f71a7e35acb20c7331ad958fe72d8fbd08da3e82b1ece371e5611b47934fabac7a392c7d5846d1f1958f6b1e8e4308e23e12b1ec46908ee391ab1dc29d194d58e60509597ab2e309ab1bc5f5052158d6b1a846b08de3e32b1acfab08ea3e12b19c633063958c62b683a3040d58be7b680611e4558b6069962b8ada0e8c2fe562983164e02b12c6190c363caaa33cfaf1f2211b472750bb8bde17b47cf50b3a17611ac859509184e6424241dc73529851b661e681bc8bf313c431086d8840f07440184035806a17e410346b3861a519a29ed3d109e6170c29e86b310f220ea275c065007613aab11d6232c4a41bab13d21b242211a49035625a4b611dc93f5623ac4641dc2369264ac4711a42389064a783036c00353718c464dc2435c485006621ac9e051c5a47e11a491c5041a07e11a4820502da05a11a4815505584060db48b75033879a5622124c249203e4154118903284934714124823d22cd47168c48233238958861e7870c871f0fe41c7554f859a553aa3ec2d706e651f2b0fc3cb0c8958761ae8414ac37101439354cd97961abca66561980da253ab0bc3f3039557ceaf9847908e647ea9e2c227044a17249e255e7841e084400485c904553f861ba8fe09e330f6c78c559b87d6566a6f9c5a11be53eb61e68fac9ddb040c7764ea18b063a82788c3f11e21524e1d580030c9a0e6414845c5a72217129bfc3ed26fd13ee1f984faa0370f5ca49416180d60582651c3ed1945235e80d95e6915f585446b81e5115d58560ed81df1151584e1f383e307c232b2b08c1df1225583e54c8531191d4f6629d93d8aba70f1438148ab83d222aaadcc1e12b7157461c9835293a35744ae949cf9422274429489ceac1b004c00480b2942314bc29a8a10ac172e342978bb48ee304043b8451f8a3e244c0f388d6abff079c5ff4c258b42168c2ce8c248c6f18dc2f3504fa09a11ac82755f3a3fe11b490555e3a46611b491d5071abfa417682e95ff20e140beaf99071047640ba2b8c5710ac6578a822d045207e11ac82055e3abc6) (ReplayFast.packedGroup 6 0x81e00388010fea1f74763844100bf183c1858609081e50ca02ec02d0a4e15cc2b284e108a215b402f8385025213cc28e8207005a001c30c823f1e463c9c25e805c870b017c1c2823f1e46094478f423f847e08ec7a1438582e23b4411d8ed482e300f4a0f405f805a186429385730aca1384003805f02e24f8c4028845070a12f42608fa11d6a1a5c2fc831f064a3d447b485c90c1d0e16279856d08a2149c2b9851b1c0905c62b68451005a149c2b9856509c2017c28d83ad074605c41a88ef309e2081a1a8c06704ab0cf406993111ce5081e37a8e171c0a1abc25e84c11a4a0c2c75a4171805a149c2b9856509c2017c103825102e1081e2b684510a4e15cc28d8f7d06a23da20b8c5791ec5017e01693e90c32001c0b88913097a017a0b8d31d27d23b5c1288ed480bf05e49e8405d82f64f42016c05d00be00b45eb403789262082016c05f006e00b400386ef0dea1bdc0b88dc51b92371c39785ed0c3210ac2c185a10b822134427889711161c7438c8385071a0fc4382863f0ade2194439866d0926208434c89d30e8905c602f805d005a0134003839b0ada0e8c20f81711efa081cb29861b1f5105c600386f50dee37246e38d7904aa1ccc003856d0746292c72e405f809a017402f403780ba013401b805f962e3f0a01bc05d006e17bc3fd82511ed100de5e9805d08824d8c306861900ba00b400386f90dea05c47be8f691d5e00dc36184b5088a1fcc9ae85e9128e594476b84ed00be116a2f4c61908a2001c1d186f7075258bc791845b048213b471f86e90c360d3a0b8c0070ada0e8c12a823f02e2292c71b4171a6c6183400386fb0df21bd40fc8a6d1cb638b44a386350d86594471785e70a7e05c445e44419ef609447af405d805a0134ac6805d1faa3fac310821d9e7608ec7af405d888200b402e804d1fb229b472d82531ec50176220958d009a001c310805d1e660874760860f061650cc304840f2cb2393a10ecf910c423ccc03086230aca1bdc2b980eb09862bec27487f30f4a4d742f4937126e618b42768fd10dd20c7c10e866b1c210176310958d000e186485d805d1e4e1d543588ea88eab0174310860f061650cc304840f1c6e094c78f46218df21bdc31a833f0dcd0176ac690bb0c32001c02e823b1d5a3d1c97b964c8bd31be437b86e50dce13b419f93711e65017602680070c1e0c2c0cc94330bd21724304837f06820cfc207805d2cb6393a02ec6190dee1be437284ed08a20174403845a888301347e186191f862f747c680070aca15cc01e842509c23f1c2208ebd0a2e0c2c0ca9568888317bc358402d968a188402680070aca15cc41c958d005a3e4485d863b10ca4d744248edb0c36390c3aa844109d2183c2e4934704823c9a220c4ed0326151a016d58d0c42001c634861b032621ec2f7802d096a48944308e5910f221949ae844090f3001c31d44418c421102430c4b50bde1884261863b10ca4d7471684418eaa13b42a1402d90f617bc63481930c365634310842b000e15942b984410c1e13a40168e591c5a1ac697b8afa805b00b42a188610fe5110600385c90c124d1c0008e5904823cea000c5ef0d2e18ec43387f510f2592422284410d620004729487b809a31a40c9861b2b1a188421580070aca15cc7ea8e4f0bee1a5c63687f30ff24d7443d875509da33042a184e90c1e172430493471f9a3ccc0f987450c7e3f443448fdb0dfe1ac2660c4b5098648947604c6d8bee001c57d802d1d8212d49124c69800e58c241cc04d1f862d1441c8bdd9c96094c7a74b45809a2d147e18bd79ede09447a74bd39f8e0c8e3068322968b013458bc32114db001c2b683a31497186c10349139ed209447a34839807a3e342f78621000e15942b9842509c23f1c31d886710ca1fd49ae964d10923af4771830b2c511fee2f78f468c3700f49cf460f808e431a2bcc5730aca13842b684510d9e146c7a38f4f06a23d7a191c6f90dea4d8c191404d8d0e01342bc80d10ff618ac3078f5b04723ce2307c68d0af2001c06883ad07361bd4148861b0c1e36f46da883918d1186e06883ad07360a442b281c307461bd437b861b0cd6372c6dc8c6d10730b043288f568ff7180c37d83ad0df20e6c0fc85e70d1a004414882128c3700c40658b450d22108466181e7195d183e2bc80070062032c66045798ada0e8c00385fc809b1a3420e804d1ca51076a17840f875a0e6c7314351897a13c470243239f9e1b0a026ce430be6180c00386870d2238ec72b886b1c4e5374026932d1cb5013672e8e430aca1bd437b85730e2e0134878830d09d238b472c93c90986384a026ce5d1c760e6c1d186f71c7e10742078db0800f0e6c1d183a9009a001c2bc8603266a4cb4b1f860f0d0e1a443fd96450c5658f430d8e570d1a394c41c8e592b1a0d4471f841d064520e638b88388c37001c99a860f0af2013434896450c061a1c996963f08da3e6438b861b1f3e1a3441c8f948c374cd4307958d0c3520e637a86f727691fee41c85788c1f001c99a804d0af2180c996963f0df61be437a86f703f21a1c3488fb71f7e1c5c307862b0bce4e743468a4b1f721bfc7d9460f800e4cd40268e470c1e58f23e1c69108411ea63488fbe8c3711b47a3824f1ed1183e11c8f4a8af315e4003804d2cad15e6003804d266a0ebeb218e4708d6390a003c007007a))))) (q (q (q (ReplayFast.packedGroup 6 0x15a017c007084e11bc07d8441086200bc348840d23fd00be2208007005e1a44212402f802200640fa808302d603540698007084e11bc07d85cf086207dca0f851723fe438c8579149221a016c04284f30392036c0dc81eb005e04f48c7877f04261d949f5442781f607d42e7843300320044218808301aa034c21390ad23f64384917941f0a2e451488481b903d6462c10a949511f5109e2198431081a47ea07dc441000e11a423a843301f61034348920a81f703ec003847508d210cc8f781f7241503ee0fa80d501a6001c23a8469088210cc22d81f700af439c21990b7010a00cc2e7842700320044041941f0a2e453488980fb00ae036c0dc81eb0ef2465c3a18215292a229222dc47508d210cc348923a8883001c219843108b607dc220445b888a124c22d41f783ea006428b8011283e001c2eb85cf086610c49ce932d09ce14840fb449388ea11a421984450826482a22dc4330862116c237841323f5116e20991fe888b10c422d444188821114206962688b7116c234846f24d9116e219843124b611d49434445886610c48e24441800e10cc2088441082647ba220c43108d2104c8f6442588621094234846f246510962198431247611d4917441d8806549a19dc55f25590cde4578924800f175c2e7863d066e001c00080110032175c2e78433086225cca0e833b24ba08ec8e6433b83ea004400c84310676034c06a80070002173c2eb843312e6507419b8083042a0b8c0b5842708d6476c85e90eb03e6018411b9241031e10941859151252a445426193c08677004400380010032173c2eb8431086625cca0e833724f208ec8ea4337886610c419b833b2411001e2eb85cf0866001c20e863d24f110762198007232a091c90440078862001c19b833ba42611ac8fe40078bae173c31e8006805b0f2c9e9400783ea004400c843101a6035404185d70676467485e822f0486476c920822b0452063ca978375052e001c28f802c881f09c485f433b88d6091c8c641f5886210cc0fa823f066f173c2eb863c864347f42369208847f57f4238847b08ee494a0fac3210d2207d411f4321886210cc7d5962306420cdc0fa868d06750e162d8857a867710d421b8a310a5e14d45138a1b0b264c04a8c8399138615ec39a85b1148d0cde2eb85cf0c7a08fa0fac433086207d4191c46908de417a190ca31086610c4b1185d70b9e006431e823f0a5e289c52087370e62270c52393510b6208ac4d2876f205a19dc10d897c861b0f247eb423f886610c482e421d88a628020fbca11144614ac50a41f5a0b607b623a906883ab167c47541a38bae17840a490108317100c0e9418383ea07dc3a6417b8f0e20a42634173880e1cf40b8c3c90841048619d833680fb019c28b407589523f4ca40405f879a515202ed5f32089015635f947c809b0f343e0402d82d643ac042943b22a2015c05f87730f3a07b40f781b9081a44540ca9240800f019c875802d010600ec0038393037900b685e9213292a0204016901b041e467412192410a2e063c88a81eb22a100b61cb825f037a2b1c0ca919d04864902003c067217a43ac909803d0076467488a81bd048607ac1cb924122a20cf49884001a66a00b4026864d0002001c02e80551c9d0176a5d841d1c8d001e000804d005a001c37d86f90aca1bd42b981f900ba3e147d784290be6180c02f90f12b1a3ae42748fb915f6130c3f980750bce287c37f87a880eb184c31286270c563edc7de8f2b0c7e1a5c0f9874480bf00b47b6802d049e3d2a02ec00129763d4c11c93a51e6500060008075005a017c02e86d080bf017c02ec05500ba395a02fc04d0bd600b40038e4700be1fd4433863b0c2e58949f48fbc80eb00b403e93a504a612b2000c00100ea015471d93a5095901d60168f4a80ab001cb164001809a193402a8001007a01a4069840f2cbe582410940018002094c721400180aa185402685eb0c9a001c435812104a6389c3598e5925ee10a430a800715f638b43078075097a000472d823b25fe38da090c6390641017e0168f85000e10947dc8afb00be3ae202ac02d009a001c2f58f8510d639bc12980d51c8d0136016800700aa3e147d986091e961a347d781211c8e00f410a82e304a23db4212830b1f72013475c41218d1a3ebc03ec2531e9501560fc8433297601547c88fcd0c1218dc7a98f330472393c01e80692cba085202ed3a52c8d01569d280070ada0e8c02e8f1f0482015471d405d800e15b41d1823b04a638dc02ac0d30bf901362f78afb02e61fd42e19406805b00b4293804d000e1be437a805d02423e44727805502e218349b18fcf1d821b2c03e8183097e0c340d187ff1ee63f6411e931d1e6505c602681211f2200b429380070aca15cc2708d0b1fa9048602e81211c86094c7a34121809a00b4293805d0df21bd419081210c1a4d8c1868fcf0d95048601685270ae61594270805d000e342c72c82531ebd01760168527064600f40168527009a001c1cd8565075215cc270805d1f223f540b8817b1dce048418b81d4824300f41cd856503160484103c0d5038505ee7b984bd0bee149c228839b0ada0e8c2b9812909e605ec28e853d06d2106c6cb41718bee001c02f8ec10fba1fe441e81711dce13cca01405d805a001c1d683a30c3242ec02e8f9f040e4f8c777823f06a2087211fc05d0881) (ReplayFast.packedGroup 6 0x12b23bfc3cf0e7e108c984877e8cab0064008801f10ce0f3c39f86cb1caa4c24059865490cf28c40d181d50f522764003883d8a4e27d44b0855114811f0e5188541139e001c4a289cb0aa227721d7ca4113221abc50d42ef87ea0bbc32241d58b420752109c5dd0dea173c330883d0f86084c37a84330862034c1d789cb128a19444ee47c387360e8c3e142138dea1bdc51882130d221ea47f3483d8dea17742e78661000221cc41e869110f2219c43d84951cfe3a5c1238e8690f700040118f171fa2091c7ad487980460eb41d182bb1fbe3a6c7ab8495053e25ba439c4331f6610cc0008f0b1d22008c7db83ad07460aec7a58273053e24e2433ca0913c619444a94853934a291c36b8a268047008c5184849a5da5362422c589094603d4a66483d87460e6c21047f9848a08bc12390308ee7457c8b78239202d1d568d9823523e51bbe29485c08c6f068c422415b8196056a28fc5b30ff111163a386ef0d961d521c5c5c10062149c00343378ff222bc365959d0c6e23420eac59f1419008e0d18a4703aa1a243418337107a1a1c33185a10046543c450881503c2170422289a8804716840ea80230d121a0c19b883d0d0e068c33184330716147ca9a85b30ee61c7c45088150b82149cb02477387ce0fb44ca451f8a3e1fe448a94db0ef611143d2438b8b42075401186890d060cdc41e86870716170422289c303ce23944a489ce87171bcc331884d109e225c981871f0e320e341f389ad136a26c423f838b092d19f61e4930883ab008c1e481d4866f1d1ca6d86ee80471dcc01189c303d2233a011c773107a1a24211802306fd075634481a30bba175ca2a867c8047008c00883f50ec210841e6811f066e0754a9a86d08ee720f434186870d12175c2e780190022212421183750456085442980110b9e08543b98865a30221868d5823b22d9214e1e594632a91212641e86830d0e1a2442489c30b9e178436281a303c21de42f789d9000e150431d892a8bdf10c421b810f0bdd2126a6d87650ef2004400f80b3086610c44d688e3128602744d490b3218920f60d1883d108b270c39a8a46907b068c2ee85d70cfa395440b4807a0ca201c837418b8196062a41cd5912a1d205e0d187a9948e1cc452047a58f4a160c2e0884f11161ea4484855103c2250a403c46b20fd20160cc84e8900321a426d8204875f0ebca3347ff87f61cec98347fb81964fea3fcc7f92a2222ea3fcc1e92c211fd64e795ca8f5326b40f0891a8f4b24c40f089c68f0f204c429474388a6125a31bd4d91165179639b8f3083471d0c2f2878703461ce478c879c834727d40d1879d0e85068e3a387430f0e06bc31b8a0508fe068a2fcc4050bf11e760f0892a8927152c00341a3880e16542af859f092607a49fd81d1016a233c50d92c52a4e068c51386630a52126c3c6c8170b811e1e3a1877983ce23ea3b2c3d90c4a197ca2595988bd34b142f447438eca071c4e183fb0e7a4c3400c8011003e108caa480b30ef255bc3a18677019a035c3bfc19b000e00c23bcc9c307f61cf498696150ecb1d944e1873d0bc2108c495880906820dfa3b9c991040625823b2d2d913851d562c089ac8e8f160c2c089f88e871cf41fd876f0e4e16c4acf45178a2e23ea1a0c4010b6a07443a883410845107e1b8841e8df70dc418646ef8b0a160447346d1919e14c451346cb8e7e21a435494db0cbe0f6c2e785e1040a017c0758761084655649e983df07ea0d6c7e293c3000e25144b589df132e261448a83bd04b21bcc16681ab28511ac60578603037919b62e785e10d8a2524361463b886616cc0a495352c0518de37b8fca8c4b0f6432f870c8c470f64a3c461b84060b1c8b745798af2578c8294619804600441eb80af0c2b567409281bc8c07397ca0c45fd8b9e178436286c90b261cfc32f95188bf319dc15d45f387b61b120e2c3db038917be2ca84e88bd741f4935846d250917a62eb85e10dd61b9c2e1c4072a4d15e6827847308f248ba2b7d17d22d208e4810451986ee108a27dc3bb296912f61e092df17950d3e16b837107ea0d3a0eac5dd0b9e004400f8579097a07540dc856f0166198486484fb03ca22cc32888d089f728dc328895c83ab23cc47f84fb11b207542a844bd8af217742e784bd11fe13ec33088d90ca2447a25ec5790022007c2b785190166079425e90888af327bc47381e5118113ee19b856f2a9622a427d88f28adf0cdc2b788c903c6552c4de456f83ce0794aa588ba8a7b233c0f28a308a332574008801f13de02cc04e90888a2f079446744fb83d2238a25ec09d1165081e2198fbf08620e6c1039644895b2374481878111d9124e39b8a4088b71c74220c5190b81109e3c68746843b11fc27d421380023c4c7e682471ead00be123822f23b5001e003802f0a5e084c513402f8426288c10e802e8427001c1098425946214ec46742138426001c4018a310a6a286c495888303b623ea0fbc3f927b5015e906917304ee4282017c05703ee00bc4e181f58d22108a02bc4310866015c4b981f4842700bc4e141f5886210cc9298f850bae173c00c801123f607d48c5941d0476472a0fac4310866091c8fd413d873e0a2a02bc433000e11d47d7843112e6175c2e780190022015c91d920b048608dc8cb941d23ad03ee1fb936a80af001c23a81f50866482c21980d301aa)) (q (ReplayFast.packedGroup 6 0x1b7c36d85ce85d70bacaaf48018f0e121a3fec5b10e49021e0438041000d1fd60e987f38726070a320c62d2602190409347ed80de4ca23f1c4a30b3a14023eec6eb230e1b923e1c0451cfa113430587128c87190c045c08b0901001e00392bc809b001c026438f800e0e3a3e0c0072bc11ea600395c48f4b001c783479d800e3a723bfc0072b791de600395928ecb001c71e4755800e3b120abc00702ad1d1e0038ef68cf3001c33c4719800e3a62368c007160919b60038e508cab001c3e045c5800e171231dc007298918de0038d0e8c43001ca9f4113800e044a30cc0072a7117f600395368bf7001c98b45f7800e52e22f9c00718dd058600381608bdf001c87b45e7800e22122f0c00726ed175e00387ec824f001c09345cf800e179a012c007004915de25185738b12533201fc03f08910d46a06835304490d2e44b8f1084ab510428e406184aa59540304255869609541a88e4f01a63d4c1a88e4f00023c3c1d6839b0ada0e8c2b28e9701aa39d414581c303a609c400880011e1e063c0ca8ee703d63b021a8cf530002091478740118022565459c42558b9e095415fc001048e08ec77d42558b9e018412a8001048e094c7194255800e0ea403e857304aa03a403383510c4207ec1d685770ada0e8c06982bf004a02042eb877d0a4a58ac2a496348baf1a2415d425580ce0eb41d182548b9f0eb41d185d71e3e173c71d806704aa15942b9856d01aa15dc03e932b1d5a0ea407480071daa019c06a8e6703f60eb42bb80d3057e3a1c9908025039206e40b6808114990d46003807d00ce07ec1d6857707460ea42b9803f06a20afca0445cf849a173a2ebc2350b9f00047814547ab6e1faa261c247045e3cca212c0011e3e3c0c1198e3a86971a44030c0011e36130c7df85e11fb6173c76585f71f4a17ec2a38fc908d21f743f9935d06963cfc0309371275613b42f98ff48697175c2618fbf0bc23f6c2a38fc90b9e3b2c0008f1b0bee3e942fd84690fba1fcc9ae834b1cba12fc2b9856509c64eb42f793e91dea10946df434b80023c6c119834b1e7e18847fa454780023c6c2a38e5d048a3d922a3c5e11fb6175c2fb85cf0986000478d85650ae6066c7b2822f1e7e18ac2f7939d09d2151a2fbc5e11fb6000478d93b70c563cfc1178f648be71be437b86270dc917be2b68573275a188429245e180023c6c1238f648987000478d84c31fb608d42f044c38b9e3b2c0008f1b073615941d485730c524e747f8831b05ea4edc7d284e9098634822f0d3a51e7d175e7bf80010bae3c6a2e7c0011e36173c7bf85d784863d922e7cf6500023c6c122822f1cba01f479f40e381c64b741c992ac836b001c1fe825f05ae1f8c77481b5292651440128f892a55147e1fd938a83ab075449a8b3903b22f3a222c007015621d219bd5f1066d014e0038053013d10d66f387351b090cde6cc8da10a5a2b5a144cb1d18160a245cb41d583aa076c0f08b2c83ab2c540f38bc88023004458a81e514d500460ed81df149d001e51880070f3a0cda003c0110c6e281421a8007088a18ec0ea8337148e20ec7888853092625f221ac007088a18ec0ea851f086a279c4508815139e170228fca310ef20cda28bd4d10409124e065952e886f20a440844359292001c2e785e1038217cc2f740378b4e1bcc251857f0b82213444b882f0e3a1c6427f838d006d10c606584032629109627e8ff4840f100ca2441a38b66062a003c9d9002228c431b8007084a124c2a481a30a2e001c00881af2b3a1654400820725b6166c2d987a48347001c2a48a310346004421a84370e8e147caf243af88021caa19bc0111385084e1e381ba804716d429e401f87ea1b4200cc3f725e1004619b82130796008c2eb864500220fdc12f8e92802328c40d185d70bc2084c1e583370c8a1b9c2fb85cf0032004421884372636007c1fc880308364ba442982150bfa18642af8655075e20142704655a3d646bc11792288c33175c2e7843103a2560c784818d09ce18f43fa401f8c320cdc1098019003e215406680af0db2035c34781952831186619b8a3104260f2caa5851908420e7c80d87fc8bef0cdc109873f0a321d92219c0af05150cde5188655102e068c10980230bae10cc2f084310e8e02bc97c866d0c324adcace855f0dce124c19b87552c0a214c94d926324324a7495090c10bee21ac34787688eab084c3a3959d0a950cde2198527066d1d1e28b8a308cab084c32f873f2a32164c32a453d8e761c42177c73129b1084e10988fb05de14f2368c3711fc91b2e1fb94268427084c17786558926276219bd6050da1084e2ca89490b9e1b2c5188747035e084c96d859b05de178432a86c528be149c2a485c10b66213c495888b03be0cdc4604655902e28c22f4cf41046609348f345dd86720ec2118c8630462090c123822f238508c63aa82311fd112b62948440888b008c73485b50bd10e2e1fd872685df173c51884090bae068c0ea84450c7a0bbc40184ad0e5e1cfc1c5884f111619542ee80068cab25144e594d913b9177641e8a30895b200c51881a3004617742eb85cf0866006400885e1003e55bc21186930dce19843658e550166033406b819b031e1482177ca31081211140d181d50bae1784372865501a61dfc3d489d90f86001c44185270322066c2e092cf109a24ac44b82ef03b6) (ReplayFast.packedGroup 6 0x249c0f08a2c916f091481d42bf8472409208fc8d3023e00841e596010c9a000c45b82be8d8b003c0fe8017003a0e041c183fd0efe1b1208fc11f11a524861f892be921f237c4df82c312f122ae455890e918f24b48fb48b38bb207ec2f181ff07fe549c0a388b2915722ac4638920925b55f41bd48c7921e56e40ee88c68bcb26fc2f28a2c915756e4455490f921e56e44dc490b946607844964547921607844ba43e587ca078420a89eb0a8e28ca482c90503c225622f4c3c529b21944a3942418bd23d048b682412355245e48b94d91209250e0d783d725c924f62c19477179521e61e89186823f21e408f89b88e4b21bc02384e68693528ca92872486870d241a183b086770cec0e8493985ba547a2aec58d08fe157249ac009265124c632893e092570f6c7b847f3839e07342af87f2924b003400481648eeb00f43ba491b814e17dc08994be922b06cc2fb949292271cd43988ada921303ac0dd49038a4e139247fc77b20351f8e29487e2864711c419148fd86c2553a439c73910e51cb6202872c80ab0f5402a45ff831a489217ac5ff270d00d617a80348b5f16bcb0b46d1873e1b4213bc3e91e6909be13b826e85cf0f0c17342a185460a8247dcf811abd23de2d3937e8f530f4c3d448f38b6a5752183c001060d1b461d686d08d4f16c436d87288c830fd43b0453d8b620f3c1fd853c85bf0b7c353453d8e76190429e48efa6c60a3a40bd3a7102e4fea476c2dd02824e0a46dc8db12d2079c4ba48df83f207f44af843310ea237c4af48e787b2239a46fc9bf07965804326800311a61a2c0fd81fd03fe07e403083b1082e08c2469c5d90ba2219631e8864916f07f40ff86f707f60ec2453c405076110ce1eb843290cb07ec43287c1237e08d491147c1845e091c8f346c58d8a1f0446981dd114d1b1671288de83031b140c088b6805300a401048eb86ba0b34ab348e78cbe580218ac1fb03fa0c52187c30f06f9236634182b8862b101418a48d1ac021a2c11948cb8e621e02459c6e506b121d647b81e714591f060ec89268f1708bc12391e48d8b060445381e7118d1b0e16694a68bcb1cd452144c38b0617920afc1b102bd0c5633b82b6849307ec0fe840311c907162d0871e82bf1bdc20392e4823f21d4516411b8b2e0712010c11f07ea130c12483f707f2005c010811b06ee057c18a81fb124e25e4465821b026244ba18ac78b12f1046e0fc811f072609240ff8313062a0fe42e885e329c61b0c08d81150d8a249a15fca3d057e28b2362c8cb03ae23da261c11f07ea2682124c11f07ee0fd42e885e303f2092426186fd0d8a1f0449e898112ce2216160820322f91f06261811f04920fdc4bc85d10bc61bf436281fb043646f43c5c2c112bd130e08f84c307f2249a2efc66b017a4aea2b7c20305824602261c56f145a076c2e885e3147a23dc44186c9098515be46581df145910963c5944c84931aa4124811f07f2249c516842509871cfc4344249823e257c1fc83fb13aa28b412484c31106232c29d8a3d13e20afc2a885a11485130e493842583b623da08fc11f073610843978060857f1cc452141f583f607d4212423383f607e41198f531e0608d478f423383f607e415f84c31e1d047e08f8885001e007400b81fd03fe0f3c1d880b3013d047e119895f11a20f3408f88cb116619444f841f5801e005c041411f8ade07d446883cd0792047c4af82330bbe17642e885e303361b1446c82490f82139a46cc5d10bc61b140fc80d50cfd23462b781fd002e07fc73083b0917742940dc9102823f003c0108195023d07d60fd81f903ea08c2459c8fd03ca28ca33fc67f04ee09d48be467fa12a09cc852456f846615bc33f83c9116617440fd85e303f21b140c448b383f607e44af88b31f6a09cc812823922d922ce37f8a3c8cff10842b7c1fd03fe15bc1d881f903f6110a2b7c41903f607e43488230849328f4459898c8467000c97288d1046610640fd81f904621a2c1244233879223644c6842306ea257c0fd81fd03f2080c4d0823322f23ec48ae867f043622ea119c1fb03fa07e41608979056e08cc80f90130cfe08ec80e423383f607e411c825322ca19fc8b341898ade06248de8233208d239606582b491b30f3446c48d18bb2174431e88d091b328b446581e511ed234600192e507920f34460841911b223444af48e3a1fe440c11d911a91a323440cd81fb03f2080c4328a2d0b7e4ac246ed16304764672468c00f0042047c465820311a207ec0fc90f521e608ec87c486583f607e443248d987922632468c0f111ed233e8d3823b22d123268c491f504e242a2460c1fb03f222f611885d90ba218f245dc2b712f122ce3578a16805307f40ff83cb2c0200a41d844d593a213544774189848a08bc81b4181830207a40f288de830323bc0f189b882ff05fc0c08187031240020bfc8b320a205fc80148b3830a05f488248af9e2222a695a935e914b176400b93268a37146c28e86cf025252ba442c1af0dea0f6c972487b8b4616bc2d68dfe90f326fc43ac737147921ce32b88730e56157c2b59301072e192a439c393073e4c042b1864a90d719b49a248678dbe1ff2396c6770e59218e191905a90ab1bc42c487de90a712242ac84c6907b100c06581cc90770b0c9af46418c821ca210ec1ab0439205e0618006900b074c7c086548db7))) (q (q (ReplayFast.packedGroup 6 0x10a4216804d123e24642ca858125f2024c03685c0809b04a4099834f026a4b3c031804d14310d3e1e681190082247c0e183f909a901b63c3848880c704a400a806f00da018c4a18125069e26724a1c175085210ac82d84d920cd245e397891691d328743988a2090a328bc0ef88f910a21cbc4748917aab224a2480ca450e6228fa474c851145e23e40ef842b085e167428088350eb220c4407872f03d216f448888e9138a1cc44e48e4d12d523a6214842d25ea245c4d54851899e28bc47c81df085610bc2ce85010eae2144480842b085e16742808757113a250c4f2891925ea0814052815f107e031ca8e88e892874bd40499541040a0f6c2cb842b085e16742808831101e13b4214842d0b02123c3268713089e4d0c7c58f87118124ce328848e920316742e085810b0627da474c9fb0f022662455c0c30f87057c9e645d9879a0fe42ec44cf899e28ba291c3db0b2e1f0c08d804909be1134303892a899f133c25a84ed085223a429185431f0d148e26788e9096a13b421585431f4e148c724857f085210bc215817502fa22ac3f1452380d2582429148e98afe169c3798429085e254c460882512c123561fc84d525cd14162bf8429085e4bd436c892f01d61cc426393e50b81133e2678429085a141449188d5126616740f4857f122224644748489090e024c97a892f0ca2250a474c429085e10ac4068811105e20a44b3450592d214144808a3903d255644e4450591d24ea4094842b085e1d443678505106a1d649a9866312be25ae9fd80b5085610b42ce81e9093e26ba474d3a9025210ac21787510d9e141441a875926a6198c9fd80b5085a28bc2ce849f2ab223a24b4ca2f0e5e10a4217842b0b3a15fc2e0884d109e20bc41389678a0225860b684c692bf4d4c33187510d9e10bc215842d13fe169427f88350eb23bc424f494582524ea2478c21b066120fe9d492f5040a021c9fd44cf83ba16a4267883f1062209c4a2842903be28e447889bb146a081439d80eb10d21aa42654945826606ac4a281df12bb161c4f64935885210bc216893492b30964a2349478cc61b3c4a34953885e10b437985a71041251e217842b085a169424b952909fd239e217842b11cd251637985a71181250e0168906926b161c496c489086e131a493c9e5110622fa48dc429085a1634a5894d8922f024c24448c1885e10ac46048f3a7f650ac4794915aa52127a487d6330a392346379842f085a2342485c429085e2f2c3579368920b1bfc26248e7900a4d32470c205147d237e7f184c691bb1bcc217842d0b4e51643c048db926a1122469c2d706e63052468cf110b565162460c8051062140245ed4d90ca222ce4488813091d22ae4188827098d2296326892a90eb22e44d994d711c120fe2d481ab085e10b429688551062133a2a7d457107d133e217842b02661402265c4cb0a9e133a432d2d510ca1cdc39a8e2290cb4b544328dae805f00bc46e486b8d821ae40fc48658e6236c240bc81724da11b4943481788f211cc92d4805885a10bc3ef47a98cd63f023bcc3d7015e4b8a3b2c76506c20d94683476595720d7456c47559b8614d47024747888a4ffc048472381fe1112373cd291c161abc70e46db82ae0742362c5a10b4630ba353c1472a5e067406180c70225038e0d780e30af519e6326872f29b508f6825823d237d19b6492941e8cab0994048463b87ae070a31bc2cd29a5188620292f08c33032c15c400f801e246a2fec00f122914f6007853c8bf7003c35345f7801e205a043c00f010d179e007886a8bc7003c36d45d9801e20120dac00f036911160078444800f003c003404d801e01321c7c00f071d175e00787a88ba3003c73b45cf801e1de21f2c00f0ec90c56007875482af003c0ab4249801e1d1a119c00f0cf107fe007866c83fb003c32a41fb801e18ea0fcc00f0c6d07d600786208227003c0894181801e18620b0c00f0bf9057e00785fa824f003c2fb411f801e0582014c00f0bcd009600785d68043003c093401d801e173a00bc025001f230408f802900420e0c0fa81f911820084014800f03fa005c00e818111560ffc3bf411f83f223040108029023e057c1fe939104921a1411986c483f323040108381005307ec0fc88bd023e1a44014415f823e1cbc487402983f207ec08f872f10ca057c7d8818f033600a41b980210e4607fc18a9175046a46e20ffc1f903f6047c397886502be3ec40ca80290ba2178c0ff83d305021d8c7b5431580520dcc0fc81fb023e1cbc432815f1f622684010818f0e460c544ea846f114a46da18ac5d90bc607e411a821b22460ca41f286e7062a236a391c017001e07ec119811f0bb207f42f1801d237644ec4d08329043648843738723062a1dfc46d4865804226fa1f2c1fb03f245fc8d4823b22d500a601083e5023e1cbc0af89be8043047c01083cb11a200a21f2c3e5137d17968be91bd046a487a014c11f082e00a21f2c11f03f607e41f286911f61151e0de81bf072613562af81d087cb1794204837b031e10241ad811f0e5e219437b83152752100448584d50a8e0eec4a1935f25a6047c397890b120a0f9448b486588121d0408f45e5832a102408f820506f61ce445984d482bf0b1c46f411f823e239c01089bf0bb21744432811f11ce00840af87150bc9057e08f815f07b621d20afca4302be) (ReplayFast.packedGroup 6 0xe3a1a5c583085210b41a58093008202bc1c7c0a5071e2464483865111660bba1a5d2f90b2a16841a58505123d0d2e2ca855f01d61cc4216953507f207dc0d18f81016a030c18a834b133a27f44b883ed0f510d2e48b875d131225941a588248553007c51282a9145e23e426d8a3f010e24a40ef88cc89b728fc1548159145e23e447089c10e6a16843798429085e10b448585810b8221344278821101e121c326892b09be3e1c26d854a921707a445f48e1840a23e2154c8f911c20aa44e0801f144a05643798a2f0b4203ac47c810f100623a650c892903561e1a154ca2f11f2007c0f088e91452535c4f482a9141d23a646a892f29ae247c154891891ab0524a93952d073a0e4c46a854711bf4ab4055856101d2257a46ac10b01fe257a460c1290b5d20de217842d0b123f8c3aec429085e16242634159945e007c47c81590eba28fc41b8a4490eb07844944837906e20fc49448378b2e14f40f089c0905b1ce4a6d88690cae0094414c67310cd021e2d981f707f24bd4102808703a11f8e05281f48ebb007c512415982b228922a9c59f0aa105665228a2f02b2078428b89c082b328bc49486fd0de210a49d4815902a64fec22280c312be1f0c50c8a030b3e154c0758049022e1e1c2d4c98f0d8e1abc7cd45538b061b640de89c107a61cdc485898e8a9b16542c1959d037e024c45e451787f61cf49864501a9b20b0cab8448f895e054c08292ca85531604214842d055255ac24442a9885210bc40888290a2d01362cf8498803f23e4026801f1106535c98c81c129920e541c980ab014a0634154848f13ee160451a448f8b0616344f642a9812610a4217842d055228d44f6892312b61bc40d585a90ca22084406848e8553024c217842d0b3a0aa40d58a3f0de20784410880d127d052e0a0814b08890aa646a892e831b3bb44af80638492073200fc04d003e018c97a82052a82029407f818d0a02153448f883f12be25841248a21259e267437989b30dae1cd4154454d840a4bd40758093085210bc21584c7104a20ac41788132b46153448c93551239153610280ff25ea024caa08429107e25842a686d713324d544cd454d8852282c9aa89fa8a03081407f80eb2a8210a4217842b1426248c263883f12c2209451c899f105e169c36b84fe831b24d44ae8a1280c7018c2be854d0aa656bc96889671469018e214842f0856018c075810b01fe06344978a35143a257c4b084c727f6269c4128a49105e1b5cad1418d80c603fc08580eb085210bc21686f10a02131c412882b105a20bc409875d031a024c05787e3123224cc48347e3815e0294049895f04924b3c46a893f118227b20c6c10d01fe042c07587e31246262c4b087f3122e1abc4cf818d0e5e23ac7d689ba8fc703fc085842b0fc604a449487f392be1fca280ca13123e257c4b093fb133a23a451086d70551018e217842b00c6284c50e891f13ca167443a86d9037a151c4d983d702521cdc4aa8501106e536243ac0ab014a21d446a406380c628d44f6892311be02ac05288c110ea26ea46fc429085e52540de898b07ae1abc4ad84c526ce2b7a460c429085a024c05580a5015e09244ad883d0ca225dc2478e2928e9018e21488c1122224bc4fb89c5126e024c05580a5049220f49d4897f140e292403188de926f10ac21681bf037a151c2af83930252074c05a8575140d24462ce842f08562354a4a81bd07ae24dc41885010252151c488890d0e6e245a49bc429085e209c44584c50d5e261c4c1893b0e6e536246ac6f10b3a024c05580a5015e22f4124883d275223544d589fb129625b44f087370552096433582c30dae2484aba899891ab10a446a8941126e25444b1873711bf4d54a2d8f1091ab10a42168651091e204c44894d905de1cdc4e448bd885210b4488890712321cdc45e48c18db202ac052892910eb092446a401f809a007c43a8a3f11be24d4214842f25ea081429180eb0e46131c460882490eb21d402688df126a007c0b58429085a287449392f5040a148c04987231182203424448c18b5206ac217842b085a20bc41088c10a0121d602688df10ea24d62bf858113c921d602688df003e05ac49a882512a610a4217820501d6131c0f08874926b237c00f85a9035610bc215842d105e20842808943126a07844d54943a5ea254a49ac935040a254a49ac09301d61c8c4608523126a2872460c4290856230246fc01f0b5206ac214842f085610b451a8a1313da4bd410285230b0e1c8c07584c7104a20bc410850111833e0c0e4806f1d15007e2d481ab085210bc21686f111be4b44a4a877b0afa024c41088e71182203444486cf025204e400f893f03c2256c49989ec927f10a42168941126626aa00fc01f0a322664772893e91bf1bf437885a90356259cad78943118204e44b488df131d25a6a8d899c92cf284c46f898a92bf031c4af4961aa5e0d3c4afc0c3002d254e0f089c4928706ac0f089b311be260a48bc5891215237e3788429085e10b42c486af0a9d214642785c08f0f10a4217842d0afe237a26ac2492751013602688cc899f0d3c1ff8595039a074c0a8856b088a1d1c3e1434f818e5472154c59d085e10acad188e70eae0e34154404d91f2214451784cf009a01b60f489c080c71cdc39a8a48809b0f340998129009a4ab42ca88d5123d013609989170b3a)) (q (ReplayFast.packedGroup 6 0x22fe2bf8581180d22f63578c068a3f528ca92851e85ab11fc16a848691731abc5f348b78286005a45acc2f0e6230b2459c3ef017a1422458c6af15fd1b0e1b086c2915b22dc8b6487582421be40fc82b690e707fc27b4809802a002409240e18036038494c46a390122c1a217c42f05690ba63d683b507c609641749560816302c400b40e78d46039c259486d8b3e24f219dc13f01fe0cea42ed3490d25210e7888df4891310ec244484187ae561241bc73d05a51d3e3a787a890630fe4a134823821602c436c480986d6349237cc6f9267d201607480168fbb21b43ee474b97723c445d0401f803e1d2a3a9c01f0ea51f7600f88408f53007c42145c7803e171a3a2c01f0e891d3e00f874e8f0f4ad4788475d87ee0f2c12f885d27ed1cb62cf8df48e23167c5d046bb8b3e2bca319ce890fb917de3988e188b9f167c6fc45cb8e62385a2dcc4070dea06c41e780230e76202415893bf0ea116a616b86948a8f545c1128071259d14f632894d90a6f50fca6745098cd651ba26dc73f099b3f14211442f81ca10ba260c38306a9119e39e9558885f01c40b2442d841e50f4392442b8e72188a214c4452af50e1e3198386871302d4a9641598b6212a42c986f50e164c0435d8393073217ecaa2872a81830f6422395cf0c161c3200fc01f145e07940f381db138224a44668803144a280c0608a4527524fec09480b50e7a0562060c0c1003e28bc2c281a911ba23444d1849312f503060608389003e28bc0ed954312510e3e1cf8760818310a45178a030b3e0e24397801f0b0a06a4060866f0e220e2c2d886cf272e28fc3788a2511ce14c4ab788cc81830e2421483fb14060e3c3978a2f003e17ec0ed85bf018228a44978751128e4d4a060c429145e280c2cf86f1144a03044944429920228ba1c7ca2f0b7e1cbc00f8a2f0b0a06a4217842b085a0e3c501859f147e1bc43988823148a1d6424b81db0cc64d4c494438f8b9617242e683890e5e0f3c1c785cf02c20e243978a2f003e06a450c898f01f2076c0f285bb0f0e24a446686f3101229121c7c65b2c410e362c980250e150e264e08a2f03ce007a060c01f035228bc2c2880510621cbc3a886cf085e10ac0604387a626119c1a5c06f066505662d2842f085610b43a893530d9e198c48a85088183251428440878cde21ca036c6e30e59007e51788f902b201b400f8087143a14d44ed4087869616843798159003e286426d80c11382021c49481ab0b2e4be40498429085e10b42bf8821101a12244f940c189b6030446a88748697291400f806d02b228fc26d85970a7a03044e085c310e90a4e22292f482b301b451f801f29ae0562036c01f00da0566466853b13ad03064668537143101b600f806d13e616fc2dc85830de210a4217842d02b213340608821101a1224049838e81830d2c2dc85bf099a160c1c6864d02b206ac2a38389148a06ac2a391e90b7e0a4c02280a90182135448f40c18b0616fc1c387030d522f2c4c7810d01810e264aa8963120e14a42e18956869716e42df84cd0b0605643788527085210bc21685a901261224406881310420e2438186a9260a10a41a5810d1d6213043bd895486970d2c50c45a98b7216fc266858302b20e3ea649495071e0d2ca64895507ae00b40de89b30216078448f8505880e17da266c583071a19340ac86f1085210bc21688891122208440981ab0912024ca649495071e0a4c28284cd123d141621486fd0b510a4ea6491e905250e3e5108993071e258a149d495299206ac2c18293099a241c486838f87ae539c1c744cd880e549c26d4293a992255448f83d705264ea40de826102160922227c045089d0e3e214842f0d5e2f2c9b384cc80db007c036838e89b728942948a18871f28941c7852f0a521cc426d850503c21d740ac89cd0a8f4c640e094c90a8e241a3aec9e5123215360e094c90a8f0e541c980ab014a0632282c9b313564c640ac894089b7220c50c438f8a6223321c6c429085e10b4243881311220e24382406d80da1cc42d085830de210bc216838d1106070498c94c91dd60e4c1d980930d52549c3818889104206ac45e438d80da007c50c88d50a4e0e8c1c787310b42160c378842f085a20841c643a3821a1dc4a4a8445029a01fc0cf438f835624a21c6c88906972f2c4c7406d803e233429b8a1903be24a42d985d900d90aa62d984a90b2a06bc0e781d30fea07d41d193de82b3194448d401f803e23e40ac8a2f055228941c7838d0696136c45884df87ae520a26dc38d069622fc39895f486971cc426d834b0b0610b421785a10de606ac410884d0b810d2e2c1873109be06f404980af069622f226fc3cd07a615344868917123d136e0a495272a5a151c1ce839311bd0e3639885a10e2a1bcc07584db0f5201244598505122e1d7441b8825071a06ac44b871f115a043407f84df121922b645681a3116a19ac46148b38b2a041c08788b28f5303ac3d485050b2a199c0838119116722e40f088ad0fc716cc4af81cf0fc61fd23d4c6fd085220dc3a08fa28a0b26cc46281e1021603fc48f84df92be54b226dc0eb0b061684379842f085a0d2c0e381ab104220dc444892705de136c47486670a09136e26f804909b63bac282d59d1161136e22691e912aa181c057828e871f289403681df0697160c214842d06961b6404980af0156) (q (ReplayFast.packedGroup 6 0x11fc335944682a714440a99543041a14440a9873f084607dc4dc46b38e7e0f3c312865f05221acc146420d8a22054c39f8423134e07de7e2899c82a714440a989ab041a07dc05a89a912d60fe498689c09353144410681f7016a26ac0f283f9261a26a44b28bc2841b0834588820d14fe08344b589ba841b077c61781df116a054c10649ab8a2226ac4a989bd0a2226ac4e28953879a254a4e2c1df02a630bc0ef872f041b30b40ef8bd129b2083444449c384b20b0410185e893571cbc0a98511135626e40fb80b513832bd42848a9d162629a4a6c89bf8ca2027429b49b39026533a4d6ca6903b62a0a0a9c5110796054caa48423073e26b405784330db2182430749adaa9626e40ef88b51366269a0a9c511079626b40a98953137b29fc588872f137722cc57a49b994fe26d60ed8a6482a726e44d68511079626d41fc85b31f0207440fb841b02a6257c093837f041223724daca7f0e5e26d24dcc9ad0e5e54d453f89b583b629a44598a5c935b14441e589ad136a254e0fa8952936b1cbc4d9c1df2b3a56ec60c85810b3e26c62e0884d112e26be7888c2e935b14444d5c72f03ca269c0fb80b513532f0c2848ba4934f077c0f28b24934b0fec21093f30845268e1e680af0866523436c49a186ce23c24cfc3f10de6563a4ced30d07ea0dfc211499b9836145c58f49998e7a4d424cbccf129b231024cad38103791b062cf85a11835082e32e820a841b225c7888c18823b1b0408e820c9327583406b499183ca2d3a4c7d5c127b22b82054c5e101512436004890c931b260c6c8450987e21422214c00d085119b60c7866c8abb1bc42ae495d8e7a257249fc739127d21162968844860f4fdc12f83f729260f2c183451b87da146a13bc40704ed09be378826e85431bcc15040378a5200da0dac3d10369262e05a892093130f6432f87128e1b1ce4043870c930f0b14759470d87aa25f40b085610e1a196c0c085e31d49261639b8de493071cdc7004981959a07945bc497f8de625d24bec3d502c21c3a4bdcd4129b2312a4bcc59f0b462fda4bbc5810afe2b9a4bac259084925ce2c08b7a923b2e6cace95ae91a30a6c8e448b187aa1af4386483b8076035a376c3b71075144628881e103d229fc28881e903c2234448e95350dda07d44b9836b06fa1d0415488b1161d0aa62d984a9055230e406380d10f8522c6363924f11622ae24b9c51103d22344376953503c224740fa836b161e25cc5758a99091e2aa24b9d3a902a616cc2038f81088a0f5c0de86810ec91bb641f86ed01c5247639a8737162229fc41f8b0e91a314443fac1e90a03079c532448f87761402154c5950b660aa405587f483eb16cc24788d1015602944af81f5039d23462d9848f022e1fcc0fa895f11a123e63f387bc884b0f0c0d482cd084922de2208f108a231444a9a8ad90fc7077c5ff451195b2144445b874103be2ffc2d881e5080e4fec9d48f810186054c0fa8b850fc611143e1811706d624441be86c70a96490a45bc51115b2077c0f28bff170a20fc376451195b222dc47c81df03ca2ffc6d885b303621bdc20393530ea24fec9d48f81011e144406181530a2a07d42bd8b85088a1654ad8811712221b1c48e411787a6045c0de48f995b2077c0f28bff01c62e1245bcad903ca077c6c285a10e2a16045c28bff0dda038c43288171136228444588150b8256c46d7959d29b2319240bc5a1102e23e23f1c53b1af1038e2d986f529b6165c97a95410c86038c3f146ed8b6606bc3a086ed0b2e0f6c97a82052a821f8c082937901c622dc321864692e3077c5fa48d183a60e7c46887f4842f184400e411b842e011c021811a9283486c8f0822f234508f611e91f9239208e482c423d847a093c4a0424d849a46023fbd3350fee0a324b7c2530472479a4b6c253048a46aa4aec66f12b925ae5878731162125a6679873119e12596398896492cf164c2bd428b8bc20a2a4b2c1e51781258e6e487311b8d25761fd85fa92b7380c3988e00921b00344864307860e0a2a1c2c6f70709255e1d280e90bc125562d88f2c92a70fe4401953506fe106a49cc5cd25dd095612a876c82ab055449c423591622c3a017c02f22ea46e411a921292a3542c148494ba37e488c11a91808f4715aca4041b383661e8a4a3c5830b022bb24a2cff904763fda4a1d21b20ee08e48f04941846e40ea304c2910c120a2a054c0170152024249fc0870bc6007433987fc927753acaaf49379b0e1cc46c449358b620b4a499c5e30ff924be5c68535175924a62cf847f093101b62d8806c924f16142bf8b7e924747a4147490f829216cc4879394914f1bdc12f88a6923f1a447d4491d86d60df4921491b8b3e51fa3b2c291051e011c2f04647a49a24aa047c647011e12021b5c36b0eca34fa48cc68926a1245e3638911253d0dae3b2836a922b05740aa801686d72b241b58cfc9223341c6d786af1b351a0620386590cba178c2fd86811cd1243617085d50455200623f8800920f024c9aa4667920e199a3b6c5610ed9242e325801c920f5294775490185ae0d6247cc71f11d33644473c66b197523861f3881787e2328a270d41b151a1382403c817100d237e1e0870291bb1a3c14748d18ac60242466d3a528564bc245bc01b095e50e2058c14d116d02a605480b0918b361c6bf8bcb19fd230e1cf8f810bc1) (ReplayFast.packedGroup 6 0x28045db499b9336268c05092f50126054c0ef8bfb0a6216743f0873929b619342c089e30b81268e0a981df0cb2266c5fd85310b3a268a4cdc1530fc226ac29885170ffe077c0f2899b164d28561588a128f3b054c6d145dd8b3a1ce49a98b7d0cc611fc24b845316f1008e2da84071f024ea49fd81b10dee0f3c0118bc70562177232ec245234519663ce86590fc2273c0ef8f7707a202bc0de850517fd19663ce81df139e0f5c3f08153015e5674a4481bd101228549d4899501bf037c3b2865d0cb21a3c34185e6942b2f7c5fd8bf9108a30023cec02d0fc118b69d493fb124a047c0de423d923e08f20b0c7390c4a021c3a893530c5a05823b5c6f7080a3ba412f83d10bf2528406285fd024e1dac3ce4a13a72e39a24cac0af07ae4ea4ace8925132928460ab93a88c6718b43194a0f9eee25340de855f020a257c48b45d78196062c1a7883d0abe15ac0a887470bad18ee05783d71eee18ec0de834f0aca04142f08e448fc307a43f04a09941230f2506cc650aa236ba504d4d919cd27ee065885e902f07945e147e18fc2205c6d849f18dea4bd4aa080e1014a055c41e481782a61f844f88da3102e27ea48bc1cf0ace035a461d4ad1a7d205ea9985311186205c41e80cb10be245c97a820501be11140388619140f236434494da922f14c42c08d910b8231944268553112e1e046a048178a62205c48b86f501c1205e29885810882205a48bcd91117232f42a98c3490bf0ffc0e981cd0abe217a461d48907ae02bcace894d0e8206f42a2855f0aca245c7bb81050fe6257c46180d71c8a159a4fdc7e10fc527c63f089ce9173160445b47e193f6054c3f08647117226aa1d3cc2f074e2fc44e5c6d722a522e63238e5503be30b429883071171191e1e6937528aa032c0c5883d0abe217c9738647267126ae0ef8c208fc3077c4f889ab2a8617fc3f08a071c4617fc4e54a07aa86281c50489491c0235ac7078a0b8dae00da504ca072a8635ac47e8d2e940f17fc50389490a62167450481350f021b5c44d889d11161d5ca6c8f491911282662a85531aa9281e1fc837f284d1f861e692b7069e2b1c4e687e11c46272e298859d0b0251dc4e547e18b3a160450386f31c0233c464c8e0f1a5e11fc78884a304060b044508efd0fc1281e2988a070aa632244368c44940f346c4228dec9357281c4d5859d0a6216040ef844113e9281e1fa8761256e14c42ce81df140e30b4ace855117a1281e6168c1d108a2f9a4f8cc212a8617fc70c85810b4227c444d88a1111620542e0960f29b2385a502c0cb263e20f24fdc1e502a627ec72a8bb50a62269c07d89f894032e842a98b3693f707944fd8bc30a6207945004a038f0227f45a04a018b3a16044ffcb4f088227f67888ba493f707945da485f869e133c0a8844510be035c01d81be91bb364ca6c8c5c8c8f01c44e040e1a5ea029410283db0b2e06bc1ff834f088a057c2eb80e10cae191a2ffc3f9284e5564057894d2b3a1b642af81d10bfe23724fccba51676154c5e0475d9d1207e207dc83d031615b40658403036203ec98a875d00e219d411549f7909a225c65d8db11e2236424fac78117e127ce7888d5493e3210c67249ef8cd62e922e7c59d0b9d279e5ed866b1831054e07a8aeb02a6068c0ef80f5181905662c9954702b1277ea678e02935b533c6c849138b3e16846ca40f581ea16cc0c5815285ab23ac4f394ce81eb03d453f81db03c203d40a982d50e5e24d44898e5515b1244e39789ad00be244c56e49ad935a1cc453342d581ea054c16a887513b10b5607a815305aa39544ecc1e115b1272608c89df13b10b560f080f515b2054c4f780f5136a27242d181ab0b022c445878a9915fe1bcc17786510aa22224448881305aa2bd24f7c1e101ea054c56c81db060e29924ebc9d70e6e2f124f6cc9b0e6a31924f5cc9b0e6232624f1c84f101e278a4f4c5511859279e3f387cc8447088c15c49e587ae097c05786088867097c21940f583d203d20fdc3fd035e0f5c12f80af25c6182437c81fb03f23bfa4f1d4cf17ed03d607a87e293c304644efc10713bb0314064801693b734bca6c8c4493b30ff415c953b043e057a4ebcb870e622e224eacb2b29b22dd24e7c1e51709271e617873517fd268e6008551179103d60a989a70a2e077c6178e55185a16841fb930d0e5e16044e495bb01ea271c2e0430784be0c1c4d149c787ee4c34397884f11162f9ca6c830717a103d607a83f7284e0b8c1bf48b997a214462a98c1881eb4adc5f383cd07ee509c28892b706b64c3439783c1138e2734add89cf10da2f2c45c80f5111e1f2417f89d38406320a4e8c20317a1273eadd872f179a154c60949cd879a40cc9bc8444938f087c4e349cba9b2326a183c0af060d27261fb9427261a0f344a4903326f21114a7f89c78192270634482b88a2302bc28842d18ea60b440d648758b6220da288c25f10fa524c304800110e9054e2888153138254d44d2c73d1349271655481df17b5270628881531382145c4dc49c18a22054c28b89a693371c54016899b0aa62c520a9c15315d607944e0851102a6254c5cc49c19382054c57549c182a626f60ef8c0c9377160440a87e729d126ae0ef8c2e9323533c5ea415382a614444c889531552077c0a98bda9323264455449a98436080c8b6420d8a6a24f20fbc2590582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d405b8dfa85d30b0c1dc81a90f0a0ba40dd45e38bc62c34352cbbb0bf70a0469445e399262eec1da859707b64ab497a80eb01262eac2f1872f29b621a432686a928ea1ebc3e4820305fd178e12c82c3076a1bb43f587ad040609e200ecceb003a324a0acc0870e72056200ec6f90e1a2eec0ec809d0b1e0b0c1db8e8f010e1ce437a8c27036216d42e193fb080e1d449a980b51ce2023c74286630ce64e2400e86330f6e1a943c283b103760f544ce415982b224fc2fd85e30d6a5762386c2c31d1e021c39c8597107e535c14083db29b64ab443492f50c9a196c07586a9012651d43d587af0f661e3c3da87c90fce1c345f28cfb1a3202f4acd93891266348a386c8eb1aae354c24480308df31ce420086f91db228046134633810e1bd42c98e850ba1115e0d893fb080e1d449a98e710c65060639c88290e19059e043873908ae059c37081808df306bc97a94d705020f6ca6d8869050a1be432d86c8941b097c47f49c786e6271a4c5d2c52a5e166c4c547f384be2832054c0af12be1fcc0a280a8943f042c0df40d981b2005a50ec0a7024e02c403f81a494371bcc251945905e1216e1f3885a94330b341ae8eb6942f049c06b4a15a5f60cba507c369097928362498403140928060ec8bba93f306f407594a88cd31b9c33449e380fe005a4e3c2d727e117761ec85dc937b07644d049ab83b2309a4d1c54103412686a448bba82030404088801682b314fc2548158933b34a407c8e0a9337293409c8a54932b1b5c56449858eae141a21bc43709951c2e96b84d70e1525f612c82c32a45161e328858729b125c67ba94d88b0f38e44484277a6be1fa43da87d104ed12262c3847f0911259e19385ae874f0fd439e8677074e13da3a1c5a508fe1d0a22ac455092d24de2299136884f06a4a2684a3084d24ce33189329163295436b8a608f330da4529455d8f3215723f1c7e308bd04161e98d51020a218e22281c28f7b20cc3de463b83ea18ea422c73907191f8e3f6862e8fc3497493584f522911bae838823f10c518be31793a505711a7e7888a5c8cb3345439b8cfe8bcf26146c2433386661d420b2c02303d236140ef81650bce0384011815307f6140c60685b50c5a4ea40c58f811cf224943d283150cb1136e50a8268899f008c26d41658bce03840a984cf080e16d428189952752062c7c08e79124a059428280e503d2038401181531b0a196620381b10dee0f3436c83b104d25014509460d942612022f3c0e10a06133c08b84cf01c2140c0a98023107e0d9c6ee8de50cb2344a08bd3a9069e4fec0a88445022e257a26dc1e912e1115e39c808712fa172422b41818dba07fc0c088b088af19cc2f3445588aa115c3a741358e7e2672070c60d01c2140c01187350e62077c26d8135099d136e39789372ab2303a09ac6eb086903860118de7026a140c01181e903be03843f084db17e903860a9802303d2077c34f87e30dd633fc07088fd1a691f8e0ef81e900462fd45f088fd0ec20fd45f5469f8d3e3022070c6f5291227ec07047e19b0a1bae39f955a8d3f550c6c0413583d2008c09a8de68c1b008c6f341358a06183401181531bba361428181530046168426792b71292191c6a58781026a1b5c44e87d50eae3d244d08cc68c1b008c3068d1303be008c47e8c0d1a96008c1b38de50cb321146ea460d82a6377220fc3c9083d140e01185028b77099400b450383ca2e62267c9bd004707a401144a1816a511a187c783105e1d7a08fc47f1041008e011872f02a60c3c37b84cf036216d49a987510cc61b3c08f8659107e07942dd85bf27f64ea45c08b7d016a023c094891b10361d5c3af850316fe12844b3438da6a619cc33787510cbe18940b0838d0d3e1b24306828f01a24fea32cc30f099e047c011872f0ea21b3c9a986630b6a06c437b815303ca16ec2df93fb275202d40478129131a368c48d881b0eae1d7c28184a10af62e142ca8d9a86671bac9a9866f1e0a1d4420381b10dee1a7c3528625076209a47388332823f119c0a980230e5e1d449a986730b6a101c37b954327f64ea41a0808f124a047c47d93311345133e18789a70a2e1f8a1d3d45508460e5c19f82b686cf0d3c26780c303fa1f0c0af8395015611140ab949c861f1f84011872f02a619644cd8869074e556c102934313e21ba41878db12b42230c69f836724890e9e0a980230cb21cbc4cd886903be16fc10289c726864c341fa81630dd20e9c610499b804619644d381e512cb550c5c246598e5e219432c95590bed205e5e08731178517de4b288168b9717dc2e5463b87ae02bc31d8a0e8fc31f84011872f1336197ca6d81e52a962e124cdc0230e5e552c43248a5873e55523f0c7e100461cbc32f94db134d1f8632c80228b97172c70d465983be22d2316c3d7015e18b22eec28d28221c4a011c1e90045176633b84308a631aa445294ce866739e419940238fc216040a9865903ca266c01185d9107e2e042ce85310b82213498185dc8bb31f844cd81530cb2008c2ec89ab0a62167450649ab8b6a101c7c093fb0b0231846d280c30ca253646c6889108fe154c409848d066e024c3e145d983ca2e045968b870a62154c5be40238fc2119c2ec853102a61f8401181e513f1268e2cc8e850a92562a2ecc1530fc216d40f289a3176a1764ad249a38fc2054c01181e508ce) (ReplayFast.packedGroup 6 0xb14675452d851e0a44104839f04c209240e881cd0ad2031c0808956863700740078b0d05d226f418d400f803a2c3400787f3066636a2007cda91a52003c6f0431b86362ff222bc2cd0e420f969bd9484831b063400e83e51b5a0e3e39f8423071e1aca1f2c01d005a36a20e7d52d0ee2257a074c2490ac2157c0e881cf073a031c4af83e501d1063670f8409031a0bc61788de0831b007439c818c866726ac155431b961a1024605800f06350aae4d0801c84f7522400e416787e61bcc12c866b017a1d344b382aa804f1cfc28c401d804e007439f84cd0a321f1200ec01d1b51038e39c8167066502e639c8456803b09ec01385e3003a05ac05c85a71d860e344238e0b0e2a05ac07186e9284238542a28fc50a5a49122d3c01d0b4e09ea05cc01d02d6009c2f1827b0172387c199c3d526a60604339833288af0f540438f050b86115a2f1c27b004e1cbc39c801d03c6387c2d38bbb1ace07d44a48e15259a382a2d3c1e313e22eea291c2d72a5e051c1a783730186040417d4425804218d415c427b84f636a217dd3e7033909ee21287be8173009c0b38e1e80ab0ef412c85e2804f324c69480270b260beca6b83bd00aa550c39f83cf08461d84a2a87ff2a321914abb94e106b60f7c3268bbb0a461bcc05c82cd19d6378412c809d0406504a05cc73f0b2654643269543077a2fbc654825904060b0413d87ab0f6a02e46a94523877a35a46158cef0d6a0b3412c820305823c043bb415983621ce40ac85b50ea24d4c9fd8673011e18ca212c16b00390a16b0680b302263c32081c0c52a75010e16e81032939009e17d802700aa1cfc1e784230ec251543ff864506b60f7c6948bbb008633ac37982591ace382c2128de080870ef46b48e0d1bc60b34101804284f309643ed4121892633aa02ac2fb02d636a400ec01d1bc1009e17d859707b6081497a80eb0126009c39f84232a325154322835b0c9a34a467583bd1ace0b342d387cb0f62522a013c2fb036e1a9408d805506c64bd4049852306f6009c1018d771b32360c21d918280ab046c17d85fb25ea0814391805500fe024c07583db035e1bd41de8ceb04b2080c5d582c104f21ebc3e482ff0d5221a4495916f0d160a140908fb085f7324c32087cd05f61f16aa1959685f71cfcaa18517261a165c973805f10d2108c1ef80eb0d520d6c70f8d29077a0b3417d87c519d61bcc12c87db0356309a320cd670c821f366d487cd07063ca408d8c930c3634a23dfc7bf16191f361c68b0c8f7f077461340b987e202e23b3d38f0fa6035a0c2c767030a05dc8064767a0ae05d48a1470d933e226a1c2c4a907091be610d8cd68d6b33bc10d8d688b7316e49fd4695a3e650c48b745338a6637122eec259131516a65d58d288b4f080c17b436586ca216a1c6c1e317750d669e5835882370f6c2cb94df02350c6e69482e9184d0bc64de801c85d30dcc1ff85a885cf0bc440e8742809f243ca96400f876a0b8c00e83d90cbe003c747804f0c4618942c986a9134206a40ec818d1ace387c4ce8e0b059a1bcc47587c50f9a1f6c3ad82572572162a0c6c38d184d013e171800f06c63a3c1da8b0d003a522432f872f14022eec0d4804f0de60b9c2c98ceb1ace0b340c6889b1e2237ea0c6c7c7031a1d32173c58f03520b8c1b183b519d6359c4ce8e0b184e0b346fd847f0cd63c442d58a1b113638543e3952705ee08043b3418d84ae1772007c01d161a268400786230abe4b144d5400f961a00744d0872f0e72076470f8bab001e54d41da8bd9058a4d7c3f488971e22305a007c73905c60f6432f8c27069e4b140a3952f07fe157c061898928d60e941739531001e3bb40c6828f266e0204348932919d63714162805c85cf4f3c13ec22906b1013e39c8e1e8087513407c947a804f0b1c171861b271e427a00ecc93161a007413e82e70d4a169c1748d29036e2c3434a83d50e2a2c343749421184e20f420180cb140a04fc0a283a504ca040400b80270102035c3f182d9008a010c0c9831b0d7a1adc16381f92092437490792052432489c23b804e8d2b107461345a7961a076435242e785ce324a174ce1f286a309a010c08709ee0b4c2af802085cf0b8c1b1837b0c361f4ca1895e71f5109f6586801d04fa124c4d5427d977601562cb83db255a4bd439180c9043e281c15c401d99d6324c586805504fa007470f86a51ace34a476e825905860f8c0ec82e7184e37eca96847f0b5619ac25042e785860ee42c781a91c2a169c42d872f108e382c6fd847f0cd6286a13ecc93076a01541f18b0d003a0b0c12c827d0b1e02740ec8e1f0de60ba417387eb0dda1cbc379809d035209646b38c27059a1094a128e0b0c9a164c98083932a4e38546fd85e38cd623da13ece1f04fa178c39783b505c62eec1b18d670b2e0f6c95688692ad603ac3548679816e23aa2f1c2c3076a0b8c5dd83631ace309c42d88d51c2909f670f86f304b20b0c1da83e3035609f43978bbb1ace4bd4a6d82cd01261934a12427d83560b8c1b18d670dda267c3f540b784b20b0c3e587c70f621fac13e86790dd90156586801d0bc61ad464981a907c60b0c12c869503b21bcc6138d29016e4b14a9a80550f7e166c70a8dfb1d7e382a34acd2d05ae0dcc0ec8c2b07fe1a5235acc930b1e0f8c1618259013a076470f86f305d21edc05bcc272a5e)) (q (ReplayFast.packedGroup 6 0x3644a938da3039e4ea49fd80c3049202042da8f81020204a40d3852703ee1cbc3a886cf0a0e114c6bc41f798ca53646c241e9827a03a40b98ad903d218ec4e741e982a607dc56c815303d207de1e492b727f6030c20385b51f024ea449283390a0a1e949ab41e982a6273c41f93fb0186101c2da8f8105cd04f607481e91ff636c42d082e9127e04f40fb85bd0e5e21946d18d91108e2e146cd8d3f0cd636140d4894483ef04f449f81f70b0a25ca0fbc9590293368c2978d78827b0fc42d0893f0292197c09e952d0a4e02d449389591b2227b40fb843492b3168445b8d90928b11fc50d47f58a522eb222dc8c308b519f6426884f112e222c3c0897b1a6917fe2978d7283d303a40f489210bfe1fd433e45ff8bfe038453246598dae2dca2ffc92101c22c440709543128a251c2ff865915e9255e2a98ad083d303a40f4867d0fea24860708ad88feb0f5439793088cfb1cbc33e88648d7711fc3fa41e98d7607a23fad53d09df13bc24b46bb83ca2c440a98f11114220542c295a90b3f167c2e046599e22228440a889b1116167c2e081532c1e0bbc57544ad8f022afa0f4c1e515e903a60f480e9194107a607481e9095a4fec05a83e30812079c35d872f0e6e4d4c331865916c620fc0548d1d188e167c23f87f48cb3196441f8b588d77079c9d4813f080e16d47c085c31a26346c5b18d25107e02a42228d2f188a53242a985291a4112b607486bb09592296a3a8e29299d12b60f480e903ce346c2cf88a512422d8c6988d131a4a535c7888581095a3482490cd1b12423c4444d8b631a26222c05489da924322942cf8b651a2e349c69980a9189215442978d0c914b2354a968b6516b2228e05a85088153137c4a6884101fe158c05447f5858625620f4c0e903d22ae23a5c1e515711cb60708ab88d771cd4698465f8a7e0522074c0e90d7624fc32f46bb9552008c666465f83ce2d3a296c35b091d148e32f827a85cf045c18a85b5080e3e049d489250f4a4fec1e989492b6a0ce476641618b42167c5d340e981d20b9c29180b982c202e2291c2e7107e1fd2173c2e70e6e148c49f81e71781148e173873703d22c3a173c5b5080e0b9c1e8852327523e0409f81270a5a197e347868326a5148e31d87f485cf16d420382e7127e4fec9d48f8101860404124808103ce2f045d28b3b1732123c2a9835b29c90b9e0b2815303ce2bac5878a9915ea29942a989492b910a862ce86ba839f167439640e9839e0a841ea865f04f60b9c39787350c46229429680a701d10b9e15094890a46502ca4482e705d204f40f38b73175a2ed45058ba485cf52243fa42a185420a0417386ef8e6a148a173c2a105020b9c291c1e717850b9e1ea8523050216840f38b9916762dcc1618259174a1bbc3358bb505ce2e32150c2a10e5e1cd445242a185421a7e0b28b108543079c0b281531532299458382c313e2252456486e92b92151436b9218839f102443282a103ce073c49f8bc3127e04f45d28b99176a3c44335889f0eb21d0c5c641cf83ce07a4150863b14c904f61e881cf2a4e02b4104813c854310240f481e705421cd439b89d7127e2c4a150c1e70d3e24fc5e1869f127e079c1508b3a854f1d2c4248b948543096416181e70d3e168449f8b3d07c610243778741176a2e94788866b113e228c4c589210f761fbc5b986e9054e4d7c36b8ff305411bbe49f952d016a548c5d2469f83ce07a434f8a9d162629a40fa894916162c0c57785290aa62be234fc1e703d216844a285830d3e293c0fa8949152a2a4c29488b715211a7e2c185a103d2054c34f894912ae3c4444d88a111162054a6c8ae90dde2b9a4abc1530b422b945798af10a52154234fc1e703d2296ca6c8889112e1a7a4a2c5a114ce07d44a495af1c0e22dc57b493fa5a2525405580a501d105260e78111039e0524040819e92671cdc69748a5914a243e281958701c123de644853518d522960718b1090771cdc5e048298dae1e04a21875e903b2cfc3c08b2a8083010441d44db828a4b3a19cc6f703620ce426d83b087b306c437b840726a61d449fd83d92751201605980d68f57164437883bd013a1eaca6c888911261f6c3ad94ec852b0b341f4956105291f9e3978f0510c91f361f794908f8b1b4415b47bf8cee13dc49a86931d0a4e5c33043418e7a0d023d7c9450472094c84d47ab8ca202749a094d88db70f3456346958422554434a45c58e7a19dcb0d840508464f4c1cb94a127660ada0a5d4c9038202ac0a583970086171235ac081032a201217ac2f5270e18143494695a9e650c434946398d2a45bc31c87d322623ea2359d18128621f4c89892230e023e3a352cbcb0d5e03e4a83464182724dbcacd463382825532175c3c10de2222c17545fb87fe1b6a2f1c37b1fb9169e835907b08d641820b4c00d001205a2299d3b119290f6615893a0877301ac99d83a0830f41e40c39292871b2f3c1018be48667002c72042bd8c0a0af4330431b8a663852178d3bb1aed09ee0568e6c803b05acb1c400f84f60074007816b29121f12155c925271909ee6d4800f04f60e32007c01d07b22c34007873f004e2294210400f9b520074586800f0fe60cca0c6c80f0911003e6d4801d161a003c32f818d07b20c6c17882ab1dba0ee4613852d014e02b407481cf0c4650843978df307ce530c45187ef082a) (ReplayFast.packedGroup 6 0xac601382fb1292077c0e382e30cbe059c20f81532b9215141588310883f0fdc1b8875d083d0bee0ef81db14ca0f2401381db038e0b8c1bb873b067203d49748645073a25b40b4896f16dd05a617180f509da045417d816926ad25be0ed8bb10bbe2e7a4b6c2e301ea076c47ccbc30a462dca39dc3770eba108a013c1e103be009c39d88f9004e577c39dc2e3178e1cec1bb947102cd148e09c8828804f009c0f081df0a4623e61408ad88a47577c013c1df038e0b8c013816711f2165c4a492b70a4604140b186e92b9215140648b070b76454c0e490ec928b25146c04967909a213c44b888b12ce53645f58c090f0230424b3cbf318621e0461149598746570a212c6770e721094b0d494b8fea2ed243fcc8f0a5232223aed3d70e8108ae43f875d0455135e0359392847f135c11f44b9907a051409f84930196100c04084b88f8b0f5449886bf0a8108ce11987c4928b36243c08d3492631c3c3478712921327545b542b18dd2058c2dd82b1159123763e08a831eea29c2430cad90e6e2c3a3e0ca7515025364535475d8c6a1482375cf5105710c8e4a588610f82252a18cc5850b02296a11fc86f09b20c620f6d0710dd608fc19181ec8b9f16842e7455d8aba486a126c24d12da3e4a126d223049a412a380cf8f12de1c04911472d9716079c6ba44ad895a2b72360c7351621197627686e90b76197233ac4030362097c6a283d10eba10c232ec5452b924a822ddc9951621157632e9076897316ec98842238cea088a217c3a5085d01ce03982a482cf03d41c380e902cd0c5618a81bc84ff15743e6416782ce12e42b1872d04fe076c53492b70d811cb60b384b90ac613b44a485452b9229fc58892b702c61ba4564813913951b0652a85df14b9158e4ec8a7e89734b6413f81e102ce2b6213fca7f02cf038496c84ce81eb0e1c074872d01ea059c016827f004e172c3bd8c2103b62ee45ca88b3174109fe01680e1160d059e13f939b004e197c95b85cb1842076c59b8bb717722dc41e28167174109fe1e493d304fe0c420f2c1e503be076c53041e594f6079459043118b96175213fc73f099a140c58340f58e5a0e1c46e80f506ee4e6c13f85190e5e03d448e81db121109fe07a939b06ee1dc41e4838701d2009c45a841b073a0e7c1ef827f097212a429f8115258e0c4c0d08081062202c450e85630122306405a8509185d12e607a939b004e22d449886c1185e30b460e84b9183124c607a8377123a2c9213fc8b501ea0ddc48e8b25185e2f4437981a901ea0ddc2c083c904b202741e18c2d29b209fc4494909978622cc5d2427f8eb62424a6c83c50ca209fa46ec72d11ba054c0ed8b9906ee24763b8810d292a02940558445016201fc0ce48f983be26d2398cd6d0e6235aa478ce0f0e62384246ec0e91819228e3608c2f183a306429a88b68f6302044f142cb8b4222da13fc88911221f6c3d882cb1dc209fa396c72d01d2228c0f08c2091471cb46d1485582ca2ba225cc1a90b0211fc78888b71136222c42a84b925911cb645181e10e59234e6ea85351b6d1cb64518153070e03a446e88d30ec61cb2469c8f102a657ec0ed8b8505021deca4a886518ca024c01888d31a7e26341f780bd08fe23e432883c5091a38a4a4548f99b3a122447c87ba91e3179c0c0843491bb228c46e89490e59237645185a301d2076c5c2815307a604340de88dd1b0a02bc63283a30a4e154246ec3d302a604340de80930502361c6ce877b00624d3c427880f1116122446e48a381d2212445187350f6e060461748a390920e1c07481e711462c940a983d3021a06f460680af07a604340de80930b0e2f42451cc2d0a46576a424c0e917fd1eee12c82c129dd059e0d58f111136227c45087bb0f2e059a3dcce110a6a37223dbcbff0e6e30b23d2c081002d1d2e5ff872d83b62e12342c16515a917560b28b068a470a040a9438799420ce619c80e9070e148c5ed81db169e043444186d90ef617546668cdf01263104498843b0061197e974839d06ee0f2495545d58e5e1462291c0e917b6078465d4387867203a4678828106a32f6c0ed8b4e867303a44e242b18272454a0b9ccbb0e6e33c209ec375028e19147f0839506a103a6074813d02e632847fd8cba83d305945544173827a0ac40f4817319410ac609e80e1155107a609e80e9197504f60f482b127524fec061824901023b6442b85c3027a03a4683802d0e7a1d447428211265a5194622433188a62612173c5d5293507a615881e9027a145c19842b1827a0ac40f49543039d0ac6173813d01d2148c054833907f2200caa183cb123a191420d8d3106b6349468d866b0b420fc4158871d113e1d6444e87d51a2633f423f88f1116e13cc24b43399a1233fc5ab89131a02160419c847f1e2219ac1c38d028a4704f40f48d312a86346c788889b1116276c68944ef90923c421c3c89b113e54f445b875909dd0ce6a9688a31a010cc63a58b6285cf04f439642b18dae33f20f4c13d01d2341a0e7cd310e6234ba09ec0e9027a101c0f492e9039d0a961c393fd1cd1073e9d493fb0186092429180b905d2215c0e741f7a7f616d42038e7105624abc73441cfa7524fec0618249010204a405a84070362319469f8daf04b20fa410d82c1054a1edc3dc888b0faa1d5c0e7835b06621b3c3a88e690d0a0ac473241cf880e))) (q (q (ReplayFast.packedGroup 6 0x3b645c98b3516962dbc5cf827716fe16e45d7894b0aa509de1de82c306ba123c13b8739175d0f560c693fb016a1fec07485c32bda0f540f3841f1bba109c2dc8e172a0631fc43f886c884f03a46308d8d289a540c3c18da52606246c39c8e4c883f1fec07480f927524fec09480b50b3a14a42518573083e07146c885b91c01107e07480f90a52128c2b98d850b7237921eac18d0ff603a42e18ed92bda107c1ea8b4d16e22e5459b8427170216e45db894b0aa1109e1de82c306ba55cc13b8739176d0f5620f93a902524fec05a8b99174a0716294847f0b822134981882f09363c543af418d831a07140f383d5084e12dc4018e04896f35fc6cb952d083a02d465a85091b15109e6cf88031c110f560e281e7031a57b47088dd507aa109c241c52f1b81109e0d4842701d2120c63e8cd307e209643d595431bdd120e2ce88b718761544aa18ce0884f167424985c1109a225c3c08c4f0aa2550c6ad43d59b1617fc2ce88b70b8232d44268493112e57ba0e2c18d2bda2e4c5d883d5038a2ea21ead52d083a02d45a58509173d07160e28b9e85f70b0c158c35d10b507163fa85a1116e17045a5884d0926225c17d418dabda06340f381c51006173c158842709060f5429a88031b850f5640183d5096e17044278785289a31fc45b8c3c896f332445b8dcc8907200c2e78c911bbe51343c2884f2bd21702213c02710063492158c8030b9e14a415883d5084e1bcc07c84a30a5206a42e0884d109e20843c288270b16131c2418ccd116e3742213c2b10a52200c2e788510f0a379ca268c9a87ab12e406580d70126170497e858a8563128c29488030b9e009c074883d092604a42e0884f056220a4a9e8cf908fe33da158c0271a6107161588db10de6168421381c5071354bca9a80b51b0232dc2848d8c838b009c1ea81a9096e071462e8c61071230d20e2c8e10de651343c18897038a239c69b8975196512de6be8d3518b632c4220c70d1e21109e01383d5035210746c08c611b1a0274a26847f0f061e243c288211026213c9aa84b70b810f56074841d1a050ac66d883d5004e0ac437985290b3a109c2e088b7109e35f462e87852899109e6588c35084e32ca1eac02705621bcc2ce883d092604a44148d351a6e109c62542b181d2124c6808a0b19e90636af680270d7a063440183d5056254bc05a872d02c214a449e954317810ac6af6818d07aa0584401844117722e545a682b1174111060b0852908822f0a1eac161107a124c09483d510062ed21eac5290b822134417875f0cb22f0a0c6d5ed031a0f54a979535016a1afc396cbb9172a2d342848ba08d7f4b142cd86bf17851c4612c866b0a12262c1618b7a8d7f14a44ff43d5abda063435f80270d7a05845e18b4f0e220f545b582b116d91c465998b31166e0e261c4850887ab57b41ea87110e5a0ac67888509114202d440a952d05611cb62808b7c8d7f009c35e85290b3a110435f4711877a2d1c5bd8b6b05860d749af46bf967e2ddc5c48b5309230d7424886ec831b57b420e84b90196124c0b086bf172a2e8406b8093056206345c546bf82c257b429480d701261704426884f112e203c35f878116d62db42448b688d7f2e745d38489171d1af60748b65083a124c5af8b5b14162d5233ec5a1127911062208a028baf385c5e58889112e210a2bbc5290aed14ee12c82c313de262a288c2c32ae514061ae86ec892312442e0441f8b3a1c421eac7e9112e27f2158c5c1269e14a45c54027804e16142bf85810562059452d894915cd0ac6013857d25a216042c28b9882d30784aee40278562009c0b28a7f05c60ac40b38153031620f42af816907a625242eb92ad020a57242a2856709ae01c4344894282d30ac40b2816906132b640b28500860714ec2978ad485630b8c15880e9031615b42af8569019612e449f84032a4e06c40b483d50a4e107c0f3894b022a4b1c272830306120ec4132828501ad107e17180e90806549c0a443d585c60ac407487fb0806549c2e78493127e05a42e0884d109e225c44583d5083e14440f389090cfa1ade2a88b988cfb2edc3c08bc48a23170442688971b5e15444a2441f909a225c20f81e7103a2cda20fcc670cfa31821eac2e3056203a43fd84032a4e12e4065883d2012035c0c5855f092624fc0b483d50f8a24c435f86b70d7a4aa40fc82070c3254ec1d286d105b218ac1ad81ed0e5a107c6bc81e7076e0b1c5b9885b171d107e59781e718b10ac6013841f12920ac429383a32bd50ac6158841f0502009c6168c0d004e144220fc02702d257721e4cb1f03ce2fda188c4811da505a6171816902ce0c440d1864702d20b8c0b3831103464adc41e80cb124a39e41e49375283e2012188c2e302d2059c1e48027256e39549e981530622059446e433982ca29fa0b4cffb02d10bee3c08b6e82d34e6c1e483770c8a4ba41ce950502d20b8c19c8027114600c2158cbd1004f076c0ef81e1004e0ac420f8a8b14ae2b6c4a4815305f62b3a32fc5531b15107e0f082b1083e252432f875d0e7636142a98d908ebb149c4ac473b83c20ac4632465f8562009c0f08dae831b0634427441fabbe0ac696c82b085f757c44ab42b1856207840ef8ad9004e0ac417d841f129207846d78d9b138e07846328d3f0a4636146d18d910746149c2a9441f856207846d842fbabbe) (ReplayFast.packedGroup 6 0x204ca678d5487db124c17d80370a9a2dca17dc2b1006e013c2a682fb07da03a4153842708823392213c1a91922377c2138ce8854f2cdc1538b4c87db0bec1588037009e032c25c80d70126323c6ee853d1be90bee15885830dfa1bc401b854d0b3a0bec07482cd078214041f687811136227c4458759076e06a43a68511132e53642488c828a23333412c8c768a030ac417d80e919e612dc6f38c9b07d213be12c81a90f55136e12c87aa85f716741588583006e15340c580cb097215a42af82fb0f02226c45087851116205426d83c725921aa406b809303761704075890289b71e0425fc89b11160ede5cc94d916750bee25c80cb0562035c0498de719361944a6c88911026277a158c037009e0ac417d83b709b612fc1c4c32d0712369a26dc493097f358caa18d3a85f70ac401b859d05f60edc25f858509de136ca97834f028e0cb406180430226005c040819f0a4e170442688971b223c4465d44ef8926136e69f95431ad512fe1db82fb056200dc2a684db097e54bc1968b7d016a2cb43888b4289b7124c25fcb752a862d9a1dbc2fb0562079c19ac0370a9a0cd459d8b4f0a762dca19ac49316e50bee158803705f635b4196d52f069e051c1ba80c300861e9435342fb897e36c2158c037009e153417d82b103ce368c01b804f2a86385a158cbb70562550c5c0404f8a7e013a17dc2fb065a0edc0d4833509b616143c0889f0eb2226c2ce84ef18ee320c2488c4089df03a40d4899f2a8633c226dc0e91b2232ec02a8c64866b0edc2c2832d0f02228440a889f0eb2226c17d859d006e15340138403031620f406584b90ad2157c09483352a86035c2e085271bca0a1470081030cc6116a19ac1a90f02226c36b83ed0de6167468382cd077e1d3419a825704320ad21dbc0370a9a2f0401b854d05f62592196c2fb1b62550c71142fb806e153401383e1097e1b5c3c0889d113e079c3ea875909b603a4166835d065a0bec59483b510b60a7414d8b3312362cc217dc3b705f62d3a26dc1e70dae20f409487f116c512fe0f384b7806e15345e144918cd622dc22dc59d0d7511065da8df5191e06a4220441f8a5e0b2a19dc1e716e10ac60f38bb4809f12a4027418d8352015201bc18d006e4ea409f93fb12be042c20385b51f02111436c808107aa03a41588ed90b8620fc66f8e0f1baa0cec293887f029214b40d3433b8676107c1ae848f1911107e6a78553189d0cee32f8c5e85630ac4074818d006e4ea409f84070b6a3e0476c93fb0b8620fc4af844502161b6419d845b1c2e37d4436887f029214446b0433b856203a42ce8529127a063401b883f1c02063401b883f1db20ac420385b51f024ea409f844527f6257c08586d9067614a42ce80e90afe04a405a841e86771674074857f275204a49fd80b50676071466c441f838a107a22dc57f194e332465b8ce719aa30f41ae8637141211fc328886d097e52c220fc57f0b8224f442c8c791b0e35343f78500867714a42ce893d199d0ac63fd803684df1d4405bc6891cd100de0c688d50b9e0f5401b80b704de0ac466f833b1baa322470784ef1bd90cee1fc83cd06765504149895f09b50ac6ae195fb196a22dc6c5426f9c2202de0c683d501d2235405b826f0562175c158818d006e02dc13780270d8e15fc46a85cf0a5222dc1ea80e9004e320c7008d910d5e0f345638884856302dc0c688d52bd2380c1ea86bd01d109be1ea88d519ca0f542ff80e8816f15fc01b818d11aa173c102954125ea03fc052896112be09240e692cf07be570c22d8db0806f06341ea80e911aa173c01b8cdf016e56bc13782b110fe22dc63e42b19c0a096416182b11bda1bb46ac426f9c26322c6f88dd92bd2154a05bc18d11aa0f5401b8cdf01d2173c10292f501d6024c4f8826f016e21fc63e88b918e102de05b8d5884df322c05b8d5c806f06341ea80e911aa173c2dc826f10fe00dc2b98c82806f063446a826f10fe16e42bf83d501d2173c10292f501d6024c4f88531083e323c36b80371905107e64284b718f509be2dc818d07aa03a446a85cf004e0b0c12c86590d8e09bc248841f1bea19ac4c58d60883f57a435f426f88121d0412c82c307c615fc294841f0d7e1c2445b8e010d5e123c2c385e91fda09ba384cd4b1ba21bb6335898a8d7f380c35ec86d1c4519662dc818d07aa03a446a85cf040a4bd4075809313e202dc6b0857f0a5235b445b8d548b7306341ea80e911aa16e467285ff8a5233644368cf08b7306341ea80e911aa173c10292f501d6024c4f88ce50afe14a46668cd9096e32aa158c2c3076a0d741588e13091e37622b9c57f116e21b464e453198ae22dc62644b78b82213c3e3880f0a6223aa248c2c306ba55cc3768e1b0f0e37da20fc5290afe124205bc25905860ed41ae80b70dda23ac3f586a90f5a3c8449543d5831620f4065855f0ad6051409f84450e8e287c00b432f86ba2dca13bc02716c50636af6818d0ff64fec2e180c307aa09dc0f380e91baa06a49d4813f1db20cbc2dc8e0f083e21fc66f8d59084f09641f487aa883f37b42a98c88865f03a41df81a9275204a49fd80b50b6a1bdc0d8802718be32d469c8d8b013a096416683e90f56367439c808707b24d4c3a884810cc61b3ca7e891b0af6206440d87090f0a55843ea81bb1fde0bcc197427787aa06343fd80e90b86)) (q (ReplayFast.packedGroup 6 0xef4207802102d2168c0d5811b11060c8c3788583084a2f0c47a8b99076e194444488911072225c98188130cc61e9c5d2861d1e2252ac177847f0cca2d3c21f8469087a024c04b882107ee040c026869d016a02ec2e380d70ea601fc04080d8884b0084207842506451106010842582d2168c08d88830d6d09de010811b110609da207c02102d2046c4418027079e1cfc72a87ff0c8a108cab6835b09222d8a191c0210236220c5e04169804200dc0b4811b11062c94606809d084905a6010811b006e009c1e7873f0b263954211870f17da2f9c2b78bda8237046c644811b11ee046c0b4840f004e168c1918c44881f05a408d80210ffe395463b8c41193622cc6414323927a32620b4c03702362f420a1c143214609d48484143a33e103c90a411b888200840b4951b0a2e050c2938037004e348424188d30f721d542c08c1d02360fcc0d586f3077a383c6ac94d90ca20b3444488390f1e1f6c331825704b2337c1fb9453056e02d406488c10455046e0a180210882120c3aa802702d2546c1e685270b2e046c72a873f26023d14346832282d3050c4978441006e05a2220c143006e14d4018438983b62f9a0b4c1db1839050e010803702d2050c1c48583078a1cf428b899908460d6c26d84bf03b627442204389871200840a180370a2e12ca25bc2c10d6512ce2598c2c8287050c26d84c90b4615446db820d1ba9050e26d84c90b4606ac1c484b72b5e388c70786f30042546c6b58de51b8e0d7c10182cd077a4d3c42787c71c02050c17b847f09761f7a26dc389004e34bc0138d130aa6346a25bc4c903b60e2426484b709660ef42d18ea70d9a51dc38144b7896e13261c48037004e2f9c01b8c2d185e19f460e44bf877a1b345b9814325e61c0a220c6a518390e260108037004e0f3c72a873f27a61d8432284232ada0f7c1ad8389066a11040ed8491877a109c5b98b4f17860864166825905821bcc3bb4441897e303219ac33517cd05a6010844102d212442d184c90a2e546c2a88e171c1e388c2918d6a899305a4220849103b6168c2a88bc0892300840b484410b0200dc01384910a2e546c4b3859f1831130e61789f5184105a62208021006e009c1e78e550e7e4f4c3b08645084655b41ef8169071308140cc81950ab905a60138169097e076c1c444bf964a30746178bdb12fe2fc20b4cbe703b605a2220c441006e0084606951b1bba375401085171bce148c6a544b7804e0cd2259c1db178112465f38c1d18422c94616848781f215da220c0371732076c606442796e626a45a74389975a23e45da433583b62d8a0b4cb6516ba2d7c2918b54804300840b48c6485f3366c21d8d7882d300840b48037066a0e2417c8031084e0fb4ad94427a9b222444098893102a194424385511376168c04994c917f10be61c48335004200dc17c81490aa10cd601083351b5d0fb608793cd0156199a19ac389004205a401b94d7040a4bd40758093066a00c21c4c0211b090cee2c084a3099220ac40989ac866b0fb46cd42f98b3a168c5fd41a18a5e15420a6c25905820cea0a1c3bd04060be2010c1e1066a07840b48021006e050c0d08c1d006e109c1c494d91126205444888130ca211020a1c03702d20084213838929b2224c40a8891102619440a1814d088a532460e8441890e00c21c4c44107110686087853f095207049e681a1033e0e54052807f0d69121e2c0843b269e155c243444183c205a410292f5012603aca6b8427006e307460183ed8b0210ec29a83ed109e17042ab855512590fb6407882710a500860f08037084e0fb40b48021021e4f340498425884a30b2213c03703c230321f6c16929ae00860f0803707da3034af58c21004200dc2ce89e8804300dc45f8169004e4bd404983db0b3a1ce4a6d88690c9a54c4010842687c30f84b0e44278b8226ec42787b3101e51d44c843ed82d200dc0f083ed021e535c9e68093185a3034212d4d90ca2224440994cf18310fb60f08037184a009c45f83ed2bd61704427888b185a536426188bd17c10fb601b816925ea029410280ff07b6165c37a81af0b6e0fb4389884b090248ac2bd43ed840a4bd407f83db0b2e1bd40d786430af612cc350893085f30d7c17c4389806e30b21a3c53f25c10cee166835f29e1010e0a0804285df194429b82ee866b00dc5e8432d8406465a17dc3690c350ac62fc8397084905a60b480370e9505a601b8168854f0a9c5ef81db16ad0a9e0f081e71631090604785d083ef0b341ae87e4816f3b240dc8e7a806f00dc1538ed9009e1fec9fd80c32752092404084070b6a3a0405b873d0ede108c3a8867303263a1499887250c7a090205bc2a71db200dc0ac87fb004e15349d481f7080e1bdc0d883dd07b20ec41a380b6854f00dc027854d05620bec19682a7066a03a41c48d471aca31445b88ce503520fc426d433589263582153c32d05f60ac401b804f0a9a0cec24981e7054d0cb617d82b1006e16741f68335084e110424884b72a5e0d3c0a3832d0186010c08980170102067c293855118c912de62a94d90ca202744448891112e204c4f994cf1949124601b82fb07da109c2208d4b065a35f46588c5b0cd60b042ee44419ada0cb46d8442783ce0cd615883ed05f600dc2a684b7066a12fc2a68b85065a280a1f6c2fb0562124c1f68d4b18aa5364328809d1122) (q (ReplayFast.packedGroup 6 0x293453a8a6b0f822a044df8a7681671cf4211835b005a1ffc28b802102ca054c08d834127f64ea49a9875110ae0aac49280b5018604a433186cf01660f9405b86f105322a3c52d8ac3052b06a414a4299861206a420f8259013a1eac84e8299214d107e5488a8912360b341f48a14861329741848a4e816f2a6c5658a67035202dc14a43e582362a845558aa3150a0c2648d932329b10bbe0b4820d0042046c0a9959d05de0c2453a8a6b14f62a041d0c1a100610c262ca86f727520d9c9fd85b5080e39e406388fb0f864a9430642ef8236008441f8a7e841b008408d830882d30834010811b14fe00840a9811b2a8605a434f81e92b520e82174c09d05dd0836174820d0042046c53f802102a6046c1b383bf82ca0dac374837d0a9256a48f892450b762a9456a82c315290ba6ace816180420c0c174815302361a7c0f48b0702a6046c1508aeb02c22bd21d0c15302360a841c3c8b715e90c0e010811b14c9058633588b702c23c4211ec16501d229ba106c02105d2054c08d820d03ce2b744c09533153e0c0c45b8ad0841b00841748153023629a45308a5114b2168429788b714b9058644d889f0eb2116a0a2c8e1197e0fa46a1404d84920e82010c021028a00b40108161028a0084016814500420134263803727f64ea476c82e30186545c124837b010208f20b0c7f3098e01320a2c02102c205143f98030828b05840188021041a05840a280b51b9233146dd85091b6d08361068161006108360b0820d03ce0132106c04d0b0a244c6578d7b1ae222dc0a4804f2b650586010804d03ce076c10681610fe62ffca828be682c3008410687f30d8a097c0b0804d03b6303426383cb2c3e4fdc1fb87f718320d6c6168c2f17e2146c16685111842130c29788a1102a1102106c20d077e01340ed841f070e0f9460c441f8a5e03d45f343e58d8a16144d843bf841a1b140b0804d03b600842c281a9077e303426383cb2c3e306423f8bdb185a30bc5f886f113ce22dc1f88f11059a226c44f874d101e222c3ac82570e0a125c3268469120e0a42106c161009a079c2c28021006e0b8c1f28803009e54b448980b504190f96010803702c201340f3858509660f2cb0f83f908360d6c0a280b507ca37446668de7083e37721f2c5cf0b0a136c66c8e011c0637d46aa88cb0dae0b341f2414587960fe420d92cf028a04fc0c78a1689b7136c70c84530a5e1e3449444db8a1232ac672878108a6227c3ac89288967173c2c284b282c3008402681db03ce05843f98e5517fd0586010838f009a0584263c1db2bfd058602681e70b0a550c48984c72b660582263c04d03ce550c4898585009e12ce0a4816193ee1702026c02102c202a40268030841b12cc2638535041a0e1c68088b71a11131e6cf8cb51b1614246bf44b39b66364c65e85091b0d013626d85a3096600840b085f3015e035c05a83d7037a03ac4a6857d263252243bd804d0a0600b448895b30b8221344279303104e222c4628d0711be364c2638d9c8a07136c2d1802102c225342be9319141a1dec28183871a36348429a88b71a61140e26d85a30042058498c8a0d0a0608346f68dd519be22cc708450389b6168c01081610be602bc06b80b507ae06f4075894d0afa4c64a448a0d009a38042938535269e21344279303104e131c66788b71bd1131e29a843b0a0624a448d84c7099617c430f863f0d32194c51d87dc8a4f384c6eb850919c1136e0108161015200c4259802102c217cc05780d7016a4c64a448a0d0ef602a461684db005a25e428d8bde89b71b1426d851b841a3072259c02102c24c64a44877b015207842598c0289b72f845f18be90a120e1a259cc2d256630741068be6865f086c26d416182c200840168b850a4e00b45c280370bb24fec76c82e3065e2d3ca8b8b7305970dec4c34161971a0b2c28d81610a4e2f0c2968b85175a541472a8b63041a12ca296c02104be2e1459283cb2c3e4fdca8283f70fee2dcc1ad8b63059a3adc5da85118a7e1442293c1e1164906d61b981b48a372e645a78bc3174a22cc59242cb80421fcc29695ed125e146c5a38b9d05962e4228dc51b0a4e200c5c2452d809e2e64293d60b00421fcc0b08581169e2e9445b8bc28a3700843f9803702c210241da851b0b0214b402785272c161702296c58102c224bc2e0852790b21fbc5a783b5058a530226dc2cd06be136a291c579081a017228dcb47173a2dec5c88f11058a0da4454451184be14447aa9315056a1a2434393a5100d144625480c5019223340898fd30a35140e9a7843b10011406986839f11fd06862ce81a089b70fac32044c982a61a1217ec3fd05f912fea4489f08977164c38544b790762e12248c0a90c59120e27688c28177004c05d44418b02167a1f0c3b507c110fe0a98854887b0fa43dd40e382d6243a05cc0b901c5109ead28ece884b0f544fd440f841224321dbc98f0a710c8e3bd89c6863325dc58642e981b20c6213bc49305d105a64a38b0c82cf0e1c64f404d84d601320b2c2e302cd03d617180f481c305ac070411b82d6059206cc16b0a0502ee00d8746806f1fcc0744021809a00dc01081db17a1008602680210236220c59d404d82d2076c010811b11062e34010811b1106009c2078277009a0fec39e85c52ade3d6405d8427085a149c22040bb96a2080c25b404d84ee) (ReplayFast.packedGroup 6 0x7162df872f18ca366c6c295dd289a1d449a993fb27521e0c3678663016a04a486c414b8b3a1d449a980e927f64ea43678663016a04a40a58b9f16662d243af87bd2711052e9d4812927f602d49a986630ea21b3c0e287f116562dac5a0825908fe052a0e2c7d70fb21d6441990d4834335f45fb8c5d1b1634043a893a9289a1b3c094830e82c3008c25b81e7004612dc0b085e70b3a13b439785b5080e1d449a981d103a61b3c331898d025202d448d881b01660524198416183b61eda09ac6f7036216d4203875126a63b640e993971d0a19cc1204027911a4ca403780d680471cbc01194db10d213b401385172a86133409a81518cae0682013c15101c207143608027038a05840a880e115ba2a7c5678ad10b0208720e2c161038e0544011872f29b6195c43484ed034316dc05b416182a203840b086c102a224840b0c1510046009c0d08735185e1cd410280ff01d64bd404995410e5e536c32688690d5203a44b08161195a334416a8cda82c31cd439788690b2e188ca6d864d0d5210d46b6820501d64bd4049835d11d605843e589b31909068601182050e5e535c97a872300fe0a0443483db089e536c27695310a82117c6bc868d03d905a621b848a82a31cbc011958702a2535c267856282c30ed497a8205012603ac33c415180461cbca6d864d10d21aa497a8205012603ac0a881e11b0a13b4ae1833b1b350546011820501d6009c39794db25ea024cac385970c46193443486a9181a05445e88bdb114a30620a8c4ed2bd60cec5fc414ba6a64fec33184a08047009c276872f00462194aac930d01c2108c45a83f512d60ddc39888830a02073c36d813911e227ac10185290a82449ca6a818f11ad02ee89c9127045e09148998e73201502ce6bc87371b8d008e28b85e70166008c43040b38a2e179c05987371b8e260c297873708fe114c08793a90a9a4fec0948e0f016a15d2059c51701761edc2f3802702e6263405e8daf09da05242c08d7908a624a440c880f104e02cc6cd9319299231940498651299d02ee39793a90ea24d4c2a693fb02521b3c331898d016a02ea08dc55f038502ee2ce80bb106a1d6448d849d08a635ba05dd5ad0b3a141c3af84531ae502ce251843b120a52aa013c0b3004e0ac406892f4804f1cbc05d802700be043e0f087b681bf156424b40bb8e5e009c02f80bb0f6e077c43040bb8e5e017c4c680b30e5e0b4c2af92d109ee19dc17a8569080a009c27680bb021e53240a584e901563a1422540bb85ea017c27695c3122213b43f1854124fa114c01840b381661cbca6d88690176038401384ed0b6e1b0432b80b6817702cc39794db0cae21a4070802700be13b42db8ad9016f535c140801281671cbc02f8864802718142cb81af0d924d64240801300360a4a013c72f00be0f543fd80e1004b1b044904021804a008405940258042046c01280b7004e02ec06f830715d6071c58783a11531037e08d802115d600840b2811b157202ec06f80b7023600845878aa913862a6206fc02102ca046c05b80272b3a02bc36c80eb15722c3c2bb8afe817700940ed8302816f009c0108e550ffe00940a9811b016e2a9421f8b0b11662bca05bc025038e00840a980270ec20fd40b18e5502ca1ffc0ed873f023616ec374915b026a266a059c1530ba9009e010811b13b2009601280270166008419c802108ce02ec0f481532b92046c18c815302360a841c3869e8167008408d80b302a6009453d802703ee293453c823d090e2a043ff87610e7e0fd432e40b3804e02ec010811b047a02cc0b040278042046c53f80250042054c06f87fb0316032c41e855f025202dc42f894d124a009c9c082050342054c08d8ab3156a2af44148aac816f062c2cd87fb0042046c18c8153016e08642e0884f10b21e143f78151004e05a40e28ad314ae513454541c5804e079c1da8799149e29a41f382c70829037e0128021023608f41068223107e00840b281530236037c0e28a95154a2b54584843f0d46123a0e2c02102a6037c08d82a1107e0c64ae48aeb275204a49fd80b500420a6457b81c51601037e9fd80c72752137c05783d701be1242111c02102ca046c11e822304690a6649e8551152508d60a9811b2b9215143a086c7046a4a7a111d4890042054c08d84bf077d086610c83370a52079c52f421995aa079c53040b794b6079c5674025816e00940fbc0bb00420ce205dc0211caa1fec07d81530c8e046c01080bb15d6008408d81f70d3e29941748af483ef046c58740bb82362a62012c0b70042046c01287fb14fd0096010811b14fe02dc0108153023606c40c58403019620f42af856b02520834ace894906ce02ec217802503422aec5588abd156a2a1c4b88aac8343008408d8153044606845748aef159e07dc56141a18042046c0a9821929b2222444b81a1095a13220d0c0210236054c10c94d9112a1fbc0d08ac5058e0f820d0d4d91112225c0d08ac10f022b8a111cacb16262b6c0fb8b0884332a7454a8a8b03ee2a22012c3db040a4c940af8223004a24c20a8c83d0252062c2cd80cb0806046c010825f0cea10c415a8663043201c414c815102d2054c08d82ef03ce2b742648abf0dae0aaa177ca6914aa22c4155c2cd29f10a6609380d70d061dd4147416994a6079c55740b78236008411e816905de145c3ff802d0166))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce009872f0846004c00580230e5e02cc05b803726a20dfa05bd4fb01e902ce009851700161cbc28c85c516c603a41c4403780463492005c00b2a42004a005c0b302a616fc009800b079e1cbc1718e55071e55b405988032ade0d6c02a80b7006e0d4205bce732a2e264c1124037806e076c05b403793a22fc401b8bd080ab0f3c72a838f2ada55bc441886929b60814a98865b032a0664113863d2b95002e00980b300161cbcab78013100622d40d587310e5e076c40b850100be27ac1de896900aa03043798e22816f02e41608b3a80171cbc00983fb016616c439493d307325424337895d10ea200c171802d026a55bc28f85170dee002a047c08f0af5002e2df86830d0e00bc29f850b0d8e0c44308800b089102ce01180b301c22c1c05980130046172caa180b70e5e038c0ed80d881c721a40a894da81b3008c5da40b380261714009851705c6008c059837f0682079205bc023184102ce009872f07f655bc7ac82e30046004c28b8bb50b7e076c6108013005a1cbcab783fb0b6a1d44ac18f091d0a084446b4087877a080c1b682fe8027021c39a8013004638640a981e703c22f0c46a8c2e810f004c011879d10ca021c6838281170a03d46d1841d098d021e011879d002610d46d188651b62021c5c2874b0352549ca96804f083a54d46c88393073e02d46cd8cbb1a7e19ac48d88190f0a267c2c589ed01264c2a043c5bf00461e74009843510ca1cbc43494db29ae4bd410286a90c9a366c17c809301d605a2009c01300461cbc059808703ce078406c85b102a602dc2e195dc81b33084ac38bb48167004c39b80231c2e054c2e1810e8027008c39780b301c6021c06c8935030216c40b0886929b620b400940e38e5e05646d1893501e902ce011879d0e5e03642e185b10166021c3a580b790d202dca6d40b381b2170c3db898d03b612dc1f685c30f6e076c25b872f26a234fc166893502e602f41f781ab0bce0b8c2df89110d8e366c059843b01c631942f980af07ae210406b811f08924c0c8319203123608e433191d310ce57da071c2e30d8e179c397893502e60ef412c80e31032246c33195810726179c2df872f016610ec08f87db1f3a573c42e411f88762034412848929ee132a071c5bd0b7e209cab0855b098a10ec05940d98046368a060c3bd029902ee1e080558582015205ccb2516e62cec10d82cd077a09641018ef90eed015610182590de20fa4166835f29ea1bfc1c84025872a5742011c02500aa395402a80250e5e521c02a8023017217dc3978f05134d02e6011802500aa1cbc05c956f074e25aa05cc72f28aa0e5c1fb80b9102e076c50288b481731efc27b86770c4e3a4a02ac02500aa0e3c011872f004a0154aa5802d0182205a02ac02500461cbc05c80d900a902e628c816480ab0094011872f0172550c02a956f1371015605c80252a861ffc0118335004602ec0d581db169e2cec5e18ba500aa2dca05dcbd1164a30bc60c8bdb031a2fc205cc0250e5e02e4ab7896b0682038a05cc0b90176038e01189b8817725ac01280230e5e1d449d480e90d9e108c094835b161e1bc45328a9915520a5456440b98172008c40b80bb0183076c45a40bb8e5e00940e789eb040613b437487310a8e1a54012895b07f21cbc21184ed0b7e258c0bd8453233646548b091730652064c0cd8239200902e601180b90182076c05c8be7004a02e460c8bd10e5e04d401180c107f63d649e9842309da02ec101803101c6114c0cc819b023d04d610783330ecd047e08f960d2652068208fc0271131038e012872f084616fc276842d026a00bc06a811f0d1a114c0a18c82817716fc39780250172008c06083fb1eb24f4c5cd842309da150401881350fa6063c08f80bb08a613e46418c0501c6304a09ac8d710de0a1ca18802703d9047e06a888d032a42d40dc911081832d8c5b98ba5164a2d3c05e832e81731cbc01283fb1eb2108c01184ed0b6a04d4ac18f090b3210b42df88d68143448c890823b225100de160821b22b9009601180a101b2009405080230dde16fc050872f0172030421a884705c6008c6cd8b85098e09dc01b81491b2227b404e81df1af1030605080230dde008c0a580a10e5e02e406085930c46047a0a4c4831b61047e6bc8d9108a6008c5c289ed086a027426384ed0292341c2c9872f040655fc0e2908f023e0354249901922e60dec1279184838b1374994845f111a0d3c31485e2823f423c08f960d01aa253c0d0d01922e608e48b0417ba652402403781cc823f465484784bb01aa01741608cba8183008c0508b850352366c25184ed2b8610d449380b90b3a15046bc80c113da038c68340c19b3635e421d872f0c4a03043548f8b098a209408f8d9082c303a415340e381f210ec0bd944c81732194050c0230172038c0e380a082b324cc68340e38172008c397815902c2079c59280e314c9056605c80230297036456c40b98172078405c81db00462e1205cc16100461cbc2df80b90826079c20595dd1e0a3b644228159029502e639781a101723c145ff41a18b7a16fc0b080230b3a13b43978845085618941e48c0d1636164c354847f0a8200c406081a917f210ec2518f8b0a9d02e605c8ed917fd02e60b080b902b22ffa05cc16100461cbc5c281c517ee02e40d041c58046071442441df8946114c244945d2b45) (ReplayFast.packedGroup 6 0x44ac866912d019207f415e41db88324f4c0fb8021060e1cbc95b82490dfa16bc3c8879711162284a87866309ae273426581db2ba653642c4843684974dd41e7824b006d094639e823c8497108c125873d0041092e211824b26ea0e5c10383fd072a0d4c09494530e5e4fdc05a80e901ea16bc3c8888b29b2120a125c6890845090e29a824322f209448d242438496090c90e4535a3ea4924123918883a30ff4a4c405385ae0ff40e8940f062e436cad380530d721c621acc3fd06b114ce85a927b090a4942298c5312212444c23a91108a6314c488a8469221914c6237846b2215127619d8399085e1b0c21f43e787ce0a541f8824e87cf0f9c1f1823480c32194030435f90ca1d0426594c682af12740ab842c81e703cc1af452f8de61bc411e4525915a46fa260c1e303ed0ea61d484de83ff10040ff890109810d0e3be83430a4913c627884f322ad14b605e87950f9914a605e805486870d0ca6a4467810a1d3a221c0d327f50ea6023850486e3077c01b4361871a088c259841f11fa0cba088c5a7022211cc236926882234a0c23c925682174fec06184d50b86044408581e686430c84820904286430c8423b847123f50ca6ab28329241211ec905432988e211cc909418b8316157c4a64313ab9e248a16ec0d1219109f60ef832884d303d410180e0849303a411cc00703ed03f622180fd0012014a04fc0c901a2027a07ec443299631cc07e41d18752000418941b386c20b343579468800f254c0034157892e116c3618166807300ec01c86d88237109c19840718d1e1d92003c3cd000e046c0e1855f258a55642338070800f001c0ab92ce800f001c05280ab0492055c9fd80712ab1055e068800787f20f340de81c30abe3ffc0e880c3000e042c492411b869e10941fc80ab088a02bc0528157142206cc16e82690bb6174c372827c80e30cc41fc83cd0d22152418d8239018201c496781d101a2046a11cc83103be0dc442f836701a6132c3639217252a094c839407180e24b9c36c855f01a23ffa038c6e91062159c99c80710662152418d907523be08e490c41b387f20f340d781b31ffe074407280070762159497341b387f20f342af856d03664b9a293c287077e02f40b3452383f6271a28fcf110501052e3a0814a891309fc1cc81d90911146e14a821b087d1446857910d0fc206e4205450b816614260fb850783b203a2281c1ed006113fe0c786b489f30eeca59422980fe08a227bc7fd08bd13b62d5897c8017002c75d42e580160b9226dc00b2b2d0c6e005831a85e3002c17844cf80165082266c00b0df1132e00586e68993002c53e44c7801655da262c00b2ac5130e005950c86c7002c1b144bf80163d9a25ec00b1e5112ee0058e94896f002c76e44b380162a5a256c00b187d12860058bd8893b002c5534497801633b2245c00b145512260058bbc890f002c6e744838016378222dc00b1951113e0058cfa8883002c6a4443f801634f221bc00b1ba510d60058afc8863002c6ab442f80163662216c00b19b910ae0058e0c883f002c646441d8016307a205c00b17650f960058dda87bb002c6d043db801638520f7c00b03dd0f660058b2287ab002c60543c980162fba1dfc00b17c90ef60058bfc876b002c56b43a1801626da1ccc00b1b550e3e0058d82871b002c6214389801634421c3c00b156d0d7e0058d1e86a3002c691433b8016341219cc00b1a550cde0058d2c866b002c531433180162c32197c00b18a50ca60058c948633002c5e7430f80163202184c00b18e90c0e0058c6285ff002c64342f980162e0a17ac00b177d0bbe0058b9685d3002c5b042d5801637f2165c00b17450ac60058dea8557002c6a942a78016332a150c00b19c50a660058cd6852b002c65c42938016305a143c00b1a310a060058dfa84ff002c614424f801636b2120c00b1bc508f60058e20846b002c67742238016325a10ec0d5033d086600480150c29037e2d28721113a227c3ab875901be13fa107c6df0cf5083610d8139225d08161c9941680c70e7c130806283ef002c5dd41e9919209cc13a908c83cf003c05941e5a12e06e487d410f82721e3c3e8810e83c30b0ca8041218a4600c2007c00b03c209ac0078bbb07ba002c70a8121001e387413581d9184e1fec76c83d919d60d8c397848f1bc104860058e1f001e21940ec8c271bc2002c0078e1d013a25c42c381211acd078600581e11776324c70f800b03b2309c3f98ed919d60d8c6b3885705950786005871503be21945dd8e151926076461387f319d637ec6f08f110cd6227c3ac87431b89077e005800e83b7002c6218c951796321a0e7c00b0a6507160058dfd266634620d0c00b0dce1b1c8fb418d8e822554371867302e506060058c43192a12f4643417388c614820b4c00b18c6080c682416580160e320b0c00b0b5105660058dc482a71a3c1464151a91e50620a6c68b12a1052e00586688287002c6b3411f88a614ac93f410fab364a2419540f58016324a074c00b184d038e7ba870281c3002c69440b9801602e206cc00b19d5030600594228173080c62940b78016382a059c00b1b5101560058d8e806f002c70e40219c3e002e0058020804706ac13f4013a71e50cc0df400b8016004c011872f016e00dc0a9872f0026108c0058023016e02cc0e7954317ce16fc0ed805516c5)) (q (ReplayFast.packedGroup 6 0x17619f834d00b9014e0ef8165009628340da81e6809b077c0b283fd009a097c97882b50d12014a026c16507fa077c02687410d1201849a582b9056e0bf42af80d1072e0dcc0e181e6809b05941fe81df009a0ad415b805381a61a1c33b88650e0101360b281df072e01341b981e7158e070426586c7031203540ca81bc809b09941cb83a502ca077c7dd88ed27ea1ec400b8429009a05840078fa902d250c43b9404d874a3eec1338265072e0ff4080941521b6014cad386b903f20132030c49302ca0ff40ef87410d1e1a2434886e10dba040c15c82b704660344064839700c204041b9805280c3077c28594c9037a2b1c36395aa80bb034c0ce81a502261502026c6350c4e4bc4330869280971bdc030402782fe4b1c1984019825a0b3c07684a501b9000612e81370e5e0f2cb0f800106ee4ba41ce83df07f6006403f8371004e0814053812702021dc418b80c10d5200846f9871d1136222c96481f6806b0a4c4d784a08033000497483fb0042000400c83771f52587c00083772a0a3fec00c930f29465354abc81a5235a036401a866b050100d6088803080331a4409b4001879604dcb0f800126ea4bac1cf8019006a05349e28fa8806b0004975839f07960a34013c68f026d006600092eb073e0f2c04080d502a1000609b83cb004e097c0a98027026e105cb0f80190d12000412f83cb28a63a4c04f85c90762103c10a4019804e04dc3448018804f587c09b84170796009c056803500024f1414182150b9a172406880d50d1203f41d882e1002a4c9c02580e5259e03a2025d4cb278a506c0e3845900620174088829f01b100d601380d5004e029c05680932c3e0dc412e8ea1005a04dc39781df03ee14bc1e5826b01a21a243478691051a095c03180e9098a012c01a804d1136038c06080b11f6211643fc81c9014101361e381a9009900d6074852f261e54941138f450c261724173844b0069012e07483c70a5e012c9879525044e184c2e482e7089600d429f84cb2592224c3ad81bb016e03e40704035898a0f1c06080310ed201c4088805d0be218fc01a889b01c71e9c010403583521e143a6818303761a6c12987450f3e00d2025c0e9098a0f1c0d4852f009614fc06080210f4e226c026c78511161d340dd870305da149c22c404b8d8e132c0c44027826e0f2c013868f0521009eb0f837104ba3a8401681370e5e077c0fb83c7082e012c0cd819901ae1a3c3489517051e506c0268541004e092c78485690abe13a435481430042038c1ed424b81821ba4018805d207217aa038d28d254e11cc842404d8332066c29f86c7099622ec47181b90f5d012e13083a5026e012c40180710d1e1a44147941b009901c63d884af0495013606b8503019a117418e404b84c204dc038818f01ae1a3c348804d004e0a3c025842080e304dc1e58451001a00240408071033d1146016961f01821ba413083a504ba04dc0ef81f70d1e1a44013828f28362a3421080d30f620654967949d0062132c29881b9219510860f6815884bb04dc1e58883000e208c2f980af037a035c07f825d033223fc2f0806f0d221124281425d815e04dc3479418826f14041e5945501b20f2c8038143079610841ef839f08460ddc1ad954b098e555c0ef852f200e07dc0108281091603a40708037078e1644a3685ab0cd6177c05e82cd043602dc1ed853f090611fc270864d08ae1b3c36986d5026e4dbc2d74137859a02f409481370a42114424f881911161d343ef870704ba129c35687a889c312a429f839f040a0a3405680a709c2085405889390ed91496a47820489ff274c143443783ba0cc220cc1d701d10f661fb8a04879f07dc1d3c1e301650c561b8808903eb02cc0fb81e30661022637e81f50c76252419884270a8a02243a080c10dd22194950408987a607d437b93a9080e01ac3fd89251cf21dfc18a80890c92284a1cac3bb078a0c0a035d3a900d64fea05cc0b9089d094e8d4825320450d4e10282b485eb0a5c16282251d550afe2d980c71e6d08ce2028232857b18bc231424b80fe13fa0edc1d70661059601c82bf0496120c15f83710e5e00e40ed82bd2c3e136a01cc03907ee05949e382f483b7222444b872f074e00e436783f703b60e5c17a80210f4e03a217ac83d263a23920edc889112e0afc1d380390d9e0fdc20d864502ca076c17a87a707b10afe1d3837100721b3c1fb930d060e00840db82490e5e1e9c44d888b09060af6a6c80f4849755bc26d403983be00e401b42458d0e093201cc24b007209140b2c0cb259e059419e83970c321a24a2a424586ea076a0fec5251f6a08bc15f41db836e136a0b2c3fd01964b3c19e88e4810f0b9c9ce40398072017c0fb403984961cbc37e8375256e00e409482bd02ca07dc18386db139a132c36380f501c20cc410190d302ea05b48108087019e1f2433f935a82cb04a441e816503920f620b2c24b02520af441e8375256e0c1c36d89cd0662132c363854b02f207240b291a0807308e40ed81f7016a092c01c833d138100e61258375060e4adc36d86fd057a273426586c7225a44f4122900f0072020a0edc24b08324f4c95b81db057a07dc37e83070db6273401084cb03f90af61258375256e53fc064835883fb1bf40fe80f5057a080c1c441fda19a44b406481fd0d8d0af637e865115be22243c785af02ca) (ReplayFast.packedGroup 6 0xe7ca5e8204805f277432a4029873e0e4c292400f83be00a41ba818f0336003c0c6802906ea077c9a888652a6a06540aa807f06e602cc07481d903ee17cc02b87d304d21b1c26591b0801f00a41b98375033600bc059800f0be61f4c07a8269058e45d202bc445279900be014837306ea063c05980e107b6003c0bf85f3016e1f4c07a8367027203a2014c19b03be00a400083770fa601d401786c7099609a41ed80b702fe4682017c07500520ddc0008081031e066c0ca808709ce015c446933d005d015e0ca819b09ce02047a885c9089500be3e9802f0142057407a887701aa015a050c7d301aa029c2fa82690142424c8d2917709e609d420f40a7a416475c1179196810f0354014800106ee1f4c0ef82e71ea2021c0cd802f00ea4cc403f9313110602040c78195294a029c06e8511083e0d4404f832c814f062c0ae8269231501d6014837700021f4c0ef807f031e066c0ca822b01aa02c408480a705ce04b49938074825b0b9c9c2817282131b1c26585e50f16233a058c7d303be021c0d384cb025a042405841a7a67a139a084c7d303be1b1c2658109013e1a34997805701e904268d091dd045e485a058d193240608bc8e940a7895213942af825480530dec05385f303be01fc040818f033606541e88029016204243b88e6b111a4b0c0db93a90a1500a60cd818f00fe029c2f981a707a202cc2fe81df060200a4084877123d222340db88a702860364162821b237246dc04f91b4836f21943a086e901824a44950809f24ed069e11281278072142a014c0a700fe049c05985f30102063c0ca80d30052142209cc203058e448c0e480d321a1029e0d3837b016606dc0c78039028603d407482c703760f6c09c82bd014e0a020ddc03901d2066c1d181b4836f00e406794950a1106d60ec81f6834f02cc0cd818f06f639cc1ad807901f203640a1821b225e03e40ef81a710ca4ea407481d9041a07dc1d183da834f03e410d81a71e9a1d049d48371077610543f487b501ea03a40e4843c834f12ec9d484c282b311f40ac41a388ee05620cec47902b1062e23a815882ff14ac0ac416988e605620aec46f02b1056e236815882a711ac0ac40e388f6056206ec0e301b905462d6852c829b0f5c10c40238b5a008a0a2d2a90625003e204800e828354bc42f4137ac260512073c51501cd04b63009364823f16c4107411d878224ea088c015293d04060ac832126920ca207fc38705f612ca07ec49d076903ee0ae80c9043e0d6207cc2c7058a12b2079c43701d103b629483bc81cb10640fb40e389e2454427e929681bb453493c84f52509032e0db8248815b10342089222808f277415c4041808e02b40204015801a005404140b1824e0a2a00dc01b002a0332056c0ad10fa0cca053c93702b10246229815880af015c048908f04e642e2048c27104ea466203dc3b70a961b1c09184cb0062445a02ec159100e4cd4126405380f6056201cc83d0346017401c80910cda029c02e81a3107a032c06b80b125520e5c0ac90090a82014c98440a78122017401c80fb000e100c06581d30abe15a40d1883d014e035c0588265100a24940c982848163017401c83d8814f017401c81a30196100c0e9855f0ad220f425c89250ace152427294a509c5024602e84030836108c1cb8689040d017606593fb03be0172038c8fd12e20e2202ec0cb0806008405987e70e820174a9787f32a4e133c37480f5058e48b202ec0b30662017418a84250981017619884bd01660e0c8fc81e3058e07dc0c580f480a71a440f6404d88760562025c0af09221a041d4828e808b0dbc1b6833a806300c419a838701f210d2018c2e501e60ba2013c6f108fe52dc56f401783be05943a08865066212f41fe96390196056c2a4831b248e07341a7833d0c32250434394450e01004e0ef816500960ff40268221043e014c013868f0d121a44081803103ce06bc00982bb0ece0e941cb81c10d8e10a400b844901fe12c4308871880270594029803103ce0ff4013868902061a4434781df0e82013410f822101a20ab402e94c926961b1c2b4855f0ad60b7c0df80130c961d2410b403187fa009c34481030d1e077c0b2874100a6013410f822102020b5c1b98523008a00c4156805d034e18cc9a5854113ba15ac08e82db121500c6344804502060aec1cb82d901ad009e029804d043e0ff4018810300e2040416b8373004e011606992c127cd009e01880710a460dcc1fe8103009a087c080805304421f8c0ef81650926011402e81a70e4e18cc2a0886513ba047431e8026808b0b5c1fe810305760e5c13390db10e618f4022403180a601343f181df02ca124c15986870cee2194053809106e6009cafc8030804f0dcc08a8027047e201c0ac4091816205943f1804d00a60acc33b80a706e60abc06a809101ba0454435857081bb05940ef88650fc61504140815907b6047c05b40b182ca1f8c0268053056619dc053852306e61a1c10f8493020201143d880430282268a022c16503be219406b8805008a00c64038030814f077c43281e70ece09140ef886501aa0204a64844909961b1c2a0835f24ea4a3c04fc46902b101c60b281e7009a087c3f183fd020601c415d8397038210a42a0801701fe050410e81bc80e3077c06980d12992132c363854100ba1c9c432835f251e421c030c47102b1))) (q (q (ReplayFast.packedGroup 6 0x1f61f380f90d2a002402d8df300fa073c3998203067101f607c800900fa0d6c0c084150fd21fac44b888b0e3e0714335820302cd01f607f804523f1019601c80f903be001c2a688650295012e008800d007203e49fd80c30096153446a84d500e602042a08100809700dc1e98007070600dc1e98007066201149fd80c300d60044006803901f2077c025815f0f864404067817d2079012e1e98007008a068201bc011001a00e407c80070096021401b8065127e045c044837080cb16d40ef816109961b1c4634037801a004401c81df000e01941988037047a088c11a824106de21942474037801a0044032833106de0194198800703be00e4025808500fa02a4082857d07ce03e401b8039000e1ccc04484f90282194405a82a709da121a054c03901f209f4256836f036e0c3a03ec3e701f22b1c022800900fa073c0c040858b2a4de4431407d84060e240b3819b0671019601c80f9000e153449f8ac70012016c01c83e701f2077c032838d05fe09f40e78a0e80cb00e40ef8203050e059c19c866b04b206dc399898b06c5012e01c80f903be001c035834f057e0f9c1b883950096153449f8ac706c6002405c805b0e66216c0c0820306a1016e1118203066d012e00383950662022456383790092088c82a83368093002405c83310e660d941b0905506a1004600380b2801b0f5cace84df129a02bc054855f0afa0cc431d88092aba00441ff95350bf6003401d80490eca1a342a1817b0841004631d8039015202bc0ef84df2b3a001c1b8804b101208941bc804501d604dc008801f006610bc19d851b0d5e0f040d991c70c9a23ba019c73305ea08d200fd641087d00461bc80fd02ae0b1417a84fb089e1abc21840058d0e00149f7815d002205bc9f78033003e06440329445047608bc8d240338246487200fd1e302a64762008c00527de05740c886310eea4d1c1214005a7de034c00f8631000a00cc0ad8775002100ce0a98032800b019c069822d01aa480487290b122960724002877523220a3c0f58271221e29ac03e817724690016900816b001e08a47a88005246900ce874920d229e00cc0b5800f04523d4491e8005852e0c7c2068004806748343ba82472331007e06a80d302de0574019801f02ea065c90e91e3046e08bc92493d5234a0c2c3b3814d022100ce019815300b643ba019d0e900b2476200fc16f02ea487486190ef23c6455488c8033010a0a6c0f980db003e4e64a8980be82eb054c906823b23b105be90091cf0476499a0adc0d5001e090c90e924921864cd40ad85f303ee08dc0dc91e322324e940cb815c82b7003c12190c30fa650b4a4a85c903ee118c0dc815d032e4462008d1a5243a056c06980d5002243bc861828f007209c4256829b053e478c9b692a282b741e4198817502fa061c2309119250246b40ad92668023469490e80d301aa430c147827109660c6400881dd2a260c0c27586d882bb06ec0b7819d02ba49520ddd25f2526054c93d41a3a4e64a2c0ad9082813f481c908809f243501860dd806120c6027c836406180c2068c92c41bba4c249f40ad907282eb05d48aa41b787761ccc45741a7903e4fe48048880800b0724002879b03dd06760b7926683371ccc247419587a630cc3a495be831f24644aa418d885e01341c7418b83ea3b64285417f874e0cc2084c03903be122439794d91122204c2c6816d021211fc04781f682df062c04f928082130424149416d8b1a0be402a847f011d048e0a9920c80631b1c0188123222d01ce039834b054904ee903921102b6412a071c2690011014639e838a8057236412f835280130024028901522ea038c8bb81a322e200ac9dc917280570144015901480a300248ba805122e6057404f9177267a45c2028c463001245d42e4862922ee062c0f89170805700240309174801304ec8bb8009202a00ac8b8815322e60d5c0b6816f033645bc891917f064a014403cc0b7009a120a028c53f028613741aa402b82da002480a819721ea066c8b793a3007e45f4792818e801305bc891813b22ee01e40b4819d00a245cc8b891ad059243d48be802b01b617b40bf88db2552573c22484470a1a422c8bc80090b9245fc9f6831d0c2e1a5c8bd90d1091618fc233417f82da04ec29f84dd1f6105be0b6813b22ee064480a816908c245ca0b6c13b22ee05b480a816922e605fc09d917702da40540ce9171066246b40b7416d827645dc2a4816d2246143c06a917302a645c42fa9179051e077c07a84830ca200da0b6c54b031a45c426c90f502da0cc20c6c549027645dc0a9917306ae4fbc06a908b031a120c242868f22f106368bd917f23021ff40ca417f88c2448a09dc13b202a05fc8b9818d22e21a1c34680d501a645ec8bc908b21a2121424a8486832b1c5c010418f85e603820c6c13b267a405209dc17f22e6056c8b8813b21ea05f4198817f22e6056c8b89159211604ec87a81b9269214fc9e6840b01220b2a0b7c16f21e905fe31490810d0e1a448c0917b21a2221c9d2917f09ee457415c8717054608d20b9c3d7129a02bc2be89f882ab11fc09cc6510b1a04e4714808e804704cc011413987865452096c1d9013a161c250410983b20b2a06ec42b0e6610ba058c4b70165029e0ef88650646045c050c0f30165023e04e86510919021e9d493530ea24fec073808e80af) (ReplayFast.packedGroup 6 0xcc4029802d015e002401b903300621b6406b83b70036410c817868d0c0500de00e80d9005a02bc006833100a601ec01b9027058a0cec2558145031a40aa01bc02d015e30dc0068331005a002401b807b015e014c00e807d0956051481f80f3031900de1628055006e0ef203ec0090662014c143801b077e00dc7fe407b805a0024057800d003a0b8c06b801b87ae02bc199801b0c2900de2d682c5071e11fc05e805304760a7424d8151103605e4405959d031a0562016c00d006e01bc016821b028500b603d83cb001a00dc0fb833100a600b40eb807d0d1240d4140866b004101f698480e880f70074006833100a601bc25f81f703c6146c1c0902880df006426d404f803258e201bc01d01b1003600e80d9000202cc01b800d0002142a01bc2c5001a007405783d711fe06f4ace80d704c2002c066806f0202066448f8036801b000400e800d003207dc02782ab090e015426682c500f6034406380c303ca044c0a282b1009a46d2027c00d03ee0064000801d00fa146c21f83e9011201b4027838f07ba11fc04a404f8002013ca93952d028a06341c9839f01a247443418290812b093c2d5809102925182044c5c302164fec47983dd01a2024484c81b921f901f6006800100f6030c01585c309aa079c13d82090d1a29ca015c00103be00aa03dc00103be4fec015c741006d007600e80d301aa00aa00ec07b290e022403e8039006e0cc47d48087003901ee344868f00f5022633b8620810f02bc1eb843313ca183c0de407d8d1a1a1c03dd2f105720344102407582524c7c19580b50f25017602e93a50e0100de00080370002077c43280d900ea4e940fe88710e0101d602e868d0d0e01d499a9159051d01d609d81a3058a01b2039c33100720f9c03a81f700e6078c127805507ba0bc4048814901bd01d606a80d307ae2534012855f122d01ce0fb963903c600e4036c8e9049d01962a4831b2281018605780e480970a1c7888336806f283409340318002152a012c0d50379008e153804d0859006600c8341004a00641b3818a803354d400c8023004a0d9c1e74023803200941b380230661006601c83ff069e006409e8330803300e40ef92b701b254d4012836703ee00dc1b880e10a5e03c40188021078e06a46f983f10a3e226c44f888b03061d649648e310d561ab4241828107b611fc04c80950c9e19ac00c8454806f00e406c872f2a961a5407a82c101c500c62c882130f06225c28f8020804b00dc004802506e21bf4a9a8030806f00240fb8025256e05fa013c543089a1082012c3ff2a4e09dc004814703ce19141ba8fe1004a18d40a38039045215040d2402384ee079a005c02700164b64025400b806e002c2a0802700460dcc1bb800f0166018408080f90cee01b42028065084101b643784470e92172430595cd2b8e3a4a030c037001e009c1bb800b0a824024030810d033d00de01b800b004e0c3403680e9016615040da949501aa581a036c0272bf20c340058541097a046c03c923080cb1a443938e852659009e00583db050200dc074802301ea0dc437e84cb016e06ac2d285890946009c2414061806e142a018c4cb0a8a046c018404b806e0282022c2c50a35008e016800b008a046c2a280370046058c26484bd01d245041be963906623ddc05781dd041611340c69146808b00dc000850b06e21bf400580af0ef617cc06b87ed028a132c363854100c1008e0228023000202ca011c3710dfa002c2a2802303161bec19884cb084e00c2011c04506e2002c01b851703f60ef421783dd076a015414a84830946008a022c04b0812062c057800b00ca25342f9855f01ae0ebc3f686870089019601b80f280b701e4932404b801610240c5804b0a8a02bc01b84df00b6035c24183310d1e223401f842703ba14cc14980910839016e0fd83b903f6006c19980af07ae06bc2008125060a21e4105826304c238d40ff404b815e17cc06b86910fda01160a285410841002e1b8804b016600dc022800b00da12ea022c073008a016c0fb804b00ca16c405b80d9090616243b582d301ea1cbc32882c709f101ce022805b03ee012c03283bb0de216c401b829707c601cc07480b701ea120c0d581dd0586123c3288331014e1cbc1d19495123a050c0c98093255201340f08349236a0c9c89a40738ef603ca032c35b123a12f202dc04b016600dc283404ba5b2011637e80450a2e01ec2d8883713321cf41fd86c7099600dc0008423292e01d409a8188808b063c1bd8037008a142a024c1d90791011637e84cb06c61b1c02483bb008a0382024d1f7031a48dcae792a9028a4cd40f48302808b12ec0a180b7059a1bf436384cb23ee104c0b98f790de22f2c444888f0fb61f2413680f4806f00dc0228330806f00dc00484c0806f00dc059404583be16d420381b10dee3b64a9393a927f601cc09f80c30f6209bc07393971d0a1f3c188893f099615042238060806f001c39e85b503621bdc0ef8599010d0046826922f02d248ca004c00d000e00440ef803901f200dc1d983d300960194004836306f201f402d804500720d8c1bc807d0172016c100837101f2012417d82bf05ea12b203ec0f90c71002601c80f903be001c1b3953500fa1cbc044800904221f4c2e4845f0a860402044c3e701f2016c022836904060602022c38702ce0ce41438045036d)) (q (ReplayFast.packedGroup 6 0x3d4a6c81d91122204c0b64005800203d400983710ca253644488813050216541b8858d08fe52ac246843901264f340e189e107260e5c06b82bb0d060012008c39507920ef41ea801b06320a4c2c681f70ca2536423f8949111e224444a83bf0f92204c3f7835d059a12341f0809304e2554c9e64007800e004400ac03901d1004600080f5000e0dc424181df00021944008873d07f6145c0fb801b013a16d49a981d30d060b72008c37129b222444098889112e163401a80170471001e241800706e2163437880130002071c0d583eb003a145c8198949110621ec04980150662004409883c50ca2536444488910f1e204c0e5848d0a4e11fc166827905310076241800103ee03d41b8858d29b222444098017811e11fc14040078906077c000800703ee00740b280190036005c38a83f30022007c16a88b3092d007ea6c8889256e225c06c84ef0095006e2c7827f0632006c149401d8b1e0dc4155832f003711fca1b4017890607dc0ef8001256e03641f781db2ade094439e822309de0cda003c0130a2e252444180150196001c010401580120dfc36540078026220c198903301aa0f342ca92ad000e252428b84830002004400a88b301b100560ef800105560b541fa8651261a50cc27f868f00a6407a009c4830502000407a83710b1a1944a6c8891102652ac02680b68023088c184830f063222cc256400d800203d2004c00d02ca000c0ef88650e82002403c93490d1a00040ef920724e203d41638399058e19441c7400982ca077c001874110ca004400680390002006c06982bd007e003c0048161138e142a008c00d02ca000c0ef88650e82152c1db835f05ae005c0ca805a801b00340b280392c72005400882bd01aa010c04080130f62053c29f87a3005d00460b2800303be004400dc8650e820172008c68700360ff408180150572087c0898010803700340b2801a802b00340b280390192031400a81132c71006e01c9638802b034c0068165007258e4008c347002500362ca800d01a227840df400d801a0ff40e882b5057619c400a80110952035c05580a5122a057c2f740158b2a0354a6481bf0232020a008c039000616dc2ca81af010a035c1cd808b277a1112006c595035e000c01c8397075a099413384810022035406880ab255a02144e4821f0d0e00340d385b709a2134c2104011872e5622006c0fb122a144c03b4003880a19dc081800b0072000400180110bf2528415b800d01a218ac31a87c30d2601440ea80390039004633b800b072e4f4c008818b0b2a2724956401180720e5c9e98015023e006c008800a803b0424144401b81620cc426481630702019200ac4050cee040c1338481072e4f4c1d5800b0072000400a8331097e006c00e89490b2a4ab408c810713c202143b38379008e135c0c293a5070a1324867913f224a125427f401d872e4f4cb1c401b81a61baa00ac39727a6002c01c80118382142a001c677080a002c00081df01461e8434795810e561c9c2b4855f001a1b44302860709d2000c0098e84801b101433b8103001617e4a508e9301a21f0c006400383be00040518677080a002c00183970bf23a4c4f0800d82ca062a001c4050cee1a3c395855f0ad200040ef95810e4e002c01c93d300060ae44f096388007193400180a30cee101437b800d068a3a4a006c00b04ce1524aeb40098012492a000c0010035002691c8153247d000600a825f0012000400693a507ae1de42198a0d03f6021cace87f70d1a12fc3ba80110242063200ac00d002a0354033801b07ae17cc9d781bc80370004004850a802b00340008009002a006cb0c80d7015e007200dc001001a002400a801b003b062c015963880374e940d780af07ae56744a681bd01ae15842af856500821c6c71a808d11fe18241a18026802b545c73980d7015e142a004c001001a006401c800910ae5494a6a82251ce60afc00a802b066100560fb81e300a610fc1278f9707b9000600680010032007a000c0150796000400e80af060e06f400d814d275e035a00ac3cb001a4adc00a868f003e1ac400e401f8072151a00ec00109b5005695b800106620f2ca4393092a2e39cc03080d6801b00940fb801500020f2c198800d26121062006c00d002a0074000802501a61a3c13d8465259e136a00ec01507960004012800d01aa015c975806f06fd0056012800d01a600740ef8015003e003c0f3952d00460d8c06c81f7005246cc28d821b009100a602290d7058a03b2011c18b02c221943a080d923f2234486f401f804a013c0129639002a0de400680d501a6007c01e84650052073200fc28f0d1a08c200ac00d01a600dc00c801f002a008c7ae839f03a607342d98f608047007c01b8019001a110c04182bf00e5007e01b801906e2003422180d504160f4401281f701a60074007807f010254b4031844b111a0a44341868d0d1e00b400f802308221034056921102a6481a011c18d00da146c8e8401f8046007c0188033071d00de012850a8063037400f804d0066146c8e04023a1be472491c91f90536008a016c1df022a02c44328741220e42aa012c00d01aa00740ef83d7004a00242f9959d129a00ec2758083001605142b0855f00d2053401688650a960edc3a09265013e008c162818c805b002c01892b7076e147437480c10992454a006c01d001a) (q (ReplayFast.packedGroup 4 0x340038371000a1cbc0008013066255bc28c80d90502038401c80e910f613140a18021059a1cbc02f8ea103ee00e42639455072e0fdc211800f06b61464ab783c50de2120c24582690ca211fc047809d2a060474a09880d1022447405b86ab04b61e3c08787c907b60bdc29f80eb01de03dc0cf81ad025201d43a980590b5d004e0028013002a0362009c72f01b2017c0eb81f6802304c40a8400786e2001439780010006145c0fb8007273655bc06c80f5001306a40048011071202ec220401184b211fc160813880130aac05d8286800f2694198851703ee006420c400586e200340038001072a1bc40028013096a002402a838f07420a5423f858d0ca2536412c888911221e3c44b88131e2205b4246824f1292024c04d809706764f34a648119066214141de81ab0b5a0fbc3e687db104204cc097812b05a1002600280d90012001400380130906123c2c3812d012607dca6484bc8013001400380130012120c00c848f0b0e02740fb89490a9a0daa004c01905320a9c22d847f0b1a1944a6c889110261234047809303ee4f34a6489490552046419882a10a0a01c411a4005800e00040048371000600e400981df002200141c78241088207740ec833105de1d8c1c483ed14320f92002c00906e200040ef8013000e00e4008800503ee) (ReplayFast.packedGroup 3 0x200140ef800701ea0dc4432800b0006036400481f7016625240ef88650e5e120c140858d0ca211fc070800d01d24fec03580d1115500361f182c304b206ac2d680bd05d6511c40c866309320774048833107b607041c9958080130dc4003800101ea0964059848305020b0c0aa4007800a1cbc0038143003255bc1fa8331261a0392003c00f001a001c1b88005000200241988281004209641e286f10e5e19ac241858d08fe0044074824907f206a40478171101a513c070400987d20c7c12c83c50de21cbc0ef84230a320d6c0708009059a07dc44180cb099606ac1348390801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32521 : (runProg 6 (evenMask 217) (s32521,get4 s32521 0) p32521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h60 h72 h80 h88 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s32521 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z6753,(R u1 Z6 1)⟩,⟨Z883,(R (R Z4632 u103 103) u112 112),(R Z7647 u88 88),Z883⟩,⟨(R u93 Z1592 93),Z5266,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3855,Z6876,(R u72 Z178 72)⟩,⟨Z1121,Z4935,Z7782,Z1121⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5483 u103 103) u112 112),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 Z2868 120),Z6118,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z488,Z4187,(R Z7227 u88 88),Z488⟩,⟨Z1335,Z5040,Z1335,Z1335⟩,⟨Z2211,(R Z5600 u103 103),Z2211,Z2211⟩,⟨Z3180,(R Z6355 u88 88),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z578 16),Z4422,(R Z7511 u88 88),(R u16 Z578 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5142,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),(R Z5719 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,Z6534,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,Z6803,(R u65 Z31 65)⟩,⟨Z980,Z4671,(R Z7676 u88 88),Z980⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5300 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R Z5868 u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3885,(R Z6973 u88 88),(R Z269 u8 8)⟩,⟨Z1160,(R Z4970 u102 102),Z7832,Z1160⟩,⟨Z2083,(R (R Z5518 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z6162,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z507,(R Z4234 u112 112),Z7307,Z507⟩,⟨Z1362,Z5067,Z1362,Z1362⟩,⟨Z2239,(R (R Z5635 u60 60) u124 124),Z2239,Z2239⟩,⟨Z3237,Z6406,Z3237,Z3237⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4502 u60 60) u124 124),Z7549,(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5166 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),(R Z5738 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3495,Z6564,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R Z6820 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z999 20),(R (R Z4724 u60 60) u124 124),Z7712,(R u20 Z999 20)⟩,⟨Z1733,(R (R Z5428 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2708 113),Z5990,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4088 u102 102),Z7020,(R Z323 u8 8)⟩,⟨(R u20 Z1202 20),(R Z4992 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2152,(R (R Z5543 u100 100) u103 103),Z2152,Z2152⟩,⟨Z2992,Z6212,Z2992,Z2992⟩⟩,⟨⟨Z541,Z4327,Z7346,Z541⟩,⟨Z1396,Z5103,Z1396,Z1396⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z5661,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R (R Z3313 u112 112) u124 124),(R Z6450 u88 88),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4543 u60 60) u124 124),Z7578,(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u40 40),(R (R (R Z5771 u60 60) u100 100) u124 124),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3550,Z6630,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z6844,(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z4915,Z7751,(R u93 Z1076 93)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5458,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2785 u102 102),Z6046,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z4147,Z7128,(R u65 Z440 65)⟩,⟨Z1304,(R (R (R Z5018 u60 60) u100 100) u124 124),Z1304,Z1304⟩,⟨Z2183,Z5570,Z2183,Z2183⟩,⟨Z3043,Z6266,Z3043,Z3043⟩⟩,⟨⟨Z560,(R (R Z4360 u60 60) u124 124),Z7492,Z560⟩,⟨Z1416,(R Z5122 u112 112),Z1416,Z1416⟩,⟨(R u109 Z2314 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,(R Z6486 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4591 u102 102) u103 103),Z7617,(R u16 Z787 16)⟩,⟨(R u29 Z1554 29),(R Z5238 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3594,Z6678,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z6770,(R u65 Z19 65)⟩,⟨Z926,(R Z4644 u103 103),(R Z7653 u88 88),Z926⟩,⟨Z1606,(R Z5279 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z5842,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,Z6916,(R u65 Z226 65)⟩,⟨Z1140,Z4954,Z7789,Z1140⟩,⟨(R Z1946 u40 40),(R (R Z5491 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6130,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z495,Z4196,Z7248,Z495⟩,⟨Z1346,Z5045,Z1346,Z1346⟩,⟨Z2215,Z5607,Z2215,Z2215⟩,⟨Z3203,Z6366,Z3203,Z3203⟩⟩,⟨⟨(R u16 Z584 16),(R Z4439 u103 103),Z7517,(R u16 Z584 16)⟩,⟨(R u29 Z1472 29),Z5147,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),(R Z5724 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3455,Z6542,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,Z6807,(R u1 Z36 1)⟩,⟨(R Z985 u84 84),Z4687,(R Z7685 u88 88),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5305 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),Z5958,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z4052,Z6987,Z281⟩,⟨Z1172,(R (R Z4976 u60 60) u124 124),Z7846,Z1172⟩,⟨(R u109 Z2110 109),(R Z5527 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z6184,Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4243 u60 60) u124 124),Z7314,Z512⟩,⟨Z1380,Z5088,Z1380,Z1380⟩,⟨Z2243,(R (R (R Z5644 u60 60) u112 112) u124 124),Z2243,Z2243⟩,⟨Z3260,Z6414,Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4516 u100 100),Z7555,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z5172,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3506,Z6574,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R Z6827 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z1003 20),Z4731,Z7718,(R u20 Z1003 20)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5442,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2720 113),Z6001,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4104 u112 112),Z7030,(R u72 Z332 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4999 u60 60) u124 124),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2159,(R Z5553 u102 102),Z2159,Z2159⟩,⟨(R Z2996 u124 124),Z6231,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z545,(R Z4334 u102 102),Z7356,Z545⟩,⟨Z1403,(R Z5107 u103 103),Z1403,Z1403⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z5675 u102 102) u112 112),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3320,(R Z6458 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z729 16),Z4551,Z7587,(R u16 Z729 16)⟩,⟨(R u93 Z1527 93),Z5211,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z5787 u60 60) u100 100) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z6652,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,Z6850,(R u65 Z118 65)⟩,⟨Z1091,Z4920,Z7755,Z1091⟩,⟨Z1820,(R (R Z5465 u100 100) u103 103),Z1820,Z1820⟩,⟨Z2805,Z6058,Z2805,Z2805⟩⟩,⟨⟨Z455,(R Z4159 u103 103),Z7140,Z455⟩,⟨Z1315,(R Z5023 u102 102),Z1315,Z1315⟩,⟨Z2187,Z5576,Z2187,Z2187⟩,⟨(R Z3048 u124 124),Z6274,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z564,Z4378,Z7498,Z564⟩,⟨(R u20 Z1424 20),(R Z5128 u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2318 109),(R Z5701 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3376,Z6496,Z3376,Z3376⟩⟩,⟨⟨(R u16 Z796 16),(R Z4599 u102 102),Z7625,(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),Z5246,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R Z5816 u102 102),Z2522,Z2522⟩,⟨Z3614,Z6694,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,Z6777,(R u65 Z23 65)⟩,⟨(R Z931 u84 84),Z4652,(R Z7659 u88 88),(R Z931 u84 84)⟩,⟨(R u16 Z1625 16),(R Z5284 u102 102),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2574,(R (R Z5851 u60 60) u124 124),Z2574,Z2574⟩⟩,⟨⟨Z244,Z3877,Z6952,Z244⟩,⟨(R Z1145 u88 88),(R Z4958 u103 103),Z7796,(R Z1145 u88 88)⟩,⟨(R Z1950 u40 40),Z5498,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6136,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z499,Z4211,Z7258,Z499⟩,⟨Z1353,(R (R Z5055 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2225,(R (R Z5620 u102 102) u112 112),Z2225,Z2225⟩,⟨Z3208,Z6382,Z3208,Z3208⟩⟩,⟨⟨Z600,(R (R Z4460 u60 60) u124 124),Z7526,Z600⟩,⟨(R u29 Z1483 29),(R (R Z5157 u102 102) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3462,Z6548,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,Z6812,(R u1 Z41 1)⟩,⟨(R u20 Z991 20),(R (R (R Z4700 u60 60) u112 112) u124 124),Z7690,(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5312,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),Z5974,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,Z4063,Z6996,Z290⟩,⟨Z1190,(R Z4982 u102 102),Z1190,Z1190⟩,⟨(R u109 Z2128 109),(R Z5533 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2967 u60 60),Z6193,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z518,Z4248,Z7323,Z518⟩,⟨Z1384,(R Z5093 u102 102),Z1384,Z1384⟩,⟨Z2249,(R (R Z5651 u60 60) u124 124),Z2249,Z2249⟩,⟨Z3267,Z6426,Z3267,Z3267⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4524 u103 103),Z7565,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z5177,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3531,Z6582,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,Z6832,(R u1 Z90 1)⟩,⟨(R u20 Z1007 20),Z4907,Z7734,(R u20 Z1007 20)⟩,⟨Z1765,Z5448,Z1765,Z1765⟩,⟨Z2754,Z6010,Z2754,Z2754⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4116,(R Z7083 u88 88),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u29 Z1261 29),(R Z5004 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2166,(R Z5558 u102 102),Z2166,Z2166⟩,⟨Z3011,Z6244,Z3011,Z3011⟩⟩,⟨⟨Z550,(R Z4339 u103 103),Z7377,Z550⟩,⟨Z1408,Z5113,Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R Z5681 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,(R Z6470 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z773 u80 80),(R Z4568 u100 100),Z7593,(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,Z6660,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,Z6863,(R u65 Z128 65)⟩,⟨Z1107,Z4925,Z7762,Z1107⟩,⟨Z1827,(R Z5474 u102 102),Z1827,Z1827⟩,⟨(R u120 Z2817 120),Z6074,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z471,(R Z4171 u112 112),Z7165,Z471⟩,⟨Z1322,(R Z5029 u103 103),Z1322,Z1322⟩,⟨Z2197,(R (R Z5584 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6286,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z568,Z4395,(R Z7502 u88 88),Z568⟩,⟨Z1440,Z5132,Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R (R Z5709 u100 100) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z6510,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4610 u60 60) u102 102) u124 124),(R Z7636 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),(R Z5822 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,Z6708,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z6797,(R u65 Z27 65)⟩,⟨Z936,(R (R Z4663 u60 60) u124 124),(R Z7671 u88 88),Z936⟩,⟨Z1645,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2578 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z265,Z3881,Z6962,Z265⟩,⟨Z1153,(R (R Z4963 u60 60) u124 124),Z7825,Z1153⟩,⟨(R Z1999 u40 40),(R (R Z5506 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2901 49),Z6150,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z503,(R Z4219 u102 102),Z7278,Z503⟩,⟨Z1357,Z5060,Z1357,Z1357⟩,⟨Z2235,(R (R Z5627 u103 103) u112 112),Z2235,Z2235⟩,⟨Z3232,Z6394,Z3232,Z3232⟩⟩,⟨⟨Z607,(R Z4479 u102 102),Z7534,Z607⟩,⟨(R u93 Z1487 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z5733 u112 112),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3467,Z6556,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,Z6816,(R u65 Z62 65)⟩,⟨(R u20 Z995 20),(R Z4707 u112 112),Z7696,(R u20 Z995 20)⟩,⟨Z1712,(R Z5423 u103 103),Z1712,Z1712⟩,⟨Z2628,(R Z5982 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z317,Z4079,Z7004,Z317⟩,⟨(R Z1197 u88 88),(R (R Z4988 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2139,(R Z5537 u112 112),Z2139,Z2139⟩,⟨Z2982,Z6200,Z2982,Z2982⟩⟩,⟨⟨Z531,Z4316,(R Z7336 u88 88),Z531⟩,⟨Z1389,(R Z5097 u112 112),Z1389,Z1389⟩,⟨Z2257,Z5656,Z2257,Z2257⟩,⟨(R u120 Z3292 120),Z6436,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4534 u112 112),(R Z7571 u88 88),(R u16 Z682 16)⟩,⟨(R u29 Z1503 29),Z5182,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u16 Z2442 16),(R (R Z5760 u100 100) u102 102),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3539,Z6592,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,Z6838,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R Z4911 u100 100),Z7738,(R u29 Z1044 29)⟩,⟨Z1788,(R Z5454 u100 100),Z1788,Z1788⟩,⟨(R u120 Z2764 120),Z6020,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z406,Z4132,Z7101,Z406⟩,⟨(R u93 Z1286 93),(R (R Z5009 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2177,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2177,Z2177⟩,⟨(R Z3023 u60 60),Z6254,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z556,(R Z4350 u112 112),Z7390,Z556⟩,⟨Z1412,(R Z5118 u102 102),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R Z6478 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4580 u60 60) u100 100) u124 124),Z7600,(R u16 Z780 16)⟩,⟨(R u93 Z1535 93),(R Z5230 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R Z5801 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,Z6668,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3843,Z6869,Z141⟩,⟨Z1116,Z4930,Z7776,Z1116⟩,⟨Z1834,(R Z5479 u102 102),Z1834,Z1834⟩,⟨Z2828,Z6086,Z2828,Z2828⟩⟩,⟨⟨Z478,(R (R Z4179 u60 60) u124 124),Z7209,Z478⟩,⟨Z1329,(R Z5035 u103 103),Z1329,Z1329⟩,⟨Z2204,(R Z5590 u103 103),Z2204,Z2204⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6351,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4410 u60 60) u124 124),(R Z7507 u88 88),(R u16 Z572 16)⟩,⟨(R Z1460 u84 84),(R Z5138 u100 100),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2326 109),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,Z6521,Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4616 u102 102),(R Z7642 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5261,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),(R Z5827 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,Z6725,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z6757,(R u1 Z8 1)⟩,⟨(R u20 Z894 20),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z7649 u88 88),(R u20 Z894 20)⟩,⟨(R u93 Z1593 93),(R (R (R Z5274 u60 60) u100 100) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3861,Z6880,(R (R Z191 u84 84) u100 100)⟩,⟨Z1127,Z4936,Z7783,Z1127⟩,⟨Z1931,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1931,Z1931⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6120,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z489,Z4188,(R Z7235 u88 88),Z489⟩,⟨Z1337,Z5041,Z1337,Z1337⟩,⟨Z2212,Z5602,Z2212,Z2212⟩,⟨Z3181,(R Z6356 u88 88),Z3181,Z3181⟩⟩,⟨⟨Z580,Z4427,Z7512,Z580⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5143 u112 112),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z5720 u102 102) u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3451,Z6535,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,Z6804,(R u65 Z32 65)⟩,⟨Z981,(R Z4676 u112 112),(R Z7677 u88 88),Z981⟩,⟨(R (R Z1657 u80 80) u88 88),Z5301,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R Z6975 u88 88),(R Z270 u8 8)⟩,⟨Z1167,(R Z4971 u103 103),Z7833,Z1167⟩,⟨(R u45 Z2084 45),Z5521,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z6164,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z508,(R Z4235 u112 112),(R Z7308 u88 88),Z508⟩,⟨Z1369,(R Z5068 u112 112),Z1369,Z1369⟩,⟨Z2240,(R Z5638 u112 112),Z2240,Z2240⟩,⟨Z3244,Z6408,Z3244,Z3244⟩⟩,⟨⟨Z615,(R (R Z4503 u60 60) u124 124),Z7551,Z615⟩,⟨(R u93 Z1492 93),(R (R Z5167 u103 103) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3496,Z6565,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R Z6822 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z1000 20),(R (R Z4726 u60 60) u124 124),Z7715,(R u20 Z1000 20)⟩,⟨Z1735,(R Z5438 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2713 113),Z5992,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4091 u103 103),Z7022,(R u72 Z328 72)⟩,⟨Z1203,(R Z4993 u102 102),Z1203,Z1203⟩,⟨Z2156,(R (R Z5546 u100 100) u112 112),Z2156,Z2156⟩,⟨(R Z2993 u124 124),Z6214,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z542,Z4328,Z7349,Z542⟩,⟨Z1400,Z5104,Z1400,Z1400⟩,⟨(R (R Z2290 u100 100) u112 112),Z5662,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3317,(R Z6452 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4544 u60 60) u124 124),Z7582,(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3551,Z6632,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z6845,(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R Z4916 u112 112),Z7752,(R u93 Z1077 93)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5459 u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2787,Z6050,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4148,Z7131,(R u65 Z441 65)⟩,⟨Z1307,(R Z5020 u100 100),Z1307,Z1307⟩,⟨Z2184,(R Z5572 u112 112),Z2184,Z2184⟩,⟨Z3044,Z6268,Z3044,Z3044⟩⟩,⟨⟨Z561,Z4367,Z7494,Z561⟩,⟨(R u20 Z1418 20),(R (R Z5124 u60 60) u124 124),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2315 109),Z5696,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3372,(R Z6488 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4592 u102 102) u103 103),Z7618,(R u16 Z789 16)⟩,⟨(R u29 Z1555 29),(R Z5239 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R (R Z5810 u102 102) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,Z6682,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,Z6772,(R u65 Z20 65)⟩,⟨Z927,(R Z4647 u103 103),(R Z7654 u88 88),Z927⟩,⟨(R u16 Z1616 16),(R (R Z5280 u102 102) u112 112),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2556 113),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R Z6947 u88 88),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),Z4955,Z7793,(R Z1142 u88 88)⟩,⟨(R Z1947 u40 40),Z5493,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u120 Z2877 120),Z6131,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z496,Z4198,Z7250,Z496⟩,⟨Z1347,Z5046,Z1347,Z1347⟩,⟨Z2218,(R (R (R Z5614 u60 60) u100 100) u124 124),Z2218,Z2218⟩,⟨Z3205,Z6368,Z3205,Z3205⟩⟩,⟨⟨Z593,(R Z4451 u112 112),Z7522,Z593⟩,⟨(R u29 Z1473 29),(R Z5151 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R Z5725 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,Z6543,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,Z6808,(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4697 u60 60) u112 112) u124 124),(R Z7686 u88 88),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5306 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),Z5960,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4054,Z6991,(R u72 Z284 72)⟩,⟨Z1174,Z4977,Z1174,Z1174⟩,⟨(R u109 Z2115 109),(R (R Z5529 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2953,(R Z6186 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z513,(R (R Z4244 u60 60) u124 124),Z7315,Z513⟩,⟨Z1381,Z5090,Z1381,Z1381⟩,⟨Z2244,(R Z5645 u112 112),Z2244,Z2244⟩,⟨Z3261,Z6416,Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4519 u102 102),Z7556,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5173 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2396 45),(R Z5745 u112 112),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3527,Z6576,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z6828 u88 88),(R u65 Z71 65)⟩,⟨(R u20 Z1004 20),Z4732,Z7722,(R u20 Z1004 20)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5443,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2731,Z6004,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4110 u60 60) u124 124),Z7034,(R u72 Z334 72)⟩,⟨Z1254,Z5000,Z1254,Z1254⟩,⟨Z2160,(R (R Z5554 u102 102) u112 112),Z2160,Z2160⟩,⟨Z2997,Z6232,Z2997,Z2997⟩⟩,⟨⟨Z546,(R Z4335 u102 102),Z7357,Z546⟩,⟨Z1404,Z5108,Z1404,Z1404⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z5677 u60 60) u102 102) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3321,(R Z6460 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z750,(R (R Z4556 u100 100) u102 102),Z7588,Z750⟩,⟨(R u93 Z1528 93),(R Z5213 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R Z5788 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3568,Z6654,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,Z6852,(R u65 Z125 65)⟩,⟨Z1095,Z4922,Z7757,Z1095⟩,⟨Z1821,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1821,Z1821⟩,⟨Z2807,Z6062,Z2807,Z2807⟩⟩,⟨⟨Z459,(R Z4160 u103 103),Z7152,Z459⟩,⟨Z1316,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1316,Z1316⟩,⟨Z2188,(R (R (R Z5578 u60 60) u112 112) u124 124),Z2188,Z2188⟩,⟨(R Z3049 u124 124),Z6278,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z565,(R Z4384 u100 100),Z7499,Z565⟩,⟨Z1425,(R Z5129 u102 102),Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3378,Z6498,Z3378,Z3378⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4602 u102 102) u112 112),Z7630,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1565 29),(R Z5249 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R (R Z5818 u103 103) u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3615,Z6704,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,Z6793,(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R Z4655 u112 112),(R Z7667 u88 88),(R Z932 u84 84)⟩,⟨(R u16 Z1626 16),(R Z5285 u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2575,Z5852,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3878,Z6953,Z247⟩,⟨Z1146,Z4959,Z7818,Z1146⟩,⟨Z1989,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1989,Z1989⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6142,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z500,Z4212,Z7259,Z500⟩,⟨Z1354,Z5056,Z1354,Z1354⟩,⟨Z2229,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2229,Z2229⟩,⟨Z3209,Z6384,Z3209,Z3209⟩⟩,⟨⟨Z601,Z4467,Z7528,Z601⟩,⟨(R u93 Z1484 93),(R Z5158 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R Z5730 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3463,Z6550,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z6813,(R u1 Z42 1)⟩,⟨(R u20 Z992 20),(R Z4702 u112 112),Z7691,(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),Z5976,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4064,Z7000,(R Z298 u102 102)⟩,⟨Z1193,Z4984,Z1193,Z1193⟩,⟨Z2133,(R Z5534 u103 103),Z2133,Z2133⟩,⟨(R Z2970 u60 60),Z6194,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z519,Z4251,Z7325,Z519⟩,⟨Z1385,(R Z5094 u103 103),Z1385,Z1385⟩,⟨Z2251,Z5652,Z2251,Z2251⟩,⟨Z3268,Z6428,Z3268,Z3268⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4527,(R Z7567 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R Z5178 u112 112),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z5752,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3533,Z6584,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,Z6833,(R u1 Z91 1)⟩,⟨(R u20 Z1008 20),Z4908,Z7735,(R u20 Z1008 20)⟩,⟨Z1770,(R Z5449 u112 112),Z1770,Z1770⟩,⟨(R Z2756 u56 56),Z6012,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4122,Z7092,(R u104 (R u72 Z386 72) 104)⟩,⟨(R u29 Z1266 29),Z5005,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2171,(R Z5559 u103 103),Z2171,Z2171⟩,⟨Z3012,(R Z6246 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z551,(R Z4340 u103 103),Z7381,Z551⟩,⟨Z1409,Z5114,Z1409,Z1409⟩,⟨(R u45 Z2301 45),(R (R Z5682 u103 103) u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3327,(R Z6472 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4577 u60 60) u100 100) u124 124),Z7594,(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z5223,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R (R Z5797 u102 102) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3574,Z6662,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3818,Z6866,(R u65 Z129 65)⟩,⟨Z1108,Z4926,Z7765,Z1108⟩,⟨Z1828,(R Z5475 u102 102),Z1828,Z1828⟩,⟨(R u120 Z2818 120),Z6078,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z472,(R Z4172 u112 112),Z7202,Z472⟩,⟨Z1323,(R Z5030 u103 103),Z1323,Z1323⟩,⟨Z2198,(R (R Z5585 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6288,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z569,Z4396,(R Z7503 u88 88),Z569⟩,⟨Z1442,(R (R Z5135 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u109 Z2323 109),(R Z5710 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3386,Z6512,Z3386,Z3386⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z7637 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5256,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),(R (R Z5823 u103 103) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z6709,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,Z6799,(R u65 Z28 65)⟩,⟨(R u20 Z941 20),(R (R Z4664 u60 60) u124 124),(R Z7672 u88 88),(R u20 Z941 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5291 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z5862,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z266,Z3882,Z6965,Z266⟩,⟨Z1154,Z4964,Z7828,Z1154⟩,⟨(R Z2001 u40 40),(R (R Z5507 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2902 49),Z6152,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z504,(R Z4220 u102 102),Z7280,Z504⟩,⟨Z1358,Z5062,Z1358,Z1358⟩,⟨Z2236,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2236,Z2236⟩,⟨Z3233,Z6400,Z3233,Z3233⟩⟩,⟨⟨Z611,(R Z4483 u103 103),Z7537,Z611⟩,⟨(R u93 Z1488 93),(R Z5163 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R (R Z5735 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3469,Z6557,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,Z6817,(R u65 Z63 65)⟩,⟨(R u20 Z996 20),(R (R Z4721 u60 60) u124 124),Z7699,(R u20 Z996 20)⟩,⟨Z1723,Z5424,Z1723,Z1723⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5984 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z318,Z4080,Z7008,Z318⟩,⟨(R Z1198 u88 88),Z4989,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2146,(R (R Z5539 u60 60) u124 124),Z2146,Z2146⟩,⟨Z2989,Z6206,Z2989,Z2989⟩⟩,⟨⟨Z533,Z4319,(R Z7337 u88 88),Z533⟩,⟨Z1391,(R (R Z5099 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2260,Z5657,Z2260,Z2260⟩,⟨Z3294,Z6440,Z3294,Z3294⟩⟩,⟨⟨Z696,(R Z4535 u112 112),(R Z7572 u88 88),Z696⟩,⟨(R u29 Z1504 29),(R (R (R Z5184 u60 60) u112 112) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2445 16),(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3540,Z6594,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,Z6839,(R u1 Z101 1)⟩,⟨(R u29 Z1050 29),(R Z4912 u102 102),Z7740,(R u29 Z1050 29)⟩,⟨Z1789,(R Z5455 u102 102),Z1789,Z1789⟩,⟨(R u120 Z2771 120),Z6024,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4134,(R Z7112 u88 88),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z5010,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,(R Z5565 u103 103),Z2178,Z2178⟩,⟨Z3037,Z6256,Z3037,Z3037⟩⟩,⟨⟨Z557,(R Z4351 u112 112),Z7397,Z557⟩,⟨Z1413,(R Z5119 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2307 45),Z5691,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3337,(R Z6480 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z781 16),(R Z4583 u100 100),Z7612,(R u16 Z781 16)⟩,⟨(R u93 Z1536 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),(R (R Z5802 u102 102) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,Z6672,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3847,Z6870,(R u20 Z161 20)⟩,⟨Z1117,Z4931,Z7777,Z1117⟩,⟨Z1838,(R Z5480 u102 102),Z1838,Z1838⟩,⟨Z2831,Z6099,Z2831,Z2831⟩⟩,⟨⟨Z481,(R (R Z4180 u60 60) u124 124),(R Z7215 u88 88),Z481⟩,⟨Z1330,Z5036,Z1330,Z1330⟩,⟨Z2205,(R Z5593 u112 112),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6352,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z575,(R (R Z4411 u60 60) u124 124),(R Z7508 u88 88),Z575⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5139 u102 102),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),(R Z5716 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,Z6524,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4619 u102 102),(R Z7643 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5262,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,Z6735,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z6765,(R u1 Z12 1)⟩,⟨(R u20 Z896 20),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z7650 u88 88),(R u20 Z896 20)⟩,⟨(R u93 Z1594 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,Z6881,(R u1 Z195 1)⟩,⟨Z1131,Z4952,Z7785,Z1131⟩,⟨Z1943,(R Z5487 u103 103),Z1943,Z1943⟩,⟨(R u120 Z2871 120),(R Z6122 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z491,Z4194,Z7241,Z491⟩,⟨Z1341,(R Z5042 u112 112),Z1341,Z1341⟩,⟨Z2213,(R Z5603 u112 112),Z2213,Z2213⟩,⟨Z3182,Z6358,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z582 16),(R Z4432 u100 100),Z7513,(R u16 Z582 16)⟩,⟨(R u29 Z1468 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,Z6536,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z6805,(R u65 Z34 65)⟩,⟨(R Z983 u84 84),(R (R Z4683 u60 60) u124 124),(R Z7680 u88 88),(R Z983 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5302,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z5954,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3902,(R Z6979 u88 88),(R u72 Z275 72)⟩,⟨Z1169,Z4973,Z7835,Z1169⟩,⟨(R u45 Z2096 45),(R Z5524 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2934 113),Z6170,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z509,(R Z4236 u112 112),Z7309,Z509⟩,⟨Z1370,(R (R Z5070 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2241,(R (R Z5640 u60 60) u124 124),Z2241,Z2241⟩,⟨Z3258,Z6410,Z3258,Z3258⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4504 u60 60) u124 124),Z7552,(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2393 45),Z5741,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3498,Z6568,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R Z6823 u88 88),(R u65 Z68 65)⟩,⟨(R u20 Z1001 20),(R (R Z4727 u60 60) u124 124),Z7716,(R u20 Z1001 20)⟩,⟨Z1736,(R (R Z5440 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2714 113),Z5994,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4095,Z7026,(R u72 Z329 72)⟩,⟨(R u20 Z1206 20),Z4996,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2157,(R (R (R Z5548 u60 60) u100 100) u124 124),Z2157,Z2157⟩,⟨(R Z2994 u124 124),Z6218,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z543,(R Z4332 u100 100),Z7353,Z543⟩,⟨Z1401,(R Z5105 u100 100),Z1401,Z1401⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R Z5669 u60 60) u100 100) u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3318,(R Z6454 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z722,Z4547,Z7583,Z722⟩,⟨(R u29 Z1509 29),Z5192,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3563,Z6634,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,Z6847,(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R (R Z4918 u60 60) u124 124),Z7753,(R u93 Z1082 93)⟩,⟨(R Z1815 u100 100),(R (R Z5461 u60 60) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2801,(R Z6054 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z446 65),(R Z4152 u100 100),Z7132,(R u65 Z446 65)⟩,⟨Z1309,(R (R Z5021 u102 102) u103 103),Z1309,Z1309⟩,⟨Z2185,(R (R Z5574 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z3046 u124 124),Z6270,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z562,Z4371,Z7495,Z562⟩,⟨Z1419,Z5126,Z1419,Z1419⟩,⟨(R u109 Z2316 109),Z5697,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,(R Z6492 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z790 16),(R Z4595 u102 102),Z7620,(R u16 Z790 16)⟩,⟨(R u29 Z1556 29),(R Z5242 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2520 113),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3596,Z6684,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,Z6775,(R u65 Z21 65)⟩,⟨Z929,(R Z4648 u103 103),(R Z7655 u88 88),Z929⟩,⟨(R u16 Z1623 16),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2557 113),(R Z5846 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,Z6948,(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),(R Z4956 u100 100),Z7794,(R Z1143 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5494 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6132,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z497,Z4203,Z7251,Z497⟩,⟨Z1348,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1348,Z1348⟩,⟨Z2223,(R Z5616 u100 100),Z2223,Z2223⟩,⟨Z3206,Z6378,Z3206,Z3206⟩⟩,⟨⟨Z594,(R (R Z4458 u60 60) u124 124),Z7524,Z594⟩,⟨(R u29 Z1475 29),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),(R Z5726 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,Z6544,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z6809,(R u1 Z39 1)⟩,⟨Z988,(R (R (R Z4698 u60 60) u112 112) u124 124),(R Z7687 u88 88),Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5310 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),Z5964,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4055,Z6992,(R u72 Z285 72)⟩,⟨Z1186,Z4979,Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z5531,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2964,(R Z6188 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z516,Z4246,Z7317,Z516⟩,⟨Z1382,Z5091,Z1382,Z1382⟩,⟨Z2246,(R Z5646 u112 112),Z2246,Z2246⟩,⟨Z3263,Z6422,Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4520 u102 102),Z7559,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2397 45),(R Z5746 u112 112),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3528,Z6578,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z6829,Z88⟩,⟨(R u20 Z1005 20),Z4904,Z7725,(R u20 Z1005 20)⟩,⟨(R Z1762 u100 100),(R Z5446 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2734,Z6006,Z2734,Z2734⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4111 u60 60) u124 124),Z7054,(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),(R Z5002 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2161,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2161,Z2161⟩,⟨(R Z2998 u124 124),Z6238,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z547,(R Z4336 u102 102),Z7364,Z547⟩,⟨Z1406,Z5109,Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R Z5678 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R Z6466 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z771 u80 80),(R Z4563 u100 100),Z7590,(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),Z5215,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),(R (R Z5790 u102 102) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3569,Z6656,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z6853,(R u65 Z126 65)⟩,⟨Z1096,Z4923,Z7758,Z1096⟩,⟨Z1822,(R Z5472 u100 100),Z1822,Z1822⟩,⟨(R Z2810 u56 56),Z6066,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z462,Z4168,Z7156,Z462⟩,⟨Z1317,(R Z5027 u102 102),Z1317,Z1317⟩,⟨Z2189,(R Z5579 u112 112),Z2189,Z2189⟩,⟨(R Z3050 u124 124),Z6282,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4387 u102 102),Z7500,(R u16 Z566 16)⟩,⟨(R u20 Z1427 20),(R Z5130 u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2320 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,Z6500,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4603 u102 102) u112 112),(R Z7633 u88 88),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1566 29),Z5252,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,Z6705,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R Z6794 u88 88),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R Z4656 u112 112),(R Z7668 u88 88),(R Z933 u84 84)⟩,⟨Z1628,(R Z5286 u103 103),Z1628,Z1628⟩,⟨(R u49 Z2576 49),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,Z3879,Z6956,Z256⟩,⟨(R Z1147 u88 88),Z4960,Z7820,(R Z1147 u88 88)⟩,⟨Z1996,(R Z5501 u112 112),Z1996,Z1996⟩,⟨Z2893,Z6146,Z2893,Z2893⟩⟩,⟨⟨Z501,(R Z4216 u100 100),Z7272,Z501⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨Z2231,(R Z5623 u102 102),Z2231,Z2231⟩,⟨Z3211,Z6386,Z3211,Z3211⟩⟩,⟨⟨Z605,Z4472,Z7532,Z605⟩,⟨(R u93 Z1485 93),(R Z5159 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z5731 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3464,Z6552,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,Z6814,(R u1 Z43 1)⟩,⟨(R u20 Z993 20),(R Z4703 u112 112),Z7692,(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),Z5978,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4067,Z7002,Z300⟩,⟨(R Z1195 u88 88),Z4985,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,Z5535,Z2136,Z2136⟩,⟨Z2978,Z6196,Z2978,Z2978⟩⟩,⟨⟨Z522,Z4314,(R Z7333 u88 88),Z522⟩,⟨Z1386,Z5095,Z1386,Z1386⟩,⟨Z2253,(R Z5654 u102 102),Z2253,Z2253⟩,⟨Z3274,Z6430,Z3274,Z3274⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4532,(R Z7568 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3536,Z6586,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z6834,(R u1 Z92 1)⟩,⟨(R u20 Z1009 20),Z4909,Z7736,(R u20 Z1009 20)⟩,⟨Z1782,(R (R Z5451 u60 60) u124 124),Z1782,Z1782⟩,⟨(R Z2757 u56 56),Z6014,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4123,(R Z7095 u88 88),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u29 Z1267 29),Z5006,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2175,(R Z5560 u103 103),Z2175,Z2175⟩,⟨Z3017,(R Z6248 u88 88),Z3017,Z3017⟩⟩,⟨⟨Z554,Z4343,Z7383,Z554⟩,⟨Z1410,Z5115,Z1410,Z1410⟩,⟨(R u45 Z2302 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R Z6474 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z776,(R (R (R Z4578 u60 60) u100 100) u124 124),Z7598,Z776⟩,⟨(R u93 Z1533 93),(R Z5227 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,Z6664,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z6867,(R u65 Z130 65)⟩,⟨Z1111,(R Z4928 u102 102),Z7767,Z1111⟩,⟨Z1832,(R (R Z5476 u102 102) u112 112),Z1832,Z1832⟩,⟨(R u120 Z2820 120),Z6080,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z475,(R (R Z4177 u60 60) u124 124),(R Z7203 u88 88),Z475⟩,⟨Z1327,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1327,Z1327⟩,⟨Z2199,Z5587,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6292,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4402 u112 112),(R Z7505 u88 88),(R u16 Z570 16)⟩,⟨Z1445,Z5136,Z1445,Z1445⟩,⟨(R u109 Z2324 109),(R Z5711 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3388,Z6514,Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z7638 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5259 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,Z6712,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,Z6800,(R u65 Z29 65)⟩,⟨Z962,Z4667,(R Z7673 u88 88),Z962⟩,⟨(R Z1654 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2586 49),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z3883,Z6970,Z267⟩,⟨Z1155,Z4965,Z7830,Z1155⟩,⟨(R Z2002 u40 40),Z5508,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2907 49),Z6154,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z505,(R Z4223 u103 103),Z7285,Z505⟩,⟨Z1359,(R Z5064 u102 102),Z1359,Z1359⟩,⟨Z2237,(R Z5630 u103 103),Z2237,Z2237⟩,⟨Z3234,(R Z6402 u88 88),Z3234,Z3234⟩⟩,⟨⟨(R Z612 u80 80),Z4487,Z7546,(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5164 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z5736,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3472,Z6559,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,(R Z6818 u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z997 20),(R (R Z4722 u60 60) u124 124),Z7700,(R u20 Z997 20)⟩,⟨Z1724,Z5425,Z1724,Z1724⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z5986,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z320,(R Z4084 u100 100),Z7016,Z320⟩,⟨(R Z1199 u88 88),Z4990,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,Z5540,Z2150,Z2150⟩,⟨Z2990,Z6208,Z2990,Z2990⟩⟩,⟨⟨Z534,Z4322,(R Z7340 u88 88),Z534⟩,⟨Z1394,Z5100,Z1394,Z1394⟩,⟨(R Z2266 u60 60),(R Z5658 u112 112),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u120 Z3299 120),Z6444,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4536 u112 112),(R Z7575 u88 88),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5185 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2451 16),(R (R Z5766 u100 100) u103 103),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3542,Z6596,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,Z6841,(R u1 Z102 1)⟩,⟨(R u29 Z1057 29),(R Z4913 u103 103),Z7748,(R u29 Z1057 29)⟩,⟨Z1811,(R Z5456 u103 103),Z1811,Z1811⟩,⟨(R u120 Z2773 120),Z6028,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z429,Z4144,(R Z7116 u88 88),Z429⟩,⟨(R u93 Z1292 93),Z5011,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,(R Z5567 u112 112),Z2180,Z2180⟩,⟨Z3038,Z6258,Z3038,Z3038⟩⟩,⟨⟨Z558,(R Z4352 u112 112),(R Z7489 u88 88),Z558⟩,⟨Z1414,Z5120,Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z5692,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,(R Z6482 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z783 16),(R Z4584 u100 100),Z7615,(R u16 Z783 16)⟩,⟨Z1552,Z5234,Z1552,Z1552⟩,⟨(R u113 Z2516 113),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,Z6674,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3848,Z6872,(R Z163 u8 8)⟩,⟨Z1119,(R Z4932 u112 112),Z7779,Z1119⟩,⟨(R Z1844 u40 40),(R Z5481 u103 103),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2839 u103 103),Z6106,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z483,Z4182,Z7218,Z483⟩,⟨Z1332,(R Z5037 u112 112),Z1332,Z1332⟩,⟨Z2209,(R (R Z5595 u60 60) u124 124),Z2209,Z2209⟩,⟨Z3158,(R Z6353 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4412 u60 60) u124 124),(R Z7509 u88 88),(R u16 Z576 16)⟩,⟨(R Z1462 u124 124),(R Z5140 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2329,(R (R Z5717 u102 102) u103 103),Z2329,Z2329⟩,⟨Z3422,Z6528,Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4623 u103 103),(R Z7645 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5263 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R (R Z5830 u103 103) u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R Z6736 u88 88),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z6766,(R u1 Z18 1)⟩,⟨Z908,(R Z4643 u103 103),(R Z7651 u88 88),Z908⟩,⟨(R u93 Z1595 93),(R Z5278 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),Z5841,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z6882,(R u65 Z221 65)⟩,⟨Z1138,Z4953,Z7786,Z1138⟩,⟨(R Z1945 u40 40),(R Z5489 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6124 u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z492,Z4195,Z7247,Z492⟩,⟨Z1344,(R (R Z5044 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2214,(R (R Z5605 u60 60) u124 124),Z2214,Z2214⟩,⟨Z3183,Z6362,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z583 16),(R Z4435 u102 102),Z7516,(R u16 Z583 16)⟩,⟨(R u29 Z1471 29),Z5146,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),(R Z5723 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z6541,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z6806 u88 88),Z35⟩,⟨(R Z984 u84 84),(R (R Z4684 u60 60) u124 124),(R Z7683 u88 88),(R Z984 u84 84)⟩,⟨Z1659,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2603 113),Z5956,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4050,(R Z6981 u88 88),(R u72 Z276 72)⟩,⟨Z1170,(R Z4974 u112 112),Z7840,Z1170⟩,⟨Z2107,Z5526,Z2107,Z2107⟩,⟨Z2942,Z6182,Z2942,Z2942⟩⟩,⟨⟨Z511,(R (R Z4242 u60 60) u124 124),Z7313,Z511⟩,⟨Z1374,Z5071,Z1374,Z1374⟩,⟨Z2242,Z5642,Z2242,Z2242⟩,⟨Z3259,Z6412,Z3259,Z3259⟩⟩,⟨⟨(R Z617 u80 80),Z4507,Z7554,(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5171 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z5742,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3505,Z6573,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R Z6826 u88 88),(R u65 Z69 65)⟩,⟨(R u20 Z1002 20),(R (R Z4728 u60 60) u124 124),Z7717,(R u20 Z1002 20)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5441,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2719 113),Z5996,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4102 u112 112),Z7029,(R u72 Z331 72)⟩,⟨(R u20 Z1212 20),(R Z4997 u112 112),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2158,(R Z5552 u102 102),Z2158,Z2158⟩,⟨(R Z2995 u124 124),Z6224,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z544,(R Z4333 u102 102),Z7355,Z544⟩,⟨Z1402,(R Z5106 u102 102),Z1402,Z1402⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5674 u102 102),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3319,(R Z6456 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z724,Z4548,Z7585,Z724⟩,⟨(R u29 Z1510 29),Z5208,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z5786 u60 60) u100 100) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z6644,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z6849,(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4919,Z7754,(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5463,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2802,(R Z6056 u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z447 65),(R Z4156 u102 102),Z7139,(R u65 Z447 65)⟩,⟨Z1310,(R Z5022 u102 102),Z1310,Z1310⟩,⟨Z2186,Z5575,Z2186,Z2186⟩,⟨(R Z3047 u124 124),Z6272,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z563,Z4374,Z7496,Z563⟩,⟨(R u20 Z1421 20),Z5127,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2317 109),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,Z6494,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z793 16),(R Z4596 u102 102),Z7622,(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,Z6688,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z6776,(R u65 Z22 65)⟩,⟨(R Z930 u84 84),Z4651,(R Z7658 u88 88),(R Z930 u84 84)⟩,⟨Z1624,(R Z5283 u102 102),Z1624,Z1624⟩,⟨(R u113 Z2558 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,Z6950,(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),(R Z4957 u102 102),Z7795,(R Z1144 u88 88)⟩,⟨Z1949,(R (R Z5496 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6134,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z498,Z4210,Z7252,Z498⟩,⟨Z1349,(R (R Z5054 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2224,(R Z5618 u102 102),Z2224,Z2224⟩,⟨Z3207,Z6380,Z3207,Z3207⟩⟩,⟨⟨Z599,(R (R Z4459 u60 60) u124 124),Z7525,Z599⟩,⟨(R u29 Z1477 29),(R Z5156 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),(R (R Z5727 u103 103) u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,Z6546,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z6811,(R u1 Z40 1)⟩,⟨(R u20 Z990 20),(R (R (R Z4699 u60 60) u112 112) u124 124),Z7688,(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5311 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),Z5968,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4056,Z6995,(R u72 Z287 72)⟩,⟨Z1187,Z4980,Z1187,Z1187⟩,⟨(R u109 Z2122 109),(R Z5532 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z6192,Z2965,Z2965⟩⟩,⟨⟨Z517,Z4247,(R Z7320 u88 88),Z517⟩,⟨Z1383,(R Z5092 u100 100),Z1383,Z1383⟩,⟨Z2247,(R (R Z5650 u60 60) u124 124),Z2247,Z2247⟩,⟨Z3264,Z6424,Z3264,Z3264⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4523 u103 103),Z7564,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z5176,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3530,Z6580,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z6830,(R u1 Z89 1)⟩,⟨(R u20 Z1006 20),Z4906,Z7731,(R u20 Z1006 20)⟩,⟨(R Z1763 u102 102),Z5447,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2742,Z6008,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4112 u60 60) u124 124),Z7057,(R u72 Z380 72)⟩,⟨(R u29 Z1260 29),(R Z5003 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2162,(R Z5557 u102 102),Z2162,Z2162⟩,⟨Z2999,Z6242,Z2999,Z2999⟩⟩,⟨⟨Z548,(R Z4338 u103 103),Z7365,Z548⟩,⟨Z1407,(R (R Z5112 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R Z5680 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R Z6468 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z772 u80 80),(R Z4564 u100 100),Z7592,(R Z772 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5217 u112 112),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z5791 u102 102) u103 103) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3570,Z6658,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,Z6855,(R u65 Z127 65)⟩,⟨Z1101,Z4924,Z7761,Z1101⟩,⟨Z1826,(R (R Z5473 u102 102) u103 103),Z1826,Z1826⟩,⟨(R u120 Z2815 120),Z6068,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z465,(R Z4170 u112 112),Z7158,Z465⟩,⟨Z1321,(R Z5028 u102 102),Z1321,Z1321⟩,⟨Z2191,(R Z5580 u112 112),Z2191,Z2191⟩,⟨Z3105,Z6284,Z3105,Z3105⟩⟩,⟨⟨Z567,(R Z4392 u103 103),(R Z7501 u88 88),Z567⟩,⟨(R u20 Z1430 20),Z5131,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2321 109),(R (R Z5708 u100 100) u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,Z6508,Z3384,Z3384⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4604 u102 102) u112 112),(R Z7634 u88 88),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1567 29),(R Z5253 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z5821 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,Z6707,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,Z6795,(R u65 Z26 65)⟩,⟨Z934,(R (R Z4662 u60 60) u124 124),(R Z7670 u88 88),Z934⟩,⟨Z1639,(R (R Z5287 u103 103) u112 112),Z1639,Z1639⟩,⟨(R u49 Z2577 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z257,Z3880,(R Z6959 u88 88),Z257⟩,⟨Z1148,(R Z4961 u112 112),Z7821,Z1148⟩,⟨(R Z1998 u40 40),(R Z5502 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2895 49),Z6148,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,(R Z4218 u102 102),Z7275,Z502⟩,⟨Z1356,Z5059,Z1356,Z1356⟩,⟨Z2232,(R Z5624 u102 102),Z2232,Z2232⟩,⟨Z3216,Z6388,Z3216,Z3216⟩⟩,⟨⟨Z606,(R Z4476 u100 100),Z7533,Z606⟩,⟨(R u93 Z1486 93),(R (R Z5160 u102 102) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z5732,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3465,Z6554,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,Z6815,(R u1 Z44 1)⟩,⟨(R u20 Z994 20),(R Z4704 u112 112),Z7694,(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5422 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),Z5980,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z314,Z4078,Z7003,Z314⟩,⟨(R Z1196 u88 88),(R Z4986 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2138,Z5536,Z2138,Z2138⟩,⟨Z2979,Z6198,Z2979,Z2979⟩⟩,⟨⟨Z524,Z4315,(R Z7334 u88 88),Z524⟩,⟨Z1388,Z5096,Z1388,Z1388⟩,⟨Z2255,(R Z5655 u103 103),Z2255,Z2255⟩,⟨Z3280,Z6434,Z3280,Z3280⟩⟩,⟨⟨Z671,(R Z4533 u112 112),(R Z7569 u88 88),Z671⟩,⟨(R u29 Z1502 29),Z5181,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3538,Z6588,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,Z6835,(R u1 Z99 1)⟩,⟨Z1042,Z4910,Z7737,Z1042⟩,⟨Z1783,Z5453,Z1783,Z1783⟩,⟨(R u120 Z2762 120),Z6016,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4124,Z7096,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1281 93),(R Z5007 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2176,(R (R Z5561 u103 103) u112 112),Z2176,Z2176⟩,⟨Z3018,Z6252,Z3018,Z3018⟩⟩,⟨⟨Z555,Z4347,Z7386,Z555⟩,⟨Z1411,Z5116,Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z5688 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R Z6476 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4579 u60 60) u100 100) u124 124),Z7599,(R u16 Z778 16)⟩,⟨(R u93 Z1534 93),Z5229,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R Z5800 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3577,Z6666,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z6868,Z139⟩,⟨Z1114,(R Z4929 u103 103),Z7768,Z1114⟩,⟨Z1833,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1833,Z1833⟩,⟨(R u120 Z2822 120),Z6082,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z476,(R (R Z4178 u60 60) u124 124),Z7206,Z476⟩,⟨Z1328,(R Z5034 u103 103),Z1328,Z1328⟩,⟨Z2203,(R Z5589 u102 102),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6350,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4403 u112 112),(R Z7506 u88 88),(R u16 Z571 16)⟩,⟨Z1451,Z5137,Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R (R Z5712 u100 100) u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3403,Z6518,Z3403,Z3403⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4615 u102 102),(R Z7640 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5260 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z5826 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,Z6718,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,Z6801,(R u65 Z30 65)⟩,⟨Z979,Z4668,(R Z7675 u88 88),Z979⟩,⟨(R Z1655 u80 80),(R Z5298 u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3884,(R Z6971 u88 88),(R Z268 u8 8)⟩,⟨Z1158,Z4968,Z7831,Z1158⟩,⟨Z2003,(R Z5516 u112 112),Z2003,Z2003⟩,⟨(R u113 Z2921 113),Z6156,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z506,Z4227,Z7286,Z506⟩,⟨Z1360,(R Z5065 u103 103),Z1360,Z1360⟩,⟨Z2238,(R Z5633 u112 112),Z2238,Z2238⟩,⟨Z3235,(R Z6404 u88 88),Z3235,Z3235⟩⟩,⟨⟨(R Z613 u80 80),(R Z4495 u112 112),Z7547,(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5165 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),Z5737,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3488,Z6560,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R Z6819 u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z998 20),(R (R Z4723 u60 60) u124 124),Z7704,(R u20 Z998 20)⟩,⟨Z1725,(R Z5426 u112 112),Z1725,Z1725⟩,⟨(R u49 Z2682 49),Z5988,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4087 u102 102),Z7017,(R Z321 u8 8)⟩,⟨Z1200,Z4991,Z1200,Z1200⟩,⟨Z2151,Z5541,Z2151,Z2151⟩,⟨Z2991,Z6210,Z2991,Z2991⟩⟩,⟨⟨Z539,Z4323,Z7344,Z539⟩,⟨Z1395,Z5101,Z1395,Z1395⟩,⟨Z2272,(R (R Z5660 u60 60) u124 124),Z2272,Z2272⟩,⟨(R u120 Z3305 120),Z6448,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4542 u60 60) u124 124),(R Z7577 u88 88),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5186 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2454 16),(R Z5768 u100 100),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3543,Z6600,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,Z6842,(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z4914,Z7749,(R u93 Z1070 93)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5457,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2775 120),Z6030,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4146,Z7127,(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R Z5014 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R (R Z5569 u60 60) u124 124),Z2182,Z2182⟩,⟨Z3042,Z6260,Z3042,Z3042⟩⟩,⟨⟨Z559,(R (R Z4358 u60 60) u124 124),Z7490,Z559⟩,⟨(R u20 Z1415 20),Z5121,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2313 109),(R Z5693 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R Z6484 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z784 16),(R Z4588 u100 100),Z7616,(R u16 Z784 16)⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z5806 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3593,Z6676,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3854,Z6873,(R u72 Z172 72)⟩,⟨Z1120,(R (R Z4934 u60 60) u124 124),Z7781,Z1120⟩,⟨(R u45 Z1873 45),(R Z5482 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2867 120),Z6116,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z486,Z4184,Z7224,Z486⟩,⟨Z1333,(R (R Z5039 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2210,(R Z5599 u102 102),Z2210,Z2210⟩,⟨Z3169,(R Z6354 u88 88),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z577 16),Z4415,(R Z7510 u88 88),(R u16 Z577 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5141,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R Z5718 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3424,Z6532,Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4631 u103 103) u112 112),(R Z7646 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),(R (R Z5831 u103 103) u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,Z6742,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32521 ok32521)
