import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s33847 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 7305658333195195957270) (lf 155653)) (node (lf 127554490237064) (lf 1144009971319988270) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107132035271) (lf 7896026205547059920926) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 1044920335768289302) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004101) (lf 3539291) (lf 107763951239224) (lf 13490004101)) (node (lf 16174686383) (lf 1135024762163740739) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065159822) (lf 9298167914032467279916) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 110016382146554406048989228) (lf 972885277557686299) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 107214061027344) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 963869282075574288) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 9372026952319524274228) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 91268592222216) (lf 7986913395) (lf 7986913395))) (node (node (lf 14832345229) (lf 810737553727979550) (lf 14832345229) (lf 14832345229)) (node (lf 17114325175) (lf 7379508363183486566428) (lf 17114325175) (lf 17114325175)) (node (lf 2072797) (lf 882790748243132424) (lf 2072797) (lf 2072797)) (node (lf 14020088513050138345532) (lf 738668407972724750) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597587) (lf 3424565) (lf 130851950936086) (lf 1597587)) (node (lf 11068316684945203691532) (lf 1144013269854748707) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262142083443753096) (lf 8855401012569777553438) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 891802896575283236) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888517) (lf 3211625) (lf 972885277557686328) (lf 24740957888517)) (node (lf 8929043885775664726162) (lf 1144052854756982908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948557) (lf 8264961095818015064110) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007368016167116) (lf 972886381565771846) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080563219) (lf 123158389325840) (lf 2080563219) (lf 2080563219)) (node (lf 417835) (lf 1135017065582231568) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 9371909859828724056118) (lf 5973401673) (lf 5973401673)) (node (lf 16980549813) (lf 8560226073697495678984) (lf 16980549813) (lf 16980549813))) (node (node (lf 303139) (lf 1080950779504255006) (lf 303139) (lf 303139)) (node (lf 11953940561512800755778) (lf 8265042150715703230492) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 17114587351) (lf 96766418706444) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 108861181181966) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 11812503588) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1135007169977540662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 9297942734051098345516) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960349040712) (lf 1130538757541249062) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828892453707908) (lf 3211639) (lf 8560226106682844512324) (lf 918828892453707908)) (node (lf 93091568025196665124454420) (lf 783713199668314128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352197) (lf 9298122879135705120814) (lf 14564352197) (lf 14564352197)) (node (lf 16175194287) (lf 1130538760896692312) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870385950048390) (lf 878297595318222876) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 1144052852273938448) (lf 2056347) (lf 2056347)) (node (lf 778315) (lf 9371954905720602493000) (lf 778315) (lf 778315)) (node (lf 17114783959) (lf 6125057699778824273932) (lf 17114783959) (lf 17114783959))) (node (node (lf 15369347237) (lf 963864884029186092) (lf 15369347237) (lf 15369347237)) (node (lf 15503794375) (lf 9298239962830412316700) (lf 15503794375) (lf 15503794375)) (node (lf 15101272273) (lf 16845488142) (lf 15101272273) (lf 15101272273)) (node (lf 3326217) (lf 8560036929110215540756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 8560181053094384680996) (lf 4765048839)) (node (lf 105015240155303) (lf 963882476215304259) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730827) (lf 9371765739143089799212) (lf 16040730827) (lf 16040730827)) (node (lf 7449976939) (lf 138001997414456) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353871) (lf 3408255) (lf 129756331606096) (lf 11745353871)) (node (lf 65424767508519) (lf 1008900880973791248) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070428668052) (lf 8855337974269622157364) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1657386792662138960) (lf 792710509358055432) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1261056277933621256) (lf 1008913529384468508) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12684992669) (lf 7527046286976412385308) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 9372026971011221946454) (lf 2056403) (lf 2056403)) (node (lf 16510779624) (lf 107761535320076) (lf 16510779624) (lf 16510779624))) (node (node (lf 12282290311) (lf 918829992434565166) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 7527055295275178770462) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 1130533258775068692) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 8560226080294565445652) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 882787994900561942) (lf 1138821)) (node (lf 3154485291) (lf 900827139937992756) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 9371765731446508404766) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1130537656955863062) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3440993) (lf 1441848) (lf 9597722763)) (node (lf 16174686381) (lf 1080987066810892384) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395977) (lf 9372080991117006307372) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639757) (lf 1130531062973005892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 107214597963792) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 1144013269854748688) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804653068487) (lf 8265042165009354391606) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 882780298319167496) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551816850382935736334) (lf 900806791725080606) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564849) (lf 8855247889082935050268) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 936833943771676680) (lf 16980353181) (lf 16980353181)) (node (lf 1139548160517701820) (lf 8560027918612425900046) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 7231871364596804927524) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 900819991971561526) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679563) (lf 9298167906335885885470) (lf 1679563) (lf 1679563)) (node (lf 7986798631) (lf 1130537657895387172) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049483) (lf 3178861) (lf 1044943972181000248) (lf 95118293049483)) (node (lf 64325255864371) (lf 774704900767711248) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178579145) (lf 7527172397661583638574) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298226494919463764140) (lf 1130533262130511942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838725143) (lf 138546787147792) (lf 5838725143) (lf 5838725143)) (node (lf 1548459) (lf 1080976068271767568) (lf 1548459) (lf 1548459)) (node (lf 1777879) (lf 9298239977124063477814) (lf 1777879) (lf 1777879)) (node (lf 16980549861) (lf 127552476479496) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351843) (lf 1135014319085289502) (lf 1351843) (lf 1351843)) (node (lf 13758963909) (lf 7896125283639350624284) (lf 13758963909) (lf 13758963909)) (node (lf 17114587295) (lf 1130511268005314572) (lf 17114587295) (lf 17114587295)) (node (lf 3227907) (lf 792716007721582612) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 1044925280483213348) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 918844280247222339) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 7527082324569524437036) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621357445551800392) (lf 138001998282822) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 25840603766799) (lf 3449251) (lf 127556503011396) (lf 25840603766799)) (node (lf 134702859460757) (lf 918821190502694928) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443400341) (lf 9371954891426951331886) (lf 16443400341) (lf 16443400341)) (node (lf 17114718439) (lf 1130538761970434152) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972877333) (lf 819740898585133084) (lf 5972877333) (lf 5972877333)) (node (lf 4094074909) (lf 6715326497336932417564) (lf 4094074909) (lf 4094074909)) (node (lf 614427) (lf 8855401037858544992332) (lf 614427) (lf 614427)) (node (lf 16577650871) (lf 7305649320498383061004) (lf 16577650871) (lf 16577650871))) (node (node (lf 99517413499013) (lf 1080971124496269356) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 6641602572536254922782) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 747682760227078164) (lf 942181) (lf 942181)) (node (lf 3211535) (lf 936845489449074708) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 114360215797796) (lf 13355786375)) (node (lf 131403384938639) (lf 1008918479804039244) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027382927) (lf 9298059827641410191404) (lf 14027382927) (lf 14027382927)) (node (lf 15906726059) (lf 138004547862584) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 3539327) (lf 134154915053656) (lf 44531361898505)) (node (lf 65424633159703) (lf 810743593928343568) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 8265060178308352278580) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107185) (lf 5534689829625983565832) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 221195) (lf 1080971123422527516) (lf 221195) (lf 221195)) (node (lf 4228309039) (lf 9297933718055750565916) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 9372081019704308629600) (lf 1810525) (lf 1810525)) (node (lf 16376463576) (lf 8707800028486463782924) (lf 16376463576) (lf 16376463576))) (node (node (lf 8486322024707295297670) (lf 1008901980485435427) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 9297942726354516951070) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 738675561106538518) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 9003056024455457079316) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 10066788374) (lf 1138823)) (node (lf 11611234443) (lf 1008905283517022260) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 9298059819944828796958) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 10403102742) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3539297) (lf 1062963873080770640) (lf 1155085)) (node (lf 7717953587) (lf 1135030259721961539) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 7896017207143898185774) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 1130538759554515012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339626131) (lf 112155286855696) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 1008906378532012048) (lf 499763) (lf 499763)) (node (lf 8191327264458147414166) (lf 7896125297933001785398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415221) (lf 1044909887320424456) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671546511) (lf 918841536971112478) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 7527091322972686172188) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 1130531058946473992) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529086) (lf 90169483231246) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 9002758795676143108132) (lf 4630618117)) (node (lf 130304007577771) (lf 918841538581725238) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663115) (lf 9372080983420424912926) (lf 1663115) (lf 1663115)) (node (lf 15638257863) (lf 137999849816102) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 3285391) (lf 1044953867785797688) (lf 112710479093893)) (node (lf 31339638464533) (lf 900805692213133328) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 9371846805035894243374) (lf 1728595) (lf 1728595)) (node (lf 69826572574823) (lf 16845946950) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118208171532435) (lf 139651063988240) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 1080981565829988368) (lf 1564843) (lf 1564843)) (node (lf 1843417) (lf 8855355999663247949896) (lf 1843417) (lf 1843417)) (node (lf 69826975260759) (lf 135249057988616) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 9371864809538799108124) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401457348696) (lf 1044920335097200652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 82473304375316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 11006312484) (lf 1543577607)) (node (lf 61026049810447) (lf 1008916274136809539) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323533) (lf 9297969755648862617644) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908967) (lf 138004682637422) (lf 1908967) (lf 1908967))) (node (node (lf 9961448974183116652550) (lf 3391869) (lf 114362497499206) (lf 9961448974183116652550)) (node (lf 1098981675319574676) (lf 1134993975837704208) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564237461) (lf 7527091336166825705524) (lf 14564237461) (lf 14564237461)) (node (lf 9372026984762366017710) (lf 1130537662727225452) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825377289) (lf 918820090991108124) (lf 3825377289) (lf 3825377289)) (node (lf 8389107741) (lf 8264852999531353325596) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 9298167931624653324364) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 9076536751577721241612) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724199943) (lf 1144008874291871788) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 7895981169550786134046) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 138000521658388) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 972858889278521364) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8781695104366632828964) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 1135019264605519939) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040681671) (lf 8855355984270085161004) (lf 16040681671) (lf 16040681671)) (node (lf 1941613) (lf 458779) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250851336) (lf 89620801110032) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104703966975552176150) (lf 963865983540641808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 8265105214304626065460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856689) (lf 6124994647185017716744) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 1144003926019784732) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 7379481341585722294300) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1130484879457419272) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 129751768203276) (lf 2072827) (lf 2072827))) (node (node (lf 15637815463) (lf 1080959575597105187) (lf 15637815463) (lf 15637815463)) (node (lf 57730333745161) (lf 7527082316872943042590) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852597349) (lf 137998776074262) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 738672806019235862) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 114359276273686) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1080971125033140276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 8855355976573503766558) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 96768029392923) (lf 1892455) (lf 1892455))) (node (node (lf 24740152582149) (lf 3260771) (lf 15973351534) (lf 24740152582149)) (node (lf 12148170899) (lf 1135039055815114819) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 9371756733043346669614) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057627309) (lf 16845930564) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147990677) (lf 117653516083216) (lf 12147990677) (lf 12147990677)) (node (lf 516147) (lf 918844280247222288) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 9371864823832450269238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662517) (lf 107761266884616) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302685) (lf 1008893184392585246) (lf 1302685) (lf 1302685)) (node (lf 1630403) (lf 9297978754052024352796) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 1130538755527983112) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678942) (lf 11812323342) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 891809494249029668) (lf 9463472261)) (node (lf 130304007577765) (lf 1008906383028650038) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 7527055302971760164908) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 1130522264866586662) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095354028164) (lf 3482023) (lf 15972810808) (lf 918820095354028164)) (node (lf 93089501971846011145191444) (lf 1080949679992307728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1990867) (lf 9298077843139431333934) (lf 1990867) (lf 1990867)) (node (lf 13503521126143666995246) (lf 1130531064315183192) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145159) (lf 774708756574732316) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 1135030259721961488) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 9298122893429356281928) (lf 761939) (lf 761939)) (node (lf 17114783987) (lf 792714907673067532) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773348923200854310916) (lf 900827139401121836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 9371909845535072895004) (lf 1630279) (lf 1630279)) (node (lf 15101321433) (lf 10403020812) (lf 15101321433) (lf 15101321433)) (node (lf 3514795) (lf 7305649324896429572116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 9002893903664964468772) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 1135017065582231619) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132620) (lf 7896026213243641315372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145161) (lf 1441819) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745222795) (lf 3506557) (lf 134153707094086) (lf 11745222795)) (node (lf 1499191) (lf 819749693805658128) (lf 1499191) (lf 1499191)) (node (lf 16443285653) (lf 9371765743541136310324) (lf 16443285653) (lf 16443285653)) (node (lf 62129856913489) (lf 16846274670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261038683465875464) (lf 963877533110681628) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2072765) (lf 6420241642551826022428) (lf 2072765) (lf 2072765)) (node (lf 1827019) (lf 8855446079352376918102) (lf 1827019) (lf 1827019)) (node (lf 16577896665) (lf 11812306956) (lf 16577896665) (lf 16577896665))) (node (node (lf 10847144912192639614982) (lf 810743601377476654) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 9371720695450234617886) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 1130511268542185492) (lf 1925351) (lf 1925351)) (node (lf 3391763) (lf 8560172037099036901396) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1140924423) (lf 3359067) (lf 11140530214) (lf 1140924423)) (node (lf 11879702701) (lf 1008923970718318659) (lf 11879702701) (lf 11879702701)) (node (lf 16040845455) (lf 8855401020266358947884) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930605) (lf 891820488761327684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3422724115) (lf 94562496643088) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1144009971319816208) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 8855446060660679245876) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919587504) (lf 7969669054559328321544) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478164998020038606868) (lf 774706001822973982) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564831) (lf 8855220867485170778140) (lf 1564831) (lf 1564831)) (node (lf 15101305037) (lf 96766150270984) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 675618013189423118) (lf 2072701) (lf 2072701))) (node (node (lf 15637717129) (lf 1135002774548742190) (lf 15637717129) (lf 15637717129)) (node (lf 119310502125765) (lf 9297969747952281223198) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693637) (lf 936833944711200790) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 8781388851895389683734) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155659) (lf 3227943) (lf 7969741119849947774998) (lf 155659)) (node (lf 127555161342088) (lf 1144021519413788718) (lf 127555161342088) (lf 127555161342088)) (node (lf 114912455614601) (lf 8264961087021922041886) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 1130531059885998102) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960357789828) (lf 3318163) (lf 108863462883384) (lf 109960357789828)) (node (lf 16174686383) (lf 1135024766928781398) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065127054) (lf 9371954890327439704108) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104396091627) (lf 972885282054144068) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 98966985670672) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 1008905279020367888) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804250415255) (lf 9372080995515052818484) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896947) (lf 936845488643768328) (lf 7986896947) (lf 7986896947))) (node (node (lf 121506572181645) (lf 819744752982736926) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 7527082315773431414812) (lf 12819226783) (lf 12819226783)) (node (lf 1810589) (lf 1130511267736879112) (lf 1810589) (lf 1810589)) (node (lf 114852565098911132447113276) (lf 7231862345302922264590) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 134150485868566) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 1144013272338382900) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 9298122870339612098590) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 1130512369127571492) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 3309929) (lf 1044942872669356088) (lf 42334217805837)) (node (lf 1482805) (lf 1144052852273938499) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 8855256906177794457646) (lf 15101206729) (lf 15101206729)) (node (lf 9298240007368016167084) (lf 1130522267014070342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838659603) (lf 131948912074768) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558540946620442) (lf 1144024264971190288) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 8855446061760190873654) (lf 6510288969) (lf 6510288969)) (node (lf 2007269) (lf 8707800026287440527368) (lf 2007269) (lf 2007269))) (node (node (lf 319523) (lf 1080971123556745246) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 8855337961075482624028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 76974068793356) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 118756785979406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 882795691481956388) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1135014320695902262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 9371729710346070769708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621357445551800420) (lf 16845684774) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1171471) (lf 3252619) (lf 8707800059272789360708) (lf 1171471)) (node (lf 99517816152213) (lf 810734797835190288) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449555) (lf 9371909855430677545006) (lf 16443449555) (lf 16443449555)) (node (lf 17114718443) (lf 14496784472) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870386419851398) (lf 810737553593761820) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 6346391615862070296604) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1007711) (lf 9298239987019668127816) (lf 1007711) (lf 1007711)) (node (lf 17114783927) (lf 792723703766220812) (lf 17114783927) (lf 17114783927))) (node (node (lf 12148056197) (lf 1008900885470511148) (lf 12148056197) (lf 12148056197)) (node (lf 15503909063) (lf 9372026939125384740892) (lf 15503909063) (lf 15503909063)) (node (lf 1013431976714764496) (lf 698140415546802196) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178765) (lf 96766955814932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 8707755005684329529380) (lf 9597689991)) (node (lf 131403519221927) (lf 963882483530252364) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415695) (lf 7527172396562072010796) (lf 14027415695) (lf 14027415695)) (node (lf 109412288176133265261412394) (lf 138002668585016) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 783713206178758790) (lf 3441023) (lf 134154378182736) (lf 783713206178758790)) (node (lf 65424767508503) (lf 1080958476085461008) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269451923604) (lf 9298059832039456702516) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1657386792527921232) (lf 7674476113383164837896) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 237595) (lf 1080949679992365084) (lf 237595) (lf 237595)) (node (lf 16980091053) (lf 7895981168451274506268) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 9372081014206750490710) (lf 2056395) (lf 2056395)) (node (lf 16510779608) (lf 7674737324360576057356) (lf 16510779608) (lf 16510779608))) (node (node (lf 15503646887) (lf 918841538044854318) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 7895990176750040891422) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 1130534358286712852) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 114359142055956) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 936831191234314262) (lf 1204357)) (node (lf 3020251147) (lf 918833285130903604) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013061) (lf 7527172388865490616350) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443613413) (lf 1107970730551590934) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3473761) (lf 13154779204) (lf 11476770955)) (node (lf 1974449) (lf 1080987063388209219) (lf 1974449) (lf 1974449)) (node (lf 62127843418185) (lf 6715425586424339398702) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639725) (lf 1130533261996294212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1946329107) (lf 109955995164688) (lf 1946329107) (lf 1946329107)) (node (lf 1107989974220062870) (lf 900819985864507408) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068439) (lf 8855337975369133785142) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577880243) (lf 891787497708126216) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960965571011592206) (lf 900827138461597726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548465) (lf 9297969746852769595420) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 1130517864806744072) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 8781388847497343172622) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 7305658340891777351716) (lf 4630585349)) (node (lf 11068532865973856010252) (lf 900819985864613942) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 9371954882630858309662) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 11007123492) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093899) (lf 3244397) (lf 13288128568) (lf 112710479093899)) (node (lf 29140480991253) (lf 783712100156669968) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 7896107279136445759534) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007367613317292) (lf 1130534361642156102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838921751) (lf 138551552344080) (lf 5838921751) (lf 5838921751)) (node (lf 1548443) (lf 1135019264605519888) (lf 1548443) (lf 1548443)) (node (lf 15101272279) (lf 9372026953419035902006) (lf 15101272279) (lf 15101272279)) (node (lf 139104664461493) (lf 129751499767816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368227) (lf 1144003926154002462) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 8265060165114212745244) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 891797947766325260) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 675621311724306452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 1062939679261130788) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 918844288233209928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 7896017206044386557996) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621357445551784008) (lf 138002669371472) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 25840603750411) (lf 3187075) (lf 129755526299716) (lf 25840603750411)) (node (lf 134702322458773) (lf 963857187447488528) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482329) (lf 9298239972726016966702) (lf 16443482329) (lf 16443482329)) (node (lf 140203773452463) (lf 16846225512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393673) (lf 878301993364799516) (lf 3825393673) (lf 3825393673)) (node (lf 8389107765) (lf 7379409283991684235292) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 9298122895628379537484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 7969732107153134878732) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229502117) (lf 1135001675037114412) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 6715389548831227346974) (lf 44535120453701) (lf 44535120453701)) (node (lf 942183) (lf 1130494775867523092) (lf 942183) (lf 942183)) (node (lf 3244303) (lf 972874286468104212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3539277) (lf 8560262117887677497380) (lf 10134610055)) (node (lf 131404458745999) (lf 1080976071694614604) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845521) (lf 9371846803936382615596) (lf 16040845521) (lf 16040845521)) (node (lf 16040943819) (lf 138004682096696) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 89620666875920) (lf 129757942218856) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 819750793317302288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 8855355988668131672116) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 666607515399782408) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286299) (lf 1134996726765027356) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 9371720694350722990108) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 9372081028500401651824) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 114358605185036) (lf 1024123) (lf 1024123))) (node (node (lf 11879637157) (lf 1008901984982138926) (lf 11879637157) (lf 11879637157)) (node (lf 57730333810761) (lf 9371729702649489375262) (lf 57730333810761) (lf 57730333810761)) (node (lf 8929278100447367282850) (lf 747682760361295894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 127553281785876) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 107762206408726) (lf 1204359)) (node (lf 15772000427) (lf 1008905279020490804) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 9371846796239801221150) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 16845553686) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 3162467) (lf 13960085584) (lf 15944059559947)) (node (lf 3691405331) (lf 1135030264486920288) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418129) (lf 8264952088618760306734) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823917) (lf 13153894427) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537312403) (lf 112163272884240) (lf 10537312403) (lf 10537312403)) (node (lf 499755) (lf 1080963973643681808) (lf 499755) (lf 499755)) (node (lf 9076798002144061571222) (lf 8265060179407863906358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329300533) (lf 1098953083654176776) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12819095703) (lf 963859941058854942) (lf 12819095703) (lf 12819095703)) (node (lf 614467) (lf 7896026204447548293148) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 1130533257969762312) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 96766553161742) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 91270471270436) (lf 2483200005)) (node (lf 95119232770189) (lf 963870386754863158) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 6641611587432091074604) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1130511269750145062) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3375473) (lf 14496235576) (lf 112711552835717)) (node (lf 64325255864357) (lf 918820090991050768) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718232147) (lf 7896125293534955274286) (lf 7718232147) (lf 7718232147)) (node (lf 69826572574767) (lf 1130531063778312272) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615985488007) (lf 734173611149213724) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 1135024762163740688) (lf 1564827) (lf 1564827)) (node (lf 1777865) (lf 9298077857433082495048) (lf 1777865) (lf 1777865)) (node (lf 69826975162455) (lf 6051171644292049518604) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 29140078338053) (lf 878297596391964716) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758931077) (lf 8265105201110486532124) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401457348688) (lf 1130531059214909452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3416479) (lf 6125057704176870785044) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 3375433) (lf 7305793448880598712356) (lf 2617319431)) (node (lf 61026049777679) (lf 1008916280780783688) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 9371756731943835041836) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145189) (lf 134152230699035) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448981879698046982) (lf 3416479) (lf 118760544075846) (lf 9961448981879698046982)) (node (lf 1098977826827436180) (lf 1144001175226662928) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16443449493) (lf 8264961099116549947444) (lf 16443449493) (lf 16443449493)) (node (lf 1974385) (lf 15838961772) (lf 1974385) (lf 1974385))) (node (node (lf 5972860937) (lf 918820090991370268) (lf 5972860937) (lf 5972860937)) (node (lf 1548469) (lf 8855148809891132719132) (lf 1548469) (lf 1548469)) (node (lf 2056413) (lf 9298239989218691383372) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 96766418944012) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 56628540203047) (lf 1144008871808360492) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 8264916051025648255006) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 85222083723284) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1044916484390191124) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 9076843009546522525732) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 1135019269370642508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13624729743) (lf 9298077842039919706156) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930667) (lf 1269816) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225023080250834952) (lf 86865915133968) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407757334) (lf 1008901980485435408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 8855401024664405458996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507057660081) (lf 675614714654539784) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286173) (lf 1144000075715338268) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 7527055294175667142684) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 698140414741495816) (lf 6241755165) (lf 6241755165)) (node (lf 2089211) (lf 6051198666989325418510) (lf 2089211) (lf 2089211))) (node (node (lf 15637733513) (lf 1080959579020197934) (lf 15637733513) (lf 15637733513)) (node (lf 99135164195684672269221896) (lf 7896017198347805163550) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 1130511268676403222) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 7231862349700968775702) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 118757322850326) (lf 1335435)) (node (lf 1417261) (lf 1135006073083625524) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 9298077834343338311710) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 138000521789476) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957921293) (lf 3309923) (lf 16510222454) (lf 24740957921293)) (node (lf 16308936883) (lf 1135039060579942512) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 7379517380278345973806) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590605) (lf 936857579513495579) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147925125) (lf 117660831105040) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 963880277192015888) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 8265105215404137693238) (lf 1777753) (lf 1777753)) (node (lf 16980549875) (lf 7674737322161552801800) (lf 16980549875) (lf 16980549875))) (node (node (lf 1843359) (lf 1008913529518686238) (lf 1843359) (lf 1843359)) (node (lf 1663171) (lf 9371765730346996776988) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 10402988040) (lf 1843423) (lf 1843423)) (node (lf 1148555360443547838) (lf 1062927584633225230) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 972874287541846052) (lf 10000343173)) (node (lf 103915728511117) (lf 1008906378532118582) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 7895990184446622285868) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3178869) (lf 16375513144) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 1134992876326060048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 9371864819434403758126) (lf 1728659) (lf 1728659)) (node (lf 16175194347) (lf 1130533263338471512) (lf 16175194347) (lf 16175194347))) (node (node (lf 819742003734659206) (lf 878296495806578716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056371) (lf 1144037459110920208) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 9371909869724328706120) (lf 761931) (lf 761931)) (node (lf 16577880279) (lf 8559955859918876213260) (lf 16577880279) (lf 16577880279))) (node (node (lf 10773348927598900822020) (lf 918828892922937388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736542807803314182) (lf 8855446047466539712540) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101321425) (lf 16845471756) (lf 15101321425) (lf 15101321425)) (node (lf 3383707) (lf 7969732111551181389844) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 9076680879959936892964) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 1135017070347386952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 8264961094718503436332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974505) (lf 1441947) (lf 1974505) (lf 1974505))) (node (node (lf 96217938911367) (lf 3539325) (lf 118761215164496) (lf 96217938911367)) (node (lf 31339772796967) (lf 900814488306286608) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854691524) (lf 7527172400960118521908) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129722695761) (lf 16375832692) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261056275651919880) (lf 1008892084880695324) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12685058221) (lf 6641602571436743295004) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 9298167937122211463254) (lf 2056415) (lf 2056415)) (node (lf 16577798361) (lf 972854491232010252) (lf 16577798361) (lf 16577798361))) (node (node (lf 88859811120685952352403462) (lf 878300895061114926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 6641611579735509680158) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 1130512368053829652) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 107762072190996) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4899086345) (lf 3391835) (lf 108862791794726) (lf 4899086345)) (node (lf 11879702701) (lf 1080981569252753494) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065159878) (lf 9298122878036193493036) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129722466349) (lf 1130512371275055172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3422740499) (lf 107213926793232) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418967) (lf 819754091852234768) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 9298167918430513791028) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919390896) (lf 82472499068936) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478164998020038606860) (lf 878296495940796446) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2089151) (lf 9297942725255005323292) (lf 2089151) (lf 2089151)) (node (lf 16980386013) (lf 138000521560072) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 82472901722126) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15637815433) (lf 1135002771931029550) (lf 15637815433) (lf 15637815433)) (node (lf 128106595147973) (lf 9371756724247253647390) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 1130517865746268182) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 9002749780780306956310) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 96767090032662) (lf 77978150488493595035746308)) (node (lf 127555161325704) (lf 819754099167117364) (lf 127555161325704) (lf 127555161325704)) (node (lf 128107668906183) (lf 8855256897381701435422) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 1130533258909286422) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3375457) (lf 114361021104184) (lf 1006739467)) (node (lf 1450157) (lf 1144031961552699459) (lf 1450157) (lf 1450157)) (node (lf 1071978770662473870) (lf 9298239971626505338924) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873101) (lf 1130522266879852612) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 100066497314832) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 1080962874132037648) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804116164807) (lf 7527172402059630149686) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 972874285662797832) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414155484147122316) (lf 819741998096760862) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 7896017197248293535772) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 891797947497889800) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 7305649321597894688782) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1089541) (lf 3408183) (lf 135249997512726) (lf 1089541)) (node (lf 11068532857727317475340) (lf 1144013269854871604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5167996939) (lf 9371909846634584522782) (lf 5167996939) (lf 5167996939)) (node (lf 7449927751) (lf 1044925283906158628) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 13153894456) (lf 81000833945388945089052676)) (node (lf 31339638579237) (lf 1144052856904466556) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 9297978763947629002798) (lf 16174948553) (lf 16174948553)) (node (lf 8855504637150434525356) (lf 1044943975603830854) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080563207) (lf 131954482479120) (lf 2080563207) (lf 2080563207)) (node (lf 1564861) (lf 963882476215304208) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 9298167919530025418806) (lf 15101272279) (lf 15101272279)) (node (lf 16443547829) (lf 114358336749576) (lf 16443547829) (lf 16443547829))) (node (node (lf 352291) (lf 1134996726899245086) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 9298059818845317169180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2089183) (lf 137998104985612) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 129751902421006) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 891802890870915108) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 1144014371850010678) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 6715425585324827770924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040712) (lf 11811618843) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25839664226315) (lf 3277175) (lf 114362363281476) (lf 25839664226315)) (node (lf 134702322573461) (lf 819741997224149008) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564352149) (lf 8855446057362144362542) (lf 14564352149) (lf 14564352149)) (node (lf 140203773485231) (lf 16846094424) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675913) (lf 810733699330375708) (lf 1543675913) (lf 1543675913)) (node (lf 1548349) (lf 6420178592157042720796) (lf 1548349) (lf 1548349)) (node (lf 778267) (lf 9372026963314640552008) (lf 778267) (lf 778267)) (node (lf 16577781975) (lf 738667308461096972) (lf 16577781975) (lf 16577781975))) (node (node (lf 15369412773) (lf 1008913530458210348) (lf 15369412773) (lf 15369412773)) (node (lf 14430036103) (lf 9372080982320913285148) (lf 14430036103) (lf 14430036103)) (node (lf 843877) (lf 1130485979774369812) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 882802293920530452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 9002902910864219226148) (lf 10134560903)) (node (lf 131403519221903) (lf 1008918477656555596) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966988999) (lf 7896107278036934131756) (lf 14966988999) (lf 14966988999)) (node (lf 16040960235) (lf 138003205521464) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3473791) (lf 127557845188696) (lf 9346855575561)) (node (lf 65424633258023) (lf 1135001672419213328) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854576788) (lf 9371846808334429126708) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507192107241) (lf 5534662808028219293704) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253979) (lf 1080953531236483100) (lf 253979) (lf 253979)) (node (lf 16980091037) (lf 8264916049926136627228) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 9298240000213807661152) (lf 1663131) (lf 1663131)) (node (lf 135256306680024) (lf 108861046964236) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 100617059360903) (lf 963865983540813870) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 8264925058224903012382) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925283) (lf 1130537656821645332) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 8560262109091584475156) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 972859988790149142) (lf 1335429)) (node (lf 7181017131) (lf 918841538447507508) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035269) (lf 7896107270340352737310) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 1130538756467507222) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3490145) (lf 13288996934) (lf 11476787339)) (node (lf 1466419) (lf 1080987068958376032) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 7379508373079091216430) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307900154029) (lf 1130534361507938372) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1946329093) (lf 109964249595920) (lf 1946329093) (lf 1946329093)) (node (lf 3825655861) (lf 918834384642424848) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 9298059833138968330294) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 936823494652919816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399830) (lf 918823944785068062) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12752224432) (lf 9371756723147742019612) (lf 12752224432) (lf 12752224432)) (node (lf 6510338135) (lf 1130522262853320712) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 9002749776382260445198) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 7969741127546529169444) (lf 1409392645)) (node (lf 97318390292645) (lf 900827140072210486) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 9298239963929923944478) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 16845668388) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3211631) (lf 972891874627551288) (lf 112711552835723)) (node (lf 64324987412517) (lf 810733698323546128) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353737) (lf 8855337970971087274030) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 1130538759688732742) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 139648916504592) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 1144026463994478608) (lf 2056381) (lf 2056381)) (node (lf 14564384969) (lf 9372080996614564446262) (lf 14564384969) (lf 14564384969)) (node (lf 16980549813) (lf 130851011411976) (lf 16980549813) (lf 16980549813))) (node (node (lf 1400995) (lf 1144001175226966046) (lf 1400995) (lf 1400995)) (node (lf 15369576645) (lf 8855355975473992138780) (lf 15369576645) (lf 15369576645)) (node (lf 12986944728738600517712) (lf 1130512367516958732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1071946878650089508) (lf 1105927)) (node (lf 1433647) (lf 963880277192015939) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 8264952087519248678956) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 138004279984232) (lf 16175145191) (lf 16175145191))) (node (node (lf 25840603750407) (lf 3219847) (lf 8560226107782356140102) (lf 25840603750407)) (node (lf 846776247694688404) (lf 1008893184392282128) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832836757) (lf 9372026949020989390894) (lf 14832836757) (lf 14832836757)) (node (lf 16040911023) (lf 1071986461069115419) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972877321) (lf 900805692213452828) (lf 5972877321) (lf 5972877321)) (node (lf 4094009373) (lf 7526983236581629083676) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 9371909871923351961676) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 8560027917512914272268) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113556504708) (lf 1135014320024813612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 7379472335485979164702) (lf 48933166964805) (lf 48933166964805)) (node (lf 106994141370981130044981282) (lf 96766955577364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326223) (lf 1044931880506163220) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 8707836070477622345764) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 1080976068271767619) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988943) (lf 7896125292435443646508) (lf 14966988943) (lf 14966988943)) (node (lf 16040943787) (lf 138005084799032) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224988445433233416) (lf 85766403489808) (lf 134155988795496) (lf 1224988445433233416)) (node (lf 93696104730989123407855654) (lf 900815587817930768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 9298077846437966217268) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507191877809) (lf 7969660047360073564168) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302683) (lf 1134992876326379548) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 6641611578635998052380) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 698134917183275016) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 8707836057283482812428) (lf 1040507) (lf 1040507))) (node (node (lf 15637733541) (lf 1008901980485607470) (lf 15637733541) (lf 15637733541)) (node (lf 48933703852041) (lf 6715425577628246376478) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876069) (lf 1130494776001740822) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 6125057705276382412822) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 108861718052886) (lf 1335431)) (node (lf 11745452171) (lf 1008913530995081268) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 7896125284738862252062) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 747687708499165220) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740152582155) (lf 3195235) (lf 14496956504) (lf 24740152582155)) (node (lf 92487031301390908245950482) (lf 1144037461594194016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192777) (lf 8855247898978539700270) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091597) (lf 13154607172) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626117) (lf 117653515821072) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 1135007169977434128) (lf 499739) (lf 499739)) (node (lf 9076770979996205891734) (lf 8855355989767643299894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1675403390463279156) (lf 9127264264) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14966579351) (lf 963857187447791646) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 8264961085922410414108) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 1130534357481406472) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544365527102) (lf 936845489046421518) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 96768029556772) (lf 4630683653)) (node (lf 103915728511141) (lf 963870381587324982) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 6715398563727063498796) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 1130512369261789222) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3408241) (lf 15570108472) (lf 112711552966797)) (node (lf 64325255864341) (lf 963856087935844368) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151123) (lf 8265060175009817395246) (lf 5839151123) (lf 5839151123)) (node (lf 69826438324271) (lf 13959913552) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118208171532423) (lf 711654507528044572) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 1144031961552699408) (lf 2056383) (lf 2056383)) (node (lf 15101272265) (lf 9371864833728054919240) (lf 15101272265) (lf 15101272265)) (node (lf 69826975031351) (lf 792711609138135052) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 55528894341157) (lf 810742501865848876) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 8855401011470265925660) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401457315920) (lf 1130533258238197772) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3449251) (lf 738671706507608084) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3408201) (lf 7969876235535350530084) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 1080973869248479299) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 7379517379178834346028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241481) (lf 138005085290612) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911371) (lf 3441021) (lf 127556637229126) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 783720896249823248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832672917) (lf 8855256909476329340980) (lf 14832672917) (lf 14832672917)) (node (lf 62129856946281) (lf 16846258284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5973155861) (lf 918841536836894748) (lf 5973155861) (lf 5973155861)) (node (lf 1548461) (lf 9297870667660967264284) (lf 1548461) (lf 1548461)) (node (lf 1810587) (lf 9372026965513663807564) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 936845488912203788) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10847144912193109418018) (lf 1144021519279570988) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874311) (lf 8855211861385427648542) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 81372115304468) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 9932570644) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 129753378816036) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 1144026463994478659) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845511) (lf 9371864818334892130348) (lf 16040845511) (lf 16040845511)) (node (lf 68726792478765) (lf 2056248) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 107212987154448) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 1080959575597105168) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 9298122882434240004148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132506789224625) (lf 7305586267904576503816) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478020865789331144716) (lf 1144021518205829148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564855) (lf 7895990175650529263644) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 1130485978969063432) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 792714907807285262) (lf 2056435) (lf 2056435))) (node (node (lf 11879620745) (lf 1080959575597277230) (lf 11879620745) (lf 11879620745)) (node (lf 99135754527527676485861384) (lf 8264952079822667284510) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 891797948437413910) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 7305649325995941199894) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597579) (lf 3375413) (lf 127553416003606) (lf 1597579)) (node (lf 24741897609229) (lf 1135006070465912884) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 9371864810638310735902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 90170355810340) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143965709) (lf 3342691) (lf 891820483057057848) (lf 42333143965709)) (node (lf 12282388627) (lf 1144046255204073539) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 7527091332868290822190) (lf 14027432137) (lf 14027432137)) (node (lf 130307497500845) (lf 1130517868967493702) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 810733704834072708) (lf 123156241842192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516123) (lf 1008916274136809488) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 8855401025763917086774) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 108860778528776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1843357) (lf 1080950779503992862) (lf 1843357) (lf 1843357)) (node (lf 1728707) (lf 7527172387765978988572) (lf 1728707) (lf 1728707)) (node (lf 17114603743) (lf 16845438984) (lf 17114603743) (lf 17114603743)) (node (lf 1148555359906676926) (lf 1107963581578018830) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 1044931881579905060) (lf 11074084997)) (node (lf 130304007577741) (lf 1080963973643788342) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 8264925065921484406828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 1130534359494672422) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707914) (lf 3277173) (lf 7674737355146901635140) (lf 918828892453707914)) (node (lf 93091568025198314593337364) (lf 1144000075715018768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 8265105211006091182126) (lf 16309215443) (lf 16309215443)) (node (lf 16175194343) (lf 1130534362850115672) (lf 16175194343) (lf 16175194343))) (node (node (lf 963857191810515078) (lf 783715955829489692) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 1135039055815114768) (lf 1400987) (lf 1400987)) (node (lf 1007709) (lf 8855446071655795523656) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 8707538819708075819020) (lf 16577880247) (lf 16577880247))) (node (node (lf 12148121765) (lf 918841537910636588) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 9298167905236374257692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305049) (lf 1130522263255973902) (lf 15101305049) (lf 15101305049)) (node (lf 3178761) (lf 8560027921910960783380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3244363) (lf 107763145932836) (lf 2617434119)) (node (lf 97318524510375) (lf 1144024264971190339) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 8855256905078282829868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145161) (lf 2056368) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671480967) (lf 3359103) (lf 8707908152260916215888) (lf 10671480967)) (node (lf 34638441930791) (lf 918828887084204048) (lf 34638441930791) (lf 34638441930791)) (node (lf 990910679371776148) (lf 7896107282434980642868) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1657386792662171752) (lf 16846323828) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1261056277933637652) (lf 1008895937198424092) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058205) (lf 6715389547731715719196) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 9371954913417183887446) (lf 1826971) (lf 1826971)) (node (lf 16443580633) (lf 1062926485121597452) (lf 16443580633) (lf 16443580633))) (node (node (lf 12282355879) (lf 819750800632234030) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 6715398556030482104350) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 972862741596012564) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 8560181044298291658772) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205138888510980100) (lf 3473755) (lf 114360350015526) (lf 9740205138888510980100)) (node (lf 132503030849709) (lf 1080981565829988419) (lf 132503030849709) (lf 132503030849709)) (node (lf 999913480043151502) (lf 9371909854331165917228) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68726792429613) (lf 936856485035114564) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 82814444134824463330082835) (lf 95660598910992) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642742935) (lf 900818886352863248) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 9371954894725486215220) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367650955440) (lf 90169080578056) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85837127663780156267462668) (lf 783715955963707422) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 9371729701549977747484) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 85221278416904) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347516) (lf 6125057700878335901710) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 96768164659336) (lf 1135014320159031342) (lf 96768164659336) (lf 96768164659336)) (node (lf 110514274869385) (lf 7379517371482252951582) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 972862741730230294) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 9076536757075279380502) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 11812388886) (lf 1106053)) (node (lf 1400875) (lf 900818892459933748) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 9297978755151535980574) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241477) (lf 1130534358420930582) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3408225) (lf 118759067680824) (lf 5033271307)) (node (lf 16174686381) (lf 1144031966183538774) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 9372026947921477763116) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 1044942876092203076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 100060054863888) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 1135006070465789968) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116164759) (lf 7896107283534492270646) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 11812274184) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 878301993499017246) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 8264952078723155656732) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 1130512367248523272) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054572732) (lf 7969732108252646506510) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 872488965) (lf 3424567) (lf 747687701855387684) (lf 872488965)) (node (lf 11068532865973856059404) (lf 1144021519816441908) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12175328511995280900106) (lf 8855446048566051340318) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986798663) (lf 1130531060825522212) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 972886377069330488) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 711654505045000208) (lf 31339638579221) (lf 31339638579221)) (node (lf 16175079633) (lf 9371765740242601426990) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368015970476) (lf 1130531063107223622) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3691241495) (lf 138549404860432) (lf 3691241495) (lf 3691241495)) (node (lf 1548467) (lf 1008918473160097808) (lf 1548467) (lf 1548467)) (node (lf 14564384969) (lf 9371954895824997842998) (lf 14564384969) (lf 14564384969)) (node (lf 2007221) (lf 118756383326216) (lf 2007221) (lf 2007221))) (node (node (lf 417827) (lf 1134993975838007326) (lf 417827) (lf 417827)) (node (lf 11953940561512599404548) (lf 9371846795140289593372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1826975) (lf 882790748511567884) (lf 1826975) (lf 1826975)) (node (lf 3219847) (lf 130851414065166) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 972867685371543588) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1144021519950659638) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 7379508371979579588652) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059760200) (lf 138001864065092) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25839664226311) (lf 3342711) (lf 118760409858116) (lf 25839664226311)) (node (lf 103915996881045) (lf 900806791724777488) (lf 103915996881045) (lf 103915996881045)) (node (lf 14161584277) (lf 9298167915131978907694) (lf 14161584277) (lf 14161584277)) (node (lf 16040943791) (lf 1130533264412213352) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825393685) (lf 819744752848519196) (lf 3825393685) (lf 3825393685)) (node (lf 4094074925) (lf 6641539521041959993372) (lf 4094074925) (lf 4094074925)) (node (lf 1007699) (lf 9372081006510169096264) (lf 1007699) (lf 1007699)) (node (lf 16577781943) (lf 7231862344203410636812) (lf 16577781943) (lf 16577781943))) (node (node (lf 15369281669) (lf 1080958479508570156) (lf 15369281669) (lf 15369281669)) (node (lf 8486466154191170060422) (lf 6420241643651337650206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876645) (lf 1130493676355878932) (lf 876645) (lf 876645)) (node (lf 3162383) (lf 891809493175287828) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 108862657576996) (lf 11208302727)) (node (lf 131403384971407) (lf 1008918473160097859) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730823) (lf 8265042159511796252716) (lf 16040730823) (lf 16040730823)) (node (lf 15906726091) (lf 138004279394360) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3506559) (lf 129756868477016) (lf 44531361898509)) (node (lf 65424633258007) (lf 1144008871808172048) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 7896125296833490157620) (lf 1761367) (lf 1761367)) (node (lf 132507192107217) (lf 792711608869699592) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 221203) (lf 1080949679992627228) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 8855211860285916020764) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 9372026976508780085344) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16510681304) (lf 8560226075896518934540) (lf 16510681304) (lf 16510681304))) (node (node (lf 127005875364007) (lf 963877534318641198) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 8855220868584682405918) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 16845537300) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 118757188632596) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1044917583901818902) (lf 1597573)) (node (lf 11745468587) (lf 963869287243235380) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 8855337962174994251806) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 10066550806) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 972891880533196880) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1135030262339436640) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 7527082325669036064814) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 1130537660042870852) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3557007381) (lf 112161125400592) (lf 3557007381) (lf 3557007381)) (node (lf 516157) (lf 963870381587218448) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 9371846809433940754486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 972852292208754696) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 918821190502998046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 7379517370382741323804) (lf 565315) (lf 565315)) (node (lf 8523620447) (lf 1044920334828765192) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 9076536752677232869390) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 8560036937906308562980) (lf 2483134469)) (node (lf 97318390292621) (lf 918834384642531382) (lf 97318390292621) (lf 97318390292621)) (node (lf 1925323) (lf 9372026940224896368670) (lf 1925323) (lf 1925323)) (node (lf 16577798375) (lf 91263223513115) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3244399) (lf 13959299128) (lf 95118293049477)) (node (lf 64325524332597) (lf 819740897712504848) (lf 64325524332597) (lf 64325524332597)) (node (lf 1080987069898653896) (lf 9298059828740921819182) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826572574827) (lf 13288824902) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 100615985488019) (lf 139646432993296) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 1008923970718318608) (lf 1564851) (lf 1564851)) (node (lf 15101272265) (lf 7896125307828606435400) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 134149546344456) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 1144021518340046878) (lf 1466531) (lf 1466531)) (node (lf 13490495621) (lf 9298077833243826683932) (lf 13490495621) (lf 13490495621)) (node (lf 12986944728738600517712) (lf 972862741059141644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 8559964871516177481748) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1107975676205924388) (lf 1006706695)) (node (lf 25841409253391) (lf 963880284506996808) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 8855247897879028072492) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 138004548419692) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961376916589078724614) (lf 3375485) (lf 8707800060372300988486) (lf 9961376916589078724614)) (node (lf 1098981675319574692) (lf 1080950779503951888) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443449541) (lf 9372080992216517935150) (lf 16443449541) (lf 16443449541)) (node (lf 17114718383) (lf 1130534364192292972) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155863) (lf 900827138327379996) (lf 5973155863) (lf 5973155863)) (node (lf 8389107757) (lf 7895918118056491204636) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 8855446073854818779212) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 8781388846397831544844) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 1144008871808172067) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 7527046288075924013086) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 96767426330644) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 882786895388934164) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 118758262374436) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 1080976073842098252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730767) (lf 8265060173910305767468) (lf 16040730767) (lf 16040730767)) (node (lf 9224444023324234301610) (lf 138005219033144) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851340) (lf 107212852920336) (lf 135255768875116) (lf 1225023080250851340)) (node (lf 93696104730989123407855638) (lf 918829986595848208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 9371864822732938641460) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856721) (lf 81372987424776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 1135014318951071772) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 6715398554930970476572) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 1130480481410842632) (lf 6510321693) (lf 6510321693)) (node (lf 1007723) (lf 118756651761676) (lf 1007723) (lf 1007723))) (node (node (lf 11879637129) (lf 1008913530592428078) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874249) (lf 7379508364282998194206) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 85222217941014) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 792723704437309462) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 7969930271034297679894) (lf 1597575)) (node (lf 15772016811) (lf 1080962874132160564) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 8265060166213724373022) (lf 119311039013001) (lf 119311039013001)) (node (lf 9003074085041038983332) (lf 1130494776941264932) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888523) (lf 3228003) (lf 15839133804) (lf 24740957888523)) (node (lf 12282405043) (lf 1144037459110920259) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 9297969756748374245422) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091565) (lf 13154345028) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537312389) (lf 117658683621392) (lf 10537312389) (lf 10537312389)) (node (lf 1007677) (lf 1144014369366392848) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061472918) (lf 9298077847537477845046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007283) (lf 7674728314962298044424) (lf 2007283) (lf 2007283))) (node (node (lf 8191210140077751713934) (lf 1008895937332641822) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 8855256896282189807644) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 1130537656016338952) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 972874286065451022) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 882802294994272292) (lf 4630814725)) (node (lf 97318390243469) (lf 963877534855512118) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 7379481350381815316524) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 1130517866820010022) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3457393) (lf 15838576696) (lf 774704907278172292)) (node (lf 64324987297813) (lf 1008892084880637968) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761491) (lf 8855355985369596788782) (lf 1761491) (lf 1761491)) (node (lf 69826438291503) (lf 16846028880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118209782210711) (lf 878288799225069596) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 1080987063388209168) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 8855401035659521736776) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 6051198665889813790732) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10773348927599370608674) (lf 878300894926897196) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412634141899923931268) (lf 9298122869240100470812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401323098192) (lf 1130537656284774412) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3482023) (lf 7231862348601457147924) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3424585) (lf 8560172045895129923620) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 1080973874818842696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 7527091331768779194412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908965) (lf 138005219508342) (lf 1908965) (lf 1908965))) (node (node (lf 10671480971) (lf 3473789) (lf 129755660517446) (lf 10671480971)) (node (lf 1098981675319459988) (lf 810742494416699408) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443482261) (lf 9297978767246163886132) (lf 16443482261) (lf 16443482261)) (node (lf 62129856946257) (lf 1130538762373087342) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5973155849) (lf 963856087936163868) (lf 5973155849) (lf 5973155849)) (node (lf 1548445) (lf 9371657643955939688476) (lf 1548445) (lf 1548445)) (node (lf 1827027) (lf 9372081008709192351820) (lf 1827027) (lf 1827027)) (node (lf 16577896681) (lf 972874285931233292) (lf 16577896681) (lf 16577896681))) (node (node (lf 10847144907794593103878) (lf 810743593928343587) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 9297933719155262193694) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 137998641856532) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 7305793440084505690132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3539287) (lf 11812519974) (lf 1122313)) (node (lf 8781505959233624260750) (lf 1144026468625399884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 8265105209906579554348) (lf 14966907023) (lf 14966907023)) (node (lf 68727060930637) (lf 891820483057057819) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 94568939094032) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1135002771930857488) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 9371909858729212428340) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367919587536) (lf 7674521149379438624776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478164980977407000588) (lf 774708756708950046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564847) (lf 8264925057125391384604) (lf 1564847) (lf 1564847)) (node (lf 1843421) (lf 1130494775062216712) (lf 1843421) (lf 1843421)) (node (lf 2056427) (lf 6051207674188580175886) (lf 2056427) (lf 2056427))) (node (node (lf 15637815461) (lf 1080971124630487086) (lf 15637815461) (lf 15637815461)) (node (lf 114912455614661) (lf 8855247890182446678046) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 1130512368188047382) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 8560027923010472411158) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 129752439291926) (lf 1335443)) (node (lf 59926403915789) (lf 1135014320561684532) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 8265105202209998159902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 137999715598372) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 3178857) (lf 936856480001851448) (lf 42334217707533)) (node (lf 16308953267) (lf 1144046259834699888) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 7896026214343152943150) (lf 15101206733) (lf 15101206733)) (node (lf 139104127393965) (lf 972886377069330459) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 123151745310736) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 1080973869248479248) (lf 1007679) (lf 1007679)) (node (lf 6510288983) (lf 9298122883533751631926) (lf 6510288983) (lf 6510288983)) (node (lf 2072821) (lf 7969930263337716285448) (lf 2072821) (lf 2072821))) (node (node (lf 15033680028) (lf 1080953531370700830) (lf 15033680028) (lf 15033680028)) (node (lf 1613893) (lf 7896107269240841109532) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 698136016963354636) (lf 1827031) (lf 1827031)) (node (lf 9408965512754617893054) (lf 9529917454) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 1098975077108449316) (lf 13221568645)) (node (lf 130303739076749) (lf 1135007172595253302) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 8855220876281263800364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 1130537658029604902) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 3309941) (lf 108864805060676) (lf 7527046286980775231620)) (node (lf 93091568007182266614972436) (lf 774706000279355408) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 8855401021365870575662) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 1130537661385048152) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386419851410) (lf 783712101566103580) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 1144046255204073488) (lf 2056363) (lf 2056363)) (node (lf 761883) (lf 9298167929425630068808) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 82472767504396) (lf 17114783975) (lf 17114783975))) (node (node (lf 11611185285) (lf 963864889196724268) (lf 11611185285) (lf 11611185285)) (node (lf 14430052551) (lf 9371954881531346681884) (lf 14430052551) (lf 14430052551)) (node (lf 15101305041) (lf 10403037198) (lf 15101305041) (lf 15101305041)) (node (lf 3293449) (lf 8781388850795878055956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3293515) (lf 7969885242734605287460) (lf 4764917767)) (node (lf 97318524510351) (lf 1144024269602144328) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415751) (lf 9297978762848117375020) (lf 14027415751) (lf 14027415751)) (node (lf 1908937) (lf 138001863180344) (lf 1908937) (lf 1908937))) (node (node (lf 11745222791) (lf 3383707) (lf 127557308317776) (lf 11745222791)) (node (lf 31339772698647) (lf 963864884028997648) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854691476) (lf 8265042163909842763828) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1657386792662171728) (lf 16846340214) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1261056277933637640) (lf 1008892084880957468) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 16980091061) (lf 7379472334386467536924) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 9298239994716249522262) (lf 1728715) (lf 1728715)) (node (lf 135256306680024) (lf 9395699724) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 15503581351) (lf 900827139535339566) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 7379481342685233922078) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892515) (lf 1130522263658627092) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 108861583835156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490004103) (lf 3490139) (lf 118758396592166) (lf 13490004103)) (node (lf 1450159) (lf 1080981571400237142) (lf 1450159) (lf 1450159)) (node (lf 1071971074081079438) (lf 8855446056262632734764) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68726792233005) (lf 1130517868833275972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 95668450738192) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 918833285130780688) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 9298239976024551850036) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085497268139327664) (lf 7305658325498614562824) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10537312397) (lf 878297595452440606) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 6715425576528734748700) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 137997836550152) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675216444) (lf 792723703900438542) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127555161342116) (lf 1144009973803499566) (lf 127555161342116) (lf 127555161342116)) (node (lf 119311039013063) (lf 7527091324072197799966) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564517) (lf 1130522263792844822) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 90170020102166) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p33847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493630186650dca1a92925c2df2449488603080ff2442050291ac03b0105480e90180d08c5318a48e287010e6e48d440444e58e920c22270c4e10a9e1392274c06109d149262af85590a1d491e01c8082a48b0b7c0ec523f872e011491f44e989d2486c8e25243885212028e2c1a3238949063308680a40f0e441749207244a486e90d884ea4430b649109224a47f114c1db523d8b3e159a910d221101148ee1c783a4a47318941dd425f82fe010405c423184be08c40468218a46f1ce42f542ff80aa13a217cc2f905fe0d0a91ac839118d211646688950b991eb63d68844845f01040bf808b045e02da919c1a300a6471631491c4a463139c917c2d9028148b61c7802b074948ae3ea87eca453085c1a152278056145a912c1a30c560762911c84f2436075a910c83910a24702274c3910c4e13a41de5209a412202290fc23b045e0d0a90ed13d109520fe466883ea437220c40351d9a3b220f290cc5e10da1485e11e8453017548562f78646a427483c32352118776483e8d5889e8a2f0e3c2fe83a48a2b14542ab8516a41b12dc28947058e0a18442f5483f907e0e92905c2e923f9482641c88a50c85481e31384ef07791efe44187be861718e403483c686130c24197830aa34306848d051fd834647f2902c1a305c207648dc8648a407200c3e5c8c30f9548060058007027547fe003813ca3fb188402e81d885af1d043a1813e8237070c08d82d385ae0c9c16951fb82ca1db42c783730f2643f40c651f98b3e0efc28751478b4a1afc3cc4143870a451a09fc143002604fa355c42908f91a9e07f811c8ba31aac2e886a6a3ef1dac2b8809f0f1219fc8fac22723e7235c407c8b9101d47c630f8646a3df082412d51ed8c2a07328f5c4c70acd47a633286d0a3cf022405b51e5813e3da28f1c37d0605478607f813ca3bf173c2e886d0a21b096c3b6910ca3bb027c5d542c5858a04728edc60d225947664658849077506e60d0802f043e06e28ebc11905a1475604480e2a3a7449c1a1870b054147460d581e98c7607a28abc37722ad473e4748837864620ec41b51cd85de238c413c8c9104d472e04480b8a39312e438651c7835a084401151c585c207628e1c0150bd5470631583bb87220eea8dfc39100c20ef245ec8b1117946f614b8342a37706ac31b85eaa373224c44f51b7841e09b28dace6d05623792881c76b220546ce36780e308f946c62f5877511a31c242b347b391a21ecc8d7c8870b6146b62b6877a87470e3c1d151ab919621228d4c1a103711df63b5877ca34f0194041477b8ed61dea8d1c775234546961c785f307c20e8a8d1c7070acd468615885f5006606ea8cfc5f307ca191a8cec72d0f0d03062d483870f3902f605e80090181466e24880eea33315fc1d48456a32f1dcc2d087510f3546560b2836b024e06328c9c37b0ee61ce43cd471b8e521c6c2f54789869e19fc3c0453b8ee60dec2ce879b0c660d642bd87890cca000a222c59d231d1106220853b088946462b886772205463e3b9837b0f39463627a918b8f6a1fba3d3c5850f11000e3b887870f121c1430585ea8003000c000843701491e9600287a70f49141e2838566a3131dcc39c879b0aae1c328c3c5b30f2a461687d8884a30722243eec8c90fb91ff61cc87fca3030d5c0cf517f8e6e1724323517d853e0d0a8bdc57f08b110061cc84010c620f1a8bcc297060945de0c880e3003204f28bac8cb113d45ce07f81408f3f1dcc3cf517187160d0a8b7c4b70acd45b62bf8566917f45b432347ad8f5a22fa8b6c7f9114145ae30a804b076d45a64418844a2cf064409d801901c51fe646687f88ffb14041ff83c68f6304041a142618f621ff2047c171011d0976130825d0685459689783a4a2c7027404f8b66a2bf15e4214849f08ad454e234915e8fd7454c3f551618d5a09ca3ddc7eb0f7622142d9515f88ce09ca8aec77303d218dc31d879ea2931b3c8a4515b835607a28acc0ff0275455e107827904e545262149148a2ab0384139515391be22128a8c1170226008a8a7c0e1041e09ca8a6c57f09b9452e43a85b2a293127424051478ee61694367879ca28b06ac31e81e88f8b230c3e248ab918622aa8a1c19b183145068a08d650d3232028a0c6950d3e31fa89fc7710f1144f6466883e90db237c436513b8faa221a406c8d3101921d6880888690e3223c43a47b58f6a21c289cc27f071944de42288830ff544d61aa9124a267197c3b351318c8e44be41f88cd1141442e1048679221544b633286a2916f22dc36f512b841e09ba894d0f711b123760488671224922de46e88df11651ede3db88b6a22f0d3488b5127835a06bc1a15125841e091a891c32904dd44463b59110a2431eec41182ee8fc31edc3e980ee8fab234c3f047b98f721f5288fc1bd06b6090240fc8d3103d44761cd839d0acd446e084870f09bd446633c8226a22f15d433c8780a22b0a5c107835b0685444e0b1857502f144462ba877ea21f1fdc449c8cb0ffd1e8e3d188930b9944363ca88e5102f22e440b510b8dbe442612d88b31027237c409510781fe008a882c4b709bd440e36f8781116a440646988d0a1ff237c3f550fd91ce1fce44787f2a1f7237c46e50f98122091a87bc7b90fcd43d60b1809b02f603bc2dbc7e111a61f422dac5b70a6e16d2879c66f067a159a878c42f08f5) (ReplayFast.packedGroup 6 0xb6409e8f3321e600e401f90692072486c7be92871e9e2c642d386aa9e67019408d90f3234e00fc834906707964172469cf8507963e0a3e3c7c7019d046e8d38039007e0094005806520d2050416c88d302363e247c28f331f06489441e889323da3df47bfc1ef1efd046e469906900ca469c01f8039001604f40c3814105b24a5c01d811b24364a1c2d386ab23714a1e0738f4303de3d028dcc06505b24a5c90d805b16323d3c0f7903d0c3e0eec42687cb019e02147a14f4f9e8210dc814411b804a41847a490531f72039c0428437244a21043e280a5021e2bf4393811a91a741a403291a7007e00e4005813d030e050416c929706fe00ec01283b9078e22b487a92890b4e186424085510852234c7c48f331f163e0c36c9225225e4a2a469c06505b24a5c46980e71e9a3d047a78f4700b2491436c91b92515234e03282d9252e2c644699043086e3d12469c8d324e60c140ff8277064e0a5c0c28afd1562043c7d98fbf05164a1a94bd25f2522039c04292972447488c83083e120a54a5e1e390f50c32492c02c9245252b200c949c7cb019d4a467a683e11e8d4a3e1f583df20ad4a3694585f3006a228489e923aa51717cc32252898c6a0f1a943c6d904a632b2941d04907aa411293acf8907aa3e1292fcf8907c23e0a925d02f07c240a290dd1c1243647b2912c4372349488e1ea83cb20ad45de8bb91c0a40f18341db5205a0be05547dc52038cae1d6c3ae870d0bd547de2ab855f08f946764709191a20220ea898c437006217cc89891a4a22f445c82f83d520d545de428880903ad459e8b3905f079641528b3c3df07a6414a465c54d1195234e7c4902f1e9a234c8388059010a094c90181daa2bb166c35551199f7a0f547dc511787d60f4c83050f58c7a0f1a879c631078d237e33686d091a740bc83082e1115a41ca465c55108f923263109204918b1dac8c848c3869a43d245cc041250522c63109274914f1894911489d869e47da44dc06b22cd22660359176912f06ac8ae488f8eee43ca446c34f2231113e1cb844e909301c4424488387b2497a314c2e10c511c161cb87049103018490342c580c2492a080c10105891e263b5878890ff1dc48ce453b8a7611120bcc16302f106260b28188831f05940c747838ed61e0a0dbc1a1036d06ee0d081ba82f7058c0bd417d82c605f20bac16302e905de0b1817687430e3c1d043a7871e0e9a0c6c1650319062e0b2818a83b7068c0ed43bd87220ef20ebc1a303ad07560d181d48f231db43c847978eda1e5a3c9c76d0f251e3e3b6878e90771dac88b477f8ed61dfa3c0c76b0f011e563b68794905720ec41547f590761fd23f4c83b0fd11f5e41d87d690b7223c42d4869911e223241cc88f10d11ebe41c87ae8f9b20e43e647c190721f02417c883105d1eae44187aa909f220c42748679172219a42cc8b910b11f4e45c87d290af232442b48219192208241ac8d310691ea646987a881fb234c07e486591a6219242ec8df10b9208e46f8822852b22c414a487d91622312419c8c3106520c646588308f43232c3d04663914e198a2e6c89d0b9921ee44d85cc90f322642e64861912e17322a5c8810a95217e43e854a90bb21e42a5485b90fe152a41ac87b0a95109e430842690672174213483190b6109a417c85f084d0c8e41a8322903720c419147d990660c8a3d4c82f06450a5640d829481fb1f6407e40058f5200123d0c7a100091eae3d580048f5f1ebc00245e18bc21a8a8f6c06124490c2e1cc830a85ff0f6c17f51c9835247b22fdc775239106e62fd81b8a28f1dcc8a351c180c247023d3c7710f4d1ff603987fc8e1b1dd43864219835a08623ccc7730f311e6e3b9879a8f3b1dcc3ce418582d606120e6c1a9039919be3bb866e8f0f1dc43c347858ee21e121e3c399078d0a860d782a0832f05b40cb478b8ee21e2a888c35122210ede1cb83b6915b18e44564231835a08c28cbc381232d03063b980c0a28b01d48a2516b872e45aa942c6210495113e22783b6a4e70cdc1988304907f12dc28747c78f8e20f2125c3e5107d076631081a324e60762122c2450652092a1d2c03507494a0e0bf811d003202da93fc61d24e6482a91fc407073213fc18551758cca1a823ffc61f0ffe45d48f852318c1a48fa88ac37d22291f9e3f38323111e20d2424c0ff24fd202641c88088fff068c1c887ff1092076491883bca503139c0a0527f8602050293ec42908b149ee0318082a4f3199487852778c6619942f5483f806a20fc8cf5275a38a49ce8dc8646a4e3483c322526f8abe1462936c5a724d710a423d43a5871e17cc1d25269a43e02da930c39124c147ae26a91ea907f22841c785f3107d49160d181d8a473068c3109244846319a41185223834648e41299222a2ff039403e41e980e206ac18081e8918f18840d181d9101220e445288c722fd171e2e38644a4cf05fc08e526581b2008a931c5770b85498627583bca4bf17c48f8525d8c3e48428b2c6670acd23361c7802b22c91316262856688ef11dc2b348ad873201cc28683c6912b1ae42e688ad119a225292dc57f09bd18a60298628a30f163c8c3525986ea0c1a241c4290acd11fe23f85590905495e2fe87148f8f232c3e348af918622ba92ac1910279494e01f8082a4a3169488e482d91be20b4191445d8afe1172927c59b0b85)) (q (ReplayFast.packedGroup 6 0x389c7129061205e412402d91c1114e3fc490d885120e20b641708809028204fc83981d70032041408386330615064e0c9902b2052016c1d2c61f077617cc9094193a0d23fc40c99045208647042f9921b109646ac16c913d113e0504945801901fe1b6c7da904b006a08f41d2419380b2064c0a082d9248a201c449884f113e470482983a18be6191a0c9c059003205bc08280ff074249148e282d9027e064c8e091ab113e191c2f885f320b61d6482c41939c46414c7dc85f3006a191c4508193227a487c1d2c3a3086602ea1d0c801100e44f442791c120a60e947dc424b8062000408d807f01020f24208824b1c4e3894830902f209241ac02d84e92382229c7f8921b20e6214483882d90c6620240a0813f03ae006408281070617093446585a70d56159c05d866b050e487c1c386d0849740cc7f8824a859317bc36d8644849701fc1e482c905b2092c0a042c980b24914403884f2382419a125c081079200640b78105020e485c12582d9027e0b248e091ab113e485483a42c99c46064c0ca921f016e02ec0c084491c41092e02c81d9248a17bc4039063109e4702018c001023601fc04083c9080e0ff401890272092410c02c85f301ea03fc0a0822f85b2076207ad0490c42092a018d0690062389c712906b02aa3ef407f91e102fe0474117814103260a5c8b840318062385470b902d205205542f98fb301fe47840bf811d045e05040c982a3052e0d0c90f82c9017a40c421983a1108644f445e88a10e2a172c8cf403180b2188401890550be622bc16c81410c8e006407f88a101ea3eec89e8035234900c6310805902aa41744578031233d03d62198435017608f4836403185b2227c0a0813f112600640b7810501fe041c0eb8dc704a63efc2d384710ace064c0c092688003046c03f83c920d200043e58841100603d4018902b23b240a2018c1a3061600c41c7905281eb3d247a08f47238217cc8d5889f23e100c604280591fe20c2c829803101e9200e1e487cb00fe10444018155109a3d247a092211e6d213607380851e8640ac7d9805b0c3e0eec8f0884d030e4a4a7a1c0590616481407f814105b207642f884d920c92106822902706163d12401d05f205a0c2c7a547cba0c240bc7a6830b80b2021407391c12436213416c87cb027e061c0674001823601fc1e49069080e0ff4185800101fe47840a0818705b23d3c40180e71e864a1a401c841205e3d3402c80850062033c3e487cb227a200c1d185c5248921064208f511e8121062f988d3227a22843238621206500060008f73204e41249428fb480030e3c8168fbb1e9641ac0d18059005a039c04288d3107a21043d087c5021600027b9c1551f663cdc7de862122610c2e821905502aa3edc07f91e10282061c16c830a9ea301644574f4f9e9e10dc7a1c0591e9a22be2f981d88617415c8148f4700b2188492280e7010a4a5207ac8d3107a224c3d0924501ea48ba0edc4292331046e1858f7f061607cc834811b03b60c2c457805700ce43d40f79039206a053c81e903b0c3e491c1dd8f43109646ac89e889f11a640dc267903f1e6717c432348d380624892457c1ef1fdd0c2e18581db023622bc4698fef2066411c81a48d3a53240e2457c1fb061522964528c0d024e341a452c12b02522ff22e3c12b07790c2e2e38f890236076c8348f771efa0c2c7c290471f010c2e02e806906164a247c78f8b0db223247c045c7a082171c08d8fff03b6046c83488af114a00e40418011115e015c23f88d31e66169c0cb86ab08fa0e0c1c380b9017619ac0bf82870da23d4430c8633077621444048f73058a22048274f33981a04ac799817f1ea2486c7b9cffd204d3d4688c90449e670a1405b48d38252032413f8caa914b039c9438f49208e3d122e3c1db0236171c83447cd8f9a22922e3c06925120f1c30c85c700ae0c2c1849247010600fc46980e7250e3d347a38f51251e3d12469cb1b02562c2a457cb1b025604a45858ac70d73169c1bf81968b8f3fdc7f68ff900b2094c36c81d71006224c457889f0b8e1ae20edd06903b6234c7be806721ea07cc93a48d38236076c7bb9069222e3ccc94c88d309a23dcc0a38f809e6749d47c4925f00d20c2c9448621099e3e3c7c58f8d05d21b642f8920923f9076e0ed81f31e6544660a38fb89e67076c03390f5222e046c79990689ffb051c7d94ffb807e3fd630383b69fe71b0423f41db83b607ec8204ff18c4218ac83041dba0d2076c88b811b1e673fd491184d12506051c88c41dba0d2046c88b830b00d243cc94483c70c32076c1849247010648d4012803f24964a4407380851e6603dc7de83e11f6d076e7f88ff31fee3fb47fc8ffd099e016436c825303b63fec44985f1113e190a88bd06922ce445c0fd92a0a54b053c82f5167a2ce4a8e01f80690105145e01a8516a08f0b7c90d424ba0863ed4824824b208d4a8681d83d320713fce7fb83e11fe54a7e26e855f08ad4a762148456a3b3187c02d803123b24892947c5f31161459e8b3806921e64a3c82a83e120d5192e1db861109bd192632585c50c914a6e306927ca53301a487952978b52065a8dcc42d011d38867108e230acd3fd67fb83d51fe93cce02c91b91e663fc4174904ea37301647998ffd85be0b847fe4f338346241c92287ab100d046e08d81f303f6469c032800b0282) (ReplayFast.packedGroup 6 0x113435052ab860e45128bbc06122ed470e00b91c2881b103495551778c5645da79bc6011e6d4b060878174a54311bc9505211a4223cca95fc3f72555452e8a587809d4b1eb492b4e879d4a0f44743493d927a026c4d852bd82de05c40d5807500454aee2b2816b0aaa05c405e80b7008a115295cc597031d363e2ba83510f0136066c08d8ea56f05ac0b6819ea56b1d0428752a58192327a207c60d007e103c95252a184de038a912cb191562028c56d4ff18b2e3fc273ec32b0aaa4a8273cc047244936162338d8107d20f7473c4d819b0a0f3c6c04d899b120fa41f78e7c9b1336241f08d80a567028c56a4e7988ce39e2958c0490d4d4abe02a83bca55b19948dd52ab8c1a4a92954c61d0c8d4a9e306840b254b11341db52a18eba1e1a94cc71f0f0d4a562ec86a8a5271b543215291807e00ec26e528f82d605b42e0819ea51710ec1f483a2a3fb16448fe528787321212942c17102da038a941c129031549fe2c0927586be21fa938c0a302f549be34286910bd549a61ce83990a214986306860b09b5497e2d18749026e144a7f9c4a5077e03847f9466b8eee19ac2b3524b8ade3efa91ec72709c148ee0988135004548e62c7876d02c615bc41a522f896e149c26e5225859644c2911c21504e51cae1cb839b08a91c7638e872b0bd5488634a845aa43f15bc86052198ade430489d85b0a42f15bc8609213a27616ca3f5c7eb0b6948162da80ef0faf1f5c44845598abe156428951fd831e08ae3f585b0844b08ac1898224a3b343ec87f837320c6063c35691a9818612128d2c59f24de12128cdc4b70b3e0efc29391f90a2245fe397811f23f545c62509242a1830d3404d817a9e43430479083d12199459e2c1871f226d45860ee8270a28f0784184513786ca1e1a822c589208944c630981cc8b43167c1e2848484eb1d042d0879a84e309d41988270a25f1d048a347898ad63fdc3c451198d2a115288bc1dd0611441e939826ea0eb238c3c950738af644fa838c81304a941b6104889ca0d70d6489f50658d66418e1b985970f29023e218808ea0c302441105029821240a282fc5db243141762b88780a0b7030c8b05053a0a6096a82cc5a5231d415e3a1879aa0ab1db43b58d46a0a71fcc40c504f888615042d6504d8412089a825c67f209315c43c1504586ca44fa821c5710f1140fe32d82048f571eac43d46878d261a1c2f54f8b9f1613d27fcc3631ff140f63598794a0770a5c168503983c20c0a81bc4df0abe11627c3cf87087940d641387ee9ff315ec7fc5031a1f61e52817c3510aea19c43c0502d837a0b3a815c4b70a2140a638782d0a04f0cbc16850018d6622da7fec49311893fe634b913e9fef236443485ac916f22dc3ca4ff186e61e4c7f7d0fd031d3efe08781789f7715042214fb98cfe2f027dbc37704e5130e26185669f6b1cd43c94fb382560bba7c8c28f105908a615682289f1f3d2c21e4f8d887e219c3f24f8b90e2239a7c4c72f0f253e1e41c88d89f0b235c77fc86708853bd608f872f060d3bc60ee826c80bf027c064818f233601763e987f080a3014402e806100be3bc202ec0511dfe017477a405180a2014c02a90009f07102494c4f8180d6441a7bfc62b03ad210603688409efb096c40b87d89eef16743cd444f8c2a102c2274f7390de13c227ec66d0431013e013804f22fd13ee27e84fb0acd08ce11983429ea30fdc22741038c36040a7a7c607081a113e022844e9e9b110c7a5c86710bd11de23984769e8f0acc7a34f498c020e8a7a3c5ff03750eee1e883ba9e8b10ac33747bd852e0c1a02dc05b0f793d0e1fd83b68f431e843e180a69e8311c41d14f37806a0ac40dd4e2780ba0b7c9224e25896e48f2711c57f24f938860bf819e9c3b00f40414e178c0246a489b923a91a7473c3c847c58f8a001245fc621117d229e2cf924283b30b7c0ec484d8b3e143a421d29d0852153423d484184d218de31b915a899b0dfc18344c5899a1312401c37507191f2e40787d88f8f16c441a88868c830a5c1664001800241022e5c2170bd515762ab855f090100060f7800089af15742b2847c8993169c0cb44758cda022c10c4471a25e1902208c72709b5101e21a91a4861715fc125c42908a908ee2d5819e810b02143e388d28327232c927418380ba48e208dc85d0fbd04062f9927e8003046c32f800081eb15dc26e400180024102018c07f0c91000608d83c9000200c48179049208e41848248407029e41aa018c00102360f240188f7d1f020174310923905be201c42781d9079217c42f98f8d1f06133c1fe8f8724c23e12018c001023641a401890270202187c07a902a820f05fc047410387761b649384101a04e040481485f300ae0f24323889f2356040c1dd902a8207409c07ac40701e9040620880f5829e40b2018c1010206410c2f98e1f1c3a188402b80810792191c450889f227a224c8d588d303ae47047a28253208a413420380f508e211d4018410380ae0f2491c82df100e213c8e0814f0206101c4579052820722bc82a410187920ff4208905100ae48e4403884f23824a92000c0011f2101fe44f805ba3564702000c0011ffd00c6018807f0ace060c02d81010ed101fe264876880b7060c08e84d70afe0b3c11d80bc806300640818567030615fc05c4001823601fc04083c9000200c4125841d0326))) (q (q (ReplayFast.packedGroup 6 0x4c6c87ed0fd20c540e60999038a7871d0c97453c18b2640f29dfc51b02c14cc62c3933084fb09f41079155870645529dec749277704dc18353b9824e0bba9dbc091269b160c9a653b58b2e46529d9c57108721e0294dc529096e4a6a9d5d1f70a21445614b9389222a1dd49d550378afe40da9d8c5a9070e01b29d7ccc718524b7469253ad8e423fea829c6b320a545563609154a7570a5c88a837d0eee4c7a9d4c09b275208840d8872705a54ea60b1880b105a0a3439382d0a74f039478a441f8cb2107a9d2c725038a0b4a547ca93151e030497486c311994e8e34c82448cdf085c33753a1a23a000a420c1b1059d01b6036884126a14e7e35f93708f4f1a543d3532f894215fc9974b5197a6309c9918b50a73b197c3b4539b9a464c8c5ca5399877e11fa9cbd305272b43f40c64ef5a60a3bd40c653918b4e1b049c853938a9e157c22d539181c245c29b2c1af26c9416e831905b25714e3e19782cca71b121c078538b8eee084c1a1538986b6072c39282cea637165c98d52f9a5f2095a2e5c7430b954e1e613888d17a541861ae876b101a1ea498c828d20c2353a9c2cc3d26462dda9c1c6790412088a9b4d36919891d3e05a874ea7031f54889537f83961c9416953718b4a1e72830c2cd0b0e06c483081848fc31f843f84897a6e2316a06ec0dd112d4df61038242a6f715d43c05379851a20b2932c36f031d037e06f926481b715d41a8937702f1035606d80d4a68703241b79342a6ef44a48885375901e1f929b9cca10192300a9b8d32917294dbe1d4922ea6db160c88e411590261f7a088c111022a008a9b5c57f26a9475e1ae91d6a6d30324613489781ae008a036c1e9112e01b442f5367839e45e2420c841112e01c40cb45cb8b4a1e6a19ec33706520cf42e55287866e0ca416740d581aa008a752c39b250d1c3614d870c8a2f3a9428b4a8d938627142f54a8995122a342f5518985361c648c4466f885e19ba9b2c29900454cce2bf83a92666136a96cc36f20a54aee1a7857525b24ca23a7c58703091d2e3a7874a8acb15fc22a44598aaa159495d84588b97449c2e58342a6c704ac27a53618e1e1df29afc3970732107298dc0c9031d0b5698d82d4a6bb160c0c2535b803205029acc7090bd54d5e0738f58a6ab0ea422a5353839209129a8c5a9070e1e7a9a7c715117a21e29a6c11903091b2e36585eaa69702440ed474b8e9617aa98cc67f26314d2624e845ca68f042438793258a664c929a2d11102121c3c27053438b2a063a9a0c7d5252d4cfe24e9198a67b127493e533b86c202d41235339816a388a96ec0c925b94cde1bf8342a66b04b42ca818ca667157c22a533186b6046405a8184a0bb19dc82e532f812249f2996c53302324c92995c11f039e13946ae53298aea4302993c3ab0c2d4c961d484e0a58f0d749635323907615d489490c0a6430464169531f8bd61cf40f38304a63b07142f5531b866e09223a3c7770cd20d0a39ec73d0e8e17aa98cc09f044d4c5e243807701e54c560d8828d059d1aee35d86bd0bd5133614b84cca627129437e530d837a081297ac59f0901017e1b7805ea0030dc4800408581ce02128c3c76d230d448e2cd92f49b130ddc89142f3879e0bca238c3f108e1040e1ea81029b0b36146c452ff87ca22ba1d2c3cf07494b1e393930ca07b0dc481e529b8b064bfa89bc42925353d0e89b8f42a55317c495452838bfe4b1a1ddc055077549562ca9282a44316149104fbf86923efa816c35b2059385e03592548edf00dc70b46638ede198a07ec16701f90a560d3829490670e4c41944278726109a417c393105d20c61c98830a6170d3493853058b2e4c2a7dac36d1f694c062cd9304a5f7166c97d478586be1e12971c35125c51e662d28798a5c315e49704f49806e3d227bfc0611efd489e1f39226a0970d3c82552bd8b4e4c0211fc60f047d44de1cc92bca0e70d648394ffb8b1244da209c4131ff543d603a90f4a393012c8e4527786f6463c93b879aa6230dcc87f90fb0b2e4c2c0c6872f023e144a987c56b091e16ca938c57324e1045e08b8184a61b0a5c8eb530b86e61e4a814c3510aea1f548808179205244428f1c1dd23c53ed62c98fb4a6131cf43a3926ea60f16741c0879aa60b10a424f8480a60715e425585c2a52f15cc94b5301870603840cb52ff82321c9c26f529ba536115a97ec58d0ade16c235cc1370d714bee2bc849f0b8546368c6818ca5f343ec3ca87910a8a0b9441652f7831e017407852f5894e12042a885c2a5e71654094818ca5e3147c2da51238506448c1c652ef8b221db42d99187110a1ab487f91570186063a976c5b125d746143c94ef186fa3bc2974c5a9070e1e6a3c2c7210f094b9e35f80c0a5cb0cdc19381bd04854b8e2ba817a8f331b2439f8798a5c310a424f8458a5bf124c07752dd824e062296dc17b25b31fa446d8780a5af129c2e152d58a62170a969c06d23a148de91b8480a5a31a7c3d352cf8d8617aa966c7bb031d4a5e04e817aa46f4754037847a919b1cfc91b485f870e4a5a18cc2db04a908fe021823f03990bce2f988cd23e10bc6179831905e10c5618b831510bd11c62f98471244d120e7c1859f08123fec2bf84b709053d0e30383fb1e8601d487992cb8afe4b262148e24a2e701948b952c7856e06ea081c06102054b1624e86aaa587) (ReplayFast.packedGroup 6 0x503c1a786790d664d8446788d71026203c3db825b28524e1a3a3ce2100da06649dd94170e1e50f4104940f019251143a38d691aca3de6829931a8e8f0324a078e21282e0824387806d06ba05ac3a382971ef21fb43f89101102e09540e783050e5e3e6c7f88d669f370d3c38794189ef30d3c06482092636063c0c48d670a6e047c33c93f10f06073c83888ce8e8f505c1a7876b0192503c1048165221641643f687f1024e0c643d48817051a09541728f790c161d1c3514f798412503c12d86ad0e1e412c808889b1ef23e747cd813f0cf2167c28693eb1a9d51160648199281e08241ba910b0fe2205c12d94431ad21acc6b254438332503c1ba910b019208240b2876b069e4164093831907123e4aa1eccc7199233141a7859706e619e43be88cf21fe43ec9da818d260a3284a15c11f0e5e4962a0bd4171879508e3f98322a8231ab437e48d18d7611ac23088d0a77701b49d4c35d0e4e0a2c1c69363865e475a9a5c29723ad05663f787dd02b14be60ff820500ce456a885d31b25ba349a711c4a10dfd2d461c68379033d2a3e47387f325e501b693f806c91674dd4113453d839e0c12036c53d1c422ddca1d8841033e4f0c036466d8c1e44b2036c53d16ee3884393943b1082067c5bb8b9506d216a41bd806d16ca08245de889d17562eec1a980c10d5a19b412d910b102a121c24c880d17424d2c446466da5d203040b6896112ba19b414c92e90e721d044b0895d0186217c9e88799038a195c100484196ca2ef45dd8679069e08245df8b5106e21acc1bc884104b6205440b910111ca508c3c048418d661dac1a782090186210487d87ab27822e54a0f8bb2908319e440588b328551eae1b8881325f10b6e1b7816506f60d4c3b5834f04124f4c8c7880b0d5a4e0c12d81b1102a0b6c16746e1812219c48bd45478ce2074e2508e2283a3074c0e887aa8a7b50f41a987271c4250ec29e8297059e0b440d881090a8e3204a05834d2821151e1ba8351033e444c3ef87e521f6203c9e1854301360824110454398fe320c1b886b327821e449dd8c768a7b50f4a1d83530e4e1b84104819f288634941b488410eda150c29e85471ad243043ef886d06f209d49748a8f1ab61cbc32b93c726c5210604d834d02c64ea408481750fbe1f94416880f051a210411054438412026c1a681630ed64ca43ef87e5101e088444681b11a460b3c1b493788dc33884a1e943b0e4e320463f86e1033d510629491049e5b4f04633d2cb18ed1b861bc83511c42316c1a9838d0dc209d49d88c7702563cb4169810922261f8c3ee918902b601dc03d82010cbe319a8c4c51b0a424e746334f2d9c4246240e294388cdb1dcc1678343038a19b446646e19c42316c1b4835119061acca20829b1e5a0b4c08491130fbe1f9487d87b727821e4463b872f0ec61d84296863f0dc2319a796c1f503ee1da43b085330a52319c3aa807b0c663cb2a20c2cf205207dc47087610e5e1e42a08c209282205d29ddc72f277550fe8b8927d08aa479e02291e6a87b38849c2943b86a6067c1bc9424a87316943ce86c30d922a329c2ccc7270a3312a1bd1d5000e479aa1ac6b304b550ce3b99127285950c624c80f2a85b1c94a16542f80f6319aa16c7190f3150ae446942981ce1b7aa13c37906a65096145838ca84714dc3ca504b869e412c8f99318a843169c8b8541f8b4604dc0cb541d86d20dc469353d386de43fc409818f04b6162c9e95259852e4962a0dd0f711cd2d46a0b940f16a2506c5df93df1775506e104809b26521f7c3f290ff101e4c6c4468d66a83319e43be4f579ad23d5c614541799062f4c9ef8c7ea6ef4ddc994541586f60e32a09c65b0dfd50469ba822086331fb43f887a9102e0c629cdd39b18b53e563f48f9496a32d44614540f86de0dc4615540d86f64e7a20fc4a5083d502e640809b177950260b187e6a80f15842a984dca80b1f7c1b890ff2635500e2d4911ca80321943e9844301de108c8d4518d8b2a46329e7c5a722394e863b892e9018216a431993a08e5b0a5c396902c83930d6c0e493cea7ff16943ce879b0d861d2a9cbc59706e60a5c18293f10e5e047c9cb53fd813a05da9fdc351252d4fe63569062a7ef0d4488953f58d324fce25086fa8e1b12f439d87190e194e561b98597272a418a78dc3cf1e353e5e1b98f96a7e30a5c18153ef8926110a9ecc09127b14b6e1a8857525b53e5646d87829e6b03742644ee79dce3cd40758f949e0715342a884849dc33b9c77080e71e054fb639382cea7d710a424253e98cbe020a7c9cf931136401216dc28d0f51093e16d824ea7cf0efc9f0c59f08f54e9e9d38f5e8dc3126437052cf8012038a82cd3e1194116de356905881db4b8c2db80ec8f3316943cc92cf0f394f966508cbd19922f949f1c59506e63ed40969394a7c3348c6018d2727bf0dbc9e242c385860d0a9eec49901e1234e41187de849f0da4170824f11a54f6e29990b2a7b343dc97153d7a166406c9eac14b1e4d4f4e356879ca7a301940a053cf807209029b8c6ad26e143f647387f327693e5e107826d2256030c35690fd25713d5e9e28d649c434f3c0de828506b60e341978331059a388488f4f059eae3c140728f96a79f0a141bc835b07194f3610281ff00ce47429e5c20503fe18de0338636a79303848ab53c78a361c9c3b453c58d66)) (q (ReplayFast.packedGroup 6 0x4c6467c867119d2198e14584a1282515262bf943e82d336240b4834f19422e5444b820901361f94407888d044e088469186710362196c14593cb0df105a61a78d890ed60de414793bf16ee256c4af820906d20c34a048bbb108219e49d880c125d209d4356872f176604ac17788251056203488087a92706152429f816702d238bc0d981b50cc61e0c38881d0a8130a2c84453bf851e3624a04830d270a196c14593bea2ab0d3c3b581630fce4ca26c4cd8918b601b4626828f16ca0d2413f837902da0e341969463061a043c3ef87e321f61f7441082bd0e1e319c13a8c77025646240ae4c67990650a47da8c669b1336241bc827f071a0ca48aa9458a73701ec0ad4d899b124e6c5ca51cd86da1cd48e68fb4a7370c3413f90889b133624a42830d273552161bc827f28fa0e32a32c76128af1ab4397878ea62f19c40d886ff262e08126c4c27f013601b4a3242ed85da1e5c0e786ad1b114efe99487e310421f741a7810f28ae0af40d8870f040a1da403b93bea90720dc46d877ca903081c8aa547f8e1e1d82a3ec32922a951ee17b826ca8f30a7c38b85faa8ef43fc87d8899066e416aa3ac20f11ba23843f6905aa8e71cbc6ad85930f2d51c635990b8a8df19c4243927ca8db1b5c3c0546b8ce21172a34d3630abe4662a33c30d28cb043c7a9cf5311723f0a365c7230e2e1b2aa31c5751f7d51868899051056e4442a2fc7230ed123761a885750faa440446e505b86e6416aa2ed3fb2252417299ac36b2669237697188dd0f01515e1a594572651516e3ea8178a8b301b45c38c4d264633e2a2bc10f28ab1f8c41082b8a8a71f548809113056a444281ac12d0b2a0bbc81a818ca4630a0c918540984120d3c99483690ed65022a28c377289f09ec1c6544d91b243dc7df544b80da33f49ef8cf8a8931c8c2f54f958aea0d447ca92e2a88f0e741cb84daa88b010c02082cc8d971b1436554438bea06eaa1ec485077e12baa1cc127200d50ce1688047059d50b60088007017550a605e84fd1ebd506e00e800f016d50662cb837303194ae61b992b8a77b15fc22d855f09c53d261e48f48a7771b048b853b78cf23b529d7c493013e03ca98ec48127d61274456406d80da09fc98e53ab877e4e5e2cf93aaa70f03849c34c1f8256049c60f53878d8209c202ec05d03114d9e29384b726c70ea48a65361842a023a9a5c1ad035609ba99bc42f1c493fbe83183730b2e3fba990c60f0d454c7e39a8796a63b01b498ac35324630ddc1c65229a8361e5238cc2970e4a1c6498f51dd8eee48a28ebc6c70d9a17aa8b7c4b70a4e442e2bf83a909b541c696585d0a0c317643515057826604bc0114f558afe5102173c36d0b2e4c14173818c9dcf15fc8b744fda0a62d9404e8c6e811b023427e4ee19dc23b9c07280e91ea9414e04d91dca073059c149882c9f4f1f548604fa5896e138c26f8527246112fe25f85669f3b047c0e783029f371fbc7bcc7dd02b93d5e0d481af059d3bd61bf93bc94cb299453480229527503c7ab49ef82ca032498d8ff10fda1fc43d4881705ca09524cdcbe519924ed465048998b2e0dcc87f90fb1de91eae1c090568e8f0b3430982d085b71cbc28c425986fe40e2042c297266d01b693f806d033209643a388990412021461480c906de16948c786ad04b620643f99343275e465c6ad408591321d1c71093bb00da096404281990f560b6c2db934b0412300c1b4825b26c2205216dc06d2776021412c874711321eac1a7876b041205941b782db0fda1ea4146899a85b70dbc829818f0b160b6a4cdc06d010a475a3d5c0c906ba06640b5837b0ee6449c4cd87aa938b0b3c1a181b1040e088a44cc06d010a27bc1ae825906f605ac3b991270f5716948c786c30d9204648eb82d305364c723a3ce2100da0d7412c837b010a06640b58c3d17a616dc3a3836f019238844e28773224e0b3c1a181c5040e096c40c93ff0fe64b7462d47479c4201b414d9439038a4c8212cd3bb00da0664710941704b2331c6148d691aca0824a07870581923de212cce2100da0d740cc93bb282e02141a7825904121d1c6138c2b0d6622643d5880b0e091eaea07876b21f6204c3d5879104ae4164397936691331acc104834f0ed60cbc1ba82cf180606c43d5880b27051d1e036835d03324eec0428259281e3884a0b8209069e1dac0b29443071a1d1c44c87ed101a1ea498a9382913303248858189052e047c16781eb27e11d1e0b28209069e359c830931a84b33884036835d03324eeca0b834f010a2f946648cc50b2e19e49b1838d04b232849f291950fda44043c085690232510212cc297272e07ac167408580da0d740b587470ee60dec8938085152650b2042c06d06ba06649dd874706f63e6c0b58773224e1c3c710834f1f3a08248259071184e16dc60b86790b0e02149b0881504b609641b481cf1806465c9f888991f4a3e9c305912ca6c30d744068705a76e4e1a042c99b0b6e309c1bd870f018e1694214918f0f36468c3be86330d86235c2f58705101e1edc30590cb270e1b7404286dea0e308241a7837b0e1e03249e988cf283208241b78165069e414c830c7ed02324182829c36f25ba4d0c69191971ab13e76036835d06f627bc0b594329f3705ac1ae837b0ee6449c71089c528591d1e9dd806d03323884a0b874717ca30a46138c2b0412) (q (ReplayFast.packedGroup 6 0xcec9658cb481fb165c1b989ed13d20d3c40691010efa1e0438787130e220acc15a853920a6089465e809902524bcc07e87ef0fe61ed44738c3d260a1d8c3b087330a3607dc0f885cd09e640cc03087ae844705941b9834f0ed605ac44e8cb50b0e10a4272910104461df2272c59706e623843f68c3d20c64bcc95c818d0d5a32f4061811f09ca469418381f1067613ec3b341d582ca33241b989ed13d20b6433c834f0ed605ac73a90b70ba22eac2c3842921721ac4357879122021df411187130e22081c96585cd068632f4404812903aa404417b9078844720343d482ad04451e461b987ed25e6389465e46dd85b2505c33c816902d60824a0782310a7e23843f68815116a1b7461580c92686062499582548dbb1acc9e0879104ae096c36f86dd018e1264463453f8cf20d3c880905b0a7e1e02118d40f282e082433c834f0ed639d485b8e710ba22eaca388c2b01923e7c1188343051a1ea43f68c66975744b43328baa93df359c6629369184e0dcc98d8ff10412059439789ef20b20dd429e4f93824e0c347c9470584121c1282dc209069e1dac40687a9054a4e0a829c749209714a43b1453d8fda1fc43d48817051a14f412a4fb386c64b427c8c36306851e7e00d801501c51d2e1c085a50e961b0c3cf468b8b021a2a7bcc30d05dd1a2e1aa837b0ee605b4893906b0d164e82796c355050a5052789c6710489394e1b48f909c5f0d240878e23a8aa3efa3a5c5a50bd61d2c364879e9c330d44a2e4dd5885213126e6c27b06ee0d54a3a4da3851e31fa6d0d2010d4d362614f83049af309e40ee837d2255100e201808281d73c1c7ac80eb212535969f481fc9abb14cc0414d598032002c05c4d3da1fe43ec82d4ce98d5a1e3a63fc30d057131de1aa87ca98df164c98f4c678afe4d0c9648d5c82d305a40cf4543a22644440848542989b0d2c82e4c3d8e5e1d243c9859319792efe0d481ab03fd2eee23784c897670d5414288029757173c3684b95861a34925c3c12b239905a60b4828506f20d541c64b77872e0e6ca0d92208f7307fc3dc8202951719c483547cb86ee44e2382c36f0e0918c631885ea854f0ac415387cb044106d61a381b492c341349ba927092b71604001481b9042206a44bd41d19420db466447e78fce05d20b4c16910830d64415c71f0b021e1a40cc58120d5172e1be81dd04fe172c3f988e7260a418c39786ad220d172e13f83730b2e4ae40c680c3023e151e27e8ef08a871c3ca2044fd866e478a155c3810b9505a60b4819e85533de43f1429184123282133c35128a50966048854684a312ec25c82a0811b099c046416982d22ef4a0582511a4a01b467d8259198e09fca33425980da0da4640820919f60a3c1a48163061a043c0ba87df105a368c45c8dd484a32ef4a0593c31ad21db40368cfb0692058c6408291198e08241b882511aca0a2c0878f5302ea06d63ef87e5105a203c0da425184124f0c6b4806d19f60d240b183790d6609443ef92c084a30dc43b690fb102620b412b828d039e3bd4a398304834309fc27e416982d24f0c128834f0ed60de4036829103422ddc5c38841177e0824145865b06e20e34193825921120aa42a182b502a20ac48258bab055620543d48e531c3235e43dcc03d2261150e32d82a906e208240368b87069e1dac2a1870f05661da42998ba100f61ee482982ab102a3c1c3d492351b991ee61b882090442202c409882d055602f46d0454386e2196c104806d170e0d3c3b5904b17560aac40a8819101a207c88087a90f7206cc160853f043e1e0a154c20900da2e1c1a782a50552412c5d582ab102a203411186711c450aae1b8895d12c2128437f86fd26121ab418281cf04ad0a461bc8542834305a412893290fca203c3e9809b27860d3c1bc81a10516196c1c683271dea06cc6648cbd0b264ca43ef90fb25764ddc338870f28ca1be20dac321054a08820d9c20904424c5c11341a182d2094499487e30fba1f9440787df21f6026c9e1834f06f205b40369459270a0824110888d2632089c0d081b3036a359c6a7867506e245541468291055a0aac15285a708523bd46ac85931ea620ac182830703e2047c3b3851b02b920ae1b88a8b0e5e1e5c35b87a3107a227c1d386431056197c3ab81fb1a7a01ec789482ba146399c8f58fd289fb077493984fd222d09461bc8251187a150e13f838d064e0ca48f184fd83223bc2128d3c3190601b46268b65069215d41bc83710a860a2c32d838d064e518c77a810f0fbe1f8c3f48c7721f61f7446d859309fa1c3c8c487690a6650bc128816089fb164c3c186710df21ab43cb872f060e1d9c08f851b0a6650bc0ad425180da31345b294630fd2236c3f287d30cb60d242ba825105521e0c33886ff090e128425284fd285e03ca128c06d189a2d94a3187e911b61f8c41087e50fa61f7c87d810f0cb60dc41a481630ed620b4415870f0ec21da439785330f2e50bc3568251271a1bf2415c06d189a2d941a4857505821e0c0d88671040a1bfc03b848701e6128427e4543990601b4626834906f205b463f94630fbe1fa487d88db0a86417419d8f2d18dd05a66c4816918b630f41b4837900da31341478b6502da518c18687df21f6208c41592e904ea1cbc7d98c76905739d463341699b1201b41a7816919262e1c104809b26521f94407888d044e) (ReplayFast.packedGroup 6 0xfca278c58d09e123a603d8ef8902b00449ad47978e2e51223a7c0a30cf625822a2c36f25e50a860b682a1032d14fe1a887d522024b8c9bd80911e2506d60da85a500722c0c3d58b110a7e0c3456687ab16222c0c147837b0f361cbc1bd82750e9e2cba29fc5a50f562c44581830d03322c0c55b85a5231e1b0c36487ab1622248448e837b0f3614fc59c835912b514fe0a18af30b4a0dec3cd872f04ea2cbc1a48369051e043c09582ef270220920dac53f036a00e459d8b03166e2c442a28841167115162a28acd0b2e0d2c9f18b2f23020e34199833506ee2bcc81e88e1220241749658b268a8b0de40cc838d156e0d141ac8355021e2ce45709113225220ea29fc1b50072200c1ac835706aa2c0c59b8b39156e2b842ba82e9a89a20ea0dac039167606d4566859702ca0a14570827f15e608241b88b370d662c0c1a3876d0a7e2c441478323106e1ea43f988e9102a1e5c174825684631c3c118453f850a09fc01c8b03036a2b3459d859702ca2b84579820906e22cdc359876d06ea418c47088e511ce081440b87f3051a095c7ce818c836b0de401c828504fe2c0c420803915c22bcc1048b3b06e22cdc35983470eda2ce433c81b50a7e238440a903d278250d412b8545165e030c127941f162123561ab838c847f0dac11f479f8c0644b23c8c79f0f2217aa031c063259e020a148c1dd24e63bc20b4c60f039900e601c81690522225a468c6510ecd225e1ab9414854304141a14291912e05a40b5803906ae0dec142827f04ea01b4150813f11a216948c786ad05224dcc60f899b20210a4609f8f7b183e23541488c5a9337266c064830d1925266e1868bf491ab300c68d8ca125b24d0a468c37b0ee620742d2918f0f3602348e948c78b06137217dc387278609d40a0410585f6041244ed3a71f3d225e0cc8168903b006400980e28fb344749ac85668f23470c00e80e28efb1694233918e85430aac01c4105820a1c2c150474f86d640d236ec58109b50a9e09691cc836b51c45d590b682fb058c0da82a702f91abe1b0874e822f160c1b080af022d1a5e1b68c6e8c6f0dc498d45db8b464832152c37d28ed08761a3821d05660a94a41415986da165c0938159031917663a4813c89cb094c83b44bd8b3e4c42174c2e9031903f609b92bc807300e407e43218e7612f428743118e1e1d7a17ac5831c490b06a169246857b18e48d842af891a03ca01cc03902d108fe3f78827057d081610483470f5106ce34c933a80730d5c145880300da1f2c32d81b30f4e16247fd90450d2e00e40c28e79040a07fc9e6803b0c6e019c15740398cb608fca16820503fe4f3401c8637055f1d9c04184170df906ce14583570332200c3e5806d036633f46648c2b1a4e03247c941b383660a2c32d8bbf06ae0e3419a833110061f2c03682bd0ec24f340e082c1047e0abc9ae42bf851e0c349dc42af83660d5c14588030f96196c1c68331066a2efc15e87610ed24f340e082c10d3219c40d8851b0e5e066444b806d02120c442ed87ed0fde1f7441385290a660abc6698cdf183e4e6a157d101103e0afc28d85290a660abc03b8203039e0c841478c1f05e90c8603d8d08855f0c8427282af02c11396147881f18fd0c8668d812902b50c465fa8c2918060d2c186828f057220742948823183e0bba160c16b048e1be437f818108d6447446842bd83660a2c32d8bbf06ae0e3419a83310332200c3e5889700da1c3c15e83210ce21a642ec85db0fda1fbc3f9881f22021f74473871700da0d5c14588030f96196c0cc838d06621c3c33886990bb2165c5df858309ca06c411f81850212134c3b3872f0f2e0afc50a8cd30d0e049c3a2863b19e2080c03b815b0a421ab49898cde857f0c4416082bf06962e52188c311051e34948248d128bb32fd46148c03182e0d2c186828f0ae21e0c46a8821057606c4272c241040a07fc9e680af00ce35743b3432182d6091c37c86ff03021184190846b234506ce14583570332200c3e5889700da06cc6418cfd1ad233246158d27069e08243b592dd02ca0a3ca1141b385160d5c0cc88030f96225c32d806d0eda06cc2cb85db0fe6239c27287610e5e1e5c35686f90bb24f340e68007007a474410145d98b9e183c97c44e586ae0a2c40187cb0332196c44b876d0366176c3f988e70b2e01b415e84e50d5e1aa42ec92f90b0608fc73c81848d5f161c32d83570f960a2c40184a10dfa1ab43cb872f0ece134c0c2823f2795176e44b931b133513962c1828b06ae200c3e5865b057a1bfc37c8bbf071a0cd40b5806d0642176c97c8e792262010c0c243218d7611ac88e42bd8b9e184c97c41b380da2fd46148bd317ca300c1a58209051e0c3472287d90fa6203c0d99319182e128437e90850d5a039c7be423182120af2111c59f287a4bd2106c30d05790756296913281fb03f48b3816881fb05a40cc816901fa0d5c14287cb03aa0d5c4019059061a422207ec16906ae03f454987cb198d03f60b483570f961dac0b4816b282e0d3c4f7867903aa03f482c820d27ca0c3473a9071216d0836a0b876b069e27bc1ab816b03aa0c348448389046103f607e81d580da2fd4a258c9281fb05a41ab83751006505c3b5834f13de19e40b586dd19922f941b9859703aa088c190820d041603f447087d10fda30f4979818d197a047c0a58307275e))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c20041c3872e070c1699059059e4a541db84c706721c2c2bf85eb0856159c28487990ea9100602d82b3079206ec32d86570eb610047c1844b076e4bec20681b5089b125424b8b04881b053c86d440180b60acc13b81bb072e196c1e486570eae18bc3ad873b0e92141428485eb19aa1004241844b076e496c21591ea8803155475a85c3092a334a124c1b1115a06bc00a800d078e0edc3a492cb06563b6c70882cf0566092213bc1bb072e0f2402d86570eae18bc3ad832d0eea1ddc7628edd1d6e17ac1f683d3035206ac7ab8d9d1d6238b47218f83115a0acc3a48e1304930b7c50241bb872e0f2432b862f1e9e06ec234840d08020cd41968775067e1ddc6e084670bd632d476c81a9035611341248e2d1c8609dc76a821f04a626c2200c1bb079222b402d875b080238440a78ec288030f240dd84651e861002232c1bb0906016c3ad844b80923e7a206c1bb079222b47a7805b0eb63dbc0a78f3e8803119445686570eae18bc3ad83b7081a112c22391eb2882100400a84670edd06ee0dd81fb007e0f2402d875b212a053c8d3900683771d6c3ab91590cae016c42483c91f3e01241db84c709aa111c0dd8efd03ee33c47938d9d1b36148c0a785210ace3bec2dd850b237f00e45974cf182ae42520ddc2b319e2055c0a580291d8a3b0c869907f20363d1c2b3850b032a1fdc0dd813e99e33c9c6ce8d9b0a46053c29085671df616ec2858cf100da2cba424c3c903e63e7c02483b7098e135422391bf1e4e36746cd814f0ace212477d51bf82ae052c7628ec32036159c424c50b109145668748f2f07b64362828d05122b2434c1eb90daa2b30f6c1f690d0a0a33c9c79283d31e393e7e7cf8f2702aa3bba7cfc15702a23f9a77ecefd20de0f6c833483d907a434485f83df21a53d1684a908d079a422a45cd0bf07ce434a44ec14f1df521464288f2707a2431a428c3cd07b63c6241ec83d218e0f2c86d483d87720f4c9b24809a11a396c72e84828edf15fc92d94410aae158425c87d91e8a0cdc19883030f3a1d5202dc75b2166016c9b983c907b642ac456876e83770b6444991ec80b74dcc3ad90b30ede06ec02d90ab07f622b203ec7490275016e03e805b20f101f60f8908880b706ec3ad90b300b601f442891c080fb01544048f9f211220f485780e900fa07dc828407d805201f241ecf4f009e3d7a404c06b101206440a991ed1faa0b648ac41bb837642223e0c1531fa91dbe0a69010837742943ad90b30eae42ec9b48f15244e211c13087c1107a46ac01593750bfa197c0fb81f120a21dbc01981bb20f2086c7ea82a300a601f40a69011117222b407f889d2156385c273862b237d4dd6852875b21660f9c9b9cf1526d307ec8445365a18a0f34868531fa63e3c9a9b0c57f08b54d762bb84daa6b716442d9918526094d662af855109b534c608e84e0963f34c458f8489165134c624b84911a614d361a99059071942162c79084a67315fc26d532d892a126c58c532b80722c9a98fc3d10296434c456901aa63719dc8655317824e0dac63353138aee149488242d586b606f416a52f98aea16b443a9110a5df221c3ea910125c6363c930c09128d5459693086a10eee4592915d3f724560632976cfbf24564bca5c3c28f170d4bae36f87b711154b762d592b725951e9e1ac87a6a02f210480b4729a0c646142da469b8d361ca43c551cf8eda08248e7903ca5b314ac0cf52d186e2344a941c57327f9492e393932c806700cc94147ff8692492a06cc0d926c119be363866e80c301843ff52cf86e64bba8ecc59723b1480e3289202a29715b48a552c98e92143a5e9d2c914062f4c4d752c9a0e20dcc960c37112fd41c62c790710b6144e62809138983f307c4425295a2f222b49f85271869e1dfa932c56d0ade25ba910c34d02f5474e2c785910b1a30928e8c4cf05a147360648bd2a387163c2c88ad2a35f16448d751b1a252410a8d2c07123c143e681492e3066e43e28d1c0c924c9462664493fb16d545562cf85109337155c4cd513980e60f1a899c011000e02da898c63d0bd544b62918c6aa2270dcc8c351078a46147c58d50b98e4a072c30b50b78abe154426f4c17982e239a842d2eb0b6541c68188884a0b710c423e5059865e0c9416746b9a28a1ae487a50538e4e138a824c5890f1540d61cc90338ab6158c23d50178ada15bc55d4f9d8ada15bc5d24f938922125c5ce4f7d86ba4d32789c07b02bd02160b680849ce315bc4614e45922612244864d678a462b6a6aecb2d09122c8a549ca93157d349e0a590168387070c02482d29a3721d43bf4bf58a9a2fd2689c58f25d933f62c2845482230d749b282d1059e06a40884cdf8b0e1152664c1e90a1d2f961a6835117c931fe0d48c7e998b02745a14cbd8a462f3265ac3b7001a17aa650c5cf252908ae2c8822b03150b2e8b582ca9927511405c4c838ada15bc2b58bae899715b42b58b2a8597137416584da8013002400380e28987132c2614c7f835607f2637c7d52615319e2c8822b0319316e04f809b169930f62828476985715b42b58c1a984f12dc712845f0a21307e87f9194982f21a42d94c038d32128499c4bf58aa211ea5f2c52318d12f4e1b791fc972b26444bd904313512a4e8218ad093df125c2488ca893d31294041499b8abe12124b0c8690b69256e291807b092e) (ReplayFast.packedGroup 6 0x13b426881511bc5040636a81571d761344028c1511bc1009e7a78775066a1dcc19d830309de07dc0288d7f1c62399c6f88621004e39bc08081031cbe0e841648e610c7205343aa84ff1cc90b263108053113e224c8d585c723d9040e7a78d7f03ee399c08080530eee158c1a0855b0aa606a41cb8615057a398492e8f430c6639ac2ad81a9072e154c3bb85630682185415e8e6100963d3c6bf81f71cce040408182c91cd9040e31085f11106040c3228e651cc61b549538e68859305342678e6482030fa41ee8e5f1cc218e47a140279e9e01446bf8e311be213bc0fb8e67065a0cec9058893113e009c08083f107d2399472f84d123a24722080d2a91cda39e40a28dd6804f13bc0fb80511cce38c46f8920b1126227c3108f4f1afe08e40138e6907de0b22013c4ef03ee01447338e311be2482c449889f100244f43108f4f1afe08e411b8e691b4a009c08083dd1cc217247208e6a820317bc7188df12416224c44f872f0c42416432285c90daa39aa013c0270bde4a2a028c4ef03ee01440808e0309de0144080864321c620140ec861d020248cc449889f1c822202402c1010da6201432483e91d32052c8284805913e224c91990e28c87014427781011c86190c402805311920fbc0a58e070dda37ea321c80503b2190c2f7888182963812321c61d0c86227c4498a3707de48cc4408e3c946f438c02988b0900b2014871488187d20f742e48e34900b1b4c0ec861d00a64714449889f0296381c70292150db60fa41ee85c91bed07663bb877103b1172631a8f431e8913b67518e851d7a18d47a1410183ee3d3c6c88d771aea040427688491b2a18d46c388811eae0f646c644eda416224c44f880510fa0b843108f4f0c8617242f985f10e6e360c6cb84ed099e3632424c7770ee21b4c36a8d9303b308e49904101a416224c44f86211e9e1ddc3ba81a91e86360c2f981011092190c1f08d871b160e642f5860f1b261b542338d9480a313bc0fb833b066a0c0c7a787750ee601440ec8d911aee35d46cc8621030618e44498f430eaa227c6c184ff233e36320ecd0e303b218e483d41d980a60e643bb87750ee606a47a185eb0bda184c51b8e0303b21d5427f8dfe83b307647064dff8c42014c0ec86471be638246ff8ec91141380e0a58e029d9344f49134a378eea1dcc51b8ec91d121d541f384ff1d7128de3ba877307e20fa47488e85077b13fc3aa405189de07dc19d833506063d3c51b8f4300a23a9c7cd83bd115f0f741f48e7a877b3d3c7ab8d8680a301441de91591b2235dc6c182df115d45660a583bd8eea1dcc7018e0d1bee37cc77e875509ce0ef49078848946f3d3c51b8d7721c7052c6f64a379e9e28dc3198d9920f7052c7064a379e9e0144277833b066a0c0c51b82df1c2541460ab81511bfe13446e24f579e9e36446ba83cf028e360c2688d70946f18649228893113e173c0fb8f4f0eee1dc47588e13146e09e414086a3029636446ca8d931c8317bc9494a378c324914449889f03ee3d3c7098a370da63d5c0a58d9110920f641ea86431b0639046c585ef00964a9c6c94f579e9e19240a58d90946f28dc1e49046946f3d5c51b814b1b2928de3b99051146e343a828c6b3146e342a7abca371935390675c83dd1b1928de76583dd1b3913be7a782030ca213ba314ce9907a23672277c1a906760cd41818f4f040618247ab87770eea156c2b08f430bd60e6428c90510eba197c720907b21c63ac451b83d11be6397c74784ef0c5128de6bf8d7505c213bc51b50e39b323ab41e88e90a0f735dc71a83d11c6541667188df11cc22204737505187323e6c32f8e418ab615841cc851906760cd41818773145a293c52f87351cde390416f8e0c9f373e6c6c68ea307a23a127cdcf9b1b060f6c73d4f9b879a0f9c6c34f578eee1dd42ad87730c5e1d542f5875b24d13d3e0fa8e5c9bb3134c6ec4f4588ce39fa7a1c7770eea06a41cb86150bd53bf630f86211c693a9e7538e8907a23642678c3590f0d334e3089312917321ac3f4930a90ff123c33b914a90a3214459e867f1651214633d8679165521262f983cf23e1202631086468a2f0ad428b476fa1ea117c712470b866e51ea284c6b3230d141624d80c908d113561a78679229511a62c8856d259911962c8914a86bf0d7c2bd887e88970dec3cd440d824e46541868f9a84ef10a48b641c390a222e478e41bb8eb6016c0dd81c304ee0f2420688511e3242fc456814b202510360a7815520263f6c200c03b234d09de3ad805b0376070c1e483e7079a09dc4568f1d03f63d1213bc75b00b606ec0e183e7029e3bec124c1fb200d070e1e490c7263e07ec84a41bb8792016c3ad81bb04ee070c200907f03e6414479388ad02960922200c40107920f4c20688ad029e0922206d05103e641ea200d0db20fa07cc0ab8f24838706ec1e4805b0eb6070c828803f0802436c0a791a7203110063ad81bb038641440fd90950eb606ec0e1905103f60f4c40441c384ee06ec3ab875b0802070c2068eb51d8638ac1f681f91b3510363ad81bb04ee0f24456824900b6120c9ea875b037609dc1e488ad0492053c02d4401a1d2438c76d83ed09063cba0e1c05b0eb606ec13b83c9115a09240e1832b0906053c9ea4249a032406c70883ed09063bea0e1c62f0eae195c1e48277039e06c402d82490386)) (q (ReplayFast.packedGroup 6 0x114e21b843525b5113e8948d8e880f0b24180c397073a15dc18083bd89ba0e96387810901b50c061cb839d26b90b261a88173001e007428d82c914960c0448680b9013a4a5c3ea87e9110e236c97e8d8f14a60e5c7b084350b823daa1d0c7730b3a4472180c51b0592292c1d083510aea293c2928a53060216c21d0c2c914960e641cd858b07420ef4527852514a6163c1d243bd8b160e641cd8593074b297c23d86bf14ae386448643a18592292c1d0848706a216d4180c8870faa4a5c48642c985920c041d2898b02da1704529858d0b1e293c52f877325950e962c8849f14a50c062c583510aea0e641cb822f0af2294c2c8858f1316297c93686ab0d5a1afc061890d14ae126c881926124090b2618084870b820b2452943a18b82294a180c575072e08bc2bc8a5325de16c2164c3970b6a4be4443870f0faa44049fb92e31b1e042404882398ce24ef2117c39b072e1cac22b867103b3024496d41c7872e3a5474c85bb2239041e1cd8397073a15fc26d856508ae1c3c33880911f29040e28f8a4e820312a49af40d78cca19a4139407f869e19e42b6878080eb192c26e40618af633c2029c7450a1d014602883d707a239fa028cd8b0796360a025c8af1b0e0f3c6c140318eea1dcc31c83bc804f0cfc19a833b1e9e009c0f681eb00620f24180863d21ea3d0c02880531b220f8c1f38eb300963ae2029c3c921ea18f419f833506760fa41f283e11b1a012c6c54051879243d431e833f066a0cec6c18e8907de0fc473f8e850097454c89c84ff255500c602882390352009c03f860f0096018401881eb03da39347278e4b00a61b542338e5080a7014c324404b809601840188051004e39ec73f8e5f0c7a052c0ab8df30ffa3a12025c0610062014401381a90c2a01fc7308e9d00960b22030c1a9004e0184309807f00a200c4730815702a23a8c2698dda80c300c401381eb03da06a403081d9060218f403f8f430bda071c0e280751c9a1b6c32288a1227a08bc72f814b1be501d603a80d7020604040838e671cbe375c36d928c820f391c72b8e551ba21c0428b410380ea035c0818e671cbe39b473286db08e1035e1cc85530ac203fc01184db067e158c28091e10d4e035c083430180a208e601381eb1c9108be015840683b3009c0f581d90c1e393a0ecc051004e07ac0d48e4900ff1ddc3ba83992261018601381ed03d6014401886191e8601fc028802703d61ddc2b183410ab6154c0d480610c3a392472b8e4f0732183c15e407f80fe1b6c726407f83b2397c7448e7b0c3a3a440a58df30a1a01fa0ecc5c5005610d41d1913d114219247264051804e07ac7a780511af50406281807e8097009c0f5832d0676133c26882d1009501460288061804e07ac0f68e4c80a3009c0f587770eea187c1ee8061072e18548dd8051242a192436981010eee1dc472792c31c95040636c8e5080c301841798e5e80c301541d280611d1e055c0a88dd91d0901fe3ba87730c760c043aa406187ba187c02a921080a7228489e806080974724025833f065a113c9538246804f014c0138eca80a719440d4860900a607dc0188e750eee1dd47a185eb1c920cd419d8e9907a201fc1828e570cbe28b41708e4280ff154c2b087570eb6136a029c7770eea0e643184027804e00c67a78d9c804f00c47a7863f0406009c02a83a507ba187c02881010c9101461ee805524b9009e0188f4f0c7e080c73a8027035201fc7198e7b00a6188402892331126227c11783ef1cfe119c7468e411d161bcc0ec422f8c422324080d2150da6076474540519cf61dd43b98e9100a2143431c88ad0bda1d541e4822e80ff3d3c31f82030be60fa4030913d1142192432388090da6186c77e81d91c7a38ec23386db1c6d01862f983e9245901463bb85630682156c2a98e911cf6013e1cc82bc806339d40288031020208e4013810301fe13b403f804f0be2055c75f404f87ba202445181570f7e0184027806b1b7908e626c810280ff3d3c31f820300fe3d0c3b885ef0be236dc768823708a6328203fce7500a200c408084ed07ba01fc404410382ae05446ef410180a200c41ee80550202040c2678e3e82073d0c30c9210820300c40288e75099e3d0c30c84d107ba04040a88de4820301fc799403180a23d3c31f82031cea35dc01884cf065a0cec26883a080633d3c7a18d8d07b213a46cc86331b2a212401840519e86186430a83971e9e18fc1018e750eee158c1a0855b066a154c3b9833b035201446bb8d8703460af431a83051b323654170884902023634081823903b234ac51e8d930bde198472088a1108a1cc41e18d1c84733d3c1438e7902aa35c2081c63f0ec904067a7832d067613446b884cf1b2e0b4415a91c9050e3352028ceb1020239d47a7863f040618541cb87770ac60d042ad855303520af43b3832d0676134426782d1239208e402841019cea3d3c31f820302020cb419d8eb10206134426783a185a20a148e441039e86156c30a81a9072e154c3bb856306820af42f786190742040c276c1571c710e860ab8ec08593055c7514103a41248ca080cf43073e1b4c0ec81011c6a3aa402985ef0daa3aac3198ead11620fc427684d102a2376a080cf430c2a0e5c3bb85630682156c2a981a9057a18d40808ed70daa43ba080cf430c6a0e7c0808ecf1c7a17bc02988b107e2) (ReplayFast.packedGroup 6 0x15f407a84ad249d16ee1cd8397223103d6440857d01ea070c007839b073a007444186f50b761bbc2558e5b121a292c2b38771065a0cfc0138a5b048626e405d867f013e36d2441d24f1103070c41e484d91ea418c498484984c225d22bec57d0cbe03d22bec1c30b364bec2be85bf0c86211e5258a570bc617541cd839d14b61a8433b8ed31daa159a2bec1c3121a295c97d8a4b0926166c2f185d5001e00742e1857b0afa296c350894f017219dc04e8f68874309ec89a423994ee410c4ea40f587320e5c07a84a3083903d607a859b24c503d642381c3033a253c0cd898b0b7e212411c83a10ee2297c52d92b906a215d43f687d501e92126423819d03360cac19981c3129e243400b801d071a09fc14280e31372506c04d8d9e908f070c0ce894f001e005c041890d07320e6c1cb801d0186166c23e849f149602e404e8847047235b46d58da705e636c2423c399072e35bc6d68da905e636ca07ac179021203d241ec57b0afa202652d8261129d20164d180c913ed1ff64d780c914051efe3df8a6f0cfe27223dfc6770cf226f2395c8ef04c224aa36ec377236d1b6e1cb86db079a0f6486446db87320e5c85f83e521a903d61cb839d01e9070e00783c9002e020c0e146d992c22362321c71f0c8519462d2844a83870e641cb81c28c870e5c1ce86dc8c2b0e641ce884c8b932494495867911f508e61cd839d047116e624d88ee89b30e641ce92c887d32a6c24d892a859315e43954261859208bc0e3c1c707320e6c1ce8261077a16e42de83cb1d5e3ac42b34261838e0e641f482611d860f3475743e9838e0e6476283cd1d6109861cc839b072e0e7441e82398b7e16ec2b341c787320e5c0e38487107a0e5c2dc85bd1d323a5488e422f85920e641cb8239045e146c41e422f85920e642e4822f07c60f2c26c8f1c845f172411c826104720b241e48017045e491c1f485c587a23c921f4c23907324342143c3e91e3508be11c82c906a2178c2ee85d50732179c11785c50fd2236c6c7904320ba19c421d8a8d15123d8c14383d1079e091477181f91ecd171611c822f06a21712130c3970b6a221c3ea91010c2a4fdc97191111b1e00b404885fd0ce211741d3884704c206e48349463141a06f44de93291225172611c83970b924312318c57f08ad17261cc8397217e0b241e4839707ae18ec78c42398b9208e2227c44f27ed172616484d9879218ea11cc2390b9213641648173073200840078397054604747778fdf07a23f6a2e4c2390b921c9c0878a148b9304242f185dd0baa008400b800f0bce0e5c1ce801d09c615fc532810f142a0b4c0de8a8d0b8f46c49854239890e0e5c2e485c7110e1f5488093f725c644446c7810901221c3c11c45c78b6a146c2e345c9801e05cc00e80b905920f2425784870c6217243218913265226f40b9864b833e19261bc864586aa0a241c6464385920d442ba8615252e221c2da85b30a3a163c32145c9890e0b242ba83990faa1fa444388db0b6a363c1e685c908763d922f9c5f327f5190e48d912f126118c616483c90c6218ee00b800f010518c61648399072e42fc78c83dd21921bd43184639910e16d2318c397211518860d281a70f5114161b785048c370d4c91846198aea3e1c6c743bd8b8216e42de8eb51d6e4472180c65d08390b2616483bd0a5e0c021dec2c9077a041c26c82a3124205cc0108017001e0e5c00e857f0c3229949fd87e911b644443878d308c3314cc16445f186a617b614b90288b8f0e5c1ce914d074a17c2276c70f01b511c61478f78820f171c16484ed08e217b42da851b093a041a2f6c4ed08e20b241cb88870faa44049718d8f012219c49a444ed89da17b444386158faa4404971843b1b1d17b62e382c90aea16d42d9851b0b1e16342c58399073a17bc25285ed0a1e1d0454f8e19126117be1cc83970cbe10722f6ca7f1c32246a238c5c70aea11c42e4c5b30b161852238c2c9072e11c2276c5ef0b8e172416484a5038e127427685ed0aea0e5c238861587320e742da85b30a3616342c78a63256a29da2f6c5750bda24949fd809d0fca1f544338887087e18262a085b289db008400b800f003a13b453245f3813a3e322f8c57f288d17be2a682c9077b0e5c1ce8533077a511a2e4c5c70b9111c6443853308e117b61a8857510fe417433b85411f0d071e2e485bf038d17261cb90c48b8f101c16445c5a52e2482203c533080d114e24d8912845f29a42bf822e880f121c1cb8399083a19642038301090e1de42f185dd0baa008400b800f0bce0e5c00e8a89020e1a845328453263513b62f185dd0baa179c4908e1915111366490806d1429101e1cb84ed09b2101a276c487072e0e6420e86590b1613b42c884870b8a0e64934839b11ea064423e45c5890e124424d810714dd13b62c7858d0b16121c1cc839b150e11ec35f8a7f0936246a203c487072e0e6420e85750b62101c32c810709da147c53144ed891e147c53f4407880e13b228bc35109df1f5488093b325c513b62438397073210741ce81070cb247e43a08a77091e2a7a203c487072e11c4470840689d323d42488990880f0e6c1ce91f928ae4f9a164c2c9080e294c48684e9090e12440838a4a89d3101c52982c90aea0e641ce84e90b66162c2c6858f149e4ad452f44e985920e5c26cc88708e31f54880934527ed))) (q (q (ReplayFast.packedGroup 6 0xb2423e826b04d2099472d911d0ee21a8c67e8ca11f2e2122028c05103fa17742f186d10302367c2f7851b0d5a0e6c1cb89210936115c1318cdf0ce211ae97585b488af126c2c785350e520e5c1cd858708ae024466f867119fa11ac4bd88b5101a22dc18d830f044d14d61cd839708ba16d444290fb20c62644650446b87360e5c66f86710dbd098e1cd839708ba264442440518d5a17bc2f185dd0da206040fe8d9f126223d41b980511242213447387f310d2146c2da92f31b2214b448d40519b3e23d41cc8021002e003c1cd83970b3615e429a852b08fa2434041891b027a09940948e5b223a01446fb41fd8bba178c36881810bde0e641cd846b04c6166c23e826904ca396c00b800f107a0f2404181fd004e22ba41ec535107a211a4efc027048522be2de911c84c7248422982628ddf0dcc83846398c722852131c6ef0bc617743688181049a0e64868826322ee41f2131c26321251bbe49081810dde22bc1cc8397218a43441e790de915f06041cc8397218a43441e88f2503f6424a377c495091229ba235c5e30bba11ac2a686ef0da12026084809102ed1bbe2f185d506ee0d64835944f0d4911ae2ee85e30da206041cd839908fa1dc41328e5b223a15ec51b8d9f033d06062f785c108d617bc4578181079218ec25786ef1ada2484243851b07320e6c1ce85b5110a21248ec8ca102da09da377c5ef07320e5c2c2911d1cfa36147438d80830322bc490846b090e17bc28d8181095e35b440485b50b0a221488e816d13bd060645785e30bba11ac36885ef0d5a127449084870a36178c2ea85b5110a221c87d91011b6a1a846de816b03320d5c88e8ddb03021bba6dec8491bca163c3ca896912aa25bc187905c9b6b4adc6ff4bbb8cee1b7a457c46b0bba178c36885ef0d5a22bc49048b1879218ec02548af8ee2146c2f185d5116222bc404849d0d4237946ec8a14915f0e647588397079222ba458c487177612744588dbc97771dc42f185d50d42378a025c04b1d4d277e1cc839b14be47644c546438ee237fa2f7cdb50bde070c32189df093a253a4efc6430bde070c13089df093a296a4efc0f5124215bc32185ef03861dc42c28bbb150e11ac23786cf093a44744ef890d131603246df4bbb8b0a1dc42f7848701ea24840e186ad08d6127488e8a5f02da461c1b9898a8c8736d42f780f512421ab46fd8bbb0c8637961308a8d090e2124539858f230e16cc187892b2682221a5ddc5dd0bc637ec36883771b6a17bc24386ad12ea37946f88bba8e9f0d343a74dff8b0244726fdc0f51be70bec4904df181ea24845468021002e163c2d9888521f61e3c3978615034205026f2c0f51242121c4ac484990922a926dac5ef02d611ac9b680f5124217bc6da846b146e1ab40e185e30bba1b446de85d50d42121c6f1cd75033237646ed85b31bc3163c2c889ae9bb7221444390fb22022e54831823915493766013833f065a09ec1214dbd946e121c24e8d6d14ae296c52f832d067e009c2c784d5137209ec05a82409b6f2a0c9a189fc9b6b1dcc0b585ef08d64db26d9c35907190fa613083e899fb0e6c1cb8587016a115a2f7c0f512421ab42f185dd05f61b4407a89211b3e0bec0e185ef14be295c6c8898b06e633f26cfc3990736169c070847c99fb163c1cd8397230e22dc2b6856b0ce2296c67e8a4a9b331f840c746dd84f61b724c8c69f19f911762f185d507360e5ca0d845708ba16143514959951a163c8c385b3061e0dcc44388f5126e4d044c848058b06511a229c4531b3116e6402892485f7210435f8d9f070e2a1c2b493c30b52463c13a8021002e0bec0cc8197018616e4130892b07d2230c79689cc8b7325a44ac894b0b7204ac5dd90189b6305447d64453891e114a6d6c56f1ae136ae28f93169b5315b498b4da786a60e326d2c10f1f51367e2d287730b56067c95b936c9b3329bc24889249b2f121c6c94d95928209844fe4d938b4a0e6400b839b003a46cc23d4d919b22249424b8a569b23126c24a890c9b1b16e44b44b1f963e123c996428787320e5c1438f21079e0f7478b428787320e5c85e82872199362e2d788671115361e28f812918cd360e495921f139935ee637888696ef3ecc5bb4a8782da2a1a531c11914c5328665089368d7f0e6400b839b003a169435f848525ce050c0714d778cba020a6bac56d0ad629ca6b8c5af1adf44ec3ff4d6d82d6161c88e4d31872e0e742bf84e299e30dbc9764ca184c226a2546c56f0ad62552544d38f07192a1e3b994028b7716142dd4a698ee64942532c67108b5206e40d82b8924300e44904a63872e0e742c19052918f0e5c1ce88c694a70d940c24a4f86a61c9c81d4a3d86a640ea51bc77102d6162488e4a2da5ca40b221dd0c508763daa50ac95512de178c2ea800f072e007405f86a91276410c33f88d921963dc443484370b69283614b8a0986ea0c0a31cc26114e6178c2ea800f072e007405f86a9139a028c9858f611ee21f5421a863893ef06f416949c9a27616d24b0c94f1496028c4dc48c98186062a451c37120e1071e451911d06561e1ca23816b256e071c29788089147511c0138e2d0a66228c4588a09056639d2458c3991d620e5c457c017001e020c31448a3804e0cb419d82ce91070e6c1ce8edb1dba159a440c4910b651bbe13d91248afb46142d640f58aee) (ReplayFast.packedGroup 6 0x19c4028839909d209aa131c671051609ac0fb826320d10c064dc8a4b0cf6295a131c00f072e007482290e1017e10ec1808f6a8473178c2ea82630d4a08e4028839909d2178c2ea86a504d64382274cbf520d511f6145847c84c70a2c32e847c84730e64028847f01860e6c23d85a70b4a162c131851b01ea2484274853522ce35d411c453581ea067a11cd1fd0b620dcc4438aa5220208e223ec0510df9098e1cb8399083a03d4490865d08a5012e0288399009640ca080c65d0201012e3b8877301ea098c02581c3124211f40c0c487093a26e452d818114bd11f63b882630bc614d2131c4a50942012c0e1877114b626e42f185d50d52292c33f8ed48303163c26a8a568097156c2a9804b0eba0602025c5bb04c61dc42f185d500961284351404b809616ec1cc83971c9e22c421983971c8e0e647268e490bf2009c028861f1c36394401b86d51e81012e2dd847d0186098c243851b0aa61dc407a892107320e6c1cb804b0c6218e422d8ea91d163b1c04883cf0b8918e62f185d50de61a8a318c263093a16ea025c47d04c616ec06184870a36154c3b880f512420e6c1cb867108b6024402584a9240a1722025c63b07360e5c2dd85530ce2116c048847d04c6030c243851b01ea24841cc804b0b8b481448645bb8b760a2c2e245ef882e18ea2e2c2630b7601442f187710baa1aa437c832d066a1bd41c645bb8bc61dc429ac5d50d5209ac76a447d8ab6014475244798ada0d3c1dec7b30f010c0610f89bc84c7014481a41c7867e277a0c0c1c71105041e72d911d065a0cfc013824080a3014449080f58a6203d2028c051077a163c0c086ad04c6041c8b381991aea0c02083c26300a20ef42c781810d5a2a344ac91870b6611e41b8888521f6163c08389fd033209844a0447982da169c3214301982e041e83192c10f29014635683bd08f201440c089130d8224041b8856b020e41c426c8399072e146c1804479892206041de80510d82278c356858f06e21e5447387f30c6e13a40cc86ad077a163c248818100a21b044f183710f2a239c3f988e10faa2554130921f08fa18dc4de835909d20a2423c44d99c8a124424b8a4a88fb24ac2488a72877b014435f818114ee0ef4083909300a21afc0c08a77020e003c00e82891262275405d8491013e3daa203d0c50b8a4342143c63b050d0ef62488930820f041c0c080510dce0ef437684870d7e1ab41f484070b1e461c2d9830f06e60db4443898714621f540cc8909252e252a203c47d080e26ba23ec35308f30de41c644078b220fa45238c1f0b650fa61a98802877b35d48228a8c8623163c3c7410783020fa46ba80510dd6121c35f86ad077a146c36d851f020e101c0c08d7500a21bac24386bf0d5a0c442528a5e8623163c8c385b3061e221444390fb22021e3c3bf872f0621101e0c08d7500a2121c35f86ad154a25bc0cc91131351041e010800f072e0e740b98107023a21248c38a8309ba0db42a684d914850ef61f48487077a0b241308a1e877b06041f48d7500a21bb437586bf0d5a008400783bd023a014437684870d7e1ab40cc8357100616d444290fb080e4c5c4d7845786da461a203ca4720c6261a1decd75090e0ef44ba8639230e0d541b6880312950ef646385330a52121c0cc863b23a60ef21f4c0510dce2062164c9c90ffd098e360805083030604028839b072e0b241318cdf0dd2424a1dec5b3110a43ec426822f1316418c52f422f87320e5c11742c980a22ddc0c080510d7e1ab41cd83971092163c13182c90ade461c2d9830f110e1f540bd80910c610b2613180510d7e21242c781810d5a0e6c1cb896f0ada461c2d9830f110e44043c086710ac9098e2508050845f01ec78c82c91e3906061cd8397090e15940c080510dca1a6433884870b761afc3568399072e08bc55289310ada125c52f841d0d82146c3fe8bd2845f014411788e70fe6098c4d4892b0c6e1b044fe4263845e239c3f988e1220201442b68781069e25ec47d86370d8226ca117c58f00a21ab4831879506e21b044bf4181890e01442dd86710d3206040cc80510d7e1ab44ba896f1276163c2b6834f0d821e044a088cf06e240c20c0c0510dca1a6424385bb0b5608bc02886bf154a27342c7848707320e5c0c08a5b083a146c90c892a8303125c495405180a2098c20381810b0a2a1c6cb41818302248413183e9080e0604490826300a21dcc22b85a90779115e0288d9704c5101e0c0892108a6098a1decd6d1b190b261e78f2884d71efc54d89cd0cf629ca134c39b072e4d82132c9a91b6e24aa131c5ef077a37cc02841fd841e0e142f185d506aa09ec1238db30d41060602885ef0b82364c2de8a8680a31ab42f185dd072e1b440c08d9f03fa0144131826519fa09a4490859b22be15e4164823d1c96396c88e426992d2268c54f83730ade461a132c2630bba178c36881811b3e01444d18a9f0bde146c35683990736099423e859b0e522482131c5e30bba06041cd839904c6099423e80510b3e29fc3688d9f13462a7c1b986ad151e418a132c1fd0302178c2ea839b072e11e422e8cdf146e1a8a131c5dd0bc61b440c08d9f00a2268c54f81fd04c609ac13482651f2d098e67e896907320e6c1cb88cb08fa11542cd869f12422a6c2038d9080a307f42ee85e30da206046cf85d507320e6c028859b0af2)) (q (ReplayFast.packedGroup 6 0x6ac901404d809a07f475882658c7a060c6ce8e750296055c70991391d8907f602681fd1d9607c472e41fd804e38b42fa81831b3a0f7473a8029038747c40ab815111423b146f387f91e8e134c76e404d85b239d40138e2d0306367401483350676390c1828303115a070a018ce75004e38b40c18d9d00520cd419d803105b201340fe8e43060601cc0e1ceb123da20043fc8f4702ae3b7476287570386510c76541fd83c200c2026c33506760c140388306806339d40c18d9d006201c41304031801e013400a8e750eee158c1a0855b0aa6390c0fe8edf04ca3ac40398031057a384c76286570ed2184416f8ecb25fe3a62132ce430c5607f476f8e75004e38b40c18d9d00521dd43b981571d8a1d6476e8f470fee224c7bf8e271c2601ac2818dc10eaa094c3198ed883fb390c0268e75004e38b40c18d9d00520b848e28801100e1fe44278f471dba09940398eb103fa486a132ce7503063674130c14b1c2507f66ce82ff0c52133c7624183830639720e1c0271c5a0acc1588edd09a6379a0c1c1c303f63b2c0fe81831d8a0f949298e98830707f40fd8ecb03de390c0e18e75004e38b419a833b246a379c8d087f71126060c70991a7001600fc74c83cf1d6248fc2808305028107f60fd8ecb03de390c0e18e75004e38b403480651d62384c1e783d9058a3a6476288010ff246842688de68387070c0fe81fb1d9507f60138e2d0bea39d40fe8de7117e46820fece75007648d48d380691c26411c75841c383de390a0c0c75b1dbd041e25b852509b503d60c284dd09be01143088449076d014619b83290599012e007860f2559008600591fe803b0a5c44c4017893616d2007c0510042003c00b80c11261005e07a89210042005c489856b001e13640e18925009601442c785b3110a43ec81e93c91201005e010800f033223bc0b6826112561dc42c293ce801f0084025800f002e23bc1308fb31255005e007802111ea070c492804b01ea24841cd839702d6161c05a8cfd14d2116c24389310d3e0dcc495856d259e1424480400f830203d44908021122615ac0e1845311ea012c00b800f003a02e408380e303fa4b3c498410781ea248401089130ad6070c2298925009601441cc839b22ae121448085a506de1424498402181ea248417d826501ea11f40258051004209ec8ab819f0b0e02d467e846d020d0086132847d038601442f185dd0baa0e640108017001e0e6c2f38791090a3c0c23f859f090e127409e808308ba268c2dc8a7f14ae04a403d8ee488bb03d4490845d135e280c28288411549117607a892108ba25fc4f3847986e64bcc28f87ea88bb03d44908de100960e6c1cb8479200202d4532426581ea11f40cf847d030303d449081c308a613946f080510bc617742ea83990736179c0c08791108211fc1118d75095e16cc442888721fe43ec880826509d2298c22e44e986961dfc3878533100911760e180f51242117450c44e581ea37ca23ec0f512420bec23e44d9838603d449080510732121c936845288fb070c23e84d9033225a226cc1c304c2210454d447d89b20664420847c89b3012c02893c888fb03d4490849b24ca21241348d9488f303d44908de1093611e449b89af0ade09a223cc0f512420dbc064818f21fe221424d85b3278a15bc4ba445d93b6289c21dc58f207909ae24d826986e21422131cf9909ca42620e6c37704f644aa0e1c0170bba012c1aa8289100606048ad8051001e196c37e89e90405060663b804a8207163c44040bf8516200a05dc7d70b5d012e420804b017e121c07a89210176040c130893b12d213542c782fb12e9040e395805107320e6c4b789cd0ade070c461858b235102ee07a89210d7e012ca0d80bf090e21242c781c3127625bc2b685b3110e440408190430ce209a44aa404b830221040b5804b0b064474007801d017606647be80f5017e098c05f800f0baa073400b84a50106101a131c9211aea162c243826b0b4a167c2d98885110e43fc8808b9504c61e041a5834f136d098e5528a83045f0dcc9794181908210ec0b5804b0b0644742f185d507360e5c351845b02fe34c446380bf0bde146c07a89210b1616943ae8181045e098a21dc4a1017d101e145903e87a315b493842638b92098a1cec07b01e50c067d38886850f19643b3423986e2473a0e1c56f04c2484c6c141038faa44040e18d8312dd04067fb807e817f02fc08182390a66040211cc05107322fd41cb80bf0496178c2ea8238820702fc2f185d507360e5c081845d19be08e642086a283871e046c7834f1275040e08180bf00a20e640078397003a02dc4214103817e012c6b6858b07360e5c66f86710206070c28d87a701ea248413184970c7608e2131c8fb08f224aa11cc399072e101a081c0f512421afc05f87a700960e6c1cb89b914be296c2c7856d069e09844a78cdf1ada19c43c088d910d215b41cc839d0b62146c08186150a16455205fc0f5124208e426c8263017e0c0414381fb21210a1e1cb8263017e430c1cc90cf04723c8c1e88286817f08e418085e30baa1aa48b380bf03860d6402883990eba2fd43c340bf801e007405f89611ed50c062f185d5060211f4352430184c608e41cc8397219e430c86e83cf050f292c4dc800f003a02ec8f2890c84c708e4028867104c61bdc143830084c719c402882630df6) (q (ReplayFast.packedGroup 6 0x604443857f24fa4b2c24389bf0b1a16ca3a5c65b177d1cae29a835709ba161c7ac81a9043e41022c3c00d003602da29ac1ad035e0fda26ed09718fe17942eb86a3001a00546bb8bbe87ef396c1a142dd938e410c53542678faa44042c34181a2021f541a5826728c102be0d5800d002a06a46b28bbe80fb007c006819d023a066c16e81ab002a06bc03e813d07ee02bc499899303021374504898289bb04ac6d2418187161bac0c08982815f007c00a819b00fa04f4298819d0a6a1ca405784dc8a6b249c48b88eb0aea4bb41b9836b125a172448244dd833a066c03e85350a6215dc394859b25f613742e14535864a0dd43a544dd803e005409e81ab035a006c29a92a109b902be1c583890dd6060405789470e56449c0878dde8e970d9c0c08947147e28cc39ec57525d9137600680150106006c1aa86eb016e3c143958127061a1372395ca330a4228a229ac5e50bbe175c2f485351cb6501c89347298a6215dc2f146eb835606bc50444dd9f56054c77943f7803e005403e813d0a6215dc4c08a0f0252178c481800d002a1bac503407d8a6215dc2cc84b700fa170c1fb84dc8e3b00a413b471b8052389203ec52b0b32005400f902b00fa14ea1fbc5d7001a4afc1fb8f5125c20eda276c10f09d91c66965842900521bd69b1817f23311bce39a84708ddb14c497d46eb8106148447445578b364b5a256c65f0ec90d8e2bb92d485bf1664295926285bb14c48b3801f001a047497d857b0bae003438f84df05ba13842ab83b7095a170a16ec5e50bae20ac40c83630d490ac638f9440830317641588181003e02bc0d68015035e39d41a1837902760b744c042b1830202bc15882df0aa739d489342df802a007c1bc813b12660b76093838920090ac6087801f001a176408e8fd50303007c2ec80af002a0ac409d814106f2449c16e830d0aa61dc43b9801f001a04740d58a231436055429494411c721c3c170819b0302284216ec01f001a04746f342b1803e00342ec811d015e06ac0d681af05620b741a1830d06f2260409383891f510b766e582df1b890ac605782b105ba0b8416f85df0bd205541bc901b224e14a43b987551c190b760d581ad035e051c6f6837906850ac60a385d9015e06ac0d681af03520b746f68fed06860ac41b389811286055480185310dd615bc50842dd861a0b742ec8981128605544208a1b0aea406c375c5290a62283c6c38a10815f06ac0068015003e05b40b585d9023a02bc09d86eb0dda26040938def1bd6370c170815102aa382c6b98dfd247e4a3c3ad85331bea37e470083d5140d1bb600f801502da02bc09d8e73035606a437682b11bd20b7c70a46ed9b920b7c6e146eb803e00540b680af027600340b585d9023a260c4a38a05021e374c6e1814f0252377496c8a32815f0ccc0b681ab002a007c0d780ae8bb306bc0d493ec853f26d40878938815f0c0c2ec830480970df4107827302d60d841a1829d053e012c05480af00451ba604f809d16d51b9e4288add15c619dc57243978ada2f02136c273072e09b236dc0270eee1dd40ff8bbf03be070a365c2732696035205cc011000e02e2364c59f077e4b1235fc2a927ed1aee2c8856f0a4635c2354c51d0d3f125c2da4687a72e11fc08f86ad2729190e3eb80f080330664602819d1a462c4c3218c5d0032328c1ab87ca8c3f147c2d840198b220dbc02f80c92346082468a87f121fe205c442825b00321ab424384971a1610a49f38d1d0c3e147c8fe4643833230140ce8d230b222c4c1ab94511946468c87f88850032121c24884971a2a342c31ec0b503b5000e001879a8c771ab422240198c3e16ca009c0190026044231cc51f25f918c62c891a28c53026c459921e8c3f15b44208d288c3b0efc8aa404b841e09b4892804b04811856214931c8bf3167422545438faa44042a145ef89be4ac426d43fb87f61d922f5c4b723f1179e33880fe8bc7128c92745dd8faa44049fb911b0efd175636486c3038502262d29192801f0224020800e800718cc89f8665000517263a193068b8b199431a81c288d311a4187914a8b77196c37e45618b2e15822dcc7df119e161e9718d8f012219c4970456186e643fc87d92b90f2a030c35693008a77166441f400f801e3e0229ac00f1969044600781108a17003c3cb4501801e415a274c00f0e951396007871889b3003c8eb447d801e1b2a236c00f0d751176007879888a7003c79a43dd801e4ffa06fc00f01bd037600780dc81ab003c06a433d801e0cf21dec00f22290e6e00788cc8733003c9844397801e4ab21a0c00f0d0d0ca6007873c85ff003c93b42fb801e48ea162c00f24dd0af6007871c856f003c8a842b5801e480a132c00f238d0986007871a83fb003c29d4003801e000a0e1c00f0bd5008e007802283070d4c54441818ada163c68985b1061e346a07fc56d0b1e0ef2026c0ff24cd00c601380311c3e38a415a8dc6806346d415982b71bad00a673a81831b3a0604765803100523ac445682608053009c71685f500520f740e14031804e38b40c08ecb0bea01340188e750306367476f861d03fa099475883dd23e2052c0a8889f1c26379c8d580ff25024aba0fec181004e060c10041819cea060c6ce818102ae3b120c0c181001e39d40138e2d030636740148777067615843ae8edd1e8e1fdc44992331c86) (ReplayFast.packedGroup 6 0x1862343c3bf0d0d1d6635588770fea08ba36dc19d12ad1aae1ca8391025213ca2fdc353237917a60368b388bcb02743cc91a28bbf139489d87be820715c408145d79f7e234c238400d80a6160c0b583bf00191756029859f0b0605ac29484b70a1e47e4006c3c5005238942178431001917161c983951069156e24f915c8aab0d448a540db8afe036c888810911b24f6494f44218cb212a4210455380de43ca285c57b0f1509e613c8ef08a030dd413f91e3222e077419b872f19d209ba274c699074113962b5810289b315cc461400386f60d642c28002890b127c355447d8b36127c93541318936485a006c00d026111b600685fa800700340014463801a2012007c00d001d117600685c488a700342ea404b801a012a1fbc00d0fb10ef6006850a809f003402743b5801a14021cdc00d09d10e6600684e48713003426c4385801a11f21a0c00d08d90cfe006845c8653003422942ff801a0cfa06fc00d01bd037600680dc81ab003406a42fb801a0ef216dc00d07350b160068398857b00341a042b7801a0ca215ac00d05fd0a7e00682fa850300341624261801a0af2127c00d056d087600682b483fb003413041c3801a07f20d6c00d0385008e0068022815f05240aa9004801b003405741ab86e244320d4c09123e904d62cc852b2605003613f800c803f163c13e400d850a003200dc52525f5003609a85e50bbe175c0d585e9003e1e441c4838b053e0b6c49388f711e223fc3b5834f02ca0dbc00681ad0502449c4968e43049e094c48283f7272900363b588f7001a06a400d816b1c5639cc05b88eb1b721d6410e890285b70e2c1c48135001a006c16d8385224e05ac05b893d1b710e164d889f90bca175c14586a3276e27ca16dc01f0bd2175c2f285df0f220e241c5829f026a03244d2897720da1d6c16d81ad224e156c014849d24860a2c36842db92ee003400d816b016e24cc04d8db8853f36fc6e09126803f007c0b6800d00360e241c581990336449c05b895d123a0a7c4e1401f803e05b409a800d0036249c4e583890716066489380b712d60a7e04d8dba803f007c14f819911d50a7e00f816d071606640d689711272163c13e828b12c9007e16d816d001a006c0b980b7003e0e241c58759224e04746dd829f1bcd0b6e0b9816d001a007c1c4838b0eb2449c08e8903021e379a140c3890716154a13ec49b09a909ce08f82da84db0e143ce41df896e1494289413587121dc41ac91270aaa4a62098c50b0269014e25b85290b3e0f0c02940158d820a0432d86f90cb60a0409885290e7600543b487450c160cf41bb826c802b0a0432d80150d8212dc294859f10a21bf436d84a708c6396c2b38583033d04d62c182b7288104c632d85290ecd0056360852907064af40708ff304fa04d4098865b050200549c382732446008c0ef82170a161d7c28585290b3e22b439d848503860ed49ac4883a67619c48a542fd840600f40ff42f785fa0bdc1a148818b9e0eda2fdc5810e3e206434786830f0e1d7c193864d0bf6070a25cc4b904ed214632b945e909f1d8c0dd8768909b12dc92f48498b824342423c36520911d963b287fe8e173f440a28f0e89bb15fc26e4035806a0e9a197c32f0e15210e1868b868f3f030c770453b8dca1e7a158c5810561004e292853a8017002c009483f86ea45e2083c577020d0136020804c8d37161434d433d86620cf241ec019172d071e19681c6843b087c10e417d869a05f2127c253049d07460d181d086330da418c44e586fa1392415c34f26310f761a7938287030dd446a42bf86d60afa19fc38107b90cf619f833c900f0ea494e480586b20dec001461d896e149c30e40038006463a13ac37b04e906be8cd8238835b06b40d7877306f60d0a3fec7711f211fde14782a68fd7163c800405f8b22017a3dfc349252d1ece33d8efe8f3b16743ce429f81360a7a3ccc0c90fc11afe08786be8e231c4c38885cc8f2f15b46c347658faa221c31c45d98e1e17623adc9e1131a03244874759835e06a416783a505991d5e39791f88e9714c42ab45eb8e8217aa395c59123291bae2b685b08bb3042498943258b1e1e52131c09b02e908e601492ca83031624529413b869e21fa00ac01503020c942ec407d869e19e424a914a802b06041bb837506f60de41b38841002a272c5508a1b134a28fc37589f8802b01f40c0837706ea0dec1b3876b047205942c880151446274452289ff0696082414787a90fda465200ac23903020ddc13189d906ea0ddc4ee8379002a007c09d812705bb0c34808426384720b7483186ad03020ddc1bc81ab002a006c071826285bb08e447387f30c6e06041ba90fd120908e603e856d0ed621040c0837706ea0dec1bc836712ee26044d5898312fa0d3c2c7828f041208e416e88cf20861e044c686710e561e544708e5904091cae35693f285bb3964416423992fa26ac4bb85e50bbe175c35186d1133e08e435986791d9908e6147834f0ed60d9c19a83330412081411c882d11c2233c7da82dd259629ea03ec07d03020ddc1ba837b06f20d9c4e18a95132e28e44f58a110dd70a3c0b2876d0b0f08143f693b48a6b14bc2f144dd89524d521fbc11f0dd5060672e8181035a06bc1ac83f68303137433885350e56272c3a589c70cee26ec4e58357127215d41a989b5065606a42c3807d1386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c3e385b1063a0594442888b20e2344c49a90fb10b21ab4397895b129a15a449f903d12ce1e44252926d1d3612444a9456992ae059449a85a3071e0e443c880e11336143c73b840b08fd0c262c8830889e325cc136827512ad0fee076856d0ae2299a184c16507260e543b5856d106a221c375426d8d5616342b4811f025204ac184893512920dfc420896d0ed615b49e1897304da1cbc3de83fb06962512136c58d072a0e44278826d0f6a0c7483a43fb8ada16c42b6876b071e0e541c88393110a221c445885d220221643bf870f07f625344ad88ec87f70e3c1c885331d3e0fec74043098d560c242b445e790de09da18ac38f072a0e4c74b8e930f8d0c260958129023e16341c7839306ae066436789850b060c240c285e7131e15ac24883150b62027c443885512f221941278211087a19c414282468bcf160c1ab8309030a0e3c1c885e70b6a222c42a8859049e256c216933f1311179e2438497100e2622184c58d01220c544c780b5015602c44bc8309090e21dc24d8497134e26844c4834f281a10a49b585e713590c261ba8395072216d4442886d09e21cbc1838309053a07840114855872a0e44442886d09e21cbc8a34315871e0e4c2b58491062915a635588550ad20e441ca858d09e61ed444485b10ada13e41c883950b1a13cc3da88890b6a16c42b5819910ef263c3d388f309362682439c5a908c521be25d80dc90ab0e441ca858d09e61ed444488550b61118e2c0846290ab15b4482469b8b52000a2b4c391072a163427988770fea21cc42c8165031a4cd4a0c831f117e15a42b5856d0d3625cc4a9896d0f171694001469b831a0dbca0c818b0d362104551469b81860e3c1c8869b12b61d644fd8a7114b216948a447598b4a118a34dc3571222241c494869b05fd1aae076895f0eb22a5c07686ab03322662355c0ed0b2a1aac43b87f5123e4d0c0a189ec8eb303b42c981990eb2266236dca5514921e9c52c46cf833223ca27cc199134d0c566c5843e84cf00e448f40ed8db60c543948395072206740768a8514ba066c4d6892f0b2a04a429084f310e621dc42c87f507e6062c9a1848d0932030c5008a75153a166c9dd40ed83860c54394819b01da26544c488b1134e23cc2908575281a268424c85f307e6263c133885484db0e541c888d281db17e439781c3062a1ca41ca80ed150223d4094918d06de050c4fd40ed888a0c54394826d149a255c48c857500f650343678a7d13ca1264064805d0be6230c0768a3514c2270404882ff0d3a4b82136c5f90e5e16543b58165072a0e441c9812909f221bc43b88350fea15d413646db8f1622c41b986db0f16228418a8729025206343f787b50d56067447846db8f160c5436d48a1862a164c2cb895710d706644ca478b908214c40b9819b10d64bec3c5486b82c621ac45092fb131d22863b68315072a0e4c2cb8373106a1fb497d88ac90d7058c3b68395072621ac2c988350a961fb43f4822f134e4fec479486b8eda0c543948a4d132a21ac48c489f871e0e4c04e8573087d0c56292831480bb0da4093805c90d712342cb857311410c560ce88d50b3222e44578901062a259c25382de862b066c1ca839302c615cc18a876b0ef217cc47f88f3125e165c1b9885d100a129c3ef88fb21b50c562b9816303360e541c98315125e24a449188f30eda41cc7fc85970ce223a447c43158ae6066c1c783950726027421f886b10ce1fa494b8315113e269c2cb8aa2913f066c0e1889e915f066c45c88d5119a058c2b98619118e10cc1c78395072624a445788f320e61db42cb86711f1d231e0cd8395072615cc1c7809d087e219c43587e9252e0c543df8275118e165c42089a6918f231c55148cd9172235445888cd12062416420896c920705941c7839507261dac2b8843d10c621742cb827512e522e624382de91430e3c1ca839302c60274450489f8af641cc2e1867111721db4481889f094e259a481c597094e268245cc38f072625cc54e85731ff210f445c89d292031ca44808903281a248a481c48d281a2952480c1c308661e2ca0688ff9532248c4b385f3871e0e4c2f948d58b321ca40cd819d25f6235208dd3f70aea046a46aca4912a6263c488807b11aa09d425b884114ea29c43c5876d0b2e0dcc98888050fbe23ee0a493f6919b19c433b907312d922be394891111da22bc466861912511e2e3c5896d0ae629c245fc395072222fa2ecd1010faa4fdc2ec911091ef23dc96541df8b32077a47bc16f02e20e3c1c88ea11d060f141d980228b7315842dc48f59502148452c48f192ae14844a648efa31613ca475c7490ba923561c7839111a91216944848480bb032402e80f091d3028c7a648d59e4e431c95190d28e9715dc3a548d38b8a3dca1f9c38f072201ec1f948cd8916124c4854619871e0e4c30c48c786be28920ecc6710ded036e1d480db0e1e4ccc9ac867103b2466245fc5c510de13ca45bc70f0f0219c499948b58faa4fea44fc163113d22c60cd819d126922be0e1892e915b4bcc53048a19e9610fa44fc395072615cc04e8f4c8deb255c37a8a60900b05941ca83930a961fd40c646878d0e030c0c78ff10fe61cbc47393f909460efc3ecd24927cd09b647691a3127e1b3c136479d8e8247e23ccd10b12a51e461df89568f1715d42b889528eb719dc6c746198cee) (ReplayFast.packedGroup 6 0x16cc243885b11b221048bd84391b1e29c4278d297125110e607282670ade16441c9839502c6152c3f4817b0b8a221c2d9843909e20dac5178a3d0ffe282a278c0e504ce15bc2c88393072a058c2a587e902f2052440244bd9082099c2c8828701ca15bc0b1839507262a8c3b583510236152c42d85c50d5604243f488d9110e146c0bd91110f0216cc04893b30e1e19c4243903714e90c7628d831c850f099c072856f072a0e4c3b681630b1e1f1c29184bd0fd23efc91c88870c72146c143837306da13e427845118e92496227cc0e504ce15bc25e87e9061e05ec04881790212163c1ca83932472221c2d984870eda058c3e3851b10b62364420946909f2293c50e93b3141513e607282670ade12f43f4830f02f60db42c78395072648e444385b302c61db442d88d914824ecc51744f1949a26244268a2a850f099c072856f072a0e4c3b681630b1e1f1c2919239110e16cc42d88d911c21e5414384f114aa210436b8d8f14b113c614384f1072a0e4c13380e5247223842c787950ade1db40b184bd0fd23efc44386390b66216c46c84f90dae363c28888411501144607282670ade058c1ca83932472221c3b6858f0f8e16cc243851b11c202c227cca7d142e29b4271c72722dd0a1e27883950726099c072923911c2163c3c9872f0ade1db40b187c70a46146c42d88d90da6138c3879111050e1b6a278c3950726099c072923911c2163c3c9872f0ade1db40b187c70a46216c46c84f109c61c3c88884f91082296227cc3950726099c072923911c2163c3c9872f0ade1db40b187c70a360a1a278c2670b1e03942b78395072648e444385b3261e1db40b187c70a4618e4243851b11c229f40588a5489c7099c072856f072a0e4c3b681630b1e1f1c28d876289bf099c2c6858f150912f607282670ade058c1ca83930eda163c2a5408986f60224428833e88db0ef43b0865328f206b2224c46d0d1e1a0c21fc7450e7606b220fc4b70979046e0728163072a0e4c08d440da8660ed21fdc429267d0fce1d883b308a6179c194861526a1099e0768266853f0efc214849d27c1039607680e504cd065e2d1829f032d058624e936a801f12dc364842926c6003c8cc40e582c2039428d85230a3e25344ab84b707e61e744b943f387e6058447643f382c2163c072851f12ae12dc291894d0a360fcc49a85a324be25241b6879123f240ac397811f0f26238c473882710d211c427289450e4e1e621f9c16101ca147c4ab85232336253218ec55925e902c61df87950f261ab439787d8815702ac058802285631814301884682c3058407282b122ce2a8c184c51b0a46147c52c85eb15010ac60b080e5108213e4158851f15010ac628d800d896e1754006917f22a909b61c383288473147c4ca416182c2039428d82390a46147c0cc89ad131217ac4ca40e9893603a448c42398b221dac2b681650b8a1fb41c9839510ba22142d9826d0c62126c28f823914022a7400a8a8484db24bc28f8275123108e6a06814313e905860cc80e50a3e03940b0858f0ada1dac28d838f072a0e441c9899502ca0dcc42e883510a6221447087ed0b661e5495c84870d5a030c2ae891912b6040c5268a6108521bd20b0c0e50a36148c2c7856d0ed60e541c981610b66221442e8165096e08e42c7856d0b66221487d8393072a1dac42e831d0eae1e4a11cc199131106be190841d07560d020b0c16b01d212dc243859f02c208e4248890b124600342ea86592336005420f8511083a1d240d788f28473167c25b8a6d1492005432c83bf23f2466c20f8511083a1d244c781af807e226c82d829e82c312dc0b5871881d30e3c1c8848f0936244448592cb07520efc73d40e584da13c418480e501d205842b6858f0eda0e541c986ab0f8e0c74689872f0ada16c44458859071e0e44367819912b607544c441618eda15b43a040e984da03a4540916709e103a642084f1061203940b58199134e03a40d78a7081d30c240b280e50b1e1db41ca83930ad6217444285af092224a2072c30909e209b40768a7901da039494d8a13061a23ac51d40e581ca03b40cc899906e6165c3b6816b0b0603a451d8127100a0ac4548816107f503a607680e5123e06644cc859702ca1db407485c50fda18dc2e589ec81d303b42c1891f096e05ac074922f09c6294411c84b701da0fec5338a91091a1dc41f9859f1c4a10bc42981fd21fe1d4c1e19419023e1462074c0ed0b060d5c0c284b702d6011407484df0c2205841fd83b715221dc4712842f23f21d4c0fe4161a6de08e2074c58302d603b429384cf03022a441fd84490e3503960768199133205ac084840d123e05943b685970b8a1fb495c8393072a21743ed816110c603b41c7880701ca03a421f8a66881b03b408481991332165c08c8a13081a28ec2c1816b100e0fec54887710b3e3894218824f02720f1481584d31ff5201e2948e65259506060c085891f4a211a3acd2cb122115a62c48758861313c413680ed22ce0c24375856904ea29e22b4c76b0ada15a43a0c6ab10d51bae13a8a808ad31d042ea430989e2459c551856901da0c2454b46ab872a0e4c0b285910f8d15a60cc89ac89e309b44ab80ed12be0e3c1c884f10ad615b44a9896d0ee223b447b8527129a125c4ad85b510ae2222278c8ed01da257c278858f0eda09b41c783950722)) (q (ReplayFast.packedGroup 6 0x33659780a50b1e3cb459a40cb8706453a052c0571596046c052805703322b2a052c057159603340528b3301961a2c59a40cb819a02945998fb3164a03ec598930f110a43ec81e8c7715e1029602b8acb014a2cd455a835101962c9443f92e71661032e80b8ab501f62cc40658487092a2c6c0e5c4290396221c0edc5b10a36036a0e5c7d522024b8c3708d8e819703341428ab5202e16cc44387d525c602442aa8671019a0d5402b8acb014a2cd406092e90c6616a43b9816d0a7e091c10980cb160210a40e5857f07ed02962d580cd156a0d440528b2510fe192c59840a581f62cc40528af118ee0332052cab50876238487d91010852363c33880a481f7033402b86491595033656f8317156a171c59280cd166219e426a92db090e125404881db1635033602b8acb019a4b9c59a40cd956a171c5928429019a2cc433c84d525b6121c24a80910629033602b8acb0b4e2ad42e38b250ed60d340b1825909424e4487d881315e20dc41048795105a1ab492180c3019903de2a986f6819b0dc43c9805715960de4146872f04120dc412a81cf05ca0c1458740cb956a405c3ff87d5110e16cc2d884870a36036c883405780ae3cb406640a58ada1f7c44292e30b660244243917a80af0814066856900ae2bc40a180cc80af03dc5988adf166608140b98915033a2cbc2c880e504120dbc1a7876b02ca21fc03f88cf11ae43fc416880f031e06341ee888d00ae032c07d802f0f8a0292102c205156a2b7c06681c3165e1644a068b3106121e2c5924205956a2b7c5998575040a2c0407b82e91661081655a834d019a03dc598883b119e235c46c880f21ee4fdc084820502862bc2102c3530ed605941b7820907ba20b40d8828d059903dea0680cd862e0e6c5788b3504ce2cc483288e70fe64ae406580cd11c244043ea86b3272a081410d8373122a03dc55a82e716020d2c82e8583164a02d40ce8b2f0ada461ca37878085cf2454102821b04ce2cc459a839b15e21acc9ca906511c21f5488088e70fe64ae406680cb01ee2ad408f88e5102e0dcc9988b2520ba0c4c12b81cf141a10e207bc0e506a215d49fb817b20ba03dc01687a084cf08141aa828910060e42102c39b15e22b7c1048b3506e605941338b3120ca1acc47088e5272a205c08f8257039e10e45788b3515be1db41ba8a0d16020814146830284cf099c145839084cf099c5998359017d099e56f839b15e22cd41738b310cf2419447091011b1e01fc1338ab485cf2b7c1cd8af1166a0dcc3b6816505ce2c0426f8b0f051e161a26fcadf09be2ad427cc37509e30d5ca1242e7966a0e6c5788adf09be2ad40ce8b2f0ada0d3c104859709e22c3c1738885119e16c4938851b0e1e213c3b4865916350b9e1b9876d02ca43fc87d82e7105913c614583e889bf0d3c1cd8af104122cd41b9876d02ca171c592825921fe43ec41682e7051a2c3c1ba889884b31f7c46792e304b2363a25ec353052e40a411c4439824e2c3a1d2c6950f090e6e59a827f0b960e421cac11326c50e4e1ab92308723061c587831f827e50e218bc84116650c568cc8b1a861335ec987428784f64c52133c19d165d08e63f688e1260a50aca0c411b83362cba074c28910050396143826701ca210418480e90a36046c28f8523150a297425b823914ea45bc1d293628473046c143884106120c5c497411b81d20c7c133811b04ea08e208dc0e90a360394420830906a21dac133856f02c60e541c9839b0722152c42d85c502361fa446c888702124b8c88887810b6602443878671090e40dc18a439181d2146c420830904ce03942c6852304ea29840768a4c81d3099c072856f072a0e4c42083090ed6058c3e3831f050e03a44d684df02da24bc18b8a75259600a41c7c52701db127406d40e990820c2407480e502e603b40cf40e984ce03942b7839507261dac0b187c70b1a0d441c78391073610e4973827514c229f42bf80e90b6a221c44587d522022164971878112b60244338933d149910e613380e50ade0e541c9876b02c61f1c1cd87730b1a05b43ac891881d3099c0b6858d092a03a21cdc26701ca0c5c9738923091e186218bc0e504ce15bc24885f2862b099c9738911093629b2184c28704ce2a8c184828715461dcc18f89a702da099c07283150b1a2a0449492e71532126c2da888710ca227c9658a70862b0394133856f0b62221c3ea83950726058c3e38317111621641c7839112524a5c4ad8a7114b20ea418a431f81ca099c2b78591108212f41cd86ab0b621dac18f8885110e319c87f87d5023e04a47df919515022874520875124b10e6e1cd876b0872210427c44398a3e099a1cdc4bd1082099c2c880e50ade058c1ca83930a96216c3fa88d909e210e438791110a324cd452087430e461c5c1cd4519908203940b18393072a099c2b7859110b6236427884390e1e444427cc6eb097913c6072816304ce16442b785c5110e12f44208109023618e4375443981ca099c2b7859107260e540b1854b0fea210421c834906a2287451e9195148110e628d84e101ca058c1c9839504ce15bc2c8885b11b2210421c86711b1e13c453883a924b6296425b851d150113c6072816307260e54133856f0b22216c46c86711b1e152c3f4884109e110e607282670ade16441c9839502c6152c3f4817b0122146c85b85c5110e) (ReplayFast.packedGroup 6 0x15c2b681a9047e06640ed423f862e126c63c41db85c6163c5dc93231ac106a60cc805703961dac11f858f059a121c24884970352058c1a881db26524ddc95d809b24321f7c3f2870f0bee19c433a851b101e0ab4659933319550ab607290fb06e2082441687950f2608840d387030d6e0ab49a741db98760dc40ed41a98b1e15b45ba8b6317522e7c1b8834f041210a432c81d90b62146c9b59199060619c40d442cd8b1e015c2b685b3110e1f5416693290ffe312a166c56d0b1e16cc443910100ae2dd45b1906d06e20d3c5d491870f02128421486ad0b4e19c42a4423f99862ee463e8351041218a4338867f0cc635320e5c56d06f20b34243849b0922125c11f83151ac2352469b858f0332072c5da423f859a126c11f8d6118f2163c0cc82e2847f0b3424b8491090e066411f8cc316ea30ec655858f26ee196490c870f0a361da211fc319070631f46a68d3b257610a411f43838b1e0dc40ed932926ee48643ef870f0a3643ec7c4876283b7163c1a8856d18da319432c81d903b50c662b68bb9173e2d8c2c783710cb20d3c0ec93c70b610766442888721f644043ca87810d5a0762166c19906f20b3418c831501da221c1c0c7d522024b8c9fb91111b1e0c7e04881090e1e19c416a40ed8ada16cc2da858f0a36148c6b08d3b1c3203b46a6431986a615b4a12831705c64c8c2c78d60862f31f461d826918f10b361a9856d06f22dd45dc83710a1250945da417d82fa050c02f817d033233049e18d1f06d216a4225872f00ae50346af849b176e15bc1668cf50bae047c42f80c311863cb463d42cda7864ec4a0683791e5a2edc6af80571982126c63d8209069a39c43a780a50c52030c6a58657038a4e94392867110be0804993840082fb015c02f8d6302fa357c18b8cc10332357c24d8d630b1e0b345db827b0ade16cc44387d50ffe4c5467a431789360dc4284856f063105f602b805f02fa0c5c18cc199176d0c5e18b8d630b1e15bc30d8cf524261ffa18bc4912722352a0becd6300be33041b8858f0eda015c0cc8bb7062e33d42ef87ff1a961f7c0be90fb05121e5435693f4862f33041b8876d06f205f418ac2891b4d05f60cc8bb70ade058c660805718f6082490f834d01361f7c3f2882d101e0a3411081b1062a33d4087817d05163d4a18ac35327d90c0e45b877e85cb03941a783730ada16cc8c38885110e43ec880930524e21e0438086230bee19d444a42e384fa2ed490b93772576171c90c8487092e1c3c3388d490a364ccc69b42cd976e357c0988c7a84cf2374443405fa37e017c0cf805704ce0b3417182e5028616442b68d61093609f42d98c7d110a43fc8ca8d2104f6083c24d85911de24c540618cf708d20d2c33b88831a990b960a18c2485c7050c6b142cd84ce017c0cf805705c60b341728897050a015c18185910a0a09f461d430380ae32fc63c82e98c6203241b782090fe2205c2db825a85cb330c2828d60859b309444b82851842126c2b682cd17a2162c1a78679231e1ab488142e3984633046b1863101920dbc1bd87f1102e3cb463d820926e2096a133c19f0726017c0cf826705c60a2c17485910ada015c31890ff110a16cc1728491281a300c6a642e586ae0b94174d40d19850b9602b8631100604fc06481650ed6505463e8d21069e0824093831920090b8ea068c2484cf017ca068d6280bf015c01c805f033e015c171826704f6083c1bb82e505d234f4442831485d3083c13d858f18420c5424d888722020ba41a5931517e50ba682e888318290b961078c231abe34f424d888509ca16d46a58523016a10a499f8d3884cf099c2b682e5050a0c5444290ff06060c541ba82e8862b15b42c781030b66121c24d84971a9218f469b42e98b1e221444390ff1132440431b8337052e32fc648849b0696220c82e8cb285cb2f8c1358c2085c7017c17183770c890b8e02f819f00ae0b8c174856d0512163c172830321fe1fcc44288e7020616cc8318487092e1ab437d86fd0d32196469743038c6e4ed464f42e9833e017c171856d0512163c02b8be306e2300c60a84e509222214443918721f6440435687930e5e0b9e32d86f90ec219c438791ac85cb0a241c042e380ae308c660863721fe22142728c031a95017e02b803900ae017c171827f00ae163c02f82e5059a15b417182e700ae163c13e85cb063e3472173c58f18f2126c2d9888521fe4ed41528c5885cb015c1718c230b96308c09f94391a3d0b8e2c782670ada0b341b982e304fa0d3c65f906d0c6e03246a487ed21fe47f42149101110a148c3c085b31a6e19c4243936a85c730ec9ef8c78859b2f4413e8c2084cf308c66093df1abd017e145819f21120e4c1ab805e84b30dcc0b2876d0c6e03241048ff10e5e14f202fc05710060e3409f836700be15b412c9007029e049c95291fc84b32f8c6009007029e0b8c968405f80ae308c63d8cc10c6e032402f82090fe2352c40b84a10cb6504412d423f8ce21372102d259234a20fa08dc727204e0e3207dd47f0f0502962d280a4819b08fc8ca40a58f361ce419f4057814a015c56580cd03362cbc2c78b350b16118a066c0571596066c02b8acb019a066455a40cd96660d440528b2f0b1e2cd4a068b310ee614dc2c58057159605b40668adf0b8e19e459292db012215fc25c80c10d5a114c8818487226d))) (q (q (ReplayFast.packedGroup 6 0x1b42035d1d500d60f1428a4661848e183c12045638ac64f9c01446558ada15ac65c461797d62fa45ed8be70c2e2f82327c49b092232da106c28f021e0832208c4b70a521042326c48f04d10af637e86fb0c9a0af2039c4b70a1e01cc906464798322f841358c1c8c87126c3f5463d96ae18c45be4629978a10ec5bd4623896e14a492f458b8a52176c29487450b1511ee21484a108f50ebe02191ca835f14b40d7425384a641fa14fc3af083906be250859f077e19640d7829e897f05bc25f4619828e42ca023c247048a011c13246178b1e0b8a304c69d0d1a06b2216c42d049d17ce9ab90928bd7190c2da45e19fc640640a390ae8587009c16145d3829a42b22e6c497092234d22e2c64f0caa06b22ddd0b32022053478a45b78b6a1f5c079458b896e0ef421f83b126710036294800c8b0f1cbc2ea440380d2100a2aec52d0ab31294058454b850a2d42194c72f034105060a0832881bf0a7406f4145828a3f522a4c841001114fe1428db28a6f479c12545198cce1202069c0d30d621f34323439589760e52113c09f0cf6089a16dc85105b514262fb839a82074fec89d810282f70d240bd44df8ba6178225cc67127250e6e1cd924087e71dcc2d48277097612e41c383f289bb47cc44644ab8ce24aea1c9c82f072512162b685b310ea410a234c7d521f108d624b9216845b08b411a8342862f50149fd43138b221eec31841838cee19e4636400980b61bb40044177837a060a004c0091a960c5c1898d6300b6015c234819d176e02740bb8d5f05063d6463b80bc82ef00246a5805700b60c5c61183131ac611a40ce8bb70ae60274369849302ee31ec05e85d10cf63dc20bbc23301860ddc107827b22ae34f435687cf0fbe4e54079814502ed11a66118cc10c6e1fc43e9819d176e027414c87291a710c4e0048c2300b6015c1bd819d176e0c4c0a18cc086270274064831325be4e7c6af431381921f3c3e893d30faa0c4c94b44398bee1c5445e838288431dd48be43dd8eea12e21cdc8ab07350396072871083a303940e8400581ca00121d5c0e50f5d0e6e07288608727039443d439181ca17321c1c0e510f10cfe07287a2863303943d242c584220ed211fc09125c1002611f800881f71bfc33882c501f50b4612581db898209da0d3c1a7246d002602d86ed001106a603d93dc834f50dc8998484801300243a5805a81d30d5407441a58cee4fba004c0570012016c0ed819b05a206940a1833e834b03941a881630ed637341b981a90fbe1fa487b90ff21f6236c9da930520c644446c786230cc217dc3808737118221140d281a70645076e02b800900b60c640ed838303360b421c1c63727be1fb445a8d4883b700240ed805a867f358470c8d4c83b7015c0cd82d103b6015c0cd85f905ae0b442cd87ab1e5a02f419f8d49264631b20edc1db013a353219fce19013a34740938f3e863332fc70c8cb285a3308470c8c148013016c16883190956066c2cd940d25f62ee400482830d824eec37e847d080a154a004cb4f0b2e0dcc214859b095615e402b8b750c6e1fcc47387950d5a45c423e923700122074037915f00460fe42608171005211da18cc05700b60b445d484a706322dd414186c10b750c660cd8b4f281a2ee42cb83730c6e41b43f98b6311ce0a243ca86ad0b750b4602d86ed05a10c5e0cd805a85a32ed402b8ba90cee066c5a78319062e0b445dc43199752015c5b185d1017a027c7b84317a7be2dd41bb827b041e34f4467905d06960a1c5c242d183362d3c22281430d5a2dd4166c0c90cee124c46286df06260c3c88442af841220aa14cc07b055d094603d9430847f067402d41db9ac235342498d61198635342b8867703b508ce3f092b880bb01ec24c805c83b7032407787cf0fa243fc4328fbb2345072e1d48533084105f633f809f11ae236443388690c12110a076c36908e1017e05a83fa80b746fc02d814300b605f402f80570396066463b81db0ada0de463c8b6318fa126c70c858f01da31b42aa88870ce21f5488087ff25c64fdc8888c4b012204243878353149e4ef41688c5907660cdc14c845704fe1ab436541cb80b6521402f41a9a6524fec636405b82fa017c0d4819900ae030435685a908961cfc9e191930ada0de40b6940d0396126c11f805b1c320cfc36186571e5a4c8c1a88c4b18b231b4147830d220638bc33883bd076206c430b405b89361ab4225873f23261dcc2b68b93170a0d2c1868ffd2206016c19f86c3175219c433c842916c60ef413b857f07620d5412886170466116a11fd40d0396015c24d80c10d5a16a48c9837902da08fc19f86570e4a1da428d85b5110e1f549fb8109274908fe24d91930ee60cfc32b87250ed2146c23586790cee2d8c5d48dd526fd072e2d4919327861dac1bc8057197e34745da8351047e072c24884971a9234dc19f83ab0cae1c94166869d21710b3665f805718f208240e286290ce24c9a11fcbb502c60da41668cf30fbe0a3c41682091e5a31e20e5c5a923260de419f8f2d0cae4f0c9d8805718f239c49d281c50402030c8b9885e835305f402f8057039606a40cc823e85c70d2c43f423f847e121c24d8491092e2ed46a48d370a66036a11fc56d047e2ee467b8d6f01d908fe2c785b3110e1f541668269047d0b3667987ff176906a632481a8847f2dd43ff8c908353) (ReplayFast.packedGroup 6 0x175613a85268ab3210461545279082355a22ec523049e34d2199cc8f1f7e2dca0bec56b108205f4243848f09220ccc10d845d163e2cf457a82c90b8e233c46c8ab921fe21a4293848983322b3a22ec33302fa124424388410ad6117457b85c720865034555910115f20c740cc8ac088bb0ccc10d817d0922121c420856b091250345a087c508ba171c46788d9157a43fc434852703322b4a244c33302fa1244244884106e215641278b208ab3163c2e3834f208619fc46780ff21f6146c3c985590e5e175455845278b220dbc0c7818d0b62030c08f87ae866705f4248848f091203d456d824f15c505f6420856b02fa149c39d8333013e1d04665867b0e3232bc13a8ccf09ca222c3db859f077e1d6436f47418ad61d02199c52701ea210413a83328e77149c0be80f510822b5461f8c411c322d6413a8c430b1e0b8c94d8c328a4f05f4420856b0e76149c18982750fd641b46b58c310e9e06645e247eb84ea03d46438c8917b238640cc8b6a8fc32f5470c8b428a4f1cec07a8275167e2d04573852709aa06648e147d783322a4a39dc0f50ad6163c13485b3110e440416483130f761cec3d0d06d242e06645e0473b990a040c0cc8b6685932cf48218ae282fb03d4420856b05921e8413a873b199e1ec40be8c428e77210407a82c90f42163c2728885110e43fc880873b2086485c5bd83570516200c0cc8ca5232a2fa239dc4e5110a163c23483570e7643fc8ca80bf18691e86a0683328e7706645e3446996b2040c62043338e762bda164c0f5108209d4164833308d2093c896906d0a27148c6a344698ad6210413a82c906660c4c07a858f06e213944428887111643ec3ea87d30aba11a40cc87d7197911a6289856b0fb611a2289cbe5252d11a62918b5e86670ccc1278468866703d42b5858f06e216cc8428885110e1cbc87d87d50aba17546b3930b090a2aea164c27501ea21042b585b5110e222c3ea87d30f420b241998199017a1ba48c48f6f0a5a1f6a199c56b06e2461c0cc856b25a21cbc2d185ab096e14a4289925f066a0ccc1298fa28fb74304836809f05322e92164c5b5110e440413a80f50ad61f14968872f033203d413a85b5110e44043e2858f0f9a0b24393904a8f9b16d444387d50f991e862da888b0fa6221c88087d5110a43ec13a80f5108215ac3d083130f7e163c1b892d10aba1cbc3eb8bd727f617545a147a1908203d413a85b5110e440444290ff23861f1454991950fb20a2c3d047d995b21e2458a47d7a0da027c14c8c108f9b4c2c3c48aba85932aa41648ad68f8b2d048218ae68f83027c66247bf9862410c5ec47bb985a410c5ea47b1999e410c62147af8a364eaa3d2c75b05c62db23d1c52317bd1e861ba8803064e22623cec52318251e662c8856b262e34b466c82e310791e468148b568d1730c45fd8c4d185d16061a8868a88634c5c69643c58592325a1e1c6770cf62f5a0c0c771058e10c42c0816b0cce0f0c1e281fd03011e1641e930b18b9157e6358309174d09ce2c785b3110a43fc2cf91d926b650642af82728f072ae49858ae28eb31ab438b475797aa4c2c5a947518ea2027404f8b588ea34acc55546e98dd22af40518ae68a4f2af4573874f167d11762e68d5c801f149c00741a58ae2069217ad05f08b90b1e0b582f4841b0d2410642c3858e0b0a1f9c16d07e517ee1ba85fa8de70db4379474d8ef200223a2c0f50a910ff61fe92a284f3083c13c40358bfa00d22a1c3510a851d0e2cf8c268de704ac37944ef81ea2b7218ec59111c21fb4443930520c6506495c85b10e5e1ab408f80c30639093e296824e887f043c91543ad86a213bc443424f896e167c1df84a50cb247e4190841d075a10fc1a090f08303093c0c0472d96d61cb45cd473b95aa2bbc39d8af88e831214821867f0a823e1239fc07b0bd51cee2c784848e730d6c0e444498a52112440c471b8cb607fa38cc523053215ac3e887d310ca222c8274717910e50044454711990e19dc64447039aaa01fc6ab46fb96522cb43598aee88bb477c22e46f983fe387410146f786aa09ec40140f598ee03d237acb1511ba2aba375d29b033d11a62918b228393440423440a995a64c5c58b4051837a4c3402881ff00ce044405484da80a300ec02881c88d3b1acc8384469a05e11a2326c56b0c99184e35988a28667451466440f581ea0d5414288030b56184c1c68777066610bc17a869c8ccf1ddc99b40f58cce0a141aa838d066216ac07a869c8dc32b3c560826915a5145659e8ad120ca2d0226bc74d1b110ebe1df84d7077e167c9cc83af23ee145236dcb3f091e2cb2210c37508411b5e8c18f128be717cc7cc404b84f61b740f2804a848709ec107835504851b460f286dc8d9f1dc42c08e248d971cbc35683108d93307498b8d188d5712dc94886ab01051ac66ab87bf1a051aae032806920550ebe1df88ca84870e841d782428d3b0d542a546958936354a347cf9f1e2a1f048594145828a4042346cd8f0f021a2e1a58b888d0744443bd8bb10cee2f0a335c191033d199e01492dc8cc70cdc1088c9281af0ddc10783550742198406b86a08a1f05bc3d844db837a4a1c88f4335833e06442ed42418b4607a435c850e81eb0cd40b584b70a52160c0298e25085e03d41de817f09b645ac12046138a5a07549ce865f279a184c21f45158cd6)) (q (ReplayFast.packedGroup 6 0x30bc0588ccc844702c43d84197973212145ae40d386e6361a062c3ad0c7102c61b78d86801b09d4062800d01ea0ebc06980b1165a355463a819917624c8c6ab83590f9502c6062800d075e034c05881990b1e03d41bb80bd032e0a7c07080fd044609f490b84108447163c0d585b3110e1f5407a85ab16c2090462b84570d5a088c2a8854324ea31ca14fc43d09dd065e2d18487163e038406c83bf0a5a4e640cb8321053e1b1c2e2443d89aa0c764208b2a8163031400683af01a6066407a8c711652163c0d58bad084a486490b87df0a36121c58f90fb01fa02c41b68d14801b003413a80f5075e034c5968c1d1aaa31d42c8827d0a4d003607a83af01a6163c18e800d179e2b2413e884118350036006823a863b306400680f518e22ca42c781ab175a109418e9216884b2ca48608c70884721d403f431d890e1f5418e441190822eba1b2cab31f7e2bfa184ccd10ffe2e42180cb4d1f7e2fc2129c3010b6909061208b6081a703140a180d2826f1d6c9fd8ae281a703d406980c5075e04dc243848f09221b6c58f858f01c203f40cc939916261e0c356836d245104de42081370332034a09bc3af01ea17442b580bd061204dc04f87410276485c98585410b1e1f943d98d6a8277027c1298f70826f03d41d7830901ea034c0c3856b018a1fac27288870faa219409b836502762da42be809d25061104084839f0a5248f209dc4e5110e4404432858f01ea15ac2d581030f0204ec1a5845716b61ab407082230846154421e839f08210d9627288870faa03d42b585ab065e2da462f857d2506115c08486ad01c214a439390b704450cbe081867716cd04de272888521f6163c09b850086131b9c19783090b1e1ba43a08b408613121459e830915750cbe5548ae5065e2b9a19ed0e11ed6458c04e867716d10cbe2c7855484c34fec2be422595523efc56b418b80a60ef209cd181100503be5ea867f1859034e13a83af0272034c2478491159d034e09c83af01ea034c5ec8ad3013e1d044208c3081a7031407a818b0ad6163c2d9888b0f6e1f4c443910110ca20343ea824d04c20cbc04f867b044a03cc14c844301de1b7c37185f500f21094069432f818a03d42b5858f0b66221c3ea9101031609841bb827f1b662f5c17187e125362f22130c7bb0eae0d943e5418b8ad6163c2d98887220221045494139875e04e424886db23362c7a09cc3af04c2031407a833d0ad616442d9888b0f6e1f4c443910110ca1f542d5832f013e4c2c821818b110a43fc2ae8bc3027235aa197c0f50ad616442d98377110a43fc8ca8c610e9209fc197433d8b2215ac2d982b1910e440442087c484c308ec2b58586831719ec22180ef0dbe108c06186ad044504e62cf85890ee205ac1bb827f03ba0cbc26b875304c2062c09c8c3d24f21a94158860f03fd04e63a981dd1de209c42a3833d249a04e4281850d0c1a107437c418b865e077423080c308de062c137811f09f911860ee859f04e2151c230850684c3211c3378261035a0ac43dc464f8e22121433d8d6a865f077488b8305023e2324197464786fa46f22eacd2d090a3182051caa701462afa2e6cbcb090a301a2c3c58726b515f67df930b18a11576442888721fe1f548ca8784827720f409d8b5c8ab32f0c1718b8c88bb3efc9858c528893049c1b5843e87a3221444390ff0faa46547df8cd8875f00540624391891e0e44408904c872315ac4348839209d09ce2c7857d0f1d094e33d8fb8849f4b8c9858c8882371ffc9fb8cef0212046a114d30b014622ca0c0c34f0cfe1dac98580a30fbe1f947ca882d101e08a20becc6f0fa102ee29180bb05310316062817d108219520bec17d018a060413a8cba830305f40628aef049e193c65b80f518721e342c7827d242e32e45b981990c8e0604139424f82fa0314127940d1975093e0be80c50b1e093c006819917c1093e0be80f5018a30e45778b73242e093c4f740c5818a15b40be85d50356066400685588357210464140f1a2ce355a062c17d018a094c0d582751aaa2cb424d831301e10cd60cc8c1a855b126c36c807e8357094c062817d0f1a0cd429181ab001a0ab219ac3710f1a41c437d91cd055b06643234253818a03d40be827504a635545968c7517624c8c293425384ea03d41568523035609ac6388bad04a61c620d5c58f09de2ca437d8b19041209a40d58053090e030c1d742ad86e2163c3c685b120e2221c37d86b30faa31c48608bac818b05f4a0680c5066a2cb422e82ac866b03140be83350a4600340cc824f18150cd62c392d0855b4734078c19918390316a0680f502fa03c40628675055a0cd42248bae866b03d405e809b05163d62156c44918e509067df8c4881e303d405e8b2d18ea2ec422e90c101361f547b788870a5a17342da40c582fa0dc43ac824104a60314291824f173903161298951069e08241b8858f0ed6139c96885b120e203fc442888711161ad435b867d21f644043e9855d07a22e747c9870100f603c41c8838301e6031c062887d01320eac81c873684a70d3c2c7876b02c643049bb92bb01360ab2120c37102fa16ac25b824f0a522c6429192d120e21cbc0cf83350bb63e8c12082528eb3163c07a84ef16c2093c2948c63092e148c97c90850e1e1cee39787628ceb112459542ad8fbe1f942fb8675101e0ab238cc8411aa5) (q (ReplayFast.packedGroup 6 0x4ac16e40a98ad6003402085490a3e02a459f80b90b1a0b8c06f40a981d2066405440b99612066406c40418ad6003406b8491008202f437480b9018a04445e18bb916d6163428f84850cf602ec2d78bc508d6157c39092750d5a4e747b5854d07fe1c5a088c5490c72221c3ea8841049d031600680d7008202f405c86e9018a2f0c5dc8b8d16d6163428f82e3068e19ec5e2839106b21f2c5be40c5801a01042b5845d0faa221c31c854881731ba424885ab1ed6067c1bc943b092202e45dc8b6b0b1a12140628bc4817312442b5845d0faa221c31c85b50a46129469d404181ae12442b5800d0e8a163428f85af110a221c87f87d52202135c0978111050e05fc31e8379050a14fc0de8bc50d061c3c26d82d301723564020814082ff0a1439383be8223221c3ea888521fe15ac088837706f20eb431e412f89ae15ac06b87450a3e12442c685af110e44043ea821b05b20dd40888297022e1cb48168bc50e1e1a0a08bd2830212293a088c53f022215645e24111a7f61ac206bc56b001a2af402b8639110e1f54880930b15ce035c59f875b01bf21045a040d995a602c41438af881af2af431c88870faa3efc584823b009b0de418a400b809a210400540318e6a3e2a005c1990016035c248800d0a9215ac2c7851f0b62221487d8fb5110e4404069835702d617341ba80310f7609a406c80df052e47741cc903b28660b3c16182150222079418281c5056d037e248856b0b62221c40680df17ae2fe404f8347240a089c061827f040e3bc206fc48505c62f2206ccbc7090a2fa2018c56b001a1524069858f0a3e16c444290fb1f6a035c248800b09f21732005c199001a15242b5858f0a3e16c444290fb1f6a034c097800b050e00c400c8c0705c62fb2018c287041e15ac006854901a60d5c0b5842101be2fe46bc838904f60d5c107866102fe0ddc0b581170e4600c406c40df8ad6163c00685490a3e16c44439101110a43ec06980df20ba0c3c3ca86ad1af1037e107837706ae05ac5fb834b022e1e043388dd901b3012c06f8342801704bc06b8491001a15242b5858f0a3e16c444290fb1f6a034c005801904d22f72005c00d0a92035c09784910ad6163c28f85b1110e4404069835702d60dd406c8be717d2185c33b82970ef64e2c9c4870f056e002c92c883f00e204f206cc58f001a152428f80d304d64b4439792c7185a16c444587d3110e44041ab8bf706961dfc3c0870f0ce20a1425680d909ca303a097c00d0a9215ac2c7851f0b62221487d8fb501a60d5c14480e9180e1f2c2c785b1110e440444290fb17ba0dc496887950e5e1ab417340d98b0606141238113008e078493940d7801a15242b5858f0a3e16c4443910101a603643eb848f0a9215ac28f80d301ae122206cc56b0b1e00342a4851f0b62221c88080d30fae00342a4851f0ad6034c06b858f033215ac5688acf0dc20b8c1438ac281af15242b5858f0b62221487d8fb501d20664562404d90820132062c3592849013602684410a3e163c2b585b1110e4404062849101ae2aa48218aba81af1f5428b930b15c90316220856b0b1e147c2d8888521f63ed44439101009a02f411d8085018a065c06b85d104c204bc132848516ce0cbc82e82e30ef60d145ad870f257a036414b840c84cb04ec5b442618b1e15ac13587a116cd035e11d8441009a02f406b8133850651f440140d78b1e147c2b585b1110a43ec7da8085025e16ac06b943b16b641b45c5412f8b1e11a43c48b7a81af15ac2c785b111161f4c44387d525a21cbc06b8b69013e1f6c2528f6a81af15ac2d8888722020d2c3bf870f0197196c3b040c58ad6163c28f85b1110a43ec7da88870faa09849418103242e04245278c5e810b15ac2d888870faa1f643e68225155217c4572404d9082135c220804d091e124459e80c515710136220858f0a3e15ac2d6888521f63ed444384d706aa08ec026808504f61bd40658b99050e1182065c27b0b1e15ac2d6888521f63ed44438103107a19dc09740858ad6021406581031a5209a465240cb907a09a45b74085962609a4575404d8b1e110428f856b0b5a221487d888709ae0d5411d816d08860214107827b050e108409982430ce204bc5c580cb01c24af41c480d70dba0134305803105ed04be880858f0ad604bc3c04243848609e2099c7d50b1e4a5c097c30f0f2a1ab406540858882135c221858f0a3e15ac2d6888521f608ec1e2808509de18a45e0408586aa0de40b6829727124e2c15b86a1099a04cc0978285038e0214331935304c913be2c7851f0ad616b4443910109de1e945bc44ef8b1e147c2d6888b0fa6221c880835506f209ac96885810d1a1cbc3bf86710e1e12b414281bf17461396048839c895b14cc25643c58b1e15ac2d688870faa4a0c08185df0212293c1e2826b19fd110e2c7851f0ad616b4443835509ca09ec143844315722aec1718aac89cb163c28f856b0b5a221c2728dad09de2cf41348af689df44043ad85ed1609139655c82691555135e324823a88c3040c2ef8cd6888736b446e8b06837f091c1228337042206fc1da8306888300342a4443d9a5635846d58c2e844715ac11187be886330fc8218cca88230c643e443d1993e46545f143bf837a136c40482d2875f1c849c49433056e0ed43de43ad910e1f547df83d117f50c862188c30853f) (ReplayFast.packedGroup 6 0x50c64e40c58276012c06285a901b104ee00580cb009600342d5805b1906014444387d506ca320c02888870faa147c2c6813b1706486479682408277320c02888890fba147c3b28b9102560c3478993db1739031642080c4826f19cc0e8412f825604a45ff411b99a22fc46d48cec818b032c005800d1906031428f8051110e1f541809317061103166a58d11175230540628ce68223147c02885b50ada1a5426540d988c6012a065c2ab00950216a06804b9082003400580d91a9a012c68c851f0196355c2b686c90332355c2b68051110e44043818c750faa04ac28f8bb10d064fdc9718d8f010a1c3c08480910ce20b54677404b9082003400580d91a9a032c6ab856d00a2221c3ea91010e0631d40258c1d03322ec434193f71f7e1c3c0848a3d19dd012e1aa856d00a2221c880888521fe147c09492f3016208ac1878cbb01861e0413d867111ba071c0258bb08063147c2c7836d0e6a00c429c8d1281e32dcc57792191871036642080f101b2320a078c0f101b3066406c40f1801a002c065800900a2221487d8fb5110e44043ea80f11722345c68a92e31076363c21d809118ae19c41d08c9c81e3002c065800d01b2002402888870faa221487d80f1175e354c7df80ed087633b41438cb881e3002c02888872202221487d816d0b1e03c421d807f02220d4c2f68b6105f62dca088d101001603c403f87d504820d941aa849b066609ec12188dd0ce22e0c1a5914a81e31f545d684251f7e0d542f68cea81b3002c065800d01b215b46158d531a9608bc28f90ff110a16d424d84ca81b3002c06580d90882034c60c80d30016014444290fb08762f8460d8887220201fc5e7820f06c23ed45ff837d02d6163c006828715922fc424d834b229619c46ec804b06860a7470b850081b3320c065800b01e2036406980511832306c442888721f61f548808fb5060220ec5ff8bcf06b617b2078cc83001600345d48d4b182a35241a880f102223efc9fb8ce7021205240aa8a4f027e4042088c58f0fbe1f543f490fb110e236c831946d0b6503c61a886ef01fe1acc0c18dcd1965032e005811b019604442b680f08237046c8b380ca80633ed40958030823704442b6800b019614e419a800d0016352c28f812906e6463439a8d17258e06640058ced001a352c1ab8c1b045e1fbc41386f3017e345a088c111019606640658357001a002c6a68c1d016248c465d41118196002c006854900a2221487d8fb501a613e40cc8bfe81bf1c9c02040cb83562104220823b0016037c06540a98eda0dc496888370e621ccc05440df80a2221c880888521f6147c1bc83530c360c5406f8bb1175e2dcc5b08fb525a249c45c8872f0e1e0a5c41f876103da0b3a06fc35300a2221c3ea888521f603b42f692e302223ed406f4111961a026c62b40ed98e6430459540cb8882014444391010faa221487d851f0476002c0768bb1175e2e0c7da834b17221dfc38780cb0e5e4b440998b7281db3efc6778ced1f6a3344074824126520d9206fc11b051231d49948b2c81b32ec40698b4c81af043c15440c58b221122020c35b02da0dfc14b903b28660b3c9c5938905860adc0204085861a1afa028c58d0c3d002e06b800b010a16a4028800d08c603043568199017a12442b585ab0012163428f85af110e222c3ea91010f6e4b9c0a185d1018a036406f833d013a12bc2998f6e81bf2eec13240d98922485c09d40c5892210c43d08b6727f63212046c08d0432205442f40bb825603b2042c051001616ac04280d70922002c2b5800d0b5600242c6851f0b5e221c88080df0ba202ec3dd83c321c2439c257877d082a105c20590d721d63cac17990ca817715ac28f84910b1a16bc4439101101a221487f93431b0e0c6c18781430862089c43f8c40810b15a40cf4051818a035c042927f0332002c028851f0b1a50342b585b1110e44043ea8783091e1f34554813715c9021606280d700a249fc2b5851f0b1a16c444391011526002c1a98085281a05ac2b5851f0b1a16c44439101101a0dec3b98d87061e1b9c16480bb0f0203643238ae5052e085c1cc89c4810b15ac28f858d0b62221c880888521fe037c54982c9266a123c04240c581ae03140cc800b001a015c2b4856b0b1a147c2d8888722022a4ca0681430175031606b800b0ad6003402b858d0a3e16c444387d522020894821930b018a2aea06fd40d0015036628f858d0ad6361c98b830f10fe2c5206bcf2d00150316439823a817716342b58d8701620c3c57b887f15e902e614b837f02da1ff4108835b27160eba054c29507050146006805680830b14266400b801a002c020854900a202a405c8199108215ac28f858d092216bc4439101101a1efc3278d8706360c3c3c08c89044e35aa05cc04103320104006854906ae014405484910ad6147c2c685af110e4404420851f0b1a15ac3df8223262e0a0c40185d48153014400685490a3e16342b582b10b61014600680410a92147c2c6856b0b62221c44591010f6e02a405c80bb275a4b1c0cc84910ad610f419082850cee1dec371870f0c7e014205dc1990a3e15ac2c685b10176221c880817310821e6434540bb83320dd429f856b0b1a147c2d888872202221487f868b268649540618279053e32641718cce817315242d580e9033204fc71080e90c8a0d9c6c38bfb1812))))) (q (q (q (ReplayFast.packedGroup 6 0x424048817e81272d6c13e8b8881031a6c13a805a809b4b9c0024035971648646284005805a071401a8199000a3ecc02540058e8a05b402585a70852001424e87450a3e013458490170c262c12026c51f009a126c07c8533211d0016025858d005208ac226851d0b6a221444390fb0faa0904026843b1442340c5c6876b0ada4fdc2aa867302c611342da888521f6090444587d3086609dc2588081040604340858093018e00143e3404d9a022e240268cfe806b210401a4203889a0e720c8c19104050206291844d0b6a221487d873f048100d6016803503320de42d5808116a20c9c10a85330ece1da43dc81e909924b4c77a805b0a3e425210ac081005a00d40e2804b033210a42d3837902da08ac291844d0b6a221487d824100f63c1c2f5909501860994264876103d2064603286f8810300b401a81c5009605b42d5826d0a661d9c040851f042902062d3837902da3b141c5821f03224f5c04085e684db00b401a81c50096066421485a706f205b4014822b0a4611342da888521f6090403d85eb01860e2c10f87610ece099601484c2843f13242d386150c66237c15041bba4e244445ad4035805a07140cc85a706f205b431f804b085210cc2d5865f005208ac29181bb089a16d4442888b21f621643db824100f60fd401a81fb03f207cc5a88327060a422483b909b043e0b843718cd4843f422482090770b6e426c170821f188900d67938f310eba13147978eef0e02495c3d6803484573e741154241961210ec582422b99ca2bf41358ce0828b05140a8814b1f61071602584a10b4e05b4145865b04861bf20b4c1ff05fa05a2046cefb1e2a051c777402d811a3cb4016417f8ce208aa052d2e31b1e024425c408d805a021e1a985a9070e1dcc13a87ab2762030405286c3011a195c9d281c50402143c9e8803b04d901361b8856f1a2641c439887330d6a021a016c02d009a015406ec58524e9029e06e9420809b066405380090a3e013402a837902fe013c80b823d86e21a7455c417f809a01541bc817f009f013c6d3417f8012147c1b8858f00aa0de42d5817f110a43ec3c9832504821cbc356917924b219ac21485a709024fac24e86b8809b0134053c26100a901360cc8009157a2f1402a84290b4e15b402888872202147c2c6816d0e4e029c5b5804d1786126c1428a2d13ee40b426d84510676131484740a78ada0d3c13e8781178619c4053421584b6016a0bfc5b509360e5c2d840f9a6d608f48cc404f894210a42d3816d0afe090c39380a724da1a4434286f1009e1d8207bc07b092e03ca053c4a10852169c0b68243042a508407b926c805b00b402540878b1e15bc2d888870faa48649fd858f0ade16c4443910120e21db40b1835101fe1dfc3108508805b509c1308279108215bc130826500124bf444387d5220203e414a888b0fa616342d3843302c605b40bf876b06a24b8c9fb877f0f020244016810902161c3c338867307f600a413b84b10f8e021c41884270f86029c16a89cf18d60eac06381a882ff15bc97e88870faa440407c817f19110a566438d6b06a24b8c9fb877f063e1e0207cc0f9243e01fc59f4265a4fe099213cc27910820dc42c7876d0ade058c004826520e24b442d886b50d6e1acc3988735110e440414a835101fe1dfc3108438852b321406f8d2884f349fc1b8858f0ade00241329071015248643598b3c84cb147c004426182da096e965802904af1274007c00f0c3903e62c68b410a3e4862054c3710eda08241a6856f02c64bf483892d101fe221444388910d6a1cd433e882d0faa188405480f902f1093e2d3816d09424b2c2b182438d7a10a41ee834105020ec42b24241887620f47da8bb4842308448dc41a38a660c0a02cc25704b6068c02c422b87e64ef2114cc0300a908965b58fb516b9088e3938f548433075c31c8caf24962dea10ac6590a661c9c2bf83a926d61d7c20e86850d22013a0f6c5a309c612dc38e41eb823e3c4a0f2c4e31935075e291869e83a34a6c02d41c7a6f222620d5c28f06d2206a0cbc7d528c5060e214857f22f6476c94e40cf80920eda02cc0590822033a002c833000906061a6822882e70ecc1da415f82524e520a0c209030104ee32986930dfd04de1a885dc82230d0415e40f18f0e44fc30586a50cca1462076d0a51ebe10dc85740d9a832035e08f81de81970c3406b8fbe80ab015493f811a80ab03640cc85ab001a016c025800b1906014444387d500aa2ebc79680ec80ab002c025811b0b56003402d835306f6163402a8ab31e5a509409d8b6080ab16ac006805b0016012c065811b01b20444095858d0a3e320c028888510da16a4225872f09ea12d425984f706f6369c44487dd110e44043ea882306a60a8c97193f71b1e4444814802d021217dc3878715051a0b4c45d889300aa05440a08f2d0f9607d40f586e7084a03c47808093026d0506973804a80ab1cbc0af82f105de0154315836903ad04ee13e8bac8223320c028888722021f5428f858d1a2e2e44586921925c64fdc6c79111063e315a06cc11b06a6012c1bd85ab001a016c065800b01b204ec60d9335284a43fc442811082770dec28f858d0ada4c5c796942515922f3c13e8c1881b3147c06c411b809603142b480c5033200342a4851f0196012c005813f025e046c16e80d99a2e2ffc586856d239a) (ReplayFast.packedGroup 6 0x90e3a382fe8483128412142238b4e088a11cc4930bc908b6013822c81530a8c0544211815a0842115c59705c9088e0b685e6814b121c2d988870faa44040528136843f2b040988b4484332d4c5678c2f092e163c90b421599c209f4671401f9822304c00f8c0e840b2c1c582807d15f90076567801d15a100d601a8aac8407042491541798b2205e42d8407f985e01fc61841ed81422c8a0f2cb8115fa487c62341d196d62f0c13e8bc48203126c08041c99782126c55d41bba2021f540e481bb243e20ec58941c9973201fc41e41c58f82316c5e741bb962a06ec90b8c5e837f013c2a441b384b615220d7c2a301ea02a20bcd45b110d051686d901909d64342046c1450119042e21584c281eb0d4c3e540df9b623be2054c0f50a3e001400180a901be0dd40bc8a4e81bf147c094836f016214e48c6872f25e643fc44285b50fe6239c2b7856d00aa037432880df27522e640188bc481bf14540dd849b006235aa054c003000a03d41a980a9017e0aac14b805501ba147c1a984e7149e4b1c10280870e5e014408592d10f22221a054c0550006001407a80dd0a3e0d4c27385ab027e06fc0e280df035e4ea40d98b49179602a460441b38ada014443488870ed60da4018812b17b22d5c7078209069e40a41468322835f0a2418a83310366067a06fc1c50ada014444391010a3e0d4c0d7861300fe2f6499880df16ad07166038031186106fe1bd8da709ce04fc2d58727033e04640a282d303ea02320ddcd2909362c520d7cc05006230ba0bfd21b04a905e61b784e7016204a429c918d0e5e1ef48d29178801710cc00540f581ea15220b0cb53055a2a9a07ac00301ea08ea08dc20909ba01fa086c25b0019042e6168613186103d6027800c814302441fd40878ada15bc5aa408589360c4a02dc84115ed00762b6807f092a3fda007c7a701090016007800317b6046c00e8c950f4e325c2b6805b1922034c002405b801e09d464c811b003a32543d38c9700062f6c2c889d701ea2ba461982e5092e06bc646401d801e000c5ed801d1922147c4208c970ada034c98b8c990556322a00ec00f1082325c007800317b6164407a8ae904fa30ca007c003010e16ac02a83a5001e0284086810b003a058428f805a82c315b42c885b1262e22140bc90ff193e08bc653401d999e2dec00e8cc1110a18e2085c10d001e0154043835302161d342b68d8706ce5092086c5ab0dd503e60aa814f24550286001940d010d003e02a8087074a0d4c5f4856d01422fac2c7800f25362f8c01892c717b902861a9837b2849021e02a80dd014203e408680870a46147c02a80dd021a05842c883530b561d1402d805902fe079411c85ed012e2aaa0bfc5230e561fb4393857f0a8645bc5b8408782c215b42c885b1262e05e4653808701a61d120bcc887110a0d4c1ba82970bda22645be41618b22332c6678b7b06e600742b78d87110a33042d98495233632ba086c05501ba16ac085810d0a3e0742086c56d262e4cc42c8856d0b62221487f805906e6344ca0c872f023e49645758ca304fa30d2085c0dd199e2bdc00e888504324a6c660401da1fe1cac6528375003903e60508beb0b1e015406e8be90ada0d4c07c800f968a15fc08580510b6216cc5f187a3090e003a085c58f110a221c87f85ed0a860f440188bdc81f3163c06e8be917ce2b0413e9331178d02862d580a1033d021e2b68591262e16c40438c351946464444340a181f215b402a80dd014209d43a6851f00a24c5c44391010556328c03f9331186903e602a80dd014209d406e8cc115ee086444290ff018b1cac1558ca4814309d45f38be917c615b40288887220201fc7968bc6810f2d145bd8da916dd016657c8c43199a09f4667404f82d6096a002d40d1931000e00280590006002c6474003800a0164574804f192a126c1bc80031932163c0438c970ada13542d98c33110e222c1aa81990e8a1f5442c8b6d0a3e00c42aa92f927ee4b8c64586710e1e04240489325277a32341cf807b07ea1b5414282730e5e06fa043c04f000a016464a80031932163c574849b03322db47d992171865000e002805915d2013c64a85a90006325c0cc8b6d1e5a4c8c6194059809e0014043804b01ba0d4c2d5805915f22bd457b856d01422b5407a819900b62aac0288031110e17b457540a181ba2bdc2b6807f069e236487b886903322aac0bc805102120206111805680b3066406e835300b203d43a2851f0102221c05080c501bf0a140e440c5999e00c406f8ca481432df401880df16dd01660b685ab00b2147c0f6805a812f2df45bc8b59003e2dea02cc5ab00b215bc04b88870faa487c6218c410bda096c61a803100b5025e2da85b10936163c666405980b22dea049c4f5096209da043cf2d010d02062da849b16f218e465f405996f20ab45ac404fa5ce00140278ae91932012c2c7819916da093c648851f0062486464580e91865013e025826106f2013a016c00b19d500160168f2d000901362148160806b024c5c5402d800a16a40168187033200d456b9017155a0314104834d04ea1eac0b1800300ae2bec0608b070c720da4356876b110a221c3d488130faa0a4c91080970142016201ac02d000a01340cc85a90b560314040858d0a3e03e4001803481f316342b68051110e1f5488081bb0e1e024c9fb92e31b1e)) (q (ReplayFast.packedGroup 6 0xd3c401849700f607640fd8f2480e7005c02d805f00aa12842b6805106e2163c1a5865b03b1017e0b580550366005c023805b00aa0d5c3d38031017e301a02dc05902d6011c00b801901522fec025801f186206cc00c834b0ada012c0288887111644043e980ab0f02304c338932f01ed01660b58019009606cc023801915a6005c01884f91589013e00280190eca2df2023c23b003e005c0b5804f00b2011c02d837300aa02ac3cb8caf092e11e202dc019199e147c094856d18ce0d9c278405982d6006402c81b30095016600c8af7018e2be2027c16b008e0dbc00f8591002e013c02c863101921fc43f790ff102e1ed444286a900b64f8c02a80ab0a3e02c409485390ada13cc634820902fd016e00c805501560a546a34059809e06bc273836f003e16440b28017053e0154055910700b21db49f18545016204a423c87ef0a7215b48fd9395090e1ed45728b150e5e1ab42798375068e08241dc847f018614f202cc019052a2d02027c229002d011e0868548803f01543d380178032005c02c8047009e2104616805b16a602a45fb87650e8a30845ea82570432007a02dc56d0afe10cc00c8c2f17ce0dc44ce816b04b602a46108bf700a2147c1a58887111622244518d1301fe44043e987dd0d6e1ad4398867106ae1dfc026871301ca303c19f849700f622a407986810122026404a8185003a04241d5812302b5013e00b8265008f016400b8055008e1d1402d858f00be0024039826b009e021a039cbc704fa2fa202fc05b0b1e011c3a280550afe016400b805f00e6087c5e340739516190a02fc04700e5016e023874500aa016400b8019184a2f64027849b00322d5c2b7825304ae1e72023c05500b2126c00b858d00fe016c00287650a3e210c5a285b517ba221c880835706ea21045f4856d069609f43c08bc70ce202d43578113050a4cec1228047066e084c0e0805e80ff005c00c807f035e2fea03fc0170032015402c849b0eca147c5ab85b5110e207c8808357108230c403f856d06961e045ec8671016a1abc0848113050a4cec1228047066e0cc410981b10382017c6d18c0880bf078415b830480b7126c21d88e710d24bc202cc01700b206bc56140598032470c00b8acf15822b4c81e88e122021934564884115a215b41a58269090e12540d18ac6802f06bc02a805b002e016402f89f1010a1d1465f8c3f01c6332c115849704ae32b2071c5910ee232fc2148257054232b411a8b78810b0dcc42087971995017e2d5819f00be01ce0df805480bf016c24d847900b3005c02d80550b22006466680590e8a330c6218131009e2df202cc0170032015402d8ccd093600142c88841199e01642b6834b08ca16cc33888890fba1d9428f812916fa01343578cb102124e6a00bc05b00aa02149ef80730ade15b400b88410012013c5e0401780aa016c318808527be01cc2b7856d21fe22149f186a9107a147c42080171782350c02f8c8506ea0d1c12c407380b618c43f988e7010a418c35680c91fe21cbc02a91cd0626146c243851f108200242cf825b114e01cc0b880e2810b016c31890ff110a1fb440680550032021468081010ade2f0c0eb8d4500be01341fd8c870ce202441a3904c820300648e68313092e351412b851f1ac1021602d863121fe221402a8085093615bc97881bf00322ee40eb807d84ae2e9a02dc05500fa2bd402d805700322be4002825b233605ac5768aab092a1aea02dc1010ada016a080c01901a62be203ec0550b5601f495b80c584b6015a03ec07d10820314063c56d01a5031659e86b302bd01f602a859100322cfc4208b41052a1d14573811b00fa07b2049c46f253900660a180190f16015200cc055003205b403c80190006024c062856d0b520664a06851f0eca014444288232786112c39780c7055a04047968b58820316a40cc93c308961cbc05d8f2d16b9031e5bc80bb1079031602a801902da01e400c85a90332000ca06851f0eca2dec0e493c3089616d45cc872f110a0a3c186836902564482049c019000616a40b680550ee609d40cc93c308960024136872f0b1a147c3b28aaf06d204ac2388093105101e612d8008803302a4a068019000a09d4004851f053e005c5fc8bf7055a3cb45e440178c62473487f856d110a005c67f401d80f2031c2f540199e5a0154a06837b04ea00242c6851f018a15b400e8051110a208c00c810104f22f1c2d282ab0f360af45e542798ada147c2c681010a0a4c5c1558c348033014444288230eca50341bd827917ce2d4c2d282ab0f360af400c427980a20aac149401d8ada147c2c6827905622afc560801d05510ac62b680b100a2108c56a4279959e02c457a40c584ea002428f837b056209e424d85b5110a43fc41180c517d21694155879b180e0af639780ba818b18c406242b1a81a32146658c2d05d22cf2154cac70142046a150c2c70a910a7e5618b07052b15b40584293910a221c87f87d5266a20f490f8c5c8397147c36b82928157196425481cb075214cc1ca841d00d202ac8cc842d28d10a4e2c684970a3a16ba029c16d0afe199c02984b70a52162c1de85ee812721c4049428d8d8a0e1416d876284f309d402b8ad115ee0dbc09492f30fde1694155882708962c54397847084db2bac555856f0a3e04ac065426580163062130cb7d10862dba127c04d174d) (q (ReplayFast.packedGroup 6 0x15b43bc800b000a000c00c85ab155a2e2401a849b0e8a012c967851f00622d1c5bf816d0029007e007800b000a00645848b8d1a024c8c629801d8e8a147c03c400f8016000c00e800f0b1e210467f8b07026231dc628400f8016003a00ec00b000a21045c5401580b20734356832904e500362bf856f0752029406d400b803a002c420800d00aa00542c7851f0e8a00242b787ff0faa1fa444388db0b66363c243867108b2043200ac58f0006007c28f8009002a15bc3ff87d5110e16cc24d82570a46350a00fc51f0a46002412b8b20803b0154006858f1082002c001801d003e147c3a28009002a001412b852316be09f45d1401f8016210402a80050a3e148c004825715610076002851f0a46002412b8ba4801b2104005800300aa003400e801f0a3e1d14004801500320e3c89693230a46351200fc00b10820154006801d0032147c2918009071e2c8a00ec0190a26147c12b8008801b015400280190a3e148c03e8008801700342c7801f001a163c420801d000a002c2b6834b0b62221c880877f0e1e011c0048055096e15fc29494412672012408e816f04b5011e420801d001a002c2b6858f0b62221c44290fb0006001400c8fb50096034c5a4805f044a4e440dd400b800a000c55d8b9900621d140048b69068e002c2da80150391002e0028529061a0a3c1b680190096163c4428887111243fc87d881f0fba1cac3c9800b16aa1cbc03981eb0bb50036420801d000a011c2b7804f0eca002400684b70a5215fc09b88870b621644029805a809f15bc00180191a5a032c98b811f257a30c2023c005000600645cd8abd178a0c341a580470e8a00245b58529055a2f0c1419094808f15b400c804b000a014409588871112072c88087dd174e1dfc9a3815c803b011c2b7801d1082011c2b78003009e1d94004800d096e14a42bf925f026e46bc02d407980061d1413d835504ce4bf200ec58f0039013e1a4856f00321d94087800902f203f461840479082000c027858f00f215b41a580ff0b6222140238087054a021403f86230011021e13f8002810b01e41a58841009e03fc023856d0b1e16c4443910101a601fc00c804b0afe1dfc387888510da43ec2c7800306fa00140ee81a10a021cbc08f8105062213d435684b104de17bc10b8533043a064203fc005000616ac5a18161050604e2023c671000a000c2d5804700a901e6001827f1082013c00280030b56067c09981c90b6a221487d800301c207740d086cb04e1017e63b800280b3083c1aa842103ce1824023404f800a00642d58bc50696013c00484b70a52497c0cf404f800a00645e2856d00962af400185ab0b1a014444391010f0219c402381d1050604cc09c40479bb2067c022c16d06fa083c1aa83a1068602cc056829d01aa1b44011401f8ade00766b785b0802f001411d400f80322104681400ba6ce08c48b7400586ae1f2c001c00502da006400b804b0006003c03c4003802e006402584a1008e00142d3800b000605b43b2851f009e003c5bd857f04820d2c07f91710ce2011200bc005001605b400c801f0b1e012c023801704b600743a28cbf16ea04c461d401d800a169c00f858f0032012c023801706f2002c001816d0eca147c1308b79093616d444587d31082025c5bd834b229619c4026802916e209dc12881a90122030c9c984c9042205ca00bc005008e0064025800b000605b400b8aaa8017017c00c804b003e0014001816d0b4e066400584a1001e0f742bf825b048200248b8847b0eca147c06180450ce20a041e0801d069603fa00ecba5092e1cfa005c019009600140b6825b0016147c2a4400b80be002c0028199003e163c2d885b50ade15b424d88411781002e00c804b000a05b412d81990b4e007c02f800b06e2163c3b68003110a221c44590fb0faa44043e9843b0f2a1e4c3ff8963176a1adc35a851f0e6221045e0856d06961e043bf80590ce217dc072804d00522e8c13b849701ee12c400e8099012a0e4c1d581670f8d0116125804d07660112039c8411749017e00c804b000a05b406280050032012c0cc901700be003c25085a7003e0dc42c7800309ce1d9428f8051157641c4443834b0d5a44040ec926d22e2068c2a9405f8032012c00f8005000605b40cc80c5202e1d9428f823c80b30d2c1b88885110e43ec88087950f261dfc3c086b70d6a1cc4389839a808b00a4111401f800a007c3bc8019009605b403c8019009610a400285a706f2011c02c8003003e0d2c2b6816d0eca147c0288887111644043e987810ce20134127802904ee12ec02f8bc3094209040e98565008a029a02fc07b0032012c02680290afe10a42d3816d04a206a404880c308b613241d981db234e3c9a02cc0050006007c0238019009605b412d874d0eca2af2023c1990009007e00281990032012c001816d10822f143b2825b1ac5005e3b280c4800b00640238059000a2fac560858f003e2fa40258017168a1d943a28be3178e0e3c11a8bde802f0164023801917d6007c5f4800500960d2c2b68ac1002e02ac5ef81d7110e44043bf870f06ae017c2a48529109d017e42180bf17b9016602c823a80b700645698bfb00961ffc3b287d5184a221c1c781d7182501660b580550366017c2b68017008e016402d80a904520154055805100620d5c1b8858f094201cc5e48bed17de) (ReplayFast.packedGroup 6 0x23c00f8b5f00f614ac2cc8577096e21043558b691b36096c8b28b610cee3caa00fc07f0a560dcc03f84a3003d023e5548b63025201745b5859706e601bc5b3818d0fe6239c9ef82250b962d6202ec06f04ea2d8c5548b6700fe16743d58b5d0b2a112c1bd872f019a2d6c2988da70e4e01349ce805d16bd01be3a5807e809b09fc0268039017d0136026871f00c1013601180f704fe066c5f4402381fe03dc0498285051609fc011808f009a0674037404d833a061c2cd849f08520344970810508b244cc91b855b23be18d400c804d1dce0f1a068cccf06e62bdc0778429093e166c2cb81871756009491b80c31b3212648cc8cae811f09fc07b8023030e03fc049828505161dcc222837b1eee06742ce863300de15e436192fb093e023c3519137286e44cc2ad84ff0e520f1a047c579050a040497d406f96f603bc57b8cb90ba202f4249867b26163da43f284a30fa60a646574023830e03fc142828b04fe0d6403081c320e615ec2cd802315f201bc04780f1094632c40e18cbb013e06745be817d0531023e0e1827f00462be4049828b050a03fc0c3806120e601bc65d84930186067426c8b7c804741cc0e18061030e0a14145827f004601be97d819d004a50dc267915e804b10a424f859b01f9008e142907300c2182c14586a5085e166c2bd83590ee203fc049827f0046067405e802501e2121c25185c1020601bc5b88ca926161f7c3f290ff0fa65064079814b029a3d6a037c37300f603cc3e787d121fe1f54a0c92f300de4c2c20f8b7480df2dcc659834d02ea05246d786ce804b10bc2cd80c325721fc43e981a9004a49e42e1806f250a130a012c487094608cc3a88ca8804741cc030860b0d4a10bc33486650ce215ec3b88aef11fa165c1b9859b033a02f455581812616082c3ef90ff2832063c9798121024a030c02b80d1011e168425f87c90046009418c40ff81ee024c142828b04fe310456a81c320e615ec0cd8bc701fe30e4249859b18860d640ce8b590ea215cc11980c301e2128c61b82510fa249fc3ea817b186503fe621859706e6166c24f84290a6a30dc24c807b25ee030c07ec55b05ea120207bc093050a0a2c13f877901fa2b540ce8b590b36066c5e3810d18861dcc1bd80f70af24bec24f838b020219c426f82b501fe44da07bcad516b21de407b85d1017a30e4249875127f63da43f284a30fa6094461b410d8b72386461c4105893e15e429b92e0811314c404441038ea2026c5b940ff8ef203fc214849f25f6166c048923708ea50dc89992db0a7619b48f4855b168a1dcc7bb84ff247e0024100812922b60be40f48e1081fb024c33c8779050a0a2c13f8577033a066c081859b0e524bec24f84290052149408280fd034e457a07ec59b23b603f40ed41059da60b42081c6790ef2174405e8f710ea22bbc9918b7281ff173c83040fd88fa4c040379284812709fc1458285012621046658445199a2bd40ce80ff16f1024e2bb828b04fe0a140ce8b79012633340e18ccb0ee630fc57a859b01fa4bec25581018852127c22a845903b503f66658c3f15ea2de404d80bd01fa17447b84093851609fc5bc878d23be2bd414280ff19960184839857b0336199417a86a50ab64beca1b84cf012503fe61f809b26524b6c3ef80fd0ac2066c5f340fd81ee30fc33f8cb681ef19e433b8c3881df2bdc5bd809b188103967f5901d028e42d206fc0e501be055c0aa8ee881cb3bcc80681531f55038e1e18bcf0cf2306a06dc0ef1831035e13f8e5a81a739cc76181571b3501de03b8097908201b203bc0cb281a032c0cc80a1018a02642c1830d024e0d2c3bc828f06d60144a0c82a70fda1fbc004881f104e0bac0e780770212510438782bb03620a2c38d4077851e049c18694190fda207c0ac82b900ee06c42034049816601b433b80aa8063025c018819b17ed00c658280311712025c0248d010386111467f86ad0aea050c64a80d501a6313a06ac0c906de430408a91ee81a701247968d008007000c99540cb800606d201cc0030071031e0019140818b000c58840bf80062bca05ac003198d02ce0018b368163000c6a840ad80062ef2055c003164d02a60018d08814f000c69240a58006356a050c003159902660018b02812f000c67c4095800633ea043c00315c102160018c8080ff000c5b2407d80062e8203cc003156d01b60018b3880bf000c6a7405b800630a202cc0031a7d01560018d6880a3000c59d404f80063502025c003163901260018cf900622e24298884125f633fc67593fb0fbe43fc1179419276a33cc08f8cd5008f1d240ef4045869a098a01ac4d325f500c6001819d19f100b61b985970bb223843f69305031a1cbc06b401f8b2e1a1a00ec60322e900663ba87770359005e23984fa802b199c0c5400f8b36159a006c0030bd100160368003835e000c00c800500964e4400b400b9bb20112002c00b001e1de400f858f002a00c400e8005005a313c90c8235042a146c0064005803a007c00a800f0062040c2c7856d00160014001849b264616cc2aa8c49110e222c33887d522021f4c42c93f725c6444408480910e1e4ef41cf83a903ca148c03d83f50daa09fc0d4827308ae030c39782911889007600a801d001d00c600a801f0b1e003c3bc800b00322c14025801d15ae19e410280a125b5005600f858f001e)))) (q (q (ReplayFast.packedGroup 6 0x34340e18d0f00922e3c0cd8bfd009a31540118d0b0f4e341405e930b0fbe43fc25386372572326c06182830d821e7c37e81f304e1008e0268c55161602a40208d0d0386343c0cd8bfd0046014c3828c9a80a702a497d851b20e61a240e18d0f17fa165c030857b0ee2014c980847d0186035c1dc8477002e4ae42588d07114a23ba029c6cd03f9008e054819b17fa2c2c0268c5500922e3c0208d0d0da641cc030860b1a0a1a942b984930e9e199433488c31936030c0118fb6809b02a40208d0d0386343c0cd8bfd0b2e01245c78b0b1ff23ecc6858d0518ee08e464d4049833a02a2020c0a9008206745c74041961602a42ba80411936012462a93290fbe43fc0cd8bfd0c6e035431d8d0e8093010464d80a9161601340248bfd0c6e0c5c9ef87ed1a0a342c3ea8699047e4b8a026cf2d1a1d01060208c7718a901060208d0b26462c2a024c19b015101063a580a88063334c1db400d833601f2005c077000500161a986408007002c0028003033e01e400680991e5a014401880c500b20a1c05f86b30d2e2384420838100d9003607e800b8c96000a002c003033e01e49e180e900a200c4006800500da010402688e1207a02fc1438099021e113c338800b009101363ea873928c60262020c0e900624f0c028806d06a215d4006804d207a23843ea91010efe1c3c0208fbf013100160cf800301d202e40654003812e000c0028031010e067c03c8053017e4f0c028800d233a40f2029c24d0006067c07080530d5a01348b04053833e021c00280310006038403c824d27860134028800d1076233c87d878f0e5e0a42001c005019603140cf816d000601442d480530156464c060877308a610a432b8725274a13143b44053800a00c404380790e9e050c05f4003800a00c4043819f00f2014c036837901ba000c6d3874f0099014e33c883b0b8e113c46780ab021243ec7da8080800b021c02a8051033e05b403c816306f200143978053284e0264099828b0cb650946d980bf0ec21d9c193832d00da0dc40a087b9060e02ac0f18195021611b2029c005033e015402880c50e6a0162002c19f00aa014400686d300f2016c05f861b013204cc00280c506da0a3c186819700a5016e0cf8379010e0154028876d00f20d340b1820906e20a2c32d8db31b4e01b404c81410aea518c05587df0fd2394c46d80c5094203ea02ad2e7033d014e470882505d900362c98058800b00140188841014e016c973806d0062003404a828f033202b41a4810f02c60154078836d00a602d404e832321ee05d49418091013602c42748084813b00c4006809500da014c05a804d2901014e02a836d01e20c341478199015a0d240878031019a0214144835501fe081c04e81750fbe208c3798053014902760428091013a091c06380b081ff0d2414780f100aa0db4066808502c60c8c0d590f7036205d49418091274602c2066c163013608243f3405980a6015a002c031108203fc053812700da001404a830d276a1fbc3ee8597019a1cbc3fb80a50cb607543b380590a363c4a07fd40d00a900c601880fd8546032a018c031000a01fa047c08f025e3442007c5790852003a04fc21b013e489404d8b9c815f02bc7d4814f1f85027e04f922481f315dc71240f7a03618647f340f39faa03be0a4901080a700e4029409f813a027c00f40539082066403c80ef0132043c31180c5051e0c34029827500a20db4055806d0aea058c1a5876b27ee113c71185c70fbe19c402481b1010e20b41aa828926f903c63b6876b00a903be002816d04b6066407783530a9503be0558087033201e498587e911b6410c93f806c81a304ec08840b3827e229406f4093a016174c786408f825e049c60a405f8c22142a023c05f008e0d7c6a9808f1a9202cc60c8129012635541b98593033a2eb491581090e4e14c452784e10ed204fc20980de811f017c8a180931aaa023c68a836d01de354c068805f008e165c093819d175a48ac08485770e4e4412047c05f033630640778d53008e024c6aa84bd011d03be02f835f008d0346292805e8167066c02f404780be02cc08f819b183204a46a48127008e3452059c0310126355402f819b033a30645d683730b2e10fc38c409380be066c03f8093028632da049cc1900be06745d681c31aa615d42ce918f0d5a03547968c70811f06745d6407f80fe023c567407f8126015c2ca807f0166034459f85f90e5e03342e48b1281a3024c02b8841167a01fc1b980d10e7a2ae2068c19d0165024e05980f101262c4c093836b10822cf403f80b30aea043c2eb922b0e5e165c2fc8b3e812702cc4208b3d00fe14ac3a4819d0ec613b455c407f8062024c03f8b3f06e6165c05980d101de03c60ce8ab881df02cc1af8b3d24560424393853105a61da40fc80de81a3049c0948b130a22015a049c11f030e01fc59f83730b2e02cc1af8b3d012604fc0ce8a4f04062ae2049c07f167e0dcc2cb80b306be2cf40ce8ab924560424393931280ff023c56780b3033a2ae40e18b3d06a6050c57a836f00fe2c4c8cb829700ae1654094922b0212090a03fc08f159e02cc2ce918f033a2ae40e18b3d06f60d4c03f87ed0faa4b8c048838d050a1e0c594849f0305023e0cd80b280ff4cd4037c27500ad017607c85312035007e00f8b43033601fa00fc07f155201bc5b3805d16d6) (ReplayFast.packedGroup 6 0x2040428046813f14c43b4409da13e42b40028f0c8137422c846805b2129008601091a6806f00dc1d34099813201cc00290be81333c7402d8f18812f4204841805b210d01fe023808500fd025604a805900da3c6204acf1d00fa42fa018c3f909a200c41e340938ed251040278106801700fc1db85cf001502460ce8002811b066c00140519e223c34028807b1e1e1344784408b80923c3a03ac57700e902261e483a2800b0f9c002408787ca0012042c48d0009020624c800480fb0f8c002407b87c2001203cc3ed000901de290800480e70f6c002407187b20012036c3d7000901ae1ea800480c70f4c002405f879e001202dc3cd000901661e5800480ab0fc4002405387de0012028c3eb00090076372801c803300641fb404f8c0e033a026c0210d4d012e0e1800880930f7c0024015802a024a022d06b0011010e01c8002808301ec002403581c6036a013d00f21620534788401b804e006c06f40178b7a005a006c03f0019009e06f870b029205347754015802a055c69340238916001200dc147029e052c77640159e3e053c77b400da40e017c1db400b80d2117c07c83c68007000c00592c7001a005402b400d84ea003200ac00309ce0034005835d02321c9c0cc837b027e023416981f5071900360288003001603140cc80a125364f8c02b400b8006002c1ba8357284a032a002c04b03362104002801500960134006801b19c614c401193fb0091008e0028afc80370054026800d28c6012c7df85730dda34ca002c041004649fc0258b21009e34cc14b83530036001401a82ce8037008c93f804116420fa400a804d001a009c00d8109008a0a146344027804e010c11b80b702e2022c2fd401b80460d4c14b87470082006c93f83e91642013400682ff1a8e014c04d8c6904f60a2465793df1a85014e00d8041004649fc6a3837320aa009c0d883e9052e0dd4026800d02c6014c634834d1b7217ec1038221038e202a029cdb90459013e00a804d022e0032020c02300360fa414b8353002a013400693f7021200143a384bd002a012c1ba82ff0aee013400680411646166429286ab265231ac069822c8047012c044804d001a0054011810927ee49fc025804f0a4a2c8494192fb1a65013e025857706a61c9c29887690ec618bc3aa829b0e120b3c97d82ca8047008c025401b80960054026800d00363044a318bef27ee0424011c5770e4e293c29894410ed20b4c0fc80b28037006c93f8bee80370054026800d06923efc087857302ea302c7d980551799005602580150036066c0118bee8037006c02581c3002a1f7c87d90ff00463394a0c9305045e047c39781df19b9008e025835f0037012c00a87df21fe008c273801b00a6012c3ef90ff0046139c00d819b182214c40cd8727009e303c07a8bdf00b22f3414281bd26990166026800d06a21f944078679209a015604d8ac6809f196c3b4402380460024027804b002a014e0cd8bee809f012c29587e5101e066c3868c11009e04d430d8c0b17be2b1c1578bcd0512129c068404f809a003460883510fd2236c97d80548047012c00a87e510ce1f7c87f804d001214ac13a804f00464ed41b59195024e351c5918ce5031215040648cb125f6186c1438d351a8a1ba40d2404f809614ac3a48767009e0fa40f8883e809f1d2413a804b002a1f7c87f80d919c900563ef90ff00960054420804f0012006e99a822f0035013e025819b1082005402787e911b61f7c41190fb009a00346088c0f181a014c02086f3278220ec0118bdf0dee2f32029c04b002a303429887df104617e422285c90e5e008c05d828d17bd006e01185c90081005600a80230096013c026800d06921fa446d87e3104214ac00d820d0e1e0184029819b00ab303c605905d1821014e3f18821009a0034106870f0fbe208c39d82be8037006c025401580960dd400a852b0e921d9c3b1860511a200640f88803065615dc16f876f0025005629587490ec60c1419c85770029013e3a5804a809b0674025c0390095012697d8cda80830104006819d009d010602088411a8d010669d804919ca013c0cd8c1300822c8a024c04f0aea0d44a3187df0fca43fc407819b0a62304c2ca8129031a33c418d8cb118ee2c8c635874b25f635141138d34808304a42ca80f519624d0c3f687d5008249fc6a3404181ea32c41b79329245631ac084828502ed007e0e280a315910036039807d001a066c5a5400d80fa061c0068b9f003e008c9f18ba7088a1674096813f156201047bd846f06c5007e0068b9f0b2a00a403e83750b922e9c1b9822f0fda1fc43f99101102e239c3c9872f1562007c4018049052e2e041a585310ec61c3c3bf857125f62e72024c187060a0c1c0e78071027a05bc1a1825d040e2dc40648254803f01f40068b9f0b922e9c11787ed22020d5400f90430dda2e72020c0c902862dc2006c07d0a4a1de40248ba3001a007c33c8041017a174404f8f7080834bec03e400d80fa00340208ba700922e8c97d8b4b15624f7c5b8837704f6083c69e88cf173a31341438b80809301f42cc9303173a01045d3800d1696012400f9043119e155c2a79310809301f45588b4b051231dc5b880c91fde3fc4356872f094e448c035806301d5010603e92fb001a0dec03e84450d5a4e7c5d18ab116962e740a182cd16e1008e58580a90082)) (q (ReplayFast.packedGroup 6 0x3f7c02c8fda802342ac02c90a4800707ec31f802900d23e0c9238e5b0082005c2f980c70006051c076400b800e000402f8069246a17840008005000e017c03492350016051c008807b21490046000800700be01a491a80e48017002c7ed400f82923f6c0248fe2801701ec7f54001801602dc0078007007e020c033927b07fa004400580050002005426780270bc204ac00c8fdf00d600ba00cc147215642ec0129078802b001c01f927b07fa002c05f400f800e00fc1fe800b001e01947fa84d1006e152403b80150289003e00780068023001c8b5800f807e0ff4062400b80ba001c207803f000a0ff4041801100ce024404c80651fea45ac1db804500ee04ac30890e721a641fc83791ed007220043fc81b900663dbc12f8fe6800f015c0374005801e406404c800f203201fc00790190086001480e800f20323844709808700e20154809901500163bea002c00f2032001420c8413202602a4003901b00b6006c80a4007801e017480c4005801e406402e800f203201fc77d8e111c26406c00280732026405400380a70e85003e027800f20263844709801d0032405403180c920350066011801d001e404c7088e1309063bec03c8018804700740079013203a014c0358efb2546405200ec0ab0161003e00780490033015c80d400f803a02342198061073e121c7088e1300463bec0158051080a405401890210c5a02a41858429001e180c93c81ad00321c1c81290230c4e17f41dd921d011100c600e843300c218941dd884b200e44f40fb8f491ffd008e00e8061083602c200ec061090e012c018841b081201b401180b3008e023c5fa8435003a407a036c0610cba00c602580490062406a030c487016a0342028d01b016a0122025c04b1df601f405380b2809f012c24380948097121c05a804b1df6014c03e806d203a404c80a80b7000d012e05a8031890e012c018901304920342025c487202a030c03584132039008e36980b50045010e02e901a8037406c00d840300763ec40aa901080373844709901b1df6001402a9013203a028400d402780c20022012c0cd23d9005603590e4801b0094006801b004e00540218079009e0142013c025001a006c03b804b004e013c04b814d000a402204bc0a71afa35fc3a18548809701c402a80871e1635f46bf80cb1e1100960068099003600540218079098e35f46bf800e801b025c0328077007e49ec05680af00960024145827f07162064012800c815f00fc041806703fe45ac0468065001201147d9927f02d102b61fe80b90825025e077809700b6021c8558069246a3f4c0fd80ae812f40240a48fcf246a01a406081fb012d0276052813e8117022c869406580ca02b2045c09d0116431a02fc0cf00bd034680c807b2039030e0619014819f033c02c807b21a9017e862805f21bd033e86290bf00d6432202fc05f21a10286050804e819b443c01940cb8152117c8f5403180d200fc01840c787fa01a49238fc91ba2373c7e68fc51e723e0c024843700823f2c00180e7002e3dd2017c3b9005e3f246e88dcf1f9a018c0638fcb08260326260800e805f0ee40fd81ef03ea3ef47f08fc11fa6018c064862b1fca133c01f91a71fd249ec7d785ff0566389c40087f91e8e06dc017821b1e7602e416040c9819201ac03d8fd681933f7402c8fd8818f3f1402c8fc6812b02a405380948187404c02c90188063220401840c18182030a056c0ad014e1aaa062d27b0171030606090b100b6428a060c3b900be0302061d0a9213a021c85340c1a14201c484e409d80be016c872408b80e24322021c09d008601f404540439e1201e4850402d805a010a018c0310085002e005804280eb01d402140938126010a05fc1930085005e00b8042801b0034021404b8096010a007c00f008502ee1b18042804b009402140b98ab6010a05bc2df008502d639480428027004c02140b38bc6010a030c061008502c697d8042815b166402140ab8a5e010a054c59b0085029e2bb8042814b066c021409f894e010a04cc49f008502562e18042812316fc021408f8af6010a046c5790085020622f924880ff128c021406fa7ae16ec0ab889c80cb1494021405d8b82010a011c0810046000a02bc531008501068af8042800f43cc0038ff4807b06740214023804601fa01cd0e921b201c4876402d86a61c9c14b83e9013e07dc1674003805a2cb40468ac9000616540374003800600b459681c3165617e40488ab3011a2b242e4827505ae2c34047901106d60172016c03915fe49fc595803d161a000c0468ac901222acc9f1802d00ad00f601c8aff01222acc04684bd159100e618e808d1592000c01e8b2d0b9209d458680570b2a112401c403d811a2b24001803d00ae06740168ab2807b0234564859706e6000c094843f007306745594037a15600dc78e804102ae054400190d31fbe1704268809521a100de85580a521a602647ef8147202a01948d39247007a00fc7b29067217e180479b87fb22d200e400185c121a210dc01b4039807e42fc01c85c121a201ec0534099a1560294869803b246a134493d8011217e3e8412f8f650132039c86885c10071026604c80a7a1aa07ec84640998132000c03d8848813342ac1cf90d3013202960aa814f1fbe100480a40a3a16a429402f90aa8143111c8f540859e7a3db40a78f5c8103) (q (ReplayFast.packedGroup 3 0x3682001c0a900ae000c3a487630ece2ecc32d88d1014e210405d83bd096e004c04080b108ce1744447400380ae02c405480050006027c05d4005807a2ecc05e4003976602940028057007a210400485d1000e02140018034800f007c0018008800b001402b80b500421a3a002c03d005a0132001c1290009000605a800b000600040038005001a00ec20180a3029e0174045400d8006001402e80f7029e03ca005c00300ba0034002800b01ed003600381fb0076000c20180030002017404d400b829e0032001c001000e002c0fd8003246a01a4849908b00b24232001c00700160004002800f0bc203dc0018011028e) (ReplayFast.packedGroup 0 0x405480bb00fe015c05880a5014e000c01e809d240212dc04980750e4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33847 : (runProg 6 (evenMask 217) (s33847,get4 s33847 0) p33847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h72 h76 h80 h84 h96 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u92 := (R u124 (R u96 (R u84 Z1457 84) 96) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33847 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7323,(R u1 Z5 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4419,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1850,Z5252,Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6270,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3741,(R (R Z7633 u24 24) u92 92),(R u84 Z183 84)⟩,⟨(R u84 Z1234 84),Z4687,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2027 103),Z5501,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2757,Z6541,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),(R Z3996 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R Z4832 u72 72),Z1406,Z1406⟩,⟨Z2224,Z5649,Z2224,Z2224⟩,⟨(R u49 Z2895 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z712 80),Z4202,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1592 93),Z5117,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5990,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3182 u64 64),(R Z7084 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R (R Z7394 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1116 u24 24),Z4465,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1870,Z5299,Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z6366,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z264,Z3794,(R Z7690 u92 92),Z264⟩,⟨Z1304,Z4730,Z1304,Z1304⟩,⟨(R u103 Z2059 103),Z5527,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2781,Z6574,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z513 12),(R Z4032 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1477 29),(R Z4866 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2251 12),Z5697,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z2985 124),Z6857,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4239,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1733 u42 42),Z5152,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u109 Z2420 109),(R Z6053 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,(R (R Z7144 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1142,Z4507,Z1142,Z1142⟩,⟨Z1947,Z5429,Z1947,Z1947⟩,⟨(R Z2649 u60 60),Z6444,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z3852,Z7742,(R Z299 u72 72)⟩,⟨Z1332,(R Z4770 u72 72),Z1332,Z1332⟩,⟨(R u106 Z2164 106),Z5575,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2823 103),Z6648,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4136,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R Z4903 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2303 45),Z5782,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3031 124),Z6946,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u84 Z922 84),Z4347,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u103 Z1797 103),Z5188,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u80 Z2479 80),(R (R Z6168 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3359,Z7221,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,Z7533,(R u1 Z104 1)⟩,⟨Z1179,Z4599,Z1179,Z1179⟩,⟨(R u103 Z2006 103),Z5453,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u49 Z2682 49),(R Z6500 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3882,(R (R Z7811 u64 64) u128 128),(R u103 Z346 103)⟩,⟨Z1369,(R Z4808 u72 72),Z1369,Z1369⟩,⟨(R u106 Z2186 106),Z5613,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6719 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4172,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1534 93),Z5093,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z5859,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R Z7000 u64 64) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u84 Z970 84),Z4386,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1830,Z5226,Z1830,Z1830⟩,⟨(R u113 Z2515 113),Z6216,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,Z7266,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7343 u92 92),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z4432,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z5257,Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z6284,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R (R (R Z7642 u24 24) u64 64) u92 92) u128 128),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),Z4694,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2041,Z5508,Z2041,Z2041⟩,⟨Z2768,Z6548,Z2768,Z2768⟩⟩,⟨⟨Z459,(R Z4004 u72 72),Z459,Z459⟩,⟨(R Z1410 u92 92),(R Z4837 u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2232,Z5667,Z2232,Z2232⟩,⟨(R u113 Z2933 113),(R Z6829 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4215,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5123,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u109 Z2365 109),Z5998,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3208 u128 128),Z7089,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,Z7491,(R u1 Z38 1)⟩,⟨Z1120,Z4474,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5305,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2590 49),Z6392,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z281,Z3810,(R Z7699 u92 92),Z281⟩,⟨Z1311,(R Z4753 u72 72),Z1311,Z1311⟩,⟨Z2068,Z5542,Z2068,Z2068⟩,⟨Z2785,Z6584,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z519 12),(R Z4043 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1486 93),(R Z4872 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z5703,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u106 Z2989 106),(R (R Z6873 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4248,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u106 Z1749 106),Z5159,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 Z2424 109),Z6064,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3321,(R Z7176 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7516 u92 92),(R u65 Z70 65)⟩,⟨Z1146,Z4555,Z1146,Z1146⟩,⟨Z1957,Z5434,Z1957,Z1957⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6460 u24 24),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z308,Z3861,(R (R Z7758 u64 64) u128 128),Z308⟩,⟨Z1352,(R Z4775 u72 72),Z1352,Z1352⟩,⟨(R u106 Z2172 106),Z5580,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u103 Z2830 103),Z6668,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z569 12),Z4143,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1506 29),Z5061,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2310 45),Z5803,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3035 124),Z6950,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z926,Z4356,Z926,Z926⟩,⟨Z1818,Z5209,Z1818,Z1818⟩,⟨(R u49 Z2492 49),Z6182,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3384,(R Z7230 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R (R Z7545 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1193,Z4604,Z1193,Z1193⟩,⟨(R u103 Z2010 103),Z5471,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2714 113),(R Z6516 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z3886,(R (R Z7831 u64 64) u128 128),Z360⟩,⟨Z1380,(R Z4813 u72 72),Z1380,Z1380⟩,⟨Z2197,Z5620,Z2197,Z2197⟩,⟨Z2870,Z6748,Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4176,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1564 29),Z5100,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2329,Z5868,Z2329,Z2329⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z7011,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨Z988,Z4401,Z988,Z988⟩,⟨Z1834,Z5233,Z1834,Z1834⟩,⟨(R u113 Z2519 113),Z6238,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,Z7280,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R (R (R Z7352 u64 64) u92 92) u128 128),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z4450,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5275,Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3764,(R Z7662 u24 24),Z247⟩,⟨(R u29 Z1261 29),Z4703,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,Z5515,Z2045,Z2045⟩,⟨Z2772,Z6564,Z2772,Z2772⟩⟩,⟨⟨Z491,(R Z4015 u72 72),Z491,Z491⟩,⟨(R u29 Z1469 29),(R Z4844 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2237,Z5674,Z2237,Z2237⟩,⟨Z2953,(R Z6833 u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z755 80),Z4220,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5129,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),Z6008,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3233 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z7498,(R u1 Z42 1)⟩,⟨Z1125,Z4480,Z1125,Z1125⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5312,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2604 113),(R Z6408 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,Z3823,(R Z7712 u92 92),Z291⟩,⟨Z1321,(R Z4758 u72 72),Z1321,Z1321⟩,⟨Z2083,Z5550,Z2083,Z2083⟩,⟨Z2792,(R (R Z6600 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z551,(R Z4048 u72 72),Z551,Z551⟩,⟨(R u93 Z1490 93),(R Z4890 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z5757,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3011,(R (R Z6883 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z883,Z4314,Z883,Z883⟩,⟨(R u106 Z1755 106),Z5164,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6078,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3328,(R (R Z7187 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R (R (R Z7521 u64 64) u92 92) u128 128),(R u1 Z90 1)⟩,⟨Z1164,Z4571,Z1164,Z1164⟩,⟨Z1966,Z5441,Z1966,Z1966⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6480 u24 24),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3874,(R (R Z7775 u64 64) u128 128),(R Z323 u39 39)⟩,⟨(R Z1356 u92 92),(R Z4782 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u106 Z2177 106),Z5589,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2835,Z6680,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z579 12),Z4153,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1510 29),Z5068,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),Z5809,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,Z6957,Z3044,Z3044⟩⟩,⟨⟨Z953,Z4366,Z953,Z953⟩,⟨Z1822,Z5216,Z1822,Z1822⟩,⟨(R u113 Z2507 113),(R Z6188 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,(R Z7241 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7553,(R u65 Z128 65)⟩,⟨Z1197,Z4615,Z1197,Z1197⟩,⟨(R u103 Z2015 103),Z5477,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2734,(R (R (R Z6529 u64 64) u92 92) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3982 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1384,(R Z4820 u72 72),Z1384,Z1384⟩,⟨Z2210,Z5638,Z2210,Z2210⟩,⟨Z2879,Z6766,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4186,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z5105,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z5964,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7030 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1022 84),Z4405,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1838,Z5238,Z1838,Z1838⟩,⟨(R u49 Z2524 49),(R Z6252 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R Z7309 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,(R (R Z7376 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1091,Z4456,Z1091,Z1091⟩,⟨Z1863,Z5281,Z1863,Z1863⟩,⟨Z2575,(R Z6353 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z259,Z3771,(R (R (R Z7684 u24 24) u64 64) u128 128),Z259⟩,⟨(R u93 Z1286 93),Z4715,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,Z5520,Z2049,Z2049⟩,⟨Z2776,(R (R Z6568 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u106 Z504 106),(R Z4027 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1473 29),(R Z4859 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z5679,Z2241,Z2241⟩,⟨(R u124 Z2976 124),(R (R Z6847 u64 64) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4235,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z6024,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3258 u128 128),(R (R (R Z7117 u24 24) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z7503 u24 24),(R u65 Z62 65)⟩,⟨Z1134,Z4494,Z1134,Z1134⟩,⟨Z1940,Z5422,Z1940,Z1940⟩,⟨(R u113 Z2615 113),Z6424,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3830,(R (R (R Z7729 u64 64) u92 92) u128 128),(R Z295 u72 72)⟩,⟨Z1328,(R Z4764 u72 72),Z1328,Z1328⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5557,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z2810 u39 39),Z6632,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z558,Z4130,Z558,Z558⟩,⟨(R u93 Z1494 93),(R Z4896 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z5777,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3026 124),(R Z6905 u24 24),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4332,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,Z5182,Z1765,Z1765⟩,⟨(R u80 Z2468 80),(R (R Z6098 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3337,Z7206,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,Z7528,(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),Z4583,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1974,Z5448,Z1974,Z1974⟩,⟨(R u124 Z2671 124),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3878,(R (R Z7795 u64 64) u128 128),(R u103 Z342 103)⟩,⟨Z1360,(R Z4801 u72 72),Z1360,Z1360⟩,⟨(R u106 Z2182 106),Z5597,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2846,(R (R Z6700 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4168,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5088,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2319 109),Z5853,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3081 124),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4370,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1826,Z5221,Z1826,Z1826⟩,⟨(R u113 Z2511 113),Z6196,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3403,Z7251,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3733,(R (R (R Z7587 u64 64) u92 92) u128 128),(R u12 Z146 12)⟩,⟨(R u84 Z1228 84),Z4675,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2023 103),Z5495,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2749,Z6534,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z414 1),(R Z3991 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z4825 u72 72),Z1401,Z1401⟩,⟨Z2215,Z5643,Z2215,Z2215⟩,⟨(R Z2888 u128 128),Z6772,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4195,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5111,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 Z2357 109),(R Z5981 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,(R Z7057 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1031 84),Z4414,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1846,Z5245,Z1846,Z1846⟩,⟨(R u49 Z2528 49),Z6262,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,Z7316,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7325,(R u1 Z12 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4420,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1851,Z5253,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z6272,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3756,(R (R Z7634 u24 24) u92 92),(R (R Z189 u72 72) u76 76)⟩,⟨(R u96 Z1236 96),Z4688,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u103 Z2028 103),Z5502,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2762,Z6542,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),(R Z3998 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1407 u92 92),(R Z4833 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2225,Z5652,Z2225,Z2225⟩,⟨(R u49 Z2908 49),(R Z6821 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z715,Z4206,Z715,Z715⟩,⟨(R u93 Z1593 93),Z5118,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5992,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3183,Z7085,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R (R Z7396 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),Z4466,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,Z5301,Z1871,Z1871⟩,⟨(R u49 Z2586 49),Z6368,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z3799,(R Z7691 u92 92),Z267⟩,⟨Z1307,Z4731,Z1307,Z1307⟩,⟨(R u103 Z2061 103),Z5528,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2782,Z6576,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z516 12),(R Z4035 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1483 29),(R Z4867 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),Z5698,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6858,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4240,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z5153,Z1735,Z1735⟩,⟨(R u109 Z2421 109),(R Z6059 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,(R (R Z7157 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R Z7512 u92 92),(R u65 Z67 65)⟩,⟨Z1143,Z4508,Z1143,Z1143⟩,⟨Z1948,Z5430,Z1948,Z1948⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6448 u64 64) u128 128),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z3854,Z7743,Z300⟩,⟨Z1341,(R Z4771 u72 72),Z1341,Z1341⟩,⟨(R u106 Z2165 106),Z5576,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2827 103),(R (R Z6650 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4138,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),Z5058,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2304 45),Z5784,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3032 124),(R Z6947 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4350,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z1808 103),Z5189,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2482 u128 128),Z6170,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3372,(R (R Z7227 u24 24) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,Z7534,(R u65 Z115 65)⟩,⟨Z1181,Z4600,Z1181,Z1181⟩,⟨(R u103 Z2007 103),Z5464,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2705,(R Z6504 u92 92),Z2705,Z2705⟩⟩,⟨⟨(R Z347 u72 72),Z3883,(R (R Z7816 u64 64) u128 128),(R Z347 u72 72)⟩,⟨Z1370,(R Z4809 u72 72),Z1370,Z1370⟩,⟨(R u106 Z2187 106),Z5615,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6723,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4173,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z5096,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z5862,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),Z7001,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u84 Z971 84),Z4388,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1831,Z5229,Z1831,Z1831⟩,⟨(R u113 Z2516 113),Z6220,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,(R (R Z7271 u64 64) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7345 u92 92),(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),Z4435,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1855,Z5268,Z1855,Z1855⟩,⟨(R u113 Z2553 113),Z6286,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u96 (R u84 Z1245 84) 96),Z4695,(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2042,Z5509,Z2042,Z2042⟩,⟨Z2769,Z6552,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z460 12),(R Z4011 u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1411 u92 92),(R Z4839 u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2234,Z5668,Z2234,Z2234⟩,⟨(R u113 Z2934 113),(R Z6830 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4216,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5125,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2382,Z6000,Z2382,Z2382⟩,⟨Z3209,Z7091,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,Z7492,(R u1 Z39 1)⟩,⟨(R Z1121 u24 24),Z4475,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),Z5306,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z282,Z3813,(R (R (R Z7704 u64 64) u92 92) u128 128),Z282⟩,⟨Z1315,(R Z4754 u72 72),Z1315,Z1315⟩,⟨Z2070,Z5545,Z2070,Z2070⟩,⟨Z2786,Z6588,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z522 12),(R Z4044 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1487 93),(R Z4874 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2274 124),Z5704,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2990,(R (R Z6877 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4250,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z5160,Z1750,Z1750⟩,⟨Z2435,Z6066,Z2435,Z2435⟩,⟨Z3325,(R Z7177 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R Z7517 u92 92),(R u65 Z71 65)⟩,⟨Z1147,Z4556,Z1147,Z1147⟩,⟨Z1961,Z5437,Z1961,Z1961⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6464 u24 24),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z314,Z3866,(R (R Z7762 u64 64) u128 128),Z314⟩,⟨Z1353,(R Z4778 u72 72),Z1353,Z1353⟩,⟨(R u106 Z2174 106),Z5582,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2831,(R (R Z6672 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z573 12),Z4144,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1507 29),Z5063,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),Z5805,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,Z6952,Z3038,Z3038⟩⟩,⟨⟨Z927,Z4362,Z927,Z927⟩,⟨Z1819,Z5210,Z1819,Z1819⟩,⟨(R u49 Z2496 49),Z6184,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3385,(R Z7231 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,Z7546,(R u65 Z125 65)⟩,⟨Z1194,Z4606,Z1194,Z1194⟩,⟨(R u103 Z2011 103),Z5472,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2719 113),(R Z6520 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,(R Z3978 u72 72),(R (R Z7836 u64 64) u128 128),Z366⟩,⟨Z1381,(R Z4814 u72 72),Z1381,Z1381⟩,⟨Z2198,Z5621,Z2198,Z2198⟩,⟨Z2872,(R Z6753 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4182,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5101,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z5871,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7015 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1016 84),Z4402,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1835,Z5234,Z1835,Z1835⟩,⟨(R u113 Z2521 113),Z6242,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,(R (R Z7282 u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R (R Z7361 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z4451,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z5276,Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,Z3765,(R (R (R Z7666 u24 24) u64 64) u128 128),Z249⟩,⟨(R u29 Z1266 29),Z4704,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2046,Z5516,Z2046,Z2046⟩,⟨Z2773,(R (R Z6565 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u106 Z492 106),(R Z4016 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1470 29),(R Z4845 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2238,Z5675,Z2238,Z2238⟩,⟨Z2964,(R Z6836 u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z756 80),Z4230,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5132,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),Z6012,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),(R (R Z7107 u24 24) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R (R Z7500 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1127,Z4490,Z1127,Z1127⟩,⟨Z1924,Z5418,Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6412,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3826,(R (R (R Z7717 u64 64) u92 92) u128 128),Z292⟩,⟨Z1322,(R Z4759 u72 72),Z1322,Z1322⟩,⟨(R u45 Z2095 45),Z5553,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2796,Z6608,Z2796,Z2796⟩⟩,⟨⟨Z555,Z4122,Z555,Z555⟩,⟨(R u93 Z1491 93),(R Z4892 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z5759,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3016,Z6887,Z3016,Z3016⟩⟩,⟨⟨Z900,Z4316,Z900,Z900⟩,⟨(R u106 Z1756 106),Z5178,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6080,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3331,Z7202,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,Z7522,(R u1 Z91 1)⟩,⟨Z1167,Z4572,Z1167,Z1167⟩,⟨Z1969,Z5442,Z1969,Z1969⟩,⟨(R u124 Z2665 124),(R Z6481 u24 24),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z326 u39 39),Z3875,(R (R Z7781 u64 64) u128 128),(R Z326 u39 39)⟩,⟨(R Z1357 u92 92),(R Z4783 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u106 Z2178 106),Z5593,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2840,(R (R Z6686 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z580 12),Z4155,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5069,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2316 109),Z5812,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R (R Z6971 u24 24) u92 92),Z3045,Z3045⟩⟩,⟨⟨Z954,Z4367,Z954,Z954⟩,⟨Z1823,Z5217,Z1823,Z1823⟩,⟨(R u113 Z2508 113),(R Z6190 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R Z7242 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,Z7555,(R u65 Z129 65)⟩,⟨Z1198,Z4616,Z1198,Z1198⟩,⟨(R u103 Z2016 103),Z5479,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2736,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z3983 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1385,(R Z4821 u72 72),Z1385,Z1385⟩,⟨Z2211,Z5639,Z2211,Z2211⟩,⟨Z2882,(R Z6768 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z671,Z4187,Z671,Z671⟩,⟨(R u29 Z1569 29),Z5106,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2338 45),Z5966,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7039,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1025 84),Z4406,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1840,Z5241,Z1840,Z1840⟩,⟨(R u49 Z2525 49),Z6256,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,Z7310,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,(R (R Z7382 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1095,Z4462,Z1095,Z1095⟩,⟨Z1864,Z5283,Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R Z6356 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z261,Z3773,(R (R (R Z7687 u24 24) u64 64) u128 128),Z261⟩,⟨(R u93 Z1287 93),Z4716,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,Z5522,Z2050,Z2050⟩,⟨Z2777,Z6569,Z2777,Z2777⟩⟩,⟨⟨(R u106 Z505 106),(R Z4028 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1474 29),(R Z4862 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z5693,Z2242,Z2242⟩,⟨(R u106 Z2978 106),Z6848,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4236,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5137,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6026 u64 64) u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3260 u128 128),(R Z7123 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7505 u24 24),(R u65 Z63 65)⟩,⟨Z1135,Z4495,Z1135,Z1135⟩,⟨Z1943,Z5425,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3842,(R (R (R Z7731 u64 64) u92 92) u128 128),(R Z296 u72 72)⟩,⟨Z1329,(R Z4766 u72 72),Z1329,Z1329⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5558,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2816 103),Z6636,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4132,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),(R Z4897 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),Z5778,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3028 124),Z6911,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4334,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1788 u39 39),Z5183,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u80 Z2470 80),(R (R Z6100 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3341,Z7208,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,Z7529,(R u1 Z101 1)⟩,⟨(R Z1172 u24 24),Z4584,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1975,Z5449,Z1975,Z1975⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z343,Z3879,(R (R Z7802 u64 64) u128 128),Z343⟩,⟨Z1362,(R Z4803 u72 72),Z1362,Z1362⟩,⟨(R u106 Z2183 106),Z5608,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2852,(R (R Z6706 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4169,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5089,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),Z5855,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3086 124),(R Z6985 u92 92),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z962,Z4372,Z962,Z962⟩,⟨Z1827,Z5222,Z1827,Z1827⟩,⟨(R u113 Z2512 113),Z6200,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,(R (R Z7256 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3735,(R (R Z7604 u64 64) u128 128),(R u12 Z159 12)⟩,⟨(R u96 Z1229 96),Z4678,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u103 Z2024 103),Z5497,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2750,Z6536,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z420 1),(R Z3992 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1402,(R Z4826 u72 72),Z1402,Z1402⟩,⟨Z2217,Z5645,Z2217,Z2217⟩,⟨(R Z2890 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4196,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5113,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2358 109),(R Z5984 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1034 84),Z4415,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1847,Z5246,Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z6264,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,Z7317,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R (R Z7332 u24 24) u92 92),(R u1 Z18 1)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4422,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1852,Z5254,Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z6276,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R (R Z7635 u24 24) u92 92),(R u1 Z195 1)⟩,⟨(R u96 (R u84 Z1238 84) 96),Z4691,(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨(R u103 Z2029 103),Z5504,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2763,Z6544,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),(R Z4002 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1408 u92 92),(R Z4834 u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2229,Z5663,Z2229,Z2229⟩,⟨(R u113 Z2921 113),(R Z6822 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z722,Z4207,Z722,Z722⟩,⟨(R u93 Z1594 93),Z5121,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),Z5994,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),Z7086,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3574,(R (R Z7397 u64 64) u128 128),Z35⟩,⟨(R Z1118 u24 24),Z4467,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1880 45),Z5302,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2587 49),Z6378,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z269,Z3800,(R (R (R Z7696 u64 64) u92 92) u128 128),Z269⟩,⟨Z1309,Z4732,Z1309,Z1309⟩,⟨(R u103 Z2062 103),Z5530,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2783,Z6578,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z517 12),(R Z4036 u72 72),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1484 93),(R Z4870 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2269 106),Z5700,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 Z2987 124),(R (R Z6862 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4246,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1736 u42 42),Z5155,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6060 u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3319,(R (R Z7166 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7513 u92 92),(R u65 Z68 65)⟩,⟨Z1144,Z4510,Z1144,Z1144⟩,⟨Z1950,Z5431,Z1950,Z1950⟩,⟨(R Z2651 u20 20),(R (R Z6449 u24 24) u92 92),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z303,Z3855,(R (R Z7747 u64 64) u128 128),Z303⟩,⟨Z1343,(R Z4772 u72 72),Z1343,Z1343⟩,⟨(R u106 Z2166 106),Z5577,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2828,(R (R Z6652 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z567 12),Z4139,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1500,Z5059,Z1500,Z1500⟩,⟨(R u45 Z2305 45),Z5785,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3033 124),(R Z6948 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4352,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1809 103),Z5192,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2490 49),Z6172,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,(R Z7228 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,Z7536,(R u65 Z116 65)⟩,⟨Z1184,Z4602,Z1184,Z1184⟩,⟨(R u103 Z2008 103),Z5467,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2708 113),(R Z6508 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3884,(R (R Z7822 u64 64) u128 128),Z354⟩,⟨Z1375,(R Z4811 u72 72),Z1375,Z1375⟩,⟨(R u106 Z2188 106),Z5616,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2867,Z6732,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4174,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1536 93),Z5097,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),Z5864,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7008 u64 64) u128 128),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z979,Z4399,Z979,Z979⟩,⟨Z1832,Z5230,Z1832,Z1832⟩,⟨(R u113 Z2517 113),Z6224,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,Z7272,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R Z7346 u92 92),(R u65 Z22 65)⟩,⟨(R u29 Z1051 29),Z4436,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1856,Z5271,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6288,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1254,Z4696,Z1254,Z1254⟩,⟨Z2043,Z5511,Z2043,Z2043⟩,⟨Z2770,Z6556,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z470 12),(R Z4012 u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u12 Z1416 12),(R Z4840 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2235,Z5670,Z2235,Z2235⟩,⟨Z2942,(R Z6831 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),Z4218,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z5126,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u45 Z2383 45),Z6004,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z7092,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7494,(R u1 Z40 1)⟩,⟨Z1122,Z4476,Z1122,Z1122⟩,⟨(R u109 Z1906 109),Z5308,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3820,(R Z7705 u92 92),Z283⟩,⟨Z1316,(R Z4755 u72 72),Z1316,Z1316⟩,⟨Z2073,Z5547,Z2073,Z2073⟩,⟨Z2787,Z6596,Z2787,Z2787⟩⟩,⟨⟨Z531,(R Z4046 u72 72),Z531,Z531⟩,⟨(R u93 Z1488 93),(R Z4875 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 Z2276 124),Z5707,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u106 Z2991 106),(R (R Z6880 u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4251,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 Z1752 106),Z5161,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2456 u64 64),Z6068,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3326,Z7181,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R Z7518 u92 92),Z88⟩,⟨Z1148,Z4567,Z1148,Z1148⟩,⟨Z1962,Z5438,Z1962,Z1962⟩,⟨(R u124 Z2659 124),(R Z6472 u24 24),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z317,Z3868,Z7770,Z317⟩,⟨(R Z1354 u92 92),(R Z4779 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u106 Z2175 106),Z5583,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u103 Z2832 103),Z6673,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z574 12),Z4151,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1508 29),Z5064,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2313 109),Z5806,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,Z6953,Z3041,Z3041⟩⟩,⟨⟨Z934,Z4364,Z934,Z934⟩,⟨Z1820,Z5212,Z1820,Z1820⟩,⟨(R u49 Z2505 49),(R Z6185 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3390,(R Z7232 u24 24),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7547,(R u65 Z126 65)⟩,⟨Z1195,Z4607,Z1195,Z1195⟩,⟨(R u103 Z2012 103),Z5475,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2720 113),(R Z6524 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3979 u72 72),(R (R Z7841 u64 64) u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨Z1382,(R Z4816 u72 72),Z1382,Z1382⟩,⟨Z2199,Z5623,Z2199,Z2199⟩,⟨Z2876,Z6757,Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4183,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),Z5102,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2332 45),Z5954,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7017,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1019 84),Z4403,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1836,Z5235,Z1836,Z1836⟩,⟨Z2522,Z6244,Z2522,Z2522⟩,⟨Z3462,Z7307,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,(R (R Z7369 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z4452,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,Z5279,Z1861,Z1861⟩,⟨(R u113 Z2558 113),Z6350,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z250,Z3767,(R (R (R Z7672 u24 24) u64 64) u128 128),Z250⟩,⟨Z1278,Z4706,Z1278,Z1278⟩,⟨Z2047,Z5517,Z2047,Z2047⟩,⟨Z2774,(R (R Z6566 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z502,(R Z4025 u72 72),Z502,Z502⟩,⟨(R u29 Z1471 29),(R Z4847 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2239,Z5676,Z2239,Z2239⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R (R Z6838 u64 64) u92 92) u128 128),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4231,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5133,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),Z6016,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3235 u64 64),(R Z7110 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R (R Z7501 u24 24) u92 92),(R u1 Z44 1)⟩,⟨Z1132,Z4491,Z1132,Z1132⟩,⟨Z1936,Z5419,Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z6416,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3827,(R (R (R Z7722 u64 64) u92 92) u128 128),Z293⟩,⟨Z1323,(R Z4762 u72 72),Z1323,Z1323⟩,⟨(R u45 Z2096 45),Z5554,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2802,(R (R Z6626 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z556,Z4123,Z556,Z556⟩,⟨(R u93 Z1492 93),(R Z4893 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2285 124),Z5760,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3018,(R Z6889 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z901,Z4318,Z901,Z901⟩,⟨(R u106 Z1758 106),Z5179,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6084,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3333,(R Z7204 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3653,Z7524,(R u1 Z92 1)⟩,⟨(R Z1169 u24 24),Z4575,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1971,Z5444,Z1971,Z1971⟩,⟨(R u124 Z2668 124),(R Z6484 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z340,Z3876,(R (R Z7786 u64 64) u128 128),Z340⟩,⟨Z1358,(R Z4799 u72 72),Z1358,Z1358⟩,⟨(R u106 Z2180 106),Z5594,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2841,(R (R Z6688 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z581 12),Z4156,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5071,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2317 109),Z5813,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,(R Z6974 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R Z958 u20 20),Z4368,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1824,Z5218,Z1824,Z1824⟩,⟨(R u113 Z2509 113),(R Z6191 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3397,(R (R (R Z7247 u64 64) u92 92) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R (R Z7560 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1199,Z4619,Z1199,Z1199⟩,⟨(R u103 Z2020 103),Z5480,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2743,(R (R (R Z6532 u64 64) u92 92) u128 128),Z2743,Z2743⟩⟩,⟨⟨Z406,(R Z3984 u72 72),Z406,Z406⟩,⟨Z1386,(R Z4822 u72 72),Z1386,Z1386⟩,⟨Z2212,Z5641,Z2212,Z2212⟩,⟨Z2885,Z6770,Z2885,Z2885⟩⟩,⟨⟨(R Z692 u16 16),Z4188,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5109,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2339 45),Z5968,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7041 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1027 84),Z4407,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1844,Z5242,Z1844,Z1844⟩,⟨(R u49 Z2526 49),Z6258,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,Z7311,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3563,(R (R Z7387 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1101,Z4463,Z1101,Z1101⟩,⟨Z1865,Z5284,Z1865,Z1865⟩,⟨(R u49 Z2577 49),(R Z6358 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z262,Z3774,(R Z7688 u92 92),Z262⟩,⟨(R u93 Z1292 93),Z4719,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2057 103),Z5523,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2779,Z6572,Z2779,Z2779⟩⟩,⟨⟨(R Z506 u76 76),(R Z4030 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1475 29),(R Z4863 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,Z5694,Z2247,Z2247⟩,⟨Z2979,(R (R Z6855 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4237,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2411 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3261 u128 128),(R Z7126 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7506 u24 24),(R u65 Z64 65)⟩,⟨Z1137,Z4499,Z1137,Z1137⟩,⟨Z1945,Z5426,Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6436,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3847,Z7733,(R Z297 u72 72)⟩,⟨Z1330,(R Z4767 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2819 103),Z6640,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4134,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),(R Z4899 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2300 45),Z5779,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3029 124),Z6927,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4336,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1789,Z5185,Z1789,Z1789⟩,⟨(R u80 Z2474 80),Z6144,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3351,Z7209,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,(R (R Z7530 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1175,Z4587,Z1175,Z1175⟩,⟨Z1976,Z5450,Z1976,Z1976⟩,⟨(R u84 Z2673 84),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u103 Z344 103),Z3880,Z7803,(R u103 Z344 103)⟩,⟨Z1365,(R Z4804 u72 72),Z1365,Z1365⟩,⟨(R u106 Z2184 106),Z5611,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6708 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4170,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5090,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3092 124),(R Z6987 u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4374,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1828,Z5223,Z1828,Z1828⟩,⟨(R u113 Z2513 113),Z6206,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,Z7259,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3738,(R (R Z7611 u64 64) u128 128),(R Z164 u20 20)⟩,⟨Z1231,Z4679,Z1231,Z1231⟩,⟨(R u103 Z2025 103),Z5498,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2752,Z6538,Z2752,Z2752⟩⟩,⟨⟨Z429,(R Z3993 u72 72),Z429,Z429⟩,⟨Z1403,(R Z4828 u72 72),Z1403,Z1403⟩,⟨Z2220,Z5646,Z2220,Z2220⟩,⟨(R Z2891 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z696,Z4198,Z696,Z696⟩,⟨(R u93 Z1590 93),Z5114,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),(R Z5986 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3180 u64 64),Z7082,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z4416,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1848,Z5248,Z1848,Z1848⟩,⟨(R u49 Z2530 49),Z6266,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,Z7318,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1042,Z4430,Z1042,Z1042⟩,⟨Z1853,Z5256,Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z6280,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3759,(R (R Z7636 u24 24) u92 92),(R u1 Z201 1)⟩,⟨(R u84 Z1240 84),Z4692,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2030,Z5505,Z2030,Z2030⟩,⟨Z2764,Z6546,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),(R Z4003 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1409 u92 92),(R Z4836 u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2231,Z5666,Z2231,Z2231⟩,⟨(R u113 Z2927 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z4208,Z724,Z724⟩,⟨(R u93 Z1595 93),Z5122,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2364 109),Z5996,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3207 u128 128),Z7088,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7490 u92 92),(R u1 Z36 1)⟩,⟨(R Z1119 u24 24),Z4468,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1894 u39 39),Z5303,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2589 49),Z6380,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z270,Z3809,(R Z7698 u92 92),Z270⟩,⟨Z1310,(R Z4751 u72 72),Z1310,Z1310⟩,⟨(R u103 Z2064 103),Z5531,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2784,Z6580,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z518 12),(R Z4042 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1485 93),(R Z4871 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2270 106),Z5701,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R (R Z6868 u64 64) u128 128),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4247,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1737 u42 42),Z5156,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6062,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3320,(R (R Z7169 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R Z7515 u92 92),(R u65 Z69 65)⟩,⟨Z1145,Z4512,Z1145,Z1145⟩,⟨Z1951,Z5433,Z1951,Z1951⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6456 u24 24),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z306,Z3857,(R (R Z7753 u64 64) u128 128),Z306⟩,⟨Z1350,(R Z4774 u72 72),Z1350,Z1350⟩,⟨(R u106 Z2171 106),Z5579,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u103 Z2829 103),Z6656,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z568 12),Z4142,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1505 29),Z5060,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2307 45),Z5788,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3034 124),Z6949,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u84 Z925 84),Z4354,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1815,Z5208,Z1815,Z1815⟩,⟨(R u49 Z2491 49),Z6180,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3382,(R Z7229 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R (R Z7538 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1190,Z4603,Z1190,Z1190⟩,⟨(R u103 Z2009 103),Z5468,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2713 113),(R Z6512 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3885,(R (R Z7826 u64 64) u128 128),Z357⟩,⟨Z1376,(R Z4812 u72 72),Z1376,Z1376⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨Z2869,(R Z6736 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4175,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,Z5098,Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z5865,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),Z7010,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨Z980,Z4400,Z980,Z980⟩,⟨Z1833,Z5231,Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,(R (R Z7277 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z7347 u92 92),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4446,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z5273,Z1857,Z1857⟩,⟨(R u113 Z2555 113),(R (R Z6289 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3763,(R Z7660 u24 24),Z244⟩,⟨(R u29 Z1255 29),Z4702,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z5512,Z2044,Z2044⟩,⟨Z2771,Z6560,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z471 12),(R Z4014 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1468 29),(R Z4843 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,Z5671,Z2236,Z2236⟩,⟨Z2946,(R Z6832 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),Z4219,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5128,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2385 45),Z6006,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),Z7093,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z7495,(R u1 Z41 1)⟩,⟨Z1124,Z4479,Z1124,Z1124⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5309,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2603 113),(R Z6405 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z3821,(R (R (R Z7711 u64 64) u92 92) u128 128),Z290⟩,⟨Z1320,(R Z4756 u72 72),Z1320,Z1320⟩,⟨(R Z2082 u72 72),Z5549,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2789,(R (R Z6598 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z550,(R Z4047 u72 72),Z550,Z550⟩,⟨(R u93 Z1489 93),(R Z4889 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2279 106),Z5755,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2999,(R (R Z6882 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4252,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1753 106),Z5163,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2457 u16 16),Z6074,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3327,Z7182,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R Z7520 u92 92),(R u1 Z89 1)⟩,⟨Z1160,Z4568,Z1160,Z1160⟩,⟨Z1963,Z5439,Z1963,Z1963⟩,⟨(R u124 Z2662 124),(R Z6476 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z322 u39 39),Z3873,Z7771,(R Z322 u39 39)⟩,⟨(R Z1355 u92 92),(R Z4780 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u106 Z2176 106),Z5586,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u103 Z2833 103),Z6676,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z575 12),Z4152,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1509 29),Z5067,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),Z5807,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z6955,Z3043,Z3043⟩⟩,⟨⟨Z936,Z4365,Z936,Z936⟩,⟨Z1821,Z5213,Z1821,Z1821⟩,⟨(R u113 Z2506 113),(R Z6186 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,(R Z7238 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R (R Z7551 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1196,Z4608,Z1196,Z1196⟩,⟨(R u103 Z2013 103),Z5476,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2731,(R Z6528 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3980 u72 72),(R (R Z7848 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1383,(R Z4817 u72 72),Z1383,Z1383⟩,⟨Z2209,Z5624,Z2209,Z2209⟩,⟨Z2878,(R (R Z6763 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4184,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5103,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),Z5956,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1021 84),Z4404,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1837,Z5237,Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R Z6250 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R Z7308 u24 24),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z7370,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4455,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,Z5280,Z1862,Z1862⟩,⟨Z2574,Z6352,Z2574,Z2574⟩⟩,⟨⟨Z255,Z3769,(R (R (R Z7681 u24 24) u64 64) u128 128),Z255⟩,⟨(R u93 Z1281 93),Z4707,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z5519,Z2048,Z2048⟩,⟨Z2775,(R (R Z6567 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u106 Z503 106),(R Z4026 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1472 29),(R Z4848 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2240,Z5678,Z2240,Z2240⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6840,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z776,Z4234,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2398 45),Z6020,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,(R Z7111 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R Z7502 u24 24),(R u1 Z45 1)⟩,⟨Z1133,Z4492,Z1133,Z1133⟩,⟨Z1937,Z5421,Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z6420,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3829,(R (R (R Z7726 u64 64) u92 92) u128 128),(R Z294 u72 72)⟩,⟨Z1327,(R Z4763 u72 72),Z1327,Z1327⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5555,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2805,(R (R Z6628 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z557,Z4124,Z557,Z557⟩,⟨(R u93 Z1493 93),(R Z4894 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5775,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),Z6903,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z905 u20 20),Z4320,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1761,Z5181,Z1761,Z1761⟩,⟨(R (R Z2461 u16 16) u64 64),Z6092,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3335,Z7205,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3654,Z7525,(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),Z4576,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1972,Z5445,Z1972,Z1972⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6488 u24 24),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3877,(R (R Z7790 u64 64) u128 128),(R u103 Z341 103)⟩,⟨(R Z1359 u92 92),(R Z4800 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u106 Z2181 106),Z5596,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2843,Z6696,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z585 12),Z4167,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5072,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2318 109),Z5816,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3080 124),(R Z6975 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4369,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1825,Z5220,Z1825,Z1825⟩,⟨(R u113 Z2510 113),(R Z6192 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,Z7248,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3724,(R (R (R Z7577 u24 24) u64 64) u128 128),Z141⟩,⟨Z1200,Z4620,Z1200,Z1200⟩,⟨(R u103 Z2021 103),Z5494,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2748,Z6533,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),(R Z3990 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z4824 u72 72),Z1400,Z1400⟩,⟨Z2214,Z5642,Z2214,Z2214⟩,⟨(R Z2887 u128 128),Z6771,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4194,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5110,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5980,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7054,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1028 84),Z4408,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1845,Z5243,Z1845,Z1845⟩,⟨(R u49 Z2527 49),Z6260,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,Z7314,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R (R Z7391 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1114,Z4464,Z1114,Z1114⟩,⟨Z1869,Z5298,Z1869,Z1869⟩,⟨(R u49 Z2578 49),(R Z6360 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z3793,(R Z7689 u92 92),Z263⟩,⟨(R u93 Z1293 93),Z4720,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2058 103),Z5526,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2780,Z6573,Z2780,Z2780⟩⟩,⟨⟨Z512,(R Z4031 u72 72),Z512,Z512⟩,⟨(R u29 Z1476 29),(R Z4864 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2249 12),Z5696,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6856,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4238,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1712,Z5151,Z1712,Z1712⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6030,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3263,(R (R (R Z7127 u64 64) u92 92) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7509 u24 24),(R u65 Z65 65)⟩,⟨Z1140,Z4506,Z1140,Z1140⟩,⟨Z1946,Z5427,Z1946,Z1946⟩,⟨Z2628,Z6440,Z2628,Z2628⟩⟩,⟨⟨Z298,Z3848,(R (R Z7740 u64 64) u128 128),Z298⟩,⟨Z1331,(R Z4769 u72 72),Z1331,Z1331⟩,⟨(R u109 Z2122 109),Z5573,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2821 103),Z6644,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z561 u76 76),Z4135,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),(R Z4900 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),Z5781,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3030 124),(R (R Z6931 u64 64) u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u84 Z921 84),Z4346,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1796 103),Z5186,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u80 Z2476 80),(R (R Z6166 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3357,Z7211,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,Z7532,(R u1 Z103 1)⟩,⟨Z1177,Z4588,Z1177,Z1177⟩,⟨(R u103 Z2004 103),Z5452,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6496 u92 92),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3881,(R (R Z7807 u64 64) u128 128),(R u103 Z345 103)⟩,⟨Z1368,(R Z4807 u72 72),Z1368,Z1368⟩,⟨(R u106 Z2185 106),Z5612,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4171,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5092,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z5858,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (R Z6991 u64 64) u92 92) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u84 Z969 84),Z4384,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1829,Z5225,Z1829,Z1829⟩,⟨(R u113 Z2514 113),Z6208,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,(R (R Z7264 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3739,(R (R Z7617 u64 64) u128 128),(R u84 Z177 84)⟩,⟨(R u96 (R u84 Z1232 84) 96),Z4680,(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨(R u103 Z2026 103),Z5499,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2754,Z6540,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R Z3994 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z4829 u72 72),Z1404,Z1404⟩,⟨Z2223,Z5648,Z2223,Z2223⟩,⟨(R Z2892 u128 128),Z6809,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4200,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z5115,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z5988 u92 92),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3181 u64 64),(R Z7083 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),Z4418,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1849,Z5249,Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z6268,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,(R (R Z7319 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33847 ok33847)
