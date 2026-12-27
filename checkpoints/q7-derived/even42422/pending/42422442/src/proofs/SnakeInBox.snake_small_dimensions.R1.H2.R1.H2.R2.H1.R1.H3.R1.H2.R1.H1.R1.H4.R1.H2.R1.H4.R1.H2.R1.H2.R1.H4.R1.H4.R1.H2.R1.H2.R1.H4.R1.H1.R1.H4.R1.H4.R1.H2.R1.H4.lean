import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s21172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420178592157042720796) (lf 57349) (lf 57349)) (node (lf 1044931881915957412) (lf 738675560972320788) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1062962225558880396) (lf 3547567)) (node (node (lf 13490266249) (lf 8264916051025648255006) (lf 13490266249) (lf 13490266249)) (node (lf 864788446912544936) (lf 140750777180230) (lf 864788446912544936) (lf 864788446912544936)) (lf 761939) (lf 3391821)) (node (node (lf 810733704834072708) (lf 7379508371979579588652) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575917) (lf 1153040261929697302) (lf 4362575917) (lf 4362575917)) (lf 7852564517) (lf 1008892084880957468)) (node (node (lf 1400995) (lf 7896125297933001785398) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 1153052360986968152) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7047094321) (lf 900815593925050414))) (node (node (node (lf 7158066364012550996100) (lf 6641602571436743295004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 85222218137622) (lf 59926403915789) (lf 59926403915789)) (lf 1761491) (lf 3473693)) (node (node (lf 13758472325) (lf 8264961087021922041886) (lf 13758472325) (lf 13758472325)) (node (lf 103366241173652) (lf 129752774901868) (lf 103366241173652) (lf 103366241173652)) (lf 6510338135) (lf 3440993)) (node (node (lf 819742003734659206) (lf 9371846803936382615596) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592303) (lf 90167738761252) (lf 4362592303) (lf 4362592303)) (lf 16040927463) (lf 864780749256523806)) (node (node (lf 8412526037914533249156) (lf 8265105227498765598796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 48933703852103) (lf 17114783975) (lf 1008913530995081268))) (node (node (node (lf 13221601413) (lf 7084360458003596869660) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 792724804284579878) (lf 61026184060967) (lf 61026184060967)) (lf 65426915254295) (lf 3211559)) (node (node (lf 11745222791) (lf 7527046293573482151976) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161174) (lf 140746615816200) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 12986944728738600517712) (lf 3162487)) (node (node (lf 1269787) (lf 7379562416274619760686) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 1153030368069730352) (lf 17114325167) (lf 17114325167)) (lf 1049465172316979368) (lf 878297596123529256)) (node (node (lf 8486322021408760414342) (lf 972862740790706184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 99135754527527676485877768) (lf 16510681304) (lf 918839888039215168))) (node (node (node (lf 10134560903) (lf 7896125283639350624284) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 1107982275759226928) (lf 35737416622125) (lf 35737416622125)) (lf 9076798002144061571222) (lf 3408193)) (node (node (lf 1450121) (lf 8265006128515753967656) (lf 1450121) (lf 1450121)) (node (lf 1007677) (lf 1153012773601722382) (lf 1007677) (lf 1007677)) (lf 1925351) (lf 878288799225069596)) (node (node (lf 10551960982613777399830) (lf 7527136372163099492404) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 1062957271984472132) (lf 1630403) (lf 1630403)) (lf 1067481769849749676) (lf 864785697394393132)) (node (node (lf 2751766537) (lf 1044920335097200652) (lf 2751766537) (lf 2751766537)) (lf 13758980235) (lf 1148553160883421374) (lf 1008916274136809539)))) (node (node (node (node (lf 548883) (lf 7526983236581629083676) (lf 548883) (lf 548883)) (node (lf 1044931881915941000) (lf 891797948303196180) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 16040845455) (lf 3227913)) (node (node (lf 9597722763) (lf 7084333437505344225310) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 130852286480464) (lf 16308936883) (lf 16308936883)) (lf 104576584825608356753915930) (lf 3408215)) (node (node (lf 5838725143) (lf 9371756731943835041836) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 1153012775078117412) (lf 4094009373) (lf 4094009373)) (lf 15638241445) (lf 1144021518205829148)) (node (node (lf 88253503491431971867082756) (lf 9371909859828724056118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13490512007) (lf 1657384043480219696) (lf 1008901984982138926))) (node (node (node (lf 2483101701) (lf 7527046286976412385308) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 1071941933532561430) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14430134419) (lf 3408159)) (node (node (lf 95118293049477) (lf 7896071241543333707806) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 6125057697579801018376) (lf 1499191) (lf 1499191)) (lf 6376054815) (lf 3539297)) (node (node (lf 963870386419851398) (lf 9371954890327439704108) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309023) (lf 1153051257985663012) (lf 4228309023) (lf 4228309023)) (lf 16577847527) (lf 918841536971112478)) (node (node (lf 30239321546759) (lf 96767426125872) (lf 30239321546759) (lf 30239321546759)) (lf 48933166964745) (lf 16577781943) (lf 864791188510081078))) (node (node (node (lf 1105927) (lf 9371756723147742019612) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 972868789379727398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 103367511432038939215151126) (lf 3326247)) (node (node (lf 1433743) (lf 6715398561528040243240) (lf 1433743) (lf 1433743)) (node (lf 4362526773) (lf 738667310071709708) (lf 4362526773) (lf 4362526773)) (lf 1585320401457315920) (lf 3342711)) (node (node (lf 1302683) (lf 9371810776238875213870) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 140749300170800) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040943819) (lf 900812295390167080)) (node (node (lf 2751782949) (lf 85221278908424) (lf 2751782949) (lf 2751782949)) (lf 110514274869385) (lf 17181802684) (lf 963875879145463872))) (node (node (node (lf 11208351879) (lf 6420223629252828135454) (lf 11208351879) (lf 11208351879)) (node (lf 35737416605737) (lf 972885282054144068) (lf 35737416605737) (lf 35737416605737)) (lf 1777753) (lf 3178821)) (node (node (lf 10134659219) (lf 8265105207707556298792) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 140747018469390) (lf 1564861) (lf 1564861)) (lf 1990891) (lf 783715955829489692)) (node (node (lf 122606218043535) (lf 7527172400960118521908) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953832472922519257092) (lf 140750776565830) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16040943791) (lf 918841537910636588)) (node (node (lf 57727649128457) (lf 698140415144149006) (lf 57727649128457) (lf 57727649128457)) (lf 42336231399437) (lf 17249067201) (lf 1008918477656555596)))) (node (node (node (node (lf 1335429) (lf 6346436651858344083484) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 1062934734143586324) (lf 11611234443) (lf 11611234443)) (lf 130856783528078) (lf 3244301)) (node (node (lf 42334217674757) (lf 7084360459103108497438) (lf 42334217674757) (lf 42334217674757)) (node (lf 29140480991253) (lf 1062968269717995608) (lf 29140480991253) (lf 29140480991253)) (lf 1728715) (lf 3359067)) (node (node (lf 84023517546408279781031942) (lf 8264961094718503436332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 882795692287361060) (lf 12685058221) (lf 12685058221)) (lf 7986815079) (lf 878296495940796446)) (node (node (lf 88255274414894044026257412) (lf 9371846814931498893376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15503777927) (lf 1675403390463279156) (lf 1144021519413788718))) (node (node (node (lf 4630618117) (lf 6641611578635998052380) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 792723704772952100) (lf 130304812884133) (lf 130304812884133)) (lf 14497235140) (lf 3522847)) (node (node (lf 25840603750411) (lf 8265060166213724373022) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258023) (lf 8560036922513145774088) (lf 65424633258023) (lf 65424633258023)) (lf 17114603743) (lf 3342697)) (node (node (lf 188425) (lf 7527082325669036064814) (lf 188425) (lf 188425)) (node (lf 8523341855) (lf 1153029267886997542) (lf 8523341855) (lf 8523341855)) (lf 16577781927) (lf 1008895937332641822)) (node (node (lf 88859811120682653817520134) (lf 698139315229851656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 44535120437257) (lf 140204310323415) (lf 963877534855512118))) (node (node (node (lf 4764803079) (lf 8264961085922410414108) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 882802294390292528) (lf 131403384938639) (lf 131403384938639)) (lf 119311441649815) (lf 3457327)) (node (node (lf 11745353871) (lf 7527082322370501181480) (lf 11745353871) (lf 11745353871)) (node (lf 450601) (lf 1153030365653811212) (lf 450601) (lf 450601)) (lf 843877) (lf 3416479)) (node (node (lf 10478020865789331144716) (lf 9371909855430677545006) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559217) (lf 891820483728162884) (lf 12953559217) (lf 12953559217)) (lf 7315497005) (lf 963862690173468712)) (node (node (lf 26940786663433) (lf 698140415009931276) (lf 26940786663433) (lf 26940786663433)) (lf 119310502109321) (lf 14093884496544902529118) (lf 1144019869408149568))) (node (node (node (lf 13356032135) (lf 8264898036627138740254) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526761) (lf 140750642962500) (lf 97318524526761) (lf 97318524526761)) (lf 6510288969) (lf 3342661)) (node (node (lf 1946329107) (lf 6715398563727063498796) (lf 1946329107) (lf 1946329107)) (node (lf 1564851) (lf 738671708118220820) (lf 1564851) (lf 1564851)) (lf 8929278100447367282850) (lf 819740898585133084)) (node (node (lf 1843359) (lf 9371864822732938641460) (lf 1843359) (lf 1843359)) (node (lf 13758963909) (lf 140751984590928) (lf 13758963909) (lf 13758963909)) (lf 1144045712696983726) (lf 1008913530458210348)) (node (node (lf 128104447402149) (lf 882790748645785614) (lf 128104447402149) (lf 128104447402149)) (lf 59928551661581) (lf 3195139) (lf 1144026468625399884)))) (node (node (node (node (lf 1597575) (lf 7527028272577902870556) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 747682760361295894) (lf 24741897609229) (lf 24741897609229)) (lf 5436448841) (lf 3326231)) (node (node (lf 11610988683) (lf 9371756724247253647390) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 1071984265065775208) (lf 64324987297813) (lf 64324987297813)) (lf 6510321741) (lf 3539291)) (node (node (lf 100615985488007) (lf 7896071249239915102252) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548461) (lf 972867685371740196) (lf 1548461) (lf 1548461)) (lf 7449927719) (lf 878300893987373086)) (node (node (lf 99517413499013) (lf 8265105220901695832128) (lf 99517413499013) (lf 99517413499013)) (lf 44535120453701) (lf 13798700558169410289718) (lf 900818892459933748))) (node (node (node (lf 11074084997) (lf 7895990175650529263644) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 972867689868099620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14497120404) (lf 3260709)) (node (node (lf 1215997190170861574) (lf 9371954882630858309662) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 135802505322663) (lf 891787498379329544) (lf 135802505322663) (lf 135802505322663)) (lf 2089183) (lf 3482023)) (node (node (lf 5972860937) (lf 7084369475098456277038) (lf 5972860937) (lf 5972860937)) (node (lf 12819292335) (lf 140748629082150) (lf 12819292335) (lf 12819292335)) (lf 13282128667113555558440) (lf 1144021518340046878)) (node (node (lf 100617059360903) (lf 792718755695558664) (lf 100617059360903) (lf 100617059360903)) (lf 57730333810761) (lf 17249001689) (lf 1144014369366499382))) (node (node (node (lf 2617434119) (lf 7896071240443822080028) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 1044931880975925296) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 135804653068439) (lf 3359035)) (node (node (lf 11879440521) (lf 7896026211044618059816) (lf 11879440521) (lf 11879440521)) (node (lf 532521) (lf 1153040261258608652) (lf 532521) (lf 532521)) (lf 1892581) (lf 3473791)) (node (node (lf 10537312397) (lf 7527091336166825705524) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 1062957271447371844) (lf 581699) (lf 581699)) (lf 15906676941) (lf 1144006675268616232)) (node (node (lf 57727112241161) (lf 882790748511567884) (lf 57727112241161) (lf 57727112241161)) (lf 972888033719779464) (lf 141304358953199) (lf 918844288233209928))) (node (node (node (lf 11342520455) (lf 6715389548831227346974) (lf 11342520455) (lf 11342520455)) (node (lf 12953460911) (lf 1062958374113345606) (lf 12953460911) (lf 12953460911)) (lf 15101272265) (lf 3260743)) (node (node (lf 99516339626117) (lf 8264925065921484406828) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 1153018271696814102) (lf 1466523) (lf 1466523)) (lf 7047258149) (lf 918820090991370268)) (node (node (lf 303139) (lf 7527136373262611120182) (lf 303139) (lf 303139)) (node (lf 15369609413) (lf 140753326932048) (lf 15369609413) (lf 15369609413)) (lf 7449944113) (lf 819750800632234030)) (node (node (lf 128104984289445) (lf 1044920335231418382) (lf 128104984289445) (lf 128104984289445)) (lf 130305886822541) (lf 3350935) (lf 1144031966183538774))))) (node (node (node (node (node (lf 548869) (lf 6641539521041959993372) (lf 548869) (lf 548869)) (node (lf 8560081976655523119240) (lf 747682760227078164) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 129756131000460) (lf 3383707)) (node (node (lf 900812293645844612) (lf 9371720695450234617886) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691421747) (lf 118757658394704) (lf 3691421747) (lf 3691421747)) (lf 778315) (lf 3457357)) (node (node (lf 1237015) (lf 7527082324569524437036) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 6494001601647080685604) (lf 4362575901) (lf 4362575901)) (lf 6778560549) (lf 1008913529384468508)) (node (node (lf 1466531) (lf 8265060179407863906358) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 140751984820312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1657385143260479536) (lf 918829992434565166))) (node (node (node (lf 1089541) (lf 6715389547731715719196) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 972862741730230294) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1990867) (lf 3490077)) (node (node (lf 11611119757) (lf 9371765731446508404766) (lf 11611119757) (lf 11611119757)) (node (lf 99517749035156) (lf 1108015261108060268) (lf 99517749035156) (lf 99517749035156)) (lf 8523620447) (lf 3473761)) (node (node (lf 963857191810515078) (lf 8265060173910305767468) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592287) (lf 1107975676206120996) (lf 4362592287) (lf 4362592287)) (lf 16577798375) (lf 864777994370547742)) (node (node (lf 8412526040113556504708) (lf 9371909871923351961676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729796874311) (lf 17114783959) (lf 1144013269854871604))) (node (node (node (lf 11074183301) (lf 7527082315773431414812) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 882796796832153638) (lf 61026184060943) (lf 61026184060943)) (lf 65426781003847) (lf 3227943)) (node (node (lf 1171591) (lf 7895981175048344272936) (lf 1171591) (lf 1171591)) (node (lf 1107986125593821334) (lf 1153040260990173192) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12986944728738600517712) (lf 3211639)) (node (node (lf 237595) (lf 7527136368864564609070) (lf 237595) (lf 237595)) (node (lf 17114325151) (lf 972874282441506864) (lf 17114325151) (lf 17114325151)) (lf 16040960235) (lf 810740302842593320)) (node (node (lf 8486322024707295297670) (lf 1044920334828765192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99135754527527676485861384) (lf 1040507) (lf 918839882200670272))) (node (node (node (lf 11208302727) (lf 9371864809538799108124) (lf 11208302727) (lf 11208302727)) (node (lf 3288719405) (lf 140749300785200) (lf 3288719405) (lf 3288719405)) (lf 9076770979996205891734) (lf 3506497)) (node (node (lf 96766553849992) (lf 9371810772940340330536) (lf 96766553849992) (lf 96766553849992)) (node (lf 516139) (lf 1153018271159943182) (lf 516139) (lf 516139)) (lf 1990887) (lf 756694358065217564)) (node (node (lf 10551960982613777399822) (lf 7896071253637961613364) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 1153051260133146692) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 900814494413422636)) (node (node (lf 7046766629) (lf 1062934733606715404) (lf 7046766629) (lf 7046766629)) (lf 1925323) (lf 2105599) (lf 1144024264971190339)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7895918118056491204636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 85222083919892) (lf 1400875) (lf 1400875)) (lf 130856783528134) (lf 3293449)) (node (node (lf 7453250302387237781643) (lf 8264925058224903012382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 10402824272) (lf 12282388627) (lf 12282388627)) (lf 1827027) (lf 3424599)) (node (node (lf 5838921751) (lf 7084369473998944649260) (lf 5838921751) (lf 5838921751)) (node (lf 12953559221) (lf 792723699739787300) (lf 12953559221) (lf 12953559221)) (lf 15906676933) (lf 756694358199435294)) (node (node (lf 88255274414894044227608610) (lf 9371954895824997842998) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 127008023060679) (lf 7986913395) (lf 1008901980485607470))) (node (node (node (lf 4630585349) (lf 7895981168451274506268) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 1107970730551590934) (lf 130303739125925) (lf 130303739125925)) (lf 14564352197) (lf 3440927)) (node (node (lf 112710479093893) (lf 8265006123018195828766) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691307031) (lf 738665111048454152) (lf 3691307031) (lf 3691307031)) (lf 8523603999) (lf 3178857)) (node (node (lf 7896026205551422750854) (lf 6715425586424339398702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341879) (lf 792724799251415078) (lf 8523341879) (lf 8523341879)) (lf 16040911047) (lf 963859941058854942)) (node (node (lf 88858040197222780681601030) (lf 17181139067) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 57729259986953) (lf 16577650871) (lf 878307492667850806))) (node (node (node (lf 1006706695) (lf 7084369465202851627036) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 1044926383417786406) (lf 97318524477583) (lf 97318524477583)) (lf 119311441748167) (lf 3391789)) (node (node (lf 11745222795) (lf 7379481348182792060968) (lf 11745222795) (lf 11745222795)) (node (lf 450613) (lf 1153011673955860492) (lf 450613) (lf 450613)) (lf 1585320401323098192) (lf 3449251)) (node (node (lf 1269907) (lf 7527172397661583638574) (lf 1269907) (lf 1269907)) (node (lf 12953575601) (lf 1153040263674527792) (lf 12953575601) (lf 12953575601)) (lf 1071986469458493610) (lf 900827139132686376)) (node (node (lf 22542605918217) (lf 140747891343368) (lf 22542605918217) (lf 22542605918217)) (lf 128107668906183) (lf 2097340) (lf 1008911880586788928))) (node (node (node (lf 13355835527) (lf 6641584558137745408030) (lf 13355835527) (lf 13355835527)) (node (lf 3288703017) (lf 1044942876092203076) (lf 3288703017) (lf 3288703017)) (lf 53332287348809) (lf 3195205)) (node (node (lf 12013707411) (lf 9371909852132142661672) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 1153040261392826382) (lf 1548467) (lf 1548467)) (lf 1925315) (lf 783712101566103580)) (node (node (lf 8191210140077751713934) (lf 7896107282434980642868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 1153040265150922822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17114718439) (lf 963864884029186092)) (node (node (lf 7046766601) (lf 738675560569667598) (lf 7046766601) (lf 7046766601)) (lf 59928820162629) (lf 2105569) (lf 1008918473160097859)))) (node (node (node (node (lf 1597573) (lf 6420223628153316507676) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 1071941933398343700) (lf 11745452171) (lf 11745452171)) (lf 130856783495310) (lf 3162383)) (node (node (lf 42334217805837) (lf 7527082316872943042590) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557072917) (lf 1071975468972752984) (lf 3557072917) (lf 3557072917)) (lf 1728667) (lf 3391835)) (node (node (lf 100615985488019) (lf 9371765739143089799212) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 1153029267752779812) (lf 12685058205) (lf 12685058205)) (lf 7047274567) (lf 878297595452440606)) (node (node (lf 99517413531813) (lf 7896125303430559924288) (lf 99517413531813) (lf 99517413531813)) (lf 127008023044231) (lf 1675403390463279156) (lf 819754099167117364))) (node (node (node (lf 4630683653) (lf 6715398554930970476572) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 882795697320525860) (lf 130303739076749) (lf 130303739076749)) (lf 118761350267028) (lf 3178789)) (node (node (lf 9961448981879698046982) (lf 9371864810638310735902) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 1153012773199069192) (lf 65424633159703) (lf 65424633159703)) (lf 1827031) (lf 3285391)) (node (node (lf 5972877321) (lf 7896017207143898185774) (lf 5972877321) (lf 5972877321)) (node (lf 12953575607) (lf 1153030367398641702) (lf 12953575607) (lf 12953575607)) (lf 15503777959) (lf 1008893184392585246)) (node (node (lf 88859811120685952352403462) (lf 698140414741495816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 57730333745221) (lf 140204310323383) (lf 1008906383028650038))) (node (node (node (lf 1543626759) (lf 9371765730346996776988) (lf 1543626759) (lf 1543626759)) (node (lf 7010555477762724118670) (lf 891809493645049904) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 135804250415255) (lf 3506479)) (node (node (lf 9597722761) (lf 9371756729744811786280) (lf 9597722761) (lf 9597722761)) (node (lf 4362510377) (lf 972854491232206860) (lf 4362510377) (lf 4362510377)) (lf 942183) (lf 3359103)) (node (node (lf 10478164980977407000588) (lf 9371954891426951331886) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17248559281) (lf 7969885260326791331908) (lf 17248559281) (lf 17248559281)) (lf 15906726093) (lf 963877533915988008)) (node (node (lf 57727649128487) (lf 738675560435449868) (lf 57727649128487) (lf 57727649128487)) (lf 128106595131529) (lf 14093884496544902529086) (lf 1144019866924638272))) (node (node (node (lf 1122313) (lf 9371702681051725103134) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 108862053679174) (lf 106114751783085) (lf 106114751783085)) (lf 14564384969) (lf 3162439)) (node (node (lf 3557007381) (lf 7084333445201925619756) (lf 3557007381) (lf 3557007381)) (node (lf 1564843) (lf 1153030366190682132) (lf 1564843) (lf 1564843)) (lf 1876069) (lf 864780749122306076)) (node (node (lf 1581213) (lf 8265105214304626065460) (lf 1581213) (lf 1581213)) (node (lf 112713432342661) (lf 1062977062656868432) (lf 112713432342661) (lf 112713432342661)) (lf 7449976913) (lf 1144008874291871788)) (node (node (lf 97318121824393) (lf 891797947900542990) (lf 97318121824393) (lf 97318121824393)) (lf 100344827939109294114947140) (lf 3219847) (lf 1008923970718318659)))) (node (node (node (node (lf 1597579) (lf 7895963154052764991516) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 792718756635082774) (lf 26941055082509) (lf 26941055082509)) (lf 6510223437) (lf 3424537)) (node (node (lf 13758472331) (lf 7084369466302363254814) (lf 13758472331) (lf 13758472331)) (node (lf 99517816152213) (lf 127553751646312) (lf 99517816152213) (lf 99517816152213)) (lf 6510321693) (lf 3318163)) (node (node (lf 118208171532423) (lf 8265006130714777223212) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548445) (lf 1044925280483409956) (lf 1548445) (lf 1548445)) (lf 7986798663) (lf 819744752982736926)) (node (node (lf 6641602578041397330052) (lf 9371909865326282195008) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 48933166964805) (lf 17114783987) (lf 918833285130903604))) (node (node (node (lf 13221568645) (lf 8264925057125391384604) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1044925283906158628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1761367) (lf 3309861)) (node (node (lf 10671480971) (lf 6641602578033813061672) (lf 10671480971) (lf 10671480971)) (node (lf 135801968320663) (lf 1153030365385375752) (lf 135801968320663) (lf 135801968320663)) (lf 1826975) (lf 3195253)) (node (node (lf 729109) (lf 7527091332868290822190) (lf 729109) (lf 729109)) (node (lf 12819292319) (lf 1153040263003439142) (lf 12819292319) (lf 12819292319)) (lf 15638257865) (lf 774711505823563816)) (node (node (lf 127005875364007) (lf 882790748243132424) (lf 127005875364007) (lf 127005875364007)) (lf 48933703852041) (lf 16577798361) (lf 1144021519950659638))) (node (node (node (lf 4764917767) (lf 8265006121918684200988) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 1062946279485440048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 135804116066455) (lf 3473723)) (node (node (lf 1450127) (lf 8264961092519480180776) (lf 1450127) (lf 1450127)) (node (lf 1405158271735988264) (lf 1153051256375050252) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 1925349) (lf 3506559)) (node (node (lf 846763051944411276) (lf 7896026217641687826484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 140750642348100) (lf 614467) (lf 614467)) (lf 15906676909) (lf 783720904101576748)) (node (node (lf 3288670245) (lf 891797947766325260) (lf 3288670245) (lf 3288670245)) (lf 1044945627757707400) (lf 141304358887615) (lf 963880277192015939))) (node (node (node (lf 11342520453) (lf 7084324430306089467934) (lf 11342520453) (lf 11342520453)) (node (lf 11879686313) (lf 1071965573368102982) (lf 11879686313) (lf 11879686313)) (lf 1843417) (lf 3293511)) (node (node (lf 10537312389) (lf 9371729710346070769708) (lf 10537312389) (lf 10537312389)) (node (lf 1400987) (lf 1153029266813255702) (lf 1400987) (lf 1400987)) (lf 7315693637) (lf 918841536836894748)) (node (node (lf 319523) (lf 7896071254737473241142) (lf 319523) (lf 319523)) (node (lf 13758931077) (lf 17180819536) (lf 13758931077) (lf 13758931077)) (lf 7449747505) (lf 878301994572759086)) (node (node (lf 128104447385737) (lf 1062934733740933134) (lf 128104447385737) (lf 128104447385737)) (lf 129756131049668) (lf 3449251) (lf 1144037459110920259))))) (node (node (node (node (node (lf 90119) (lf 6715326497336932417564) (lf 90119) (lf 90119)) (node (lf 1044928033423917192) (lf 792718756500865044) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16040681671) (lf 3178761)) (node (node (lf 1138699) (lf 6641611579735509680158) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 127553751547984) (lf 12282405043) (lf 12282405043)) (lf 778267) (lf 3244369)) (node (node (lf 2080563219) (lf 7896017206044386557996) (lf 2080563219) (lf 2080563219)) (node (lf 4094074925) (lf 747687703466000420) (lf 4094074925) (lf 4094074925)) (lf 15906709733) (lf 1144003926019784732)) (node (node (lf 1351717) (lf 9371864823832450269238) (lf 1351717) (lf 1351717)) (lf 12027736550504384708614) (lf 1657385143260282928) (lf 918841538044854318))) (node (node (node (lf 872488965) (lf 7084324429206577840156) (lf 872488965) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 1044920335768289302) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1728659) (lf 3522845)) (node (node (lf 13758603405) (lf 7379562407478526738462) (lf 13758603405) (lf 13758603405)) (node (lf 846776247694688404) (lf 1152998479547695112) (lf 846776247694688404) (lf 846776247694688404)) (lf 6510338079) (lf 3490145)) (node (node (lf 963870386419851410) (lf 8265105209906579554348) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523358271) (lf 140748494864420) (lf 8523358271) (lf 8523358271)) (lf 15638257863) (lf 878307491057238046)) (node (node (lf 1368103) (lf 9371954907919625748556) (lf 1368103) (lf 1368103)) (lf 44535120453641) (lf 17114783927) (lf 1144021519816441908))) (node (node (node (lf 13221666949) (lf 7896017197248293535772) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 891803996086911014) (lf 61026049777679) (lf 61026049777679)) (lf 65426780905495) (lf 3260711)) (node (node (lf 11745353871) (lf 8264916056523206393896) (lf 11745353871) (lf 11745353871)) (node (lf 1107989974220062870) (lf 1153049057083326472) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1585320401457348696) (lf 3252619)) (node (node (lf 253979) (lf 7896071250339426730030) (lf 253979) (lf 253979)) (node (lf 9371810785588483047582) (lf 1062946276331094064) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15906726091) (lf 819747502097350696)) (node (node (lf 1384489) (lf 1062934733338279944) (lf 1384489) (lf 1384489)) (lf 119310502125765) (lf 17248919741) (lf 963875879145439267))) (node (node (node (lf 13355786375) (lf 9371909845535072895004) (lf 13355786375) (lf 13355786375)) (node (lf 3288719401) (lf 891820488761327684) (lf 3288719401) (lf 3288719401)) (lf 9076798002144061472918) (lf 3522881)) (node (node (lf 1204243) (lf 7896125290236420390952) (lf 1204243) (lf 1204243)) (node (lf 1007679) (lf 1153029266276384782) (lf 1007679) (lf 1007679)) (lf 1892547) (lf 774708756574732316)) (node (node (lf 10671546511) (lf 8265006135112823734324) (lf 10671546511) (lf 10671546511)) (node (lf 1728707) (lf 1044943972181082182) (lf 1728707) (lf 1728707)) (lf 8523735087) (lf 900827139401121836)) (node (node (lf 3288670217) (lf 1071941932861472780) (lf 3288670217) (lf 3288670217)) (lf 1663115) (lf 17249067233) (lf 1144024269602144328)))) (node (node (node (node (lf 1106053) (lf 8264852999531353325596) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 972862741596012564) (lf 3154485291) (lf 3154485291)) (lf 122059348295822) (lf 3326217)) (node (node (lf 1155085) (lf 9371729702649489375262) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 17181139024) (lf 16308953267) (lf 16308953267)) (lf 1827019) (lf 3490135)) (node (node (lf 30238650327059) (lf 7527091331768779194412) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559213) (lf 8560081973902582349860) (lf 12953559213) (lf 12953559213)) (lf 15906676901) (lf 878294296917508126)) (node (node (lf 88255274378863047984037892) (lf 7527172407557188288576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15503909063) (lf 135256239390898) (lf 1144009973803499566))) (node (node (node (lf 1409392645) (lf 8264916049926136627228) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 140747891458070) (lf 97318390243469) (lf 97318390243469)) (lf 14161584277) (lf 3473695)) (node (node (lf 7527046286980775231620) (lf 9371810767442782191646) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7986405415) (lf 8560027915313891016712) (lf 7986405415) (lf 7986405415)) (lf 15101321431) (lf 3211625)) (node (node (lf 1543675913) (lf 7084360467899201519662) (lf 1543675913) (lf 1543675913)) (node (lf 4228243487) (lf 8560081975002093977638) (lf 4228243487) (lf 4228243487)) (lf 16040911015) (lf 963857187447791646)) (node (node (lf 88859811120685952419553314) (lf 698134917183275016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 48933703852101) (lf 140204310421719) (lf 900819991971561526))) (node (node (node (lf 1543577607) (lf 7527091322972686172188) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221927) (lf 1062940781927301158) (lf 131403519221927) (lf 131403519221927)) (lf 122610110881991) (lf 3457325)) (node (node (lf 10671480967) (lf 7895990182247599030312) (lf 10671480967) (lf 10671480967)) (node (lf 4362526761) (lf 1153012773467504652) (lf 4362526761) (lf 4362526761)) (lf 17248821465) (lf 3187075)) (node (node (lf 1269899) (lf 8265060175009817395246) (lf 1269899) (lf 1269899)) (node (lf 141300197744817) (lf 1153052358302613552) (lf 141300197744817) (lf 141300197744817)) (lf 1941613) (lf 918826693899681832)) (node (node (lf 57727112241189) (lf 698136016963354636) (lf 57727112241189) (lf 57727112241189)) (lf 119310502125705) (lf 17181802684) (lf 1008911876090257472))) (node (node (node (lf 11208417415) (lf 6715371534432717832222) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 1062957274601717828) (lf 4362477613) (lf 4362477613)) (lf 6510288983) (lf 3260741)) (node (node (lf 12013723795) (lf 9371954888128416448552) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 1153051256509267982) (lf 1548459) (lf 1548459)) (lf 1925283) (lf 878297595318222876)) (node (node (lf 1302685) (lf 9371846808334429126708) (lf 1302685) (lf 1302685)) (node (lf 11953940559313576148996) (lf 1153051260267364422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040911023) (lf 1008900885470511148)) (node (node (lf 97318121824421) (lf 747682759824424974) (lf 97318121824421) (lf 97318121824421)) (lf 44535388872717) (lf 2105537) (lf 1144026466477916236)))) (node (node (node (node (lf 1204359) (lf 6641584557038233780252) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 85222084214804) (lf 15772016811) (lf 15772016811)) (lf 1071978770662473870) (lf 3211535)) (node (node (lf 9887797112474035109892) (lf 7896017198347805163550) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7852171301) (lf 140751985139800) (lf 7852171301) (lf 7852171301)) (lf 1663131) (lf 3473755)) (node (node (lf 118208171532435) (lf 7379562415175108132908) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548469) (lf 891802891542118436) (lf 1548469) (lf 1548469)) (lf 7047274535) (lf 810737553727979550)) (node (node (lf 95119098552453) (lf 8265060184905422045248) (lf 95119098552453) (lf 95119098552453)) (lf 8486466154191170060422) (lf 2023543) (lf 864790095440904244))) (node (node (node (lf 4630814725) (lf 7084333436405832597532) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 891802896575283236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14497235092) (lf 3195173)) (node (node (lf 1215988393071165446) (lf 8265105202209998159902) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 100617327796375) (lf 882780299124572168) (lf 100617327796375) (lf 100617327796375)) (lf 17114587351) (lf 3375473)) (node (node (lf 729111) (lf 8264952088618760306734) (lf 729111) (lf 729111)) (node (lf 12953575599) (lf 1062940778772955174) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 1008913529518686238)) (node (node (lf 100617059377319) (lf 738675560167014408) (lf 100617059377319) (lf 100617059377319)) (lf 48933166948361) (lf 140204310192311) (lf 1008906378532118582))) (node (node (node (lf 2617368583) (lf 7379562406379015110684) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 96767425773616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211661586583) (lf 3178809)) (node (node (lf 1171597) (lf 7379517376979811090472) (lf 1171597) (lf 1171597)) (node (lf 532533) (lf 1062926485121794060) (lf 532533) (lf 532533)) (lf 843843) (lf 3383707)) (node (node (lf 10478164998020038606868) (lf 7084369478396991160372) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151792) (lf 1153030369411907652) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906726061) (lf 1008898686447255592)) (node (node (lf 2751782921) (lf 747682759690207244) (lf 2751782921) (lf 2751782921)) (lf 128107668906121) (lf 14093884496544902398014) (lf 1144021520621748288))) (node (node (node (lf 4899282953) (lf 6420241643651337650206) (lf 4899282953) (lf 4899282953)) (node (lf 11879702701) (lf 972886381565771846) (lf 11879702701) (lf 11879702701)) (lf 1777879) (lf 3211591)) (node (node (lf 99516339626131) (lf 7527055302971760164908) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 140747421122580) (lf 1564827) (lf 1564827)) (lf 7852597349) (lf 864776894858919964)) (node (node (lf 1843357) (lf 9371909858729212428340) (lf 1843357) (lf 1843357)) (node (lf 15369576645) (lf 140753058463824) (lf 15369576645) (lf 15369576645)) (lf 7449976881) (lf 1144008871808360492)) (node (node (lf 128104984289447) (lf 85221681266702) (lf 128104984289447) (lf 128104984289447)) (lf 100344827939109294114947084) (lf 3227907) (lf 1008923977362178134)))) (node (node (node (node (lf 1335443) (lf 9371702679952213475356) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 882790749182656534) (lf 59926672416805) (lf 59926672416805)) (lf 6510223433) (lf 3375389)) (node (node (lf 112710479093899) (lf 7527091324072197799966) (lf 112710479093899) (lf 112710479093899)) (node (lf 846776247694688404) (lf 140753058881640) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241755165) (lf 3375457)) (node (node (lf 118209782210711) (lf 9371810775139363586092) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 1062939679261327396) (lf 1564735) (lf 1564735)) (lf 7986798631) (lf 819741998096760862)) (node (node (lf 8412526040113757855906) (lf 9371954901322555981888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 57729259987013) (lf 16577880279) (lf 963869282075697204))) (node (node (node (lf 10000375941) (lf 9371729701549977747484) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1062939682415673380) (lf 1433647) (lf 1433647)) (lf 65426915254343) (lf 3326245)) (node (node (lf 11745222795) (lf 7084324435803647606824) (lf 11745222795) (lf 11745222795)) (node (lf 855784546461073558) (lf 1044909887320621064) (lf 855784546461073558) (lf 855784546461073558)) (lf 17114587295) (lf 3277173)) (node (node (lf 729097) (lf 7896026214343152943150) (lf 729097) (lf 729097)) (node (lf 17114325175) (lf 1153051258119880742) (lf 17114325175) (lf 17114325175)) (lf 15638241449) (lf 878296496611885096)) (node (node (lf 8486322024707362447522) (lf 891797947497889800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 57729796874249) (lf 17248887001) (lf 900825489529700416))) (node (node (node (lf 4765048839) (lf 9371810766343270563868) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1071953478740197424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076798002144061571270) (lf 3350935)) (node (node (lf 1155209) (lf 9371765736944066543656) (lf 1155209) (lf 1155209)) (node (lf 516157) (lf 738668409583337486) (lf 516157) (lf 516157)) (lf 1876163) (lf 3539327)) (node (node (lf 1302559) (lf 8264961099116549947444) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 1153040265016705092) (lf 680003) (lf 680003)) (lf 130307497500845) (lf 878297596391964716)) (node (node (lf 26940786647049) (lf 85221547048972) (lf 26940786647049) (lf 26940786647049)) (lf 1679563) (lf 1153061708849987774) (lf 963880284506996808))) (node (node (node (lf 13490004101) (lf 7379472335485979164702) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 108862053974086) (lf 12953460909) (lf 12953460909)) (lf 1777865) (lf 3342663)) (node (node (lf 12147990677) (lf 6715425585324827770924) (lf 12147990677) (lf 12147990677)) (node (lf 855787295240175770) (lf 1153030366324899862) (lf 855787295240175770) (lf 855787295240175770)) (lf 7315693605) (lf 963856087936163868)) (node (node (lf 1351843) (lf 8265006136212335362102) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 140753998102608) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315726385) (lf 864786796906020910)) (node (node (lf 128104984289417) (lf 1071941932995690510) (lf 128104984289417) (lf 128104984289417)) (lf 112713499443340) (lf 3482023) (lf 1144037463741677664))))) (node (node (node (node (node (lf 548871) (lf 7084261378811794538524) (lf 548871) (lf 548871)) (node (lf 1044931881915957384) (lf 882790749048438804) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 16040648847) (lf 3211529)) (node (node (lf 1006739467) (lf 6715398556030482104350) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 129752774836304) (lf 12148170899) (lf 12148170899)) (lf 680011) (lf 3359063)) (node (node (lf 3691241495) (lf 8264952087519248678956) (lf 3691241495) (lf 3691241495)) (node (lf 4094074909) (lf 8560036937906308562980) (lf 4094074909) (lf 4094074909)) (lf 15638241477) (lf 1144000075715338268)) (node (node (lf 29140078370853) (lf 8265105215404137693238) (lf 29140078370853) (lf 29140078370853)) (lf 14430052551) (lf 1657385142991847472) (lf 963877534318641198))) (node (node (node (lf 1409359877) (lf 7379472334386467536924) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 1062934734277804054) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 16309215443) (lf 3359007)) (node (node (lf 13758734477) (lf 7527136360068471586846) (lf 13758734477) (lf 13758734477)) (node (lf 103366241058964) (lf 1153003977105915912) (lf 103366241058964) (lf 103366241058964)) (lf 8523604055) (lf 3514795)) (node (node (lf 963870385950048390) (lf 9371909854331165917228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309039) (lf 1153040262869221412) (lf 4228309039) (lf 4228309039)) (lf 15638257831) (lf 900827138461597726)) (node (node (lf 30239724216359) (lf 9371954913417183887446) (lf 30239724216359) (lf 30239724216359)) (lf 57730333745223) (lf 16577781975) (lf 864791194952532022))) (node (node (node (lf 13221798021) (lf 8264952078723155656732) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169894) (lf 91269867634726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 103366625961301253300994070) (lf 3309863)) (node (node (lf 1302671) (lf 6641611585233067819048) (lf 1302671) (lf 1302671)) (node (lf 9076653868811560468630) (lf 1153051256106614792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457348688) (lf 3277175)) (node (node (lf 1286299) (lf 8265006131814288850990) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 1107982273275887664) (lf 1581121) (lf 1581121)) (lf 15906726059) (lf 864783498371137576)) (node (node (lf 26940786663461) (lf 1071941932593037320) (lf 26940786663461) (lf 26940786663461)) (lf 128106595147973) (lf 2097388) (lf 963875884313002048))) (node (node (node (lf 10134610055) (lf 9371954881531346681884) (lf 10134610055) (lf 10134610055)) (node (lf 4362477615) (lf 107762542051396) (lf 4362477615) (lf 4362477615)) (lf 9076798001593970114710) (lf 3547567)) (node (node (lf 1543675923) (lf 8265060171711282511912) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 1153030365788028942) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1892515) (lf 774704902311346204)) (node (node (lf 14966579351) (lf 9371810779537410097204) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1062958370958999622) (lf 1613893) (lf 1613893)) (lf 17114718443) (lf 918828892922937388)) (node (node (lf 7046832169) (lf 85221547343884) (lf 7046832169) (lf 7046832169)) (lf 1679437) (lf 17249067201) (lf 963882476215304259)))) (node (node (node (node (lf 1204357) (lf 9371657643955939688476) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 1044920335634071572) (lf 11745468587) (lf 11745468587)) (lf 130855441318030) (lf 3195149)) (node (node (lf 42333143932939) (lf 6715425577628246376478) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 1044953871208480856) (lf 1482805) (lf 1482805)) (lf 1826971) (lf 3539287)) (node (node (lf 47832447049751) (lf 7896026213243641315372) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581245) (lf 1153018272636338212) (lf 1581245) (lf 1581245)) (lf 15369543845) (lf 774706001822973982)) (node (node (lf 88255274414891845003001860) (lf 7896107289032050409536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14430036103) (lf 204517015437412) (lf 1144009971319988270))) (node (node (node (lf 2483134469) (lf 9371720694350722990108) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 747687708499165220) (lf 130304007577765) (lf 130304007577765)) (lf 14564237461) (lf 3490079)) (node (node (lf 1171471) (lf 7896125284738862252062) (lf 1171471) (lf 1171471)) (node (lf 7986405399) (lf 1153011673687425032) (lf 7986405399) (lf 7986405399)) (lf 1843423) (lf 3309929)) (node (node (lf 188437) (lf 7379508373079091216430) (lf 188437) (lf 188437)) (node (lf 8523341871) (lf 1153018272770555942) (lf 8523341871) (lf 8523341871)) (lf 16577781959) (lf 963877533244899358)) (node (node (lf 88859811084653856798556166) (lf 698136016694919176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729796874309) (lf 140204310421687) (lf 900827140072210486))) (node (node (node (lf 2617319431) (lf 7896026204447548293148) (lf 2617319431) (lf 2617319431)) (node (lf 131404458762415) (lf 1071947981182058534) (lf 131404458762415) (lf 131404458762415)) (lf 135804250415303) (lf 3359023)) (node (node (lf 11745222791) (lf 7379508369780556333096) (lf 11745222791) (lf 11745222791)) (node (lf 532535) (lf 1153029266142167052) (lf 532535) (lf 532535)) (lf 140752589668568) (lf 3219847)) (node (node (lf 1286173) (lf 8265105211006091182126) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 1153056756349190192) (lf 17248559295) (lf 17248559295)) (lf 7315693613) (lf 918841537642201128)) (node (node (lf 3288670247) (lf 698139315498287116) (lf 3288670247) (lf 3288670247)) (lf 128106595147913) (lf 1933500) (lf 1008913531800387648))) (node (node (node (lf 13355901063) (lf 7084306415907579953182) (lf 13355901063) (lf 13355901063)) (node (lf 4362477609) (lf 1071964473856475204) (lf 4362477609) (lf 4362477609)) (lf 5973401673) (lf 3293509)) (node (node (lf 1220629) (lf 6641611587432091074604) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 1153052356020912142) (lf 1548443) (lf 1548443)) (lf 1990819) (lf 819744752848519196)) (node (node (lf 1581215) (lf 7896125296833490157620) (lf 1581215) (lf 1581215)) (node (lf 11953940561512599404548) (lf 140750776860742) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 17114718383) (lf 1008900880973979692)) (node (node (lf 92919941079177) (lf 792718756098211854) (lf 92919941079177) (lf 92919941079177)) (lf 59928820162573) (lf 3162371) (lf 1144026463994478659)))) (node (node (node (node (lf 1335431) (lf 7084306414808068325404) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 738675561106538518) (lf 1417261) (lf 1417261)) (lf 53331750395977) (lf 3244303)) (node (node (lf 9887797121270128132100) (lf 8264952079822667284510) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852171285) (lf 1062977065811017832) (lf 7852171285) (lf 7852171285)) (lf 122059885199514) (lf 3490139)) (node (node (lf 118209782145171) (lf 7527136367765052981292) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 1153030367264423972) (lf 12684992669) (lf 12684992669)) (lf 7449927751) (lf 810734798842003486)) (node (node (lf 99517145063557) (lf 9371864829330008408128) (lf 99517145063557) (lf 99517145063557)) (lf 1646665) (lf 69826975031351) (lf 878307492533633076))) (node (node (node (lf 10000343173) (lf 7527055294175667142684) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 90170356006948) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14094467220) (lf 3227941)) (node (node (lf 1215997189164187654) (lf 9371909846634584522782) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135801968418983) (lf 1153029265873731592) (lf 135801968418983) (lf 135801968418983)) (lf 14967038111) (lf 3457393)) (node (node (lf 172041) (lf 9371756733043346669614) (lf 172041) (lf 172041)) (node (lf 17114341567) (lf 1071947978161913894) (lf 17114341567) (lf 17114341567)) (lf 7047028777) (lf 1144003926154002462)) (node (node (lf 127004935774343) (lf 747682759421771784) (lf 127004935774343) (lf 127004935774343)) (lf 57729259970569) (lf 17249001705) (lf 1008913531129298998))) (node (node (node (lf 4764852231) (lf 7527136358968959959068) (lf 4764852231) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 972874286937866288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122609976533143) (lf 3211577)) (node (node (lf 1171593) (lf 7527091329569755938856) (lf 1171593) (lf 1171593)) (node (lf 434217) (lf 140746884251660) (lf 434217) (lf 434217)) (lf 942147) (lf 3408255)) (node (node (lf 10478164998020038606860) (lf 7379517383576880857140) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 1044942872669454404) (lf 565315) (lf 565315)) (lf 130307900154029) (lf 1008913530189774888)) (node (node (lf 7046766631) (lf 792718755963994124) (lf 7046766631) (lf 7046766631)) (lf 1044953874296258756) (lf 14093884496544365527102) (lf 918844286085726280))) (node (node (node (lf 9740205152082650513412) (lf 6641602572536254922782) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702697) (lf 1044943975603830854) (lf 11879702697) (lf 11879702697)) (lf 14564384969) (lf 3227975)) (node (node (lf 10537312403) (lf 7895990184446622285868) (lf 10537312403) (lf 10537312403)) (node (lf 1466539) (lf 738672807629848598) (lf 1466539) (lf 1466539)) (lf 7047258181) (lf 900805692213452828)) (node (node (lf 123158188507292) (lf 9371954894725486215220) (lf 123158188507292) (lf 123158188507292)) (node (lf 13490495621) (lf 1071986461069115472) (lf 13490495621) (lf 13490495621)) (lf 7449944145) (lf 878300895061114926)) (node (node (lf 128104447402121) (lf 972862741193359374) (lf 128104447402121) (lf 128104447402121)) (lf 130305886871749) (lf 3318163) (lf 1144031961552699459)))) (node (node (node (node (lf 1597587) (lf 6420241642551826022428) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 891797948437413910) (lf 59926672416781) (lf 59926672416781)) (lf 1513262256791060552) (lf 3391773)) (node (node (lf 11610988677) (lf 7896026205547059920926) (lf 11610988677) (lf 11610988677)) (node (lf 103366241173668) (lf 1071986464089030764) (lf 103366241173668) (lf 103366241173668)) (lf 1826911) (lf 3408225)) (node (node (lf 118209782145159) (lf 7527172396562072010796) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592311) (lf 1071946878650286116) (lf 4362592311) (lf 4362592311)) (lf 6912794663) (lf 878301993499017246)) (node (node (lf 8412490009117514285188) (lf 9371864833728054919240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 40136939708425) (lf 16577880247) (lf 1008905279020490804))) (node (node (node (lf 11074117765) (lf 6715425576528734748700) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 1071946881670430756) (lf 26941189316623) (lf 26941189316623)) (lf 48934106488855) (lf 3162407)) (node (node (lf 1171595) (lf 7379472340983537303592) (lf 1171595) (lf 1171595)) (node (lf 1107989974220161190) (lf 1062924286098538504) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1843297) (lf 3309941)) (node (node (lf 1261056275651919880) (lf 9371765740242601426990) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819226783) (lf 1153052357631524902) (lf 12819226783) (lf 12819226783)) (lf 15638012073) (lf 783718705078321192)) (node (node (lf 8486285992611741450374) (lf 85221278613512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 57730333745161) (lf 17181884632) (lf 900825483422752832))) (node (node (node (lf 9597689991) (lf 7527172387765978988572) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 96767426068528) (lf 1450033) (lf 1450033)) (lf 8191327264458147414166) (lf 3375425)) (node (node (lf 1450125) (lf 7896071247040891846696) (lf 1450125) (lf 1450125)) (node (lf 499755) (lf 747675608838094862) (lf 499755) (lf 499755)) (lf 1876131) (lf 711654507528044572)) (node (node (lf 10551960965571011592206) (lf 9371765743541136310324) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 1153049061109858372) (lf 1614019) (lf 1614019)) (lf 15906480301) (lf 819749701120606252)) (node (node (lf 57727649128485) (lf 972862741059141644) (lf 57727649128485) (lf 57727649128485)) (lf 15772262603) (lf 1153061708313116862) (lf 1008916278633300040))) (node (node (node (lf 110512261111941) (lf 7527046288075924013086) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953460905) (lf 1107994370387132486) (lf 12953460905) (lf 12953460905)) (lf 778333) (lf 3457353)) (node (node (lf 12147925125) (lf 7084360466799689891884) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 140747555340310) (lf 4362575925) (lf 4362575925)) (lf 7852564549) (lf 1008895937198424092)) (node (node (lf 1368227) (lf 9371810780636921724982) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1153051261475323992) (lf 1630279) (lf 1630279)) (lf 7315529777) (lf 864786790463569966)) (node (node (lf 792726454291169416) (lf 698140415546802196) (lf 792726454291169416) (lf 792726454291169416)) (lf 129756131049612) (lf 3514795) (lf 6346391615862070296604))))))
set_option maxRecDepth 524288 in
private def p21172 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x316a072cc7315562c6c07283cf036623546108c91163104a60bf812891ab06cc1e7853b15ed06ce2928361079e0e540fb81fd160a2c2c63188d508b62c8c28e817b01ba035c5648add010e08fc02a81b31887309405b48d583ee2c140e2843b15ee016409a8b190b762c8c59086778a3a30142c5859918ee19222fbc5ab058514ee0418037038304bc57840e598e62aac58d8b1511aa17dc29f853b07aa2c640e08b0501ba2b2407080d71616039456e41c182fe07040df82bb047a2c8c06e8ac901ae2b7402b80870ced17de58a85f71632324c5828c910bee2c640e28c6500ba310a649cb1903ee3246041803718a704ec57845f786b216ec5918b210b1617dc04181c503ee2c1402e8c53180917de011803b006e2c4457884ff052e0db42fb859291ab2bdc46a83d5185f04d458c4c2781c22c2a46acb1515ee016c09a812f16322bc42dd80371646020c0e281f7185e2c12231c5ab08c519de33b8c5081cb073c0724677816e308c33b45f18922123422e40e58a3e01740bd8359047e021c0d78c270c8219240ae86cf0cba17c433e8383087630340918af101ca00b400548cb960a038406b8b0b15ba073c11f88d51196303c19c82f704a5323e06b8adc990f0d7c0208c8698ff10bc63f8b10988731446218c04991b0f742084c0582f63012631c2ad0556318c5914c218a4a0d841e58c20991713942738020985f0d641598c2f18b6310e621867a99130d842828041078e321e1fc837c98df12cc24b466b8c821b3c335813718dd314e6298648990b0d5c1b64bcf86c2148c1e58bce99072c7c640c5170bb531fe27f8b208573166c27842b7856e0ae417e4c7d89a22fda63dc13715e205946064c7398e62c6a63cc3c70a8131de32e86c898eb05fc0e045f78bee19ba639c46518e316f45924c6f98b22bc2636c0b7010e037c5644c058a3a3012635c5430ac131a621d82a9024d319e28e8c65989e2c8a631c45b15ed317e62f846497f72fec3354c6182f6147415981b098bf14941b083cb072a31762288c4498b705ec28f81b08a37146c5fb4c59885e0db45884c578056009c578842f1621315611f81ae98a7197433e8c0298a30d6428d843d0705313e2db8b24974f09345d34c4d961609340df4c4b885e2bc2624c10b070519d61b68baf0ce9311e0378c44986f1b3c61b4c4582622bda621c69b0c8d13a62748570988314e42ed8bf30d5530fe12081ae987b0d5c27f836c88cb04f458c446388c6122c2324c3b8842118261cc5110b1613d42cc843b088a110458a8b1906c201c42998395072e0f1461983cd16221ab455583570d9e00ac61bc66b06d930d615982a698670e5c1e2853909ee2c42618c029004a2b22617c51b088a0e0a616c167181930ae34d860a9853018404142c58a5e01941ca42c385860bc416242a782f60a9a613c17b047e06bc0598c258c86308e3628616984311441ca42a78a2a01640d842a3854e0bac1514bb3828a170c25183310baa2e2c0b04bad89660e1c22e412980e22eb2092c3411765005609480150249307e1ee840c983b03a4080464d8d72193260dc5130a7130663398c02982f08341244c158a1e068a609c2bb040130462168496981f0ce415e4c0d81d2048a26dc4d909b615c2605c6cd0ce6176a0c6c179005e08840c6453181fa0a820e1c53103852f6e19a8bda9813108c2c64c078d9e1aea2ecc5d90ae12fde0288bf6980b0ab40d84c038a3e176e1ac8380849f093c2ed85708d7b1acc35e4c01850a0bf25ffc17f0a5a13c25fec6650c0918d603b863517f71b3c3034bf98cca1aaa5fbc359070201dc33986cd0c092fd6107825286d70d5c1b54bf38d9a19ca5f8c49507f92fbe0bc818c97db0d5c27b83af06d52fae308863697d313dc1d985388bbf12f41a185de97bf2f7c2624be786e20ff25f2c4b50b6a17725f1c1450652041c0b04be1898e2f7e1a486a50d4e198a5eec30f0b952f6e107827304b12f662fd862a97af0f8c25c85670bbe0bcc2a545f3801617cc2f84bd5898e175c365cb890d39186e365861a97a70d042f04bd189f206325e7c44f07292e9e0bf852703ea06fa000c00700022e9a5e6c28d05f92f2e14282be979303a409346bf86be05f402380208bef17dc35f49fd93fa125a5e3c69b0cdd18f6367863481d703ac17e45f98bf218f2045c14d01152e9e27b8539174e0db25dbc3dd07f9189e5db8626978b158c12c46038c4e180c34e84c6978714342b04bc18a6207025dfc17f03852ef60768120977703a40904bb981a209625dbc6d50d392ed607d80f700412ece25c856f0bbd2ec60bf8533038518463628610975f1b3c3354bad8a660702343c6d50d0d1a3630f869e8c971b44325468b8d4e1a322fdc5fb0d152eae337869b0c752ea6003800109ee0dac29c8ba78cd61b3c35646d38d6a161235bc20f04a91ad636986d50d6917f62fe86b6974b0b1c5d1c2f704b92e860c0818305f92e7e1078238973b0c642af85ce9737198430fc6d10c3d2e660c9831104692e5e1b18365092d2e561428b93841e0c4417e46658d9a18fa300c6010cc9194635c86508c9f1b543274b91884210d25c7c1eb0b112e3636a862697171b6c317c6a70c5d2e2636a86d2970f0c4411b462386921b4c36a865e8bff17fc3114b858286126c181815489970514252832302c11326265847f0991) (ReplayFast.packedGroup 6 0x2ec01041f380c6116c5918451163210ec0728b050a2a0efc030853503ae318c0f9805515ba0db401d803716222bc41d984f286db020c06c820083e703940eb851518ed06a607281d700aa091460286430d8a185c2bc8c6d161502e60bf83bf00c6018407281c503ce3132019c3bf07922c441e68b19072e0e1c072851505520efc0318061024e0054074815d15e200cc2798669034e1b3430980c715ba06a405c4063877e0db40318af7026a2c640f980e11616039406b8add00a603b42998361072a112c2268a370af22c7c202849683e72bdc09a8b19077e0e5c1e681f300b62c521b6caf7077e2c140708b0b0d8e2b7407281d3077e016428a817b185d0abe04380b6806700cc1b641f381ca0efc07681c1164614441e6864515ee01943588b05055e2c2c0f9853a855f0efc0e08b23055e0394288864503ce14e435586cd0d8230e459041c1879a0d8422782c481db2c6c0e08b1918a60efc07680e51616074c1c08af700c22c5428981c116320e9c0748c210d9a1aac305438181ca2c540e08b19074e03b446583808cd7142c643438182f6144c1ac8c1b0d561b3431f8673189206c214bc339172907061df8c2701da06940728b15077e14d412f8201052e0e7458886c303822bda14bc0e501da075c3228b150a263102076c0e5162a0efc5828063052e0e5c1d3839d16322c441af803b010607cc585842f15e204bc57b8b250b7215e42be8b1f163a150c285842b17fe163423a82b501da049a14bcb05052e0efc5788b1507022c6409a8af701d22f5433d869b0d5e309c5fc80e487030efc6138af118fe03941c08b1488a703a45e94297960a0efc0318b1501ca04bc09d8af71632191414b81c30cea0aec229823d038a005460d815d02ca1aac56e86cd01ba184c6328ac88c8b232c072429782762c640978af7162a0efc14b8b0b03e61b0c3358b10852f2c8c07281e701ca2c5459084f5052e19142c586ad0d9e1aec2c946498cba1922610c17b06b218fc33981b118d20e0a5fcc1e70c152f561df806301ca0e9c28983590706314421d8b2317a70aec0934bc183a62c2c58dc0e1077d0e06289835903ce0e02555c3dd07fd1b1e06b83be8d8700ec1e88c2889e700cc2798be88d63075c6028bf90a7119d60bf82bb178119ae1df80610066039427b83590cea05fc3638c81037e14b458f43bf81ca2aac0f58aab01ca0f541db8b11077e2c642178c4715550db61ab84f706d9182e3228b20887f0d6421f43d587aa2c6409e8aaa87ab2aac3618c5d07a913ce356835709ee30da1eacaab07aa0124026804b15ee31ec56e43d581ca182c59185110d860f542798533160a3014324865d0d62232c29c44f38d8601bc3058b2306c22aac1ca8137078a2bc4588802b09e5182e3058b0b155619ac027804d00962c1457b8add0496070a335c6c30a5e2aac072813702622bc457b806f035a03a41e2812716220aa415d835709ee00ac582817b0a2a19ac0d848d582f606c2465c4f516410e061c08c1a8d872c5455580510c162c2c361865d0c1a037c6188076838701b40bf82bb03851b1e1268c828d8719f407285130bb51ace0658020887f10fc1c1460b955604f4305467782f630fa305c60b16322aac62e860b06c22c64555813115ee01bc33b847d072919de072852b0af22c7a337c5151195182e555813716322aac58a8af100a203941d581e9085e31fc588860b1835191627a8c1a87031aac36686730701182e01580e503d21abc2c7c69b0c1601da279c0e50a220f145888357072e2354337869b0d5e30ca209c56f17a50e160378c20835b0d84037845b0729039658d8413160a319c58d81ad164213cc2098b05070a1494072839706c219dc032839518c610ec6278b230b16166436186cf0d76163a0d6c385163614940728397035a07142a041ad88262c146278b230a3a0e1458d852501ca0e5c1b0867700ca0e54631843b02f62c842c585990d8e1acc32281b1035a015456e8407163e090458581fd0a8119de2098b05070a2c6c5558bd500de2bdc1558c4f164631c458c84410cee2c825eacaab1636317c1c24679808a31cc1be467783aa013c33b441396360e1407283970cf22c6420981f718a601c462b443d89462f52209caab16360e140388c5e870b10f45558385188a2c621c2c413087a2aac0318b0500c22bdc1558b150a3e01241ac8b1b0b762c8c59084450b1616641c286c6988b104c030813515ed070621781c0887b039458a83a9188a2c62209cb1501ca19e458c83a91556038458580e516320e6c5888b1b072e0ea45558413160a017428f81cf189e2c8c21e82ad18ef3014324865d0d9216642c58b20989f313c58d4c7387ba125a209c03b03ee020a207c40f091a104a33ccc7116350e163598679070931ae366861298cb021c0594c57806e020a62ac165024530be11f81af0c861b1430b80b7010e30ba625c4b9172d311662280e4988f04dc57846598daa19641734c45873e2c4409b8c4a87ab2bdc0988aaa81cb03941ea8065188e2aaa1eac0e507aa2c6a617c0dd1591306606f823a919705ec0e88c5488cb12bc26743d588ca018457b8c2f00c601841ea8079160a2bdc15588ca88cb2c545558c1908c9186632e861898330124622806d160a315c1ac813715e23064366866911a931662828c6a91ab31fc62c41b38556)) (q (ReplayFast.packedGroup 6 0x32644ec83eb13b9327609e89de99330d7c64c4c9b80a22c9264bc4dd06be325c10f876919330fc41f78a66992f274c0b581f10afa278264ac9e50af2275a3aec14b029a1d743ad8020992708744e94c918212057a647c3150b95321e04981569907142c2184c81896e16ac08e84608a93152424b4c7f830205fc1294c7b8936300a63cc1150236008263bc4a30b86050c24d81f298e3084c12c4c6f8942128c4cd4c6d8c4e1322055c0ab02b531a6248848d08c108a631384c4844b08a416f822498cf2e245c68331188e058c2b180af0829319621084b3070e11cc5d6845f0b2a040c5d94b57894612944564abd96ae2af41cf8b64958b0ec41d78ac496bf2d6c55b83bd16bd318e2f58c5f8636172a62ec277036a07fa62bc30104c2315a179c56f04ad096e2d184b50bb9095e12d82f304ad316e2d180b898af08341134c53836a0b0a628c33904ee313e0da803304a9313618785cc98931594623c3310956114a622c3e50115310e286816a89d3138c2744c4184c6306a5e2c0af178930fe286819a8ca718bc3294c398a1a173a61bc20d04c6089a619c391081d1a2e1928456813f1a2c2244099813e0262618c20f04ea03242b7834104b130be2b28452813302640104c2d84f6064c0ff4c298bd6172a613cb8908a530960c9829e984301a40104c1b8aca1b4a60ac0c917b51b4e3698452980b0cc422b8b8b02c5300e079815497f310842184be989060fd2162c2c50db52f962cb84568d171a2c36d46258862011431240ed808603b25eac1030b2a0b025e9c1b504a51426284819a97a3140c4654bc18a1200e40b54bb183b6232a2e8c3cf0ba12e962838c7896c3141c5b04b258c6a232a193c4d1035d06fe27c80290c0e181431e866509e6063c0ec8305041a06fa141c0290c6a2c920dfc515009e076446a8283064e092432881be8bab01a42ea4b95804e0ed46424b2589f2232a591c4f7164301dc32dc65b0c0d2c7e012804b00ed0f1622883c50ba52c76012807696370f9c1b546c3807a056460e828f0d86321258cc50319090db61fa83bf06d92c562838a368cef146433b4b0b852a2c2a588c3e7161b140c1b54af78a32009457b4b0b8a02063a582c5030cb9152e28b802517ed0f7e1ef854a96070a141604af7848a2bc603b8add97fa06ba564c51717ed0da65d78368946f0f1c072495d8a66068a465c02f04362fba36ac05905562352368c28506720b02367c311173d1b36284816a8d8f108463746c5806a140c64282930d8719c42fc818e8d83086c2818bef17563212287c50f02d51aee2598c8c83b314540ec81ae8d7314cc06481a28bab09442ea443f86760b0202dc05b087d1ac619983548d5f13140f9869e8d4f085427846a589161244208469b891e12542064699897603a234bc4bf02ed1a5630f8b848d270f745f344f589ea14e2322c0310c891a4625d8685867603a205bc23f035d002e00580b68d0700ec28380e48d03310c0d5467f82fe008233dc4d106d5002e611800a8cf3142c55545d180ca174233ac4bd01d119ce1f0808a8cdf28d424b466786722e9232ec3ed06d5196e5d78c848c9314ac0b2464587da2fb231fc2cf12b918c601683ed06d117d62fa81a88c4b142c072453d8a7a16ec2c684f08c2f122c248840c8c270ce415f460f851a3022306c1a90a3e08fc2fa460b816e30940d745f58cfa19240d745ef8bde2c340e78b068bdf075c0f38b028baf09342eac52d0345174e29981648ba314940b2453b86be19e2297c04b0cdd06ce02e81b289e705e45e84155828605520b1c14502c5062e0bc818a832305e40c8418982f206220c7c179031d055e0a1815682a3050c0a841538286054a1b4c35706d10dbe1ab836e82c305140b0415f828a057a0d5c17b03550e0e1ac8382835f05ec0d744898b86174a22bc5c30ba911562e185d088a7170c2eb444f8cce18c2226c6670c490b1635382c488971a9c35244138cba18321e6c69b0cf50efe35c868287671ae433f41f38da207ca1d3c6d10d010b9e36a82e6872b1b1434243818d9e183a0dec6cd03790df634c848886db1a5424442e78d221222162c697091107ce3498488837f196c173400b8bea002a0dec5ef001506c602e8c5a835b05f460a418d89fa06320d4c05d1805068e0bf81be834305fc0de415b828e056a0cfc17d034506760be81a0833705f40ce416b82fa067a0b2c361072903b60be819a81d305240b540e586be0df205cc4b90825021629781ac80c70cf45f2405780e22ec2019c2f705e60afa000c3bf00022c540768057191d003e01084e5037d00061df806300c20d840078033079a2c6409d8af101d205fc01b8021010a03941e48b1109ee0e5c299838707ca114c6068c2d164605740b2851115ba104405c85390d561b3430980b501ca0efc031800f00660f3458c813b15e201841c38453164614441cb83c9162214cc616836101d205fc01b802107ca30340b2841101720002019c3bf00c614cc0bf836100c228dc1ca845108aa115c58c813b15e200dc074802107ca125a007cb0501ca2f0407283bf001e0f2458883cd16320e5c582851500c613cc5f48af10d5603a4366863f01ca14540bd83bf00c601841c38033024606c40b2805515b9003e5828361077e018c03080e50a6a07cc1628395164614ac58f81a915ba0db40078c548177) (ReplayFast.packedGroup 6 0xbec11c81d3000a02c42bf89be816302c424a803b080219fc01d8037140e087c65286368cff125401d8401006e087c1f886370afe282a31bc147105200dc01c82ef05f20a7433f40b1935a00ec01b88f4811f124c2194005800a023c4ed807306de02c2047c00503a6079404783a513b9023e011805100ee181c5d7863d0c6e274c27e808e8c6f008c0a5814d0d7e276427d8ca506d5023e4e68bef13a5001603980b1011e00141f7857d94e60dbe20380e2800b023c24a83ff000a01cc05881d305de0bec11c80e306de087c03981c7123e05e420383da838f0ef42038a7682f30ddc48f408f892a0ffc002821f00e6074c17782fb04720dfc0bc808f074a247c1bb83da82f30fbc047c57d1509001610f80b103a6008c17782fb047212540a382f9038e06140bc84fd03ba232c31983ff000a0d640288b25073e0e945338a8b008a0a9450582991042240c04780f1037900160398023000a038c2038764800b077427e88cb0c7630ac31b8611043e2c9458f8005012e0fbc43f4c55826e28323b2c765181716f45404765892629d41da876514c928ce5198a73077629d2519c3a507522a0a4fec139150521fe4fa836f880e29ca0e3c1d3029605340e3836f10fe1afc02188f5892610da43fc07303fd1d9602284348c1b0dac1c0cbfb00ed0dbe1b781d305de0bec11c80430a120bbc17c82a0838f02c40e982ef05f608e417c8381038e010c1508508838f17540e3438183e20dbe2bf8000838f27ac04381e5043e008c0e386070702025c1f8836e81630bec17a80b1019209622bac13714110dbe5198045032f04dc50040b183a60bbc17d8239032e15d405841c7804612542478493038e01dc028804d027a19bc50b83851471071e09b813d0262280451c8a17008a0e14519839f1469068e4e7812d13a102c64e6849513ca28fc1b780b1138e00ec2008a6f07e223040ef81c7034502c61b789e5004612540ee818d0c6e18440588a13008a100453783f1118102c64f2849501610dbe27e89e5038a063431d8bc706de00ec02289c7026e284a058c3ff15120fbc24a814b091e124c0a488f510fe025c05889fd027204b45498a290816114462a436f93ca008c53783f106dd065e0e982ef05f608e424a814b028e053435f8039008610042ba8a6f13ca271c50983f1043e20a430681970cff03cc481460d918207440f481a3949e2a6429381a284072f1c1b741d385de0bec11c814b029a074c306817d0d7e32ac10180210cfe1d9410f857513c91d9624a840105f6051c17a89e3153e1d9412a8a4d04821e1404986ec8ecb07c42bc8a968cff0bbc17d82390c1a05340a584950d7e10043b48c9305de0bec11c8495029a052c30686bf08021da40be8021040606140e982f5192e095433f8c0a8c1b074c17782fb0472052c17a814d0c1a32a44e687690eca09540bf802106be32941af8c9393c632845364765939a1da40a5814d0eba302c33f8a9f147a09040178a4d02fe0084272876503462a5c0e28c9a8cff1d743b484950296123c0a683ef1512102c12083610cfe291a605c75d029605344f189e5048227540bf802106be32924e6c9cd1926278a4e6c21b043e28f2306c2ef05f608e424a8a5b0c1a275a0e9c2ef05f608e424a81d314b6275c101860d87fe28c4110876907de2952101c9d714b60bbc17d8239092a052c0a6817d0d7e32ac010840114a207141b083f109f600c452982030fb20dac04086711372104c64f4203873a0e7c52c81fb1371074e17782fb047212540a582f5029a32646518c0b04a6074c101817d0d7e32ac010840106c232bc4ea89cd13b2276c02a860d073a0e7c4f081fb135932be10f8cb50eb9080e17a82ef05f608e464c8c0b04a6328c24a814b029a32bc10f82030eba00841af8401196b1da41f88a43047e27c2657c9d5139a274c11f821d0eb9080e651821f05de0bec11c8ca3181632640e9873b09be125424783ff081a1da41018ca483a7326424a81d307fe32ba659c48f19630d842064cab8296053465541d3838a074a605cca305de0bec11c8c99092a0ffc60581c5195e074e4ea81c703a6274c36689e0995f052c0a6821f0ed232941f786bf148e071c0004c0b880e052c0a68caf043e1da465283ef06be1afc5238a730042000428f805d09be06340728633072e302a657c57f13b932b65fe8076995705ac0be84dd00411da60a5814d0ece1da40104ca5994a0fbc1f589d8994b27741f88a6699470bbc17d82391932052c0a689e3149a328c010817d09be28f410d81c70e763294536820314f2147c4f1817d147a086c39d802f09be32a4072839717ee02044e24ca9892a0ffa101c49504060ffc072420387920f1c1014ca585de0bec11c817d147a278c10d849506ce1004650876699470bbc17d82391932278c24a835f080229b46528ca314793296526836114f2147c1af8a6d006213740b581c5194a2a5c0fd89c5073e2fda652c581150d326624a814b029a05fc010835f06c213742008c9913c629b453c8031194a28f40b581c503de07c44e28a97076e329e2898bf6994b0d7c5368ca384361da4650c3ed150d326e1af8a6d0a06086c018836114f21cf40fb89c5073e326a3b2c36114f20d7c536839d03be13cc3b2873d0c76020461589c5193f014403b4c99892a0d7c2008c97092a0d7c200821d0ed2))) (q (q (ReplayFast.packedGroup 6 0x10440a6814b06c205fc010804506de282c4fe8385025a28821b7c14d02960d840bf8021008a0eec064805718aa07a617a82f9179e0e141604195832a26fa0c4c36f031226fc03f81958af6271a0c4c07f03ca06244ea804f032a07a427a89d900ee181c5d78c3d13cd07a60ca818913aa013c03f814b029a1afc1b783d113ca068e03b8bfd0ced06560c489dd0a720ec41dd89d913be10bc1c281a2831314e429283610a7a06540c48a47077629242178385140604b450c41898a7a0d8429c8525032a0dbc0c48a8907762a4c217838503d1062602782ef05f605340a586bf046a009403f82f50ac6090433b82550c8218f42bd814d02961afc0a380010436062440f875d01e601145054195872e01fc24a83fd032a15dc0c8857b15060ed4533457795120ec45374195800a141417d814b05de05342a185610a8208d40ca817d004114f603f85390a4a00142828361092a0bec17782f9092614f41fe85770a86158411a817d09e217e62c685918b6e172a2bbc02506c2052c0a6857702fa00840218591009e01dc3038605175e199433b8a8914de18c450945918aee05340a5836102fa0084021858b940604b409c8a19070a29222bbc0250aee291c5218a2f17a215f65d58b048aef009402780770c0e181431e86650cee28fc5e88a6e8a7b01fc29c82fb02960bbc0a686bf078e08d41b7853d009e15da29ec53d0aef291c2bd8a4e8a7b009403b86050cca05340a586bf0cee28fc10d81ff117d14e6026807f150a15ec1b78a988a2304dc50744f9804a077436044f5804a00ac4ec409797d6025a228c45107520e7c534445194ca0ed453a419185de06421e8c029004a274a1e4c1dd17a10e0e0f28bf6850716dc4e5418f831e0e7c1da8a77181629d20c7ca6514d60ea453485bd14e101360c7804d050626fc1d1836f13790a0e026818f077a0eac2be420984120edc1de8a66841326fc1d789ba831f013403f818f0af2271a0c7c3bd031d07a6509812d1451013603f804d028316044ee404d80fe05040f4814b029a009402686bf041216045398a6700a22c8a104c36f00fe16040c7c5791511013603f8141031e0e0c1048283009a0f22141c07f0b020002104c1e90a6a125424784930cde0a0c2bc804f009629ec52289f3041217521e4c1e9050615e40258a93080e27da1dcc131142d04ae095812d143901360f482830af2012c026812b1452101c4f44383804a1d9215dc495091e102a0a0c14100fd06760228c1c831f01fc09e81418b0226fa058c54317fd01fe03f853d0162296403f89d705f60bbc0a0819d02fa05fc11a8a311482080401784f903c614540c787490a721cec35686ab01262ebc1c1836b14a60f24528419d8162296403f8141033a11a40a5814d00420d7c1b083d706be29440588a5900fe05044eb849514aa0ff41f687d8833b00ec01c803714a228c450281e30d89063e0a3817d0dc6073451841418772295203fc0b114b2050403f81eb137200e40f18a3080ff02c452c814100fe063c4dc83bd14a9063e01d8a51075e2952095c14b02921144091407f816229640a082990046275c24a8147025600ec01c803714a228c45028a5507fa19141f686710bf2063c079881900fe217a095c0b114b2050414c802314ae275c4dc812b033a01da14cc4f709f229440238a30833b181c31e8baf004632145288047033a28c20dfcc8514a104ae0a5814900a2013c0268a531482286c1e2845102560aec5288a5514c20fb42888ba88283050452b419d831e10bc502829914bd050600280b114b205340a5819d0042137c27682ef05f605f411a84f514aa232c0a083970746294c23a81648283295452c857702fa28c40bf8a41039a275c01789a902820f444dc804f00ee038c05781be87a329640be8a3102fe29040e683d104021d2227ac49507fa15820ceca55016229644eb8005092a0bec177835f06c213742758a5107fa294c32283af0a2619b45d786bd0d5a1584531823514be06740e284f4833b0d7c52884f709ba067414785910b72162c53040b18296053405888f50042240c53185bd14ad240e1af849308d210c247ac17f148205f451882ef05ea0be452f85cb0b6e0afc14f8a61052a0ab43c9438382fe290402e851f02fa28c40a581490cca2fcc02d8383143610ec09582a9039206c2465c14b029a322a29ec13d137102c646580b1137204f452b40b1919614f424980b090ff01dc1b486068a7b232c43f42a58022004c28282f90926074e2a1853d0a8106462de85ca800b074c002819114a2011c02289d714b628c41108a0505de0bec11c849505f20ffc52a83ef14be0a9414c8902919716f4531487f808a281401d88cb1371064600289d714b6074c0c8822110fe28c2465c13914ad064600281d3032221fe01c8043137213ee09b8a04832312541b38401000a275c52d83f109f6074c01182ef05f608e40c889b914620fc427d81e1031a18ec5e3836b04070ec452a41919462051c4148023006e28140798191040618ea33fc0af0d35087e247840c800b00140e9821f138a00e417782fb047219fc53689e3139a00dc5088a87092a10041f686368ecb07a4653421f800a074c33f8a6d0046278c3b28a3d0086087a3b2c1dd17a218ec5e38765160a2a1a3b2c3b1150d19fe01d8045138a087e09b8a10816300dc219400585de) (ReplayFast.packedGroup 6 0x73c15588c8809b00ec4de81c5137200c403889b700de26b40438049047e26cc1558680807702bc10f40398a860bd417c850517fe167c16040378a0a1502018c04d000a06240cb8031006e2a140fb83ae806f01340c4817f007600c4533807f0296053429a81ef006e00e4010836114e60e740f3836102960524386874b07ae11cc09187530212288201bc03100fe06240f7804d02fe00ec17d82ef092608d40ca800103be063c01b843683df01340c4817f007600140cb8543092a0ff417d814b05de05340f7823500f6008403ec4dd0ac100c6026818902fe00ec03f814b029a01f41dc81c503ee07bc15d858114d628ec53b83ed0062086c2818bef07322eac1b543b980fe16040028189092a01340bf803b07fa065c1d785d500fe01f417d814b05de053453583ed0d360d840108039006e08d451d8a0f043618da1d7c5d5092a123c1d7407d8312065c0028495091e0f442ea807d13c20ebe1dc840c80fb01fc0c4819707a21754026817f092a052c247814d00fa00e429c407d82fe00ec4ec83af092a052c247814d00fa14e6658802080fb274c0ef8037139e274c17782f9053a0a4c03e88ce87a301340c4807f03ee0f420cbc04d0312065c24a848f081605fc0a5814d05770d8403d8020832f062417d82f5032e0aea299c361081506564ee821b000106260ca818889ff28bc11f89ea8077052c0a6835f007600821e8c58113c10626002848f092a0bd417d82530822150c0c482ef0ae20f162f185ca843f12541bf821e832b035c026418f8296053439d873d004106260028543009a125417d82ef09b2232c01d803907fa08d42b0417986fe0aea026c179137e0624539805107a201fc4ee804d078a1254247840b081a063c1c18a470baa14f40e281950001063e0c48179137e01fc0268369078905e6002807f009a06241e2849505f6052c177848f029a05e41f384ff07a2102c2068c59046a1afc0c7853d0a660fb45328383148514ce4ed89d50707147c1c143d1829605341e886bf09e913fe0bc83e700fe01340c483c5000a125417d814b05de123c0a689ad07da26ec35f82350a7105e603f804d03120f1424a814b091e05340bc89ad137a14cc4da86bf137600c41cc82bb081a272427f836b0cd22fcc0d489b70a7b07c42ea453383121254247840b05de0bec0c2823500fe00140268189078a141424a85430a4231645f8857717ce13e60ff854082f301fc0268189078a05e41b4c191146505e603f804d03120f140bc89db03ca01440a5814d06d2274c35f84f513b20f2603b8607175e31f41b5436980a20014282807f005201dc3038605175e2fcc58689d90af627942a18577035227520bcc07f009a06241e28005092a0bec177802509f206140ee83c9046a05e41fe8a6518b2152c537417986d213e417782fb030a08d429981790ed114ce1af807f0312052c0a6837b004205fc29981dd004a29140278b250a0229f2299c1dd004a01440ca44f980fe01340c483c5000a125417d82ef091e124c27c82350cde079402880250a0a152c03b8a3f0c0a150c62c8bf30af913e61b4802500fe01340c483c5092a052c0a686bf07fa13e45328533038a07c4522804f10fd14ce0a6814b02fa051c0f288c110321d3c01080430332282407988d089f3009403f805109f219f4209853289f301440a6814b0d7e009403f804d03120f140f280770c0e2ebc29e81f109f114f60c480e3092a123c0d485db09a2102c1b585d5148513e60d485db0cf6290a1b4c4f90c0a2fcc303807f0436085c0128005009a06241e2850503ca0da42a5853d147e150c62c857d97e215dc0d48a2e8aef0d7c17782f9092617e45ff453d842e12540a5848f029a1afc1fe853998b2102a1b4c21b0296053451a86bf06d2299227cc07f0436085c0268189078a13e4028804f148a28d40f88cab008615d227cc07f004a14ca1e2c14b029a27844e18a8514ee00941d2805109f20f1410d8a3b0d7e29ac1b486070a67079403b43c593c2270c5428a7709f20e9424a814b028e05341e28a3b02fa1afc1fe83db10be247c3ec80210086066450780f312d10f1602883a5004a0f1227cc051074a00940a5814d07da29ac35f8a3b078b07740cacc7d164906260268189032a270c27c814d02960d840bf8021008a283c0968a25078a04e454744f980fe01340ca89c3031229ac0a6814b06c205fc010802313c22a141e48a3b008614421e4c3b10afa0f220cac14d02960d840c4817f0042001417d82ef05f2124c28281950a862ffc1dc81f1046a15845f883730ba616742c643b98a0a0d842a18bff05f2124c094859f0b19065e4ae86b904b106560cb8195077216f41b789c1137e0eb44dd43b9832e06544e58a7107622a321b7c36f14d20ec4541436f876a0eec5334195832a0624071853f0d71065603f8195091e1254208818906de07c435c436f80fe06242e9819705f60bbc11a836f070a32741dc84f9027a29a21dcc13d14710dbe247849508220dbc1dc813113a10ee610d83b886df02bc0a482f505f221f40648057058216d42ca8921095630120cbc14d02960d840c4817f004201fc24a82fb05de123c17c86bf078e011411a8411032a0dbc0f4829d0a6614e410d81968a73051c413890101e604f45064533826e273a0f4c53303d203245df436f80fe06240ca848f092a)) (q (ReplayFast.packedGroup 6 0x68c0a08027037a071c0ec836103a6010453341c78346071a0ecca47009e295401b840713ea32b429741bd806e050427b81a30cb601dc0de8407038f2a242bc8a54837b012c4fa41a38b02009c0d181bd008200dc528829901aa27bc0258b20837b009c0d181bd02820d840e9803703b200143038baf0b02071a0dec14106c2074c0d18027006e051c0a680ad042e06f4279863b1856076603b804f009603544f641bd800a05340a380ad0466160451841a3804e00142c0808e8283009c0de81a3004600ac0148581028200120dfc0ad04660f520d1c581034629ca0dec037000a051c0a68a5300a2023c03b8607175e18f40de81c7015a010414c81be838f0f9c1fc8a5517da29420dec037000a085c11984f31461023e0a3814d011d068e01b8ca68313085c0564141821a051c0a680ad04660002086c3f914cd023e011802b0052294451883f9046602b203fc02317ed016e103807e804f00dc018808f021a01a4013818900b62754522854b149d016e01b8031021a01a4013808f0312016c0a080251929050628a8031009200dc03b86050cca07640a0824117ee294a0a0c03100ce04c4514405b8062012452c89e114962a6401281a2804f00c40868069011e06f40138a5914ee278452580250705009e047810d037a00c40338049006e05043238c2b079a01dc27a8025004e276c4e889cf085e144c02d89de828300dc047810d037a071c2898bf7004a05044eb41c7806e023c08681c7000a00c40338069148a287c61a8a7f0a52063c54041c7818200c20dec1c7150a0eac53941a18336063c2e5419b85f2124c2c6418f8a8617620c4c18907560e94542418994ee0ef4539410d811e1a6a04ac5190cee06bc12289ee811f01cc018803980d6038a01bc005006e071401c807f012a00ec04781e50262286a047c095038a00e403f803b006201b40ea81e5148101fe01f810c8073025401c89b903b626d201cc1e103ca28c201bc005031200dc01c8095039500e601b81c500fe010c0cd4037831e071401c8037011e06f40f08a3e8073149c2eb824d003201b401c81a0837b01fc0068ba7027a2a4a0c7c48f0ac607140c784950821023e0e2808f012a063c0de89b300da2e9c0efc495091e10420dec1c5011e149c0c78495091e06f409481a1049a10520dec09502060bd417c82830581023e04a81c5011e072c021807e811f02540e2808f0396011c03f408f806e023a0cdc095038a0bbc17c81cb054208bc2844189800a02540cd8189037a270a0cdc095006e071403f8043033626c409d89c0833707ac09e8a8e806f071417782f9006e143403f822f00860a840cd4037812a071424a848f0396063c0ef81bd006e270a0efc1c5012a072c0c78495091e062401bc037079610320e5c1cb136a07244db41cb83c20754517418983d606220dec1e303d626d20c4c9c303c228ea01bc527006d0436286823302d50256070809501cd017e02f869a81cf03740184095892a123c02f818880ff08bc6214045812a18443044005950e011400280dd13c5011602289fb00fe28f44e280290096072c07381bd021a01da0e9c14b029a05fc03880208397011434d40e7838a011403f8a3d092a123c0ee81cb14b6293403885d7082102ce28180350c6a2fba03fc00513c612540a58147029a05f401f80b3149a039c03f86bf004229b41fd8361015a29e41168a5b03a6034c4e2802b0705074e00289e3029a00fc24a814b00fe05f4659802080ff00144f1807f0cfe03544fd407f80de019403f89c481cf039c0dec9c507620eec0ef8a6d1522289c21781bc81cf039c1cb800513c600fc0328a7907460e6454b8a6d03f61b34053868281cf00144f1803f02fa052c0a686bf00420d84536839914f102ce24a848f016601a407341bd825a2842059c00513c600fc0be84950296123c0a6802106c21034022c00501aa278a002c0b3138a01144fd808d000a019c03f418f849601a42eb818e800b036c00240d9839601da059c04513f6023406c4045892a023402289c5091e02bc206806501c20012022c0af092a02342478045016600c4073c071081902ce0578495091e10440228025011a02cc07381c503da2c7c51e810d8c0e18f45858aa081cf175c036807e808b29340ea8a4d0096021c04681bd153e02cc58f8bfd008902ce24a83ff072e0e941de83b1077629e454b8a6d1522141c51b800d08ea1922022c087009629340de8a9f021a289c0bd8025092a02341ff82f505f22c7c3038605175e18f45f980b3035208fc53c8a5b0a560aac46a82a709aa2a5c2f980e714220af40228a3d03f22e9446b83ed14d9011624a808d07fe2c145858a6d16c2011451b410d949a0094025810d03be2c7c3038605175e2fcc0d48a7903ce199446a82a903a5079e26885150a3a2a5c5518085078e197453641df874a0ef41dd8a79152e0e1454841d38c0a2fcc0a58149035229e40378120837b091428c860a821b075452640b382f631ac33281af035602cc26a810d03790736255816281b3017c06c8004838f0e940e3418f892a123c0c7840a832f0734000419594aa2a2433b8a46831f01c44ae418980ca103203fc131144d00ee018803b018626ba026c505002e006417c84930a42074a01dc9b9006200ec4de807100de0bd405782fb04a626dc11f804d136626dc17a82f9057a) (q (ReplayFast.packedGroup 6 0x1424a82fb0296123c17a814d001a0134025803b1372270402089af137e016c02f89bd06c232244dd83ad00ca26dc129823f0046009c3c080490041009e006804b0082019402f89bd06c2016c002814b029a008c013817d00fd009e006804b00be26f402d8005008201944dc89af136e08fc011803707120bd417d825303fe009a03fc3890041008e24a848f00461042032c04d001a012c02f89bd06c204e40e9405f8082087a02dc04b001a016a020c00d00960102026c04d0097012c03280e6809b0034026804b0796016e02d89c2809b0034026819113850136006803b000a19ac104800d0076012c002805f1386035424a848f009a0434208404d935e26e41b0849505f6052c24782f5029a074c4db8253047e1e04010804d0821017e006805b937e16044dc404b809600340d4803a8097017c073404181aa00ea01cc0dd03fd009e0a5814d0e7e1d04010400d804e00e41b4800d004e001424a82fb091e0bd41b081d3008200c4035825300930254208404181aa00e41cb80050cd60d8400681d3004e149417d848f05ea094c0ef8543012a15c41b785bd179e177201cc041035200e2020c03901aa0d8400681d30082013c02589ec80830bd41b0800d03a60bec1298041029a052c02480210072009c0028c89006e016c4f88a43047e01fc3c0405b82fa009c0028c8906c200340e98041006e00ac03b86070c0a2ebc332805b011e0f9c586836b09fe0c9a047c037001a0d840e98027000a05f417a82fb04a61494020850500e6051c0a680ad042e13e405984ff00ff14fc39f405b828e0534517805b00fe02ca024c039004e00146448361001a074c020803705f6051c17a814d009201bc0358253012a023c11980ad07ce04ac015887e825704c450e4095802e14941b0812a811f023c2bd8a67032a00ac656408f828e053451f8a6f005202cc03b82170c0e02b45d78b1080b728bc521802907022c3201cc05b006200e4539806f0262288201cc03100e600e4018804900b601040138037000a276c01280770c0a199404785210d3601a40338a45143e2a040998c6114fd023e2bd8a7a80b7016c1bf81a880b700c41bf8027000a05e400b80190a0a150c29084f100b60be4249859b0b19016e24a848f012a15c2020c027006e00140208a5300b6023c0de8a5d035e00c40a08188837b0014047804114a6016c01b8ac8811f009404789d6835f01040d4c495091e063e06a840c8313146c53041418a42298c099c495091e063c04ac0cf0819016e1d28a548083016c0208a5707762952020c05b072e010403589ef06c200340e98a41009e009c01b8005009a297404a82450c86308c09982af13ad04ce644820314a1016e020806b13de0d8400681d31482013c0138037000a016c52b83cb009a297457b809513ae191c047858e80b70104037813280830d8400681d3004e00dc002814b029a00c4010808f19122944101804114ae016c099c133143501fe1f3818880b729440be8a310a0600c436286c31409010652082f505f22f3c1c283cb14c20b1c50d82b30f59008e29282fb05ea05042038252801b0034018803d09f60034018803d006e016c020807f0aea04dc0068031007a008c5648a12834303540184041800a009c0208527091e12540a0825100b61032020c1a100b60014013803705f60bd402085210282068e0648252808300340188041148629141cf80231592293a0d0c00d0062010402d81a308a2069401f8005004e1414039803703420f6429084f88347013c02d8023000a009c01b807f034214840a0823d034606a453f851d15e106a628f85f4834716ec01341a18046013c03b86050cca2fcc33b81a914f5043629082a480ff0034018804100fe0e7c1d88a7280ff29941d28a6680b700340188027000a12542478525021a016c1e582a500fd016e0278525007e00f40208023001a001401b836f00b6068450080770166181c3028217175e1994586867707ce316450941a180820dbc027803f004600dc00280770c0e18145d786650cee06845ca836b14722a4c1f380b3042e31620d0c03f006e00142688503035e28fc11e81418022004c095c50505de150c0d084f0821b0014013810d025604e6249800d0062010401e8432825714940068495091e0f2c15281e908210436013800d006200f42c5407f81aa104202dca07027204ac534402780e60014013805b072e19ac104805b004e00141cb866b14d60ec4542405b806e04340de8a4b028229dc02d851f00fd016e08681bd1496013c0138073000a068c02d8a3a828304340de8a4b009e009c52c814114d600ac01b8005028e05340df800d00d6068c4fc80771476181c3028233175e199405680b707ce19ea0dfc361021a009c0a5814d037e28ec0e3c17d007e00820dfc027037a04345258037009e0504535802b00ee181c5d78b18837b043401381bd06c2074c01e8510837b0504535802b006e00140a3814d14ee01440de8a3b046600fc05683e7079106f60a08a6b0a06014401580371641068e0a08a6b0a0600ac01b8147029a01dc0598607042e2ebc58d80ac828300dc002814b028e05341af804107f202b410b8233147600a40d18a4b02fe00840248140834700a4027814180ee181c31e8bef0a022a6a086c02700e600dc0028147029a068c0a08023005600a408681be8283) (ReplayFast.packedGroup 6 0xbee17d80050a9a0bbc11c409586620252366c4ab18cd1b1605182b88cff128c33f84c486271b8c3a6873b0e8e0c4c3ac46c3864a0c8418f893e8d83029415c46bf8976031c64646b98612055a28ac51517091ace3ee87af0fca043c393400f82fe003a356c1ef12151aae426810f10111a9e24d849910311a4625184a5094222da341c32301651056259841488bf12cc22f42298452131a340c25102c919a633486da8cff309c34e467d89461a2a33dc2f105d20a7a33cc4a3064a2f8211bc17d046d19d6192824a86270c9432d42b986260ae2157c149055d19ce1818156846f060411b408f8946023a338c17d02fe0812336c17d0cd9180e252860302bd19be072801109e1028605080208cdb05fc0ff45138c3e07ba114c62702c107ae252822902c1075e33681eb03ae144a336c66d03920784289466d960e075455644ff80ce01a427f46698896131a1e8cb89171a083c13a833907a10ffe1ee80a707fd19762088497084615a232dc1ef173614c2288c0930aa214440f74645897219142a98bd68c8f0c9419188b88c8b172c02582e90bb903e6049855101f1160619680b2834706d40d143b98b020ee2019c1b500660222163cb47055a2caa0dec183003a005c09182c681530c5c05481bc8c8712dc61d463f8b56048a2f4c30f066617a2122c245165d18ee0a380268c6f0b5431f4635804e1582318c3e30ac10fde19c81b5066212ac0ca83f7057d016e18c805a8c230c642e545ff86320bf22f0c33d097217fc2b385e08c17052401345ff897213c4158856b0bc1134613881b5067213422fcc271036a0ce435b45f7867e034463f44558ac611522fac4a712e508060be817f040106960d285f68bd317b41aa45db863e0c944c545d7971a2e240e68c47015e176a025c5d70095176e2b1825c8baf15642e341bf8bc6122207ccc3701f206fa2eac1b50ccd174e29f8206819b0cf406643cb867a16942f483ca8ba306e412942b5856a094a2e6c28b05f90dc61b8849117cd0f4619883d0854f0ca415345b584e60d522d9c03f007a0a722d7c301044516a618a83898712173a2d0c2a100860a7a2cdc4ab066205822c7c3150b9d073619881cc87ab0f5432f443f887e25f416888e08b170f742b78410813b084c04e867288a312cc22845818216041c45a457d8ac602bc12b437186e210ca2b6c213188915a62b4856d09e115ee21084730aef0dc421845758232044c010454b80da094a296c25904a614b463a453d862a0f1222dc04908b6103a29cc5e318bd14ce2108437086a11cc33544298852125a298c3010691047619d811c87ab12ac1988b8d17120f52297c59508cd149e19d82be80df01bc09342af850a0aba292c29f05fa0614105822287130a7c28683888a4303e411340e7865e193c073451f88ea2e4228ec4b701d1146e19785650491146625d8c8c8a2b17fc36d41e383c62cb2289caa903c62ac2288c6210c9a0892287c5e7191d0fde2ca810307ed0ebe213859d075d14262b7825c87af0cc425583d7188d141e1ce8ab889a30cc426844ff850a0af227dcb89032113e61ee841489ef0e1c259840a821f12a41988191021e0f5a27ac13115850186030812689a3083c12986b7015e158c26881cc89e72e2c11744d19716311a244c5a500c91216253822e85830b643ab411d8b560474160446189562f8a0a0c47508420502228c61708bd10fe16c82cf11b510f61818301105910be25981d887a7315c180864b07a50fee2b68021019e30ca1fcc387081d017e17882f700bd0fde0d483d7971605821eac1a917aa05821e9c66106910e060c1838087a3311c5e281cc81cf039c12340cd8b4a0f2a05dc0cd0175033e06786b2850f052c1438b9281f3193431040f581ea03e401043cf97360d221e6c31105ee0a6c11a43cb897217721e4c2f705da0a7a1dcc987021222821d7c2890b190e2614f82a1008605aa1c1c76d0ee213c2119c23305450e061438020856316cc158436f97421a9c17e436b85120bf21b4c3630a65065e0cb8b34864f0dc41fd42bb897a0d0c2f042b981fa056a158c5af09e10abe19d82fc854f043c2548160854b11f407e8371087106be18981ae837713c414181bb057d0a6614282088507167c2d484f084ab0a1421f425189661042126c32f188107760ee8b248497170c21e423d80aa2bda117c32f185d04e61ee8138845b12a4648421f860e300a104c3111849080e0178b04816f015405b41ef861206fa0d4c4ab03510646195819083db12bc64641e9862a17220f3c0611819062625d8188808f011c28741e583f62f020efc3d30d05076603885d2835b011c0d641d386622e345c484ab035205842ca810308c1071e24c841b098d06fe24e8c86837b03ec0ad41af850a14c20d4c33108ad06560da8c0e8323129c5f24189867e03440744179894613120a0c0fd086904e633c83fc80bf0a1c02f4133820e132a095c4a109361312086c11d0d21039e5c48453091212141588658816712a40848160812b12942e184c7087a1a742b18b8d17b602bc0b1408f898a1b2c22b408986722f4a03fc3250aca099c3694065897a0d0c2ee405f84aa09640448c2080b7157c2e6404d8c06058a025c5a1057101261a1867480830fdc24b403b8ba212cc1e78683084231ca013c3dd0d8d008e0308bc8801b052c0a681c6800b))))) (q (q (q (ReplayFast.packedGroup 6 0x102c25d84b9093e13dc0ef8469043a0b040b98523098a1a7434f8b8d0c3e0e6c0e687290dc207bc38840ad81aa004c00d80ad01c5077e0418361081e0d7c0ef40ad82e602b210ec08304390e6e39c822d0ff10d96195824a856b0eec36941a181b606820d8c3230ea5020e04181b100c3018416041b1810612c41b18361081a006406a81b101b600c205bc7410991020e04184e509d615c41b2836106c60d7c064840d07fa12bc052873d02ed020e27284eb0ae20da42b180b7093e12cc257840909860b0420e839706ca11a426486a10c36020c10d85bb0b7a111462f8522810711a400c801300e60374070817701060c6c0ad85cb01de16e409f82b5073513465628b5e898713ac27285710bda130a204c4eb09ca02dc2578409096615c41b283690c5a17b4268415381de02340a944d189d6137431985cf0ac205dc13a80a301c611f400c80130fca1c9c35984d1010518ce18d81768c5b13ac26e85cb063216d62b085c6898713ac26e8335061e31342da8560888b0d84262869d171a2e2426187f1088a106c5b444c38cfe311c26144458faa1fc439c87f90996106c2228b7c816f1394275857106c60d8405b44c3864a1c9207cc30901f110de25184a50e710d961b083630976034420640618356007c00c873d086e0eac09083650972130c252836106c618cc3168b8d0ca2197c206840b015e03242b1863905961eac030877a8c731e5c030877689871c7c165871888cf126c26144378e7a12fc21b817686cb0d841b284b50b46119a1cdc39b0f62042438f463397c618cc19187aa8c672f8c05987b08083126c18180408757178c066421b86c20d7c10d8abd073a0eac55a421b86c20d7c5a8821b16c9164e1a381768b230efc351457f88da04240f5426984d214c2289c5130d3d10de07e843684b70d0c12d44c3898614ee34686d28a47126c24c86fa8a0f048c1614505897214062b8840e89a70d8c1af80a507f90b06269870302e61f3c16a87a105821f3a269c4d30e7a1402269c14f0e7a1f3c26982c186d214f423a87fd0fea0c9416787b7050a0b04104877104da14c432f8b8d035602cc39a45018f9e0b3c16a87b70f4210b6142842c89eb179c5ee44d3803e004c080443786be0d9421b44ad814a056a22cc31b02b510b618a82a088030d8c1af855f014e10021f8cb5b07e22b5a1ecc19305450eee34684c882bf02bc0af43b5865e19fa1d6c325011d0e8619a8bf48737041c085872e873312d424b436986be0d9421842db84ee0ad60648032845312941948228843b12bc1b4421b876e141a0fdc0d5081d079e34f84c883bf035c1ec41ab86c20d8c25d81aa83a3106c3ec41b38fca073439341b189622e5a0d5c0c70819062e07080dd15a6000410d8b4282d319b43a341598b4e117209ec14f02ed04c60e8804f15ba1db205bc0c90819021617b82b480c30c84133834905be092202cc5650495010619184a517c100ee18a8c28804716dc2dd8023072e00ec0428398807716dc2dd8523004600ec3b48b70807707141cb83b5073207ec0fe81f7010a00ec0208b5d17062c9c5a58b01006a0aac02c8b0b0c66199433b81ab170208fc2038aea80830eb43b2403b96620eb459d40238a460e5c2dd85b7004600ec59d81f707362b0c0428131077500ee01d8397074213d41cd81f7166500ee5b88b3903ee04f456040238a4607142dd85b700760e6c0fd81fd03be16440208b7116f600045b48b490a02018409a8aff004e008c15481b10c8218f45d880dd15ad01865b8813b15e901062db85bb007616441cd83970a4607f40fd81c5016e2e0c5b58b2716960a5428081590c6619940d881b305522c0402084350a3e109403040418082008a0acc18b1762087456c866b16fd01062db85bb170607ec5938501052a07f45a581c50082116425b84ad160206cc15586550c820b6c31e8347176205dc0ac8ad8808310b40ef80410afd02de2dd85b700760e6c28283970a4607f40fd81c507422dbc3d78b17052a14040b486330c72199435e859309a61b5457e80b708b214ec28f40b787422dbc05b813b15e502de1cb8b17052a14040b4839b016e14ea0b4c18b17620874568866b16d902de31986390cca1af42c984d30daa02dc57e8ae702d2079a29dc397085a14ec2c8ca8d15020e8454a44f5810a04d41dd403b8b6e16ec1cb808507761644177803b026a13d232ac6570caa301c332868a87772bfc5808a2d077600ec55343a98c3a05521cdc7dd07520e6c5b543a987520eec5b447dd95862b041d08aba87330e643ee43b5876a2adc56183ad15810ed640c83bb076a2d6a40ccb5d07622dc21cdc3a516e10e661cc837f07420e6a3eecb5516d60eb41cd45238a0a148c1cb85408f5f2d04531803a81b307245974029805203623b6c04f03a201da1cdcb5b07362da23b4c13515fd1d9609a8afa8d17164c26986d48aff2dfc2bf8b4a87332d741cc8b708a0b16dc28285c6879f0f3c5c24669894619a434542eb85d20bac04281d905791b2e25284c70d9606a23aec1c9155d133e24584ce86ab0c2c33d83548eaf041c19481ea8ea709b4298405f851215a402f474f8bda31323a0c58500cb17f4351404b8bc6171c0328553009519162f186448e7b17b45ee43df8aa60f7a386c5590b9d0c1e18381548d031a0420746d3860e31ea2b6c0cb0ad9) (ReplayFast.packedGroup 6 0x187c10c86b88317097c01841678b460a0a094c61f0da504860e6857d188d047605987c681cf031c08640cb8946114a058c5c3041a159407340318cda080439e817f030205f406585b700620a4c10180d7023a094a018c2010a7e032c2de85b70cda05fc00b801d01ba00c4058823302ce04840948171058e062c20e841b004e1f5a0c5c73d059e1f2a0b3c201019616dc33680b10466005c06e803109da137c0bf8183057e0ba431a85ce8253005c00e817d02421d7c3d681710f661074238818a81631cf40bf818302fa0b0c0588315053d047633d80b081970804336853f01ae1cf427684df02fe060c065856118be172c64782e9031e02c415e8177057e16ac1758167183d032e39e80cb023a07a4058411d840216ec33680d709da139c0bf8183057e080c161833d070a1402065c66d01ae1cf42df82010a7e13b42738181030607a409485c918be02c40bb84890112047417585008163032c05882d50f4d0a4e149875b04da1df2149c26304ce1d8206cc17f02fa0364587405d8ac60174121824115c1096623c8464846705fc00b801d0306048c2938126840705fc0c1861283830c8c1928736833314fc2e0418f88f604a6631801d002204042f584cf0869041e2f5846481971e4c038830f01630b2c167879480e30b2c03882cf0e7a1e52028c17f0022005c00e8149028e01c40808051024202c40658715020e28644ff82ad026e04ec51589b3144607042dd847d143e288451283a30f31032e00e801702920144090817f02fa032c1498a17055628ba065ca03055627fa058c01d00a200440a38071020205f4377879301e6280414a8a1480a30bd40a4817f002e00740c1805080e3060c0be829e80d7051c18d8ba080a30af431f82be807b0ce412e400f836a2f2a006c3350616083c007805105f2123c24a82fb053a003401e818e80d30964058825280a3014400782330b1d014614b83351726083c1858b99046a06640288203019614b2028c30b041e08d419a86cf0a1a0dac5d081f517b601a4028400f841e0c2c19a800f079a0bec17e403d80d601c4129400f866a083c0078b8706160a6c17e8193046e065c06a825302521a6a007c55b066a15340028b9306162e8401e800e873b0c84130865a842b08541ef439b88a2103c081856307ad0e0623684c486df16c42d681c886d311b409543638ade116c05c4361811a2e621afc70d029212ec639842307ba104460f82250b9d02ae18d80fb01550b061c3845e8263083c009827504a62e7c0988234856f15342c7419d886a067421842b1971a132a141c421175909162c883f2846315ac2b381c883670ec40d9422b845608c417e42298c2e2eb2015c02b0762013c3064045810e011458f41bb89c20a1427184d9037508962a1852b039106b620181ad000108762558331171a2e240e68453015e158c0f6405f89720f8c2b38410801f003c02f404b801e012a10dc00f0cdd080e007838081eb003c07a41fd801e19120fdc00f0cb907e6007857483ef003c2f041f5801e15a2067c00f019d02ee00780ba83e3003c1fd41e5801e0dba0f1c00f05610036007800c8163003c05841bb801e06ea0efc00f050507760078c7883a3003c5da4099801e02620e4c00f09e1008600780208367080c5fd8b1c8053013c01441ab98222eda0cbc00f0672083c1428297050e053417d85b3004213fc2e8416b830e0892050c00f01360282098c00f0a1a02c2096c0c502ed020e107809480c31a5434f4013841e09d412c400f86d208740d5800f02ee051c62584d301060d8420780af01ae317c23482c100c216f400984c90c4e0d841af83db043606ca04ac33f1771018623e8368801f05cc0cb813102d60874160816f00c210dc263869d1712003c04180950e7208bc60a8712812b04c40b5821d058205bc0308437098e1a745c48b8d01060d841b1809503920cb4117816102c6042405784150ff10256098816b043a0b040b78061086e131c34f861f0d3a2e34007830d01060cd45ed820f00a20254057860302c62f8c369810305ba1eec3d2815516060adc09680d7137d07265c6836106c61e4419886cd016612cc3c34197826205ac10e82c102de018421b84c70d3a2e2400787090dc208bc04a86ec82d7003c10e82c1093612640b984010df5018610e806082630874160841b06c2020c20780c9015e0d8c20584b9093e05bc007840107361fc43c284f30399034e19880ad816611b4636407d894608ba02cc32f00b1017657182451699014619a82730d6d00d60518234803f041c114401b866202ca00cc5ef03b607240f1400f801e0d7c5db808306c207ea007c21d0582077c0078013883a0742007c1df09ca1374007854106be10240098b590032000401a850306c22d9c007801b03ee07d455f8b45073e01440ee80ad15a9006e204801306be2d6400c80010a0607140418b7706c22d9c0078b3500ba006c0fe8b450cee190431e8bb101a62b5200dc01904fe07fa00cc0830812004c5bb836116ce145c1af8b59001e07e40f881e5168a2cd455f8241073e00ac098401389d601f2007c4eb09ba158420481df01062ddc5b9800f0af22d12007c36116ce0d7c5ac839d09ba007c00c8013003609e413f800f02d6065c3a544098a9a1d3a1ddc0c9081d034e069840e8737106c39441df86c2020c20780af06c6)) (q (ReplayFast.packedGroup 6 0x19407285410e922d7c2688b75076e2b02032c11d007a037c02881330e9a036c070825f02fe0e5c0b8875508362ce456b8ae9158200a402a8087047a181c302863d18d6063405a8585094a01920b8c03d04b104ce3a6817d0002106420d874904b21d5202dc3dd095e08ec2324051826600f402d828106960d440288ba08267047401e825f04ea09e4092873b0e8e1d6418083250692197c5c681710eaa05d409986e282e305c410e870a82eb047413c874704ea1cec180825f007a04943ac832506921984331844b0c3e037c24d8679170a05e420e80ef08d20dc43a4403d86a6037c01e406b869200a43048395083e0f3c24d829103d100f60d383dd023a2aac01e874704ee01ac01e811d0e8e069c5558bb701c2036c27384ed049e0bd41ee8017031500f60d38bb715560f7407084ed09ce005c01e817505ea093c06d818b83961a041e3867082eb00f413b81a715560f74035c0db0b8a2e84247814900d613b427384110ae217940bb403d834e2aac2e2818b023a097c27384df02fe0604277818305021cec06482eb06021d6419283490cbe00f40f285d702921c2a01ec11d01920bac3ac8325034e062c39d830104be0d2432f8b8909da139c127833f067200f435d8745021e1d42099c06b02da05d419c870b0eaa04cc3a2418b814e062a0e0c0a51555069e1a985e3023a069c11b81c083af0b3c3a241c1823a075c0e081e102e2097c17d820304661bcc3be87c101f21d82119c2ad05060d22101c65f171208cc10187ed00fa1e0a119c77300fa1d6a101c6610c3e197c5c481ef0dd21c1403e81710dfd078608e825f04ee0c4a0e0c11d03ae097c0f082770e8e1d3439d86e30382196a0f0c11d034e03840eb817709da139c2b882810022007406d84cd081e1a942c7810108662c5433841d7834e06040be83191831069e12f84ed09be06040c1856104fa080c13a827b0bfe0b0439f87470dc605241908303034e1c2c2f283490eb2197c0eacb891891072e27684e7081e093c2e28ba0823b03840ea81cb01be071427684e709be05fc0be81d70a8208dc035811d0d2615820e5c0db038a07541a981cb05020af40f081888397075410181ca83c3071427384df02fe05f40eb85410b7a16dc1148232839705fc0c0818302fa072c2ff41d581c205fc0be82fd03c2075458441e183c20bf60be817f0eba2aca17cc17f05f10bee27684e709be13bc3e583830fd21e241ce86fe85f32cf459c8acd04420fbc3b342ef954a088456341ed80022b2c1f78b28807b0f740f6803d04a21cc438d872b0b2e19f2175c17f03020d0428442e9971201f2160c147062e2e8214dc1030a5d094e210847509660e340ac405383a2147a005c053010e002a11fc42318e508de18d85ce8433234c40e88ed11d6080610086d283e307e40c441d98672083c12981b90632076404c814b0b99076618c8339041e0bec098cbcd026101c603886a70636173c03884990d4e076446080a3057206f20ecc07109321a9c19187530cbe2e3419181d908b214cc05988e483b303f40dec2d511a101c61a3807082d309840b441a3891a0a6a042c2f10109053619c814c83170c6410c405185de01420b4c32107a5053613b81a281bb139c0f8407180e20c6c5ce80dd0cbe0b540d888bb01fa12b206ec07106360f140a38323171a0374059802711d503760388147004e11fc1918b8d02c602bc0b08b8900e206a42ca8c470ac6040c23f8c49021223345f183dd014a23642078be703b2199a038c323093611fc038865f171a058406e810910350376191847f02c6126c37180af01a901c65ce807081ab009c34d814d02960e3c050802106f62fc205cc42108e60b0204bc0b90ade08540f14071902206c440b405d82fe06f2002c09709da139c0bf8181030605f412f818b01ba0c3411b82350a9a00140b485ff0ae20ccc1a7807101aa097c02e8aef047e2cfa038c30d00e21de20b4c18103060cdc17e40dd812e097c06e8319046d03760c58097030205f412f816905d60ba411a80dd04ce097c137866d0e7d0bae12f854d000a06040c185fe82d3062c175877d04be099406e816880cb01940e342eb812e06040be825f058f0c6411a418b812e05fc0c0817d04be0b1c186818b07410b1e0be8181006a17dc15ec03b02ed062e06a8234806b0c5c01a409783161cec39e82d90ec100be017809717dd0ab618083030dc90aae281802a843306040be8218853b0c0c1e7429b8922101422e429386fe0f02114c38704510a0e19283210f1908ee2158496807700ec0c7403d82fe060401e42198abe08ea101c2e9030205f408e8c18834f1d1c38586e30eaa080c3a6411d89da139c12780db081e069c2a6827504f60d3418e825f04320cf408e828305250a56181849d02a90a4e18e817d0e7e1c2c3ac84ab045e1b74300834905fe19ec3a14283869a09ec13a81a709da139c12780db081e038410c84df02fe005c00e82830a8216dc1c38506850705fc0be81d6823b1df43a387210fa212ac2b2822f0db21b6c2fe862f0b0614dc3de8387023908662f183448407106c02041a781b609d413d84ed09ce093c1a682e906760d0c25d817108220f740d382030ef9069e0bf82030e8e1e9c3e887cb0f82106c0d38565166d080e03882d90e89080630f869f06d104ae235812a83d3050c32f86610cb2) (q (ReplayFast.packedGroup 6 0x272001c1330306027404b851f031618ec251835706b6000c003849909821a7c1d383f30a9a08da001c0ef0006001e0a082d50f35000e24c84170946170c0b084d70012001c00184d5098a0eb435082cf05b2186c2cc86c90826186403b8111027d062e09981830b8602740cb818b0f85065e31d809c831712640b181ba8307027404b81070fe6041c0a0879f059606343da417588e6068a0b8c16d013904ce04e80970265058e1ae835b028a129435741338266317c2f187ef0c761fda099c31b020e0d5c1ad8c5f0bc61fec24c841b0b9e15341f983a703cd02760838701013a126437c8097031e1bf205dc0c90175027608387010266128c2e1835d06b6058c04e816f0de9058e08387010266128c0ba81830dbd027604e86de82671c1c0b8870703161b7c19181070e02129409984c90d3a1aa45c6860102c602bc0c586df020e1c040d886e70646129404b86fd18621bac133834905c2058424c80bb0df104ce38380970dfa12d40838701083a1bdc2398132831705bc37a8183812e1bf4063810d030505d62e1816186ba0d6c04ec1450d5d025e04b8109013a042c08181b2813b05b404e411d82c231ca04ec09702e6042c08487230e3a0b540d78716812f072404e8097023a05b40b98722823b072404e8539023905862128034823b0724250835906ba111c2fd86a1098a126404e868f0c0210ec18d811d05aa173c0b086c50abe1e6a0b0c16d031504763a982cf064a0b540ba409d812e0d641ae84a1088e17ec350868f0c02065c37a809d0e0e0c940bc84990df22e743a986e6813b12841ac835d088e17ec35086df098a126402586f8812f0d641ae84a1088e1a3c2278145013a0584153859b05ca047424c80970e0e05c627a86f4812f0584196809702e605c204bc1730f521dfc3e1831b0e1a025a0e4c1070e02041c0e48107013a05cc3e641c982da1cca0ddc16d0e4506ce36f86f10976031c34241a786ba0d6c2e184a705cd06860a181450dea065e0b786de823b0d741ac811c831f009c05d80c3034105fe0bf8441035106362d5812083171dac04e870e820f11ec083409d895202745ec868283070b3c378418187ca008208ec11d0d12111a06ac27501a905fe0a2835d06b60df4227816082fb17c427b41758f4606bc3dc41718b36058419187d282d3168c5d641658aee1be2099c35706b21c1c37e8133084229d45a9845d092e0dd41f1806482670e1c37e4123870e0e6a04ec35d06b20424223403b87ba0c6c38680ab028e125c11f803b042a109400b8039013a13e41c88010800b051c00241218966051c23a842108ba00161c786c707ca001208ec35b06ba07ca07ac339189d036e2c386b5188d0226138808881b30bc45d140538a8a005a002c00500a5035600281d8812f001404b40cf800a07c205dc00501a90286002835e81330014112406b800a08c2032c00506dd018e00281ba80bb00140cb405b800a0282025c0050095014600280f4809f00140fe4045800a07ea020c00503f100f600281f6807700140fa4039800a033a01ac005017500c600281e2805300140ef4021800a077200ec00503a100660028098802f00140e440118042001601c817f0306001415f873d006100160bf817d0072005c00e867b031e00a4018833b0586048c0bb8011030205f401a817f000a00640e284ed09ce137c2a082370af61582014c34f005100e6008817f000a05f400c85b7005300140bf817d0052073c0ed8b088063001416c82d10f4d00a6002801101b100160088005006206040be82c7002200140bf817d0071001639e8747000a060416a8743062a0abc0eb4005800a1cf43a34005800a1c2c0148759095600f4191801102fe0d2432f8b8d1712048422985650e7d00a601e870b064600440bf80050692197c5c6803b0bc600a43aa8b2f0e8a132c15982a7169e168c3a8403d802206040be830106061cec01a86e2800b09b40024029867a00a2017c6010ea500ae106851a8053018c2d2848900b9009662f8176802313b426f811d007a038406f80db002209fc13d8277004a00a45db85608053097c0bf817d0806014401787c10ece1e0c18083210692197c327802b167a00a4594402b841a153c2b9824700820884557802b162501065658aa505562b3a017c40302fa07b417c802907de0fac567402995da2b1c56d8b6300aa06ca012c4df004a00f4008827b09da16d2012c0df1556036c00883dd07ce00bc13f80df01c200f408e825f02fe05f40328b3915ae2a340008ae9158200a4027802500b6021c022860518d602d45f387bd00821f7a032c01101b609dc03580df01c200f427380170d2601940b289cb004d01ae27684e70a0a307a032c01104f613b42a683dd07ce00bc13b827f01b600f408e825f09ce005c3c087630f7a1a04106816906420c041a48c8f0ac615c4012865f0cc21e6425c864f0c96307c12482470b5e0594022806b1356009a017c01104ee036c070803d09da139c26f801709de0e5c017821b07ba1a042b884b9183e059401382f5151a272c2ee83bd00462a72017c01104f6036c06f80e1007a04745db84ed09be05f42b0805100ca2d8c5728b13159e13f411083ef010e00ba032c17d07622abc55282ef07da1d9a028cad700022ba45ad8b79010e140c11083f1005d0046070803d023a139c26f801100a2) (ReplayFast.packedGroup 6 0x59e02b816702ea10744c641758836015a0b3c05702ea059c20d81dc82cf11dc0b3417588ee015c0ba819f04b507764cb8c65114d075e029817682eb12dc20d841d131a031c1c381d107f210342948174833f031c0cf41bb83de247202bc05300ae1a5a0acc49b093220da088c81d105e0a6442940fd859e214a02bc1d7034e015c063816d021a04440f084a30936131c07e869e8223031c08682cf127d015e0d381d702da015c08881590946016424c802f1051056641788630602077c24c855101d2198424183a707e60d9c0dd4111896e05b40ac84750221015e063810d00ae126c02c82cf12260e744c240578606126c063810d096e015c0ac818a81fb187c07e40578cea19e42b182410486103c02b8ade83af069c0eb89431292126425184c70d3e187c0f489430932252425184c70d3e187c25b816d106a087c0ac892c83af05b40d381dd03e2069c24d81d701f207b20f8c1a702da07c40f981dd90ae12640ee41f3893605b40f982b508d204420f9c05912cd07c625b815883db01644cb41e991e607bc0b6883483cf1a7c30f81e303ca0b2c42041e583de087c47f41e38d5a212a0f0c2cf1065077e19082610a6103f607e8b8483bb016442e41d780b22472021c5510085067e1c381d68087098c2c2403f833e010c01f845883b72eec5de82a08133136c04c41d98aca0ed20e8c3870d360e1c25983f90c2e07420ebc4b3081e10342f883e30a521762075c14b01d507462a48570839f21cc02c8868839708e428682348377108423a843082b311d41d784210b1e06ec0b1838b02b10726192831f1145044618c8421033a04420ddc47508420c6428f85cf173a18920d9c0f31109069e2f1825a834726444b3885d08e20ad208fc14b08510136252804c822f047c08b80108307169c0c141a18aba155c00b4197841e09c411a41838b3a060a0c5c2cf05aa257a088c6430222173a029c47500a504462ad85550221060e0b1823683031084002845e82ff16540904123824626320bec59508aa095a0b8c19307922e620b4c28b002105962f1861082c7156c2aa8016806b12f411f803480170b3c48740038006002a0a2c0030be5050e5f1884e82670b3c49e4127850e0a5c093400d84e60032095c32504ce188c11740e984ce0c845f040778bda0d52010c28507ed001e28981c68007000c39e800702661f4c1818021093601dc3c7826706420d241e786610cc603bc30f844b02ae023428f81450fee071c0a1812b0fde11a41b887e280ef001c09980e90292000c0a7818902c61fbc03b8145084211d428f86c7033a03fc0c041638e7a001c3e980e9029200840138b9d028a1fdc3ba826d08da050e00183030042126c0a1835d06b61abc1728bde826703a425e814906ae0d642f185c7037e012c2ef825b0c22150c2b0850b16aa10142038497009201be212806e80ef001c01080770aa215343ba83190b9d0276234809c800f1cf400340978d3e071a003c0210946000c24d835d06b631dc34f85c302861abc23486d7000e04cc1b484710f921efc2108c810f520cac04b41338042128c001849b06ba0d6c2e181430d5e04cc2268160800f04cc226835d06b60084001849b0b86050c25186af000e058609d8b84800f0084251800309360d741ad8c770b86050c35784690c521b5c3918c47000e07342cd81a90ac61f2405781030b2a02720a2c0210942128c3fb41338006008424d814306ba0d6c2e184a306f90476146858c8223169c2ce80168083084c0204021820e04443f5873d0f9a00843fd8325023a2e743a9876e823b047423f81070e7a1f3401087fb064a197c5c484530ac6041c08887eb0d7e03a208ec10702221fac07481490e7a1f3400180210ff60c940a182d50f3e163c2af876f0ea6197c01381a70fe504460748149020e1cf43e68003060600843fd832505aa1e7c08883490ea6099c167876f0f160a5c3da4111820e1cf401087fb0f9a000c24e83030286197c33081a70c3e1fcc0aa80fd81de147a074c1070e7a04f4001402f864a08bc01786dc8043041c39e87cd0bc614f43cf82c9004103962d08040806b0de41bd806b023a3232010c0cd0f69002625b802101d1000e08380090e021cf43e6800301fa0b543cf4003820e0024380831b000611a439e87cd078a1fec19280530fe6039421c8459086a0ddc21280350ea6028c3b74035894e0c94083865f171a2e2434184530e66158c01a86a481cb041c004800308de1f82004c009000611a4238846d0dee1bf421080e502d21c1a072c0090946170c001846d0dfa108423886f708d20d741ad8bad0b561bc419580970dae059424c81f3059e068204ecc6904a1025e1c3845308ae158c2ca817c8013000c004846906360f1423680530fed0026004800280ef0d5c1ad8499083609140e3400988da11c4234807700a605b400440538636173c0a384210242094c3638c830b3a014a03bc31b0b9e1cf403b808d012e19ac5fc87da812f051418d85cf0a9a128c2e1835d06b6319404b879d054a1f9c24c841b06d9025e39e8c65012d01de0a38459057203ec03b8c650f3a025e16a87c880ef1f6c21080270862320c072400988da1cb2003c35d06b60514162833102fd000e0998183013a025c001831b02e21cb400387e702e612b43e480fd05aa1e72003c5c30932058a001c00302e6)))) (q (q (ReplayFast.packedGroup 6 0x1dc006800902da128c24c841b000611b409784c10d3a2e2403e8889019204c418d809110de0b5c44882850711024613b81b502fa00ca03dc277037201e40ff404d84d605aa001c41b0946126445487c506621b2c0e38059009a092c2ca869d0d3e25140578563171a192c1e8859b1232040c08285510baa237c13586d10006258a03bc1730019004e0a28614801b126400484bf00260034637885d133605dc1b4846d0836001c34f8467123a187c4b3801512fe01ec13d807680f725fc023807785a2238a023c19302e2054c15140158622052419d81a2801b1264004816f008e11b4006880f023607c40ce883c801b12640b78691008e11b4262869f0c3e01ec00a8077001a07ec0e440778d3e187c10f81f7113100560b7801509321a44023846d098a1a7c30f81670236106c0f481c9114609f408580770bda064c0ba8af880f7067424c8691008e11b4262869f0c3e106c0c681810236067a023c691116e21940e380070d3a249c5c6827d17c617a44c440138932002425f84a30e7a05dc0a4801308da131434e869f1712187c0c8804703c6212c10f841b00b2255449c833f018a083c13a81690d31011e24c84a308da06ec20d8059106a03140e588250aa206f441280c5098a1a8c2fe869f0c96210403d825f04ee16242c288170a6e158c0c388550d4a000423e804680f701ec04a814d0ac6080c05b407b8416084c06780c101220b6c0da807b10aa008c10340c1904a0c1440b82030181072e20d849900b2035441a41bb8932128c23684c50d3e187c0dd80c501aa07940dec315050a0abc10985a1019d06ee24c84a308da131434f861f043e07bc19d81490836016449688f30622068e14285ff018e1a6410880e48027128c24c885908360164003894512320cfc06280130ac603541b2897a833b09e42f4418d84fa17a20b4c54b024d04d60978191100904be198857e825322b44a4899b02370cb42bf4115883a132207fc2d9037903b61678984804b0b5407f400980a603b410d8025067e031428e811b022a043400482d5010209d40944123893612941918135098a04bc0f541018672083c13a831900ae03ac08040ed804a002439e885718b6265c09188a7067e0314086851d022a046c07680808247316c4cb885709360324259816901aa25e43ab846908e2048a0b4c99710ae126c48b8309084211d428f81d301de0ea2076c27501d9057e10f89608253083c00c852d173203fe167895881db25e419584a3041e004c00c852d0ac62e64229896102521b5a071c5ed191d03060c3822280eb154413680ec801300240608025018a0d8a004c0250182002403a816d067e031428e8081896e05242108475092e0674218858f0a1618c203ac33f018a147408d8115021a1264107827500260064296856317320204062810d041e09d419f851d022a046c00c852d1732062a004c41b004a0304071816d02de1264004885d123a06ec2a88007012607cc3104009804a0304071816d02de031408684990946131c34f86a30c3e17f40f183650ac601d40f7855103fa2154004825f04ee162429b881680130cfc062816d02de025463882f705da002416585a1108101d624c816f02da031408684a3098e1a7c30f81e306ca158c35183b3104a07f448a847101fe09dc45e840f0a6e01d414940ff82de079419f80c518e2002407f851e81c70cfc062851d023604540b6816f021a083c13a8013003214b42b18b990836043424c815f02d2068a040c675082e038c04081d082d30204071415f89460d94263884b0a762552090c2cf104503b6180865b05c603b2042c1b518a60afc081815f010903ee19c8c008183086c0128169018203ec62d84990242106c2ca866903070b3c451417f8ea621da07dc73d004a0854060873d02d2226c10d80250d3a2e2462d88ad16ae0cac0bf8456807303ec07b803882d312940e380c1094a086c34e86a9171a18045f1818d03620b540c18168831b086c06084a50d3a2e345f1841b0e7a12640128c5b12fe05fc3654183830604820b4c14111f904c619c8147062e083c05181308183063410d409184ee06d404085d2800705ac048800281530ce40a3820f01aa17fc05480bd018205a2034c1cb00d1086e39e8696842b071c62d8b56826b058430e81350561080e412826b102d06ee0dd885c83fb03241fc41fb8d3a1a7c5c6861f17c6076a0fcc21f03de24220fbc69d0d3e2e3430f8be3043e257a076c1ef01261482023c04701da10ca0fac931043e20da0f9c3bf17d107c63ab8852833f067c0e441ed906607bc47840258e7a00920f4c80f056a22620edc85303de244a0e4c88303de203a0d3cb89171a12cc366859b0352124414d419f8932128c02c8875000e20020c0c88d11f620f4252800682eb09940e74167927e1d5c446412f825e018208ec475030102662748098806b052401a402b84c600aa044c3230391019e2cf811c80c7083c044400f8672003a02ec33900c5015e188805c804b05d40b38057004a019c02981db033e069a0edc41d133d069e20e894a833f128c20e885f01730c0c095406780a6009423b819f018e108405c8bad033a019c2d5831503b5009625f85e3034e00920eec2d51085074616a82cf12ad067e1fc81d10a5208a204ec4a50dae18a434f81a9188e166c0e684c50b2a158c08180af0139) (ReplayFast.packedGroup 6 0xc00482d5035e25ba003c0830e7a000c0038149067601dc001808508da003c34e869f1712187c02083ad0b2a01f407f82db03e9001e02b842d01de001c24d880910ae04241eb82d90aca01c40108158800f001c097800f00c2229a02bc057010b126c0ee885680af04bc02b88a681071cf400180091326218409182d5115e25bc0a4833b00ef0c5414282af00db163c2a3829f04562f0a034c12f001e02dc44e406386fe0eea011c1910216008a02bc2d51125012616a896e808f0b3c4c0404182be215a003c863025e2022001c0030a72001a007c4a10701001e00380030932002400780410bc604940668121008e128423684c50d5218040ef81e0808f0b3c4274041801e001c001849900120c0c2f18125019a010425083690d3e187c0f782cf11e2106c074404185aa01041ce81328083323c4824007800614f40018539000d00f60648277036a0bca003c00f00061264004803d02de001c250846d098a106c06380490082010e2f1812480831a7c30f81e5104a154442083050d4617f43258835041a098c02181e70182162411185630a6a061415d8c130386038410240078932001c42c89190c42187c04983bf0d3e106c0e3855117d100f625f817709ea000a00fc27f0d61003e0b280028017183c01e400790b2087c4b14003800e002c00184990012003c02084a108da131434e8b8d0d0605b40c1400f800e06bc00480030016001c24c800f094211b4262869d171a1a0c16a816d1131001e00580030012007c00380fd00820da434f861f059e076a003c0090006002c00f8499000e128423684c50d3a1a7c3548b8d0c3e180434181c9008e20bc0ef883d00ae0a1418a82af04260b6440e80e50329015e16a8848808f002c0018009003e001c24c84a108da131434f861f010607e2003c49910ca249c04981ef0c420efc00780070906106c15b83f4803f126400f818b0082128423680fd098a1a7c30f83110606055c0468047063a1b0c044820f018a09d40a4858f06d601a2023c303098a1a7c30f8bdf05b20b3c12f804711b901061678988803f007c0208499094211b4154821705b20444262869f0c3e020a020c28504120b64475401f801e106c00f8499094211b4262869f0c3e010434e8b8d0d0612fc0f480c500c60b6410c4041926e1b4c41e401f89320c8400784a108da1314354860105aa212418182670691003e16a8974801b0cfc068806d0311002e0018499001611b40bc86a90c020c9402b801f001a003c3a9849908da0eb42cb812f02da21e2007c01f0006015c00581af001b126423681790d5218041d68597025e0c940068753093205e435486010d3e187c192867f0ac6208c43c8303170a0d24077825f001e07b404a82f705da0a82007c49903b1003624c846d02f21aa430083250ea60a1424c846d02f21a7c30f83ad0b2a04bc03b8315085a168407782950ffe207c12a8041055d002e02b800300120034251800f064a1d4c005400d803e000c004800d035e007a006c4a3001a003e0428662801b0c9404f800d001e05843a9882a801f128c30f8096801b0c9424c83ad02f2165434f861f001a003c06f882b04d2206a06fc1ef05b2230a041cb8500b303bc2164057803e000c24c800900ae0164236812f075a05e42cb869d1712020c16c807d062205b4051888710da064c0cb408380b2126423683ad0b2e05e434f861f0d3a2e24192867f0ac604bc03b82d90106083c13a8095026a21b4181836102ad020e4198083119101de24c8076810709ec02340598d8a128c24c841b038e19d402c869d0ac604cc5c682750106037c0a1880a81bf048c167889e80af007c00184990012015c09780df028e0a5c0b6849905b2106c14c81ce81bf126402b846d02f21a7c30f869d17120a1418882d900fa0a6421685a101de0a54080881280af015c04fc4a300fa1b6c042c44b038d015e16c8299119a09d402b88cc80ef11b40ec401f8006002416a8077093211b40bc86a90c020eb42cb812f064a007c0bf816d010a0c041818820810b1264192867f0ac60eb42ca84a317be0b6412f826d093223f445d841b00b203d4477401f893211b41d68597025e007c0b6888f083601640548884803f126423683ad0b2e165400f8303107e106c02c82d910620b6c40a401f864a1264236867f0ac60eb42cb82d9003e20fc40a85f908360164418401f89461264236832517be097c16c83ad0b2e19fc2b181790d460ecc34f861f0d3a2e24097829502ae04dc042809f0106165c03e892b0ac6165423685f9003e24bc20d857907860f041f4844318ed027e24c841b00b2020c46340858932223c435841b00b217e40d9407785aa0c942518499083601640e3867512661a74354856301922e343008753120a0354107827512b602545f1889480db083c12e806d024d008e2cb809e803f11f40cc400d91ee07bc41c4003801a05b4004800d000605cc637899b08da126420d84c10d42186c35185fd0d3e0e9c325869d0d0e2e3409488ad0afe04243ab822d05c60c7416e897f015e04c448e831b0aa2007c077815b011a037c11383f504d6121c47184490b2a00ca00fc10908da04fc039801f11c609dc0da85d3010a081c0118990803f09ac5c74003801a002403b800302da128c24c841b003e11b409784c1113602de27d869c803f22a400f897a8007)) (q (ReplayFast.packedGroup 6 0xcc06b81fe803722ac4b28999003618bc36d84ab0662114c22b8c4905ae158c2ca894718a22382005c0050042002c287891a80170084287800b000a22ac0188947006e01744ca4037800a25f4194853910b607bc30e8b8d00d202cc4cc4031809e00144ca80f90a72216a00fc1411331002e0108315050a002c2f3801f0b51002e018800b004100c600289950aa20014018885b00c60c240f780f90c42251c326803d006e2382018c1af0043008427a813c804313d4002802110b6051c18d80a500ae12b2010c005004213d448d4021800a0084020803109ea0092018c0050062010627a8964806313d40a789950aa2018c0f780f90c42251c326803d009a2382012c2cb12f90086002853909ea216a002c025011200140108025124602540028025110200c4041892880630094010892300ba001601080251246001447c8031122201644948041059202344834059804a00c4488853d0592241a018c02511f200844918005006224a40498041887a0104440403185aa241c005c3150b1e1c34018800a804b008403a8077004a0164036c33f01760192012c07700ea001421e802100da0164012808d8b1e01ae06384bb012d0096035865f0cc2187c012808f013e02340638098813f054435c80f308fe25dc0958934813312ec5558097991a026460f408f84da219c41d80b110a101b6036807700ea023c063805e811f0d0c032406d80da01de03a8021000a01dc0478095818a043425d818907ba104408c8113183e016c324856d176e0dcc067408f80ea00840028077011e024e19d80c709761a641ee84110232044c60f805b01322aaa047c0750042001401a8076810b0c5406380a0806b0cec06386990232044c02d803480ef09b421e8077129a031408689a1037e269419284a70a62197c5c4809105b2239a03bc1bf134a04ac25380e7134101d6002859280df0dec1fe406187ba0182032c4bb00c901ae2ed875280cb05241ee80c70d32125c0378616806b00d45db4061823e014625986bb183e02641c7805080bf12d41ee8c8d183e047c02f838f00b604e40358065084e066c1cc405d897203242c540318aa61564018405180b62aaa002c00502da220429c8929059e01dc4884005863614e400284ad014a05b432387530cbe2e2402888b90382018409c8553116a129c0c8848508a6115c450888b0ac6165416d80c90d4a21c403382d7002e017444b4051863605b432387530cbe2e3425680b300a201841dc859b134d014618d84ad00a20186259807480a30c6c0b686470ea6197c5c680b3171202942568301134e01840d48c470b3607342ca8563020602bc2b686670baa06e4474805105ae25ca002c021000a05b445840058a7200844d283250362197c5c680b3134200140d34075814a051c1ee81aa80db008402cc2cf1305015e1ee84b90355008603a82d5120e00840448149062a0f9c14282af067601b2010c075068e023c416808512520b54483888100ae0b3c02c8021122102162f18593037e24441658084811f01d404480750a7224a403b816d110101de03b88f90107020c16a890681070a1401085a880ef12ac19282671892159409586d907ae0b7c32881030212091c0d2892480eb01dc0418075059e2142041c16d012601dc2ed808f0ea6197c5c680830bb622e40598141134d023e2ed818b0ea6197c5c6808381060b3c450405380a622d2041c4610166014c4c34077812a0cec0a4808307ce01dc04740958106024c13683470c8e023c18a8285053e06142888867101a015c3a9833907a9023e03a808e810705b402980930c8e0c6c0a3826d0aa20c043a9865f0cc22e343258083050a149414f8339030a16bc10689531116006c4a740838126191c3a9865f17122e341808083117222d444b8485094e0b5c445887101920242041c0b300c2269c4b981cd015e020a049c3ab0bc6323c31b408f85aa211a044c2cf12210216647890680c301844a74083934e12ac22b859b188e1654081856305ae1754474403f863630e401f40618082269a01bc03704d60134030822680b301d41818325118a09bc1a4866105a60b3430f89071222016414a405780ae10f409584ab110203e4406405791f2015c41d406990b6246c07c8c5b128d018e48d809310b501864b2820b062a03ea02bc0f900ea251a024c275173d0106255812a801f002418a83c5001900260078003001201240b6816f0082015c012896080af080442682c910ad012600680478a72086a007c00d0a72003a020c0491325003e00681bf0d2e0f2c006c003000e1cf44cb80ed000e000c00788630e7a265c0b6800c801f000c003800913461cf44cb849b06d20c0c34f861f02aa087c077842d12e1003645982d5024625c40d78862800f1cf400380030012003c2368041004625e4006816d1099003619281490946000c004849b06062f7c33f8025025609b42b1893b001a2432011c46d09460cac2cb80230902023a020c46d0946000c03480410902126c35582d5008e008c44e801b021e2e3432f82b90362028c48640479126043c4ac400f808e264a003c73d000e003c0b68003008206bc00182d51126042400d8bb307ae2e342ca85650cbe24c40d882d901520b6c460404188da128c4538109003604bc1eb862b0902158c2b285fb088e018c4a1400f80061cf400380091326) (q (ReplayFast.packedGroup 6 0x5cc052899b008a00fc2d580090042238a004c00912390046005801102e605b4456401188da1324350861b0d3a2e34015800b001a000c084822d015e05cc052813108b200fc077813f05ae01cc62e88e28013071401a40078636173c2a980a508b203dc01c870d015600b401d8693081e0374217801701b23022001c00702de0044005800d0012001c0018149004e006c0018201009220d2004c00702de002400380030026005436940138022001c005800d00120cbc001815d0d7e01ac2b180cb0db6112c16a804d002611b408a88548013001c0b780070006004400482d500160034003814900a10026001800b04020022008c16d000d0026024885c800f0044003800905aa1cf4444401585d21872003c0150032128c0088007003e200c39e80b91121007e00a84bf0b26003c0088015031e007c24d873d100d007e00a801900221cf402188a8802b05cc0038011002a224400c84a3001e04ac1808b9d10ed005600c801105aa003c0e0854d014a1a4c0b9832f094622945ce8015083a306a00cc00f0022001c0058899031e22dc100880f02e60b54456401180320044004801f0936048c10086d30c3e0274017401f8022002400f82d50065007e007818f003200440048173014a1a4c00d800905aa034c20e894080370b544a240198022002c0078019009e063c4a84019801600240b982d51291004600c801b0096048c003800f0022007c39e8962803f1b4c0ea861c803700640258007001e0044005897505aa1cf44cd40198032007c01884a5001e063c0078b9d0016006c39e88588033007c005800710921cf40204011804e00640a58010803f011c00f80070062003c0528147094a2aac01386930a9a0b544b5841d00fd007e0a384a5001e00c4013800f014a05cc5558693173a15344c7801f1231011e0b98147000e003c005804700a60b5402ac02712e9014e0058051804e266a023c00f014a002c02882d5008e1074349896c80a3003c0528173094a002c22c811b0b02042423680ef090218ac5c6861b0bf61a7409f844709921a4c1d28990809f00240058201107900c62b28030808f0c8c056400b8016011a026c8590c16201a025c49b02350096012817680930b540014045814e157c18c80488087080409782d5100d010616a885c800f0a3c003403d8916124c022403784da09bc45d4035830e0002019c73d106900be39e89448057003c36080e300561a5a016c213017a0f8404d808a8057003c1478007004b0254036401187ba004200fc41d0499006e432802f10550066259805f00c10056133826310f5002639e80070012000c442892d002a24cc3418b8d0cbe06c45ce88ee802b001c4968003110a048c4188147004e0022003c0e30006003c36086968007001c00a800302de24b2001c01902de000c4a1401582de005400d80070096000c4b0401582de006c003800d12ce01f436d844b02da21041b4801f12c5004e1ee83268017012c007400780360024025800b003624dc0038013064a0052009c16d1061002e00d800900960034005801b02da212400f88450046024c41f400b801a12ec0638c1f191a14ac18181490016004a00fc4b7018e018200dc00f0033182c0468343006a019200ac0c70031004e25d80c7064205740a483dd0822158c00982670029004e24d832104c208340ef829d0cbe198432780f10c3e305c3398087005a004a00cc0190ac6146200cc49b0cfe032c09d8514802b0d2432f86631712112c0658369004e249a009c247049205ec0094001800230fc0d6400b87fe08fc0d04005800a2e7400d816f00320014005801b002a10fa00cc00500160c640c983d9079219ec07580188037002c64785ed003500662c7827b02e2082400c828900f2058c0db8c2c803705dc00586c50009002e39e800b00362594015801f004900ae00280a90049006e005801b0c6e007e002812d01a9006e0058005015218da005c00b003625f416589648037002c31b401380aa004c05a400b8036002c00f894712ca2654455816d10b603cc24e83070c3a2e2407384851331007e005801b0056007c16a8847112e0c0c07385f5025500ae0b6889711160bfc09584a700a5002e00d815d001605dc4a3856507ae040c084811d1331002e00d801f066212ac2b2812b18920b541eb82df0db2040c084865112e60694005401b80360eac4ce401b8756006a00fc2d51269006e16a89768017099c1234005800a002c00d816f1235006e005816f0016007c00d806d000a00ac4ce801b12fa002c00f816d10b626540f7861d171206240c880811331006e005801f037a006a015c043003f0014005816d10b6006c4a380f9010a265200dc00b02de002c002801b003e265403680050016006c00f80951329007e4b280250aa203144b281bf02da04344ce885b00c626640f784a70c3a18845c4864d009a0244470401b800a259401280050016251c00d8995037e024a00dc0f902da216a005c00500161cf448d400b8e7a002a008c0bf0186016c03780108017002c00288ab133a006c019897d08c218a430f801f10b600ac0f78995021e02ec4cc401f933a043c00f4033803606bc0bb402b933a251c0158565133200c608483d6803700144b28025000a002c4ce81d7003500ae4ce894701f2265425983dd023e014405781cd0ca600aa010c277036a) (ReplayFast.packedGroup 4 0x8380050e7a003c0008003097e0092000c00b001a00ac000800708da11c40528147004e1a4c4b54007801600340528003005a0004015831b02da1164055870d007203dc0098007038218ec1ee8553007a037444a80170046019c44740078016003400980030056000400480070022011401f82cf002a06c432f863b171a1a0c4ad40158016003401680a508b2007403d82d900e1001e005800d008a001c16788fc800f01140b68877005a029422c801d06361c3401f85cf00f61a4c2a98037117624040148537083a001c2b180da8027000c005800d02da011400480010056051c48488990362197c5c6868300a900460048301064a128c1368bde801300ac0b98001001600340b6889112ce051c008802712c5000616a817300020024005800d028e009c165897a80030024005800d0056000c05480a5005a0c6c01f80ab0e1a11642e7801d0d26154c03d80290c1e005c0008475022e0e4c23140019232237c4c78187083a0002004c0090596004c0b680111135004e0b68009001600340158003005a02940548011007e116400e807b05ae21ba008c00b001a000c0848bb307ae16542b1800680130024005800d02e6029420e869313210026005800902e60b2c4bf4009802200ac005800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21172 : (runProg 6 (evenMask 217) (s21172,get4 s21172 0) p21172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h12 h28 h56 h64 h72 h76 h80 h103 h104 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u122 := (R u126 (R u124 (R u106 Z2984 106) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s21172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5059,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1037 u92 92),Z6178,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R Z1975 u110 110),Z3339⟩,⟨⟨(R u72 Z186 72),Z5217,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1249 u120 120),(R Z6598 u64 64),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u45 Z2298 45),Z3672⟩,⟨⟨(R Z506 u76 76),Z5433,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1502 29),(R Z7382 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2531 49),Z4171⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5674,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),(R Z7829 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u56 Z2859 56),Z4382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5089,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z6262 u104 104),Z1114,Z1114⟩,(R u109 (R u106 Z2110 106) 109),Z3455⟩,⟨⟨(R u72 Z286 72),Z5253,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z6678 u122 122),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,(R u45 Z2383 45),Z3760⟩,⟨⟨(R Z559 u76 76),Z5472,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z7543 u104 104) u122 122),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2602 113),Z4210⟩,⟨⟨Z933,Z5802,Z933,Z933⟩,Z1823,(R u124 Z3030 124),Z4452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,Z6402,Z1155,Z1155⟩,Z2199,Z3500⟩,⟨⟨(R u72 Z332 72),Z5318,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1409 u92 92),(R (R Z6862 u64 64) u104 104),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R Z2456 u64 64),Z3850⟩,⟨⟨Z618,Z5532,Z618,Z618⟩,⟨(R u93 Z1594 93),(R Z7659 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2677 u120 120),Z4260⟩,⟨⟨Z986,Z6002,Z986,Z986⟩,Z1843,(R u124 (R (R Z3102 u92 92) u122 122) 124),Z4518⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5159,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,Z6486,Z1203,Z1203⟩,Z2238,Z3615⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z5368,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1472 29),(R Z7106 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2511 113),Z4124⟩,⟨⟨(R Z747 u16 16),Z5599,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7760 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2783 u120 120),Z4326⟩,⟨⟨(R u28 Z1003 28),Z6078,(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u109 Z1906 109),(R Z3263 u125 125),Z4571⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5064,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u92 92),Z6198,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u103 Z2023 103),Z3353⟩,⟨⟨(R u65 Z221 65),Z5224,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z6614 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2312 45),Z3718⟩,⟨⟨(R u12 Z519 12),Z5442,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1508 29),(R Z7500 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2552 113),Z4188⟩,⟨⟨Z904,Z5697,Z904,Z904⟩,(R u103 Z1798 103),(R (R u56 Z2866 56) u64 64),Z4402⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5093,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,Z6278,Z1121,Z1121⟩,(R u109 Z2122 109),Z3462⟩,⟨⟨Z290,Z5262,Z290,Z290⟩,⟨Z1360,Z6793,Z1360,Z1360⟩,(R u45 Z2395 45),Z3764⟩,⟨⟨(R Z563 u76 76),Z5502,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1565 29),(R Z7560 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2612 113),Z4220⟩,⟨⟨Z944,Z5907,Z944,Z944⟩,Z1827,(R u124 Z3034 124),Z4471⟩⟩,⟨⟨⟨Z88,Z5126,Z88,Z88⟩,⟨Z1172,Z6422,Z1172,Z1172⟩,Z2212,Z3506⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5328,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u28 Z1414 28),(R Z6951 u104 104),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R Z2460 u16 16) u64 64),Z3857⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5541,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7666 u64 64) u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2719 113),Z4274⟩,⟨⟨(R u28 Z991 28),(R Z6018 u122 122),(R u28 Z991 28),(R u28 Z991 28)⟩,Z1848,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5194,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1212,Z6542,Z1212,Z1212⟩,Z2242,Z3632⟩,⟨⟨(R u65 Z434 65),Z5403,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),(R (R Z7151 u64 64) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2515 113),Z4134⟩,⟨⟨Z768,Z5608,Z768,Z768⟩,⟨(R Z1734 u42 42),(R (R Z7775 u64 64) u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u103 Z2829 103),Z4336⟩,⟨⟨Z1008,Z6106,Z1008,Z1008⟩,Z1931,(R u124 Z3297 124),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5073,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z6214,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R u103 Z2027 103) u104 104),Z3375⟩,⟨⟨Z266,Z5236,Z266,Z266⟩,⟨Z1315,Z6634,Z1315,Z1315⟩,(R u109 Z2322 109),Z3733⟩,⟨⟨Z538,Z5449,Z538,Z538⟩,⟨(R u93 Z1531 93),(R Z7523 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2577 49),Z4196⟩,⟨⟨Z908,Z5716,Z908,Z908⟩,(R u103 Z1810 103),(R (R Z2968 u60 60) u62 62),Z4420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5102,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,Z6354,Z1139,Z1139⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3467⟩,⟨⟨Z314,Z5280,Z314,Z314⟩,⟨Z1375,Z6812,Z1375,Z1375⟩,(R u109 Z2411 109),Z3800⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5512,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1569 29),(R Z7596 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2616 113),Z4234⟩,⟨⟨Z960,Z5962,Z960,Z960⟩,Z1831,Z3042,Z4492⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5133,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,Z6454,Z1193,Z1193⟩,Z2224,Z3540⟩,⟨⟨(R u103 Z346 103),Z5343,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z7008 u64 64),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R u49 Z2490 49),Z3875⟩,⟨⟨(R Z692 u16 16),Z5576,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u80 Z1646 80),(R Z7733 u104 104),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u56 Z2750 56),Z4290⟩,⟨⟨Z995,Z6038,Z995,Z995⟩,Z1859,(R Z3232 u64 64),Z4550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5203,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1228,(R Z6566 u64 64),Z1228,Z1228⟩,(R u12 Z2260 12),Z3641⟩,⟨⟨(R u12 Z460 12),Z5419,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1489 93),(R Z7207 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2521 113),Z4143⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5624,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u106 Z1749 106),(R (R Z7802 u64 64) u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R Z2835 u120 120),Z4352⟩,⟨⟨Z1019,Z6130,Z1019,Z1019⟩,Z1943,Z3319,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5079,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z6242,Z1101,Z1101⟩,(R u56 Z2042 56),Z3430⟩,⟨⟨(R u72 Z276 72),Z5246,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1327,Z6658,Z1327,Z1327⟩,(R u45 Z2331 45),Z3741⟩,⟨⟨Z555,Z5458,Z555,Z555⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7539 u104 104),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2588 49),Z4204⟩,⟨⟨Z926,Z5738,Z926,Z926⟩,Z1819,(R Z3023 u60 60),Z4430⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5109,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1145,Z6374,Z1145,Z1145⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3493⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5306,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1404,(R Z6848 u104 104),Z1404,Z1404⟩,(R u109 (R u103 Z2422 103) 109),Z3830⟩,⟨⟨(R u12 Z580 12),Z5521,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1590 93),(R (R Z7611 u64 64) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2652 u60 60),Z4252⟩,⟨⟨Z979,Z5982,Z979,Z979⟩,Z1835,(R u124 Z3084 124),Z4511⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5142,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1198,Z6470,Z1198,Z1198⟩,Z2234,Z3589⟩,⟨⟨(R u72 Z385 72),Z5357,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z7021 u64 64),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,(R u113 Z2506 113),Z3884⟩,⟨⟨(R u80 Z708 80),Z5589,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7743 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u126 Z2777 126),Z4310⟩,⟨⟨Z999,Z6062,Z999,Z999⟩,(R Z1866 u104 104),Z3242,Z4556⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5210,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u72 Z1235 72),Z6582,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u106 Z2279 106),Z3647⟩,⟨⟨Z502,Z5426,Z502,Z502⟩,⟨(R u93 Z1494 93),(R Z7342 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2526 49),Z4155⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1755 106),(R (R Z7811 u64 64) u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u56 Z2847 56),Z4374⟩,⟨⟨Z1028,Z6146,Z1028,Z1028⟩,Z1969,Z3328,Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5060,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,Z6182,Z1038,Z1038⟩,(R (R Z1976 u104 104) u110 110),Z3341⟩,⟨⟨(R Z191 u76 76),Z5221,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1255 29),(R Z6602 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2303 45),Z3675⟩,⟨⟨Z512,Z5434,Z512,Z512⟩,⟨(R u29 Z1503 29),Z7489,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2532 49),Z4172⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,(R (R Z7831 u64 64) u122 122),Z1789,Z1789⟩,(R (R u56 Z2862 56) u64 64),Z4386⟩⟩,⟨⟨⟨Z35,Z5090,Z35,Z35⟩,⟨Z1117,Z6266,Z1117,Z1117⟩,(R u109 (R u106 Z2115 106) 109),Z3456⟩,⟨⟨(R u72 Z287 72),Z5257,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1357 u92 92) u122 122),Z6682,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,(R u45 Z2385 45),Z3761⟩,⟨⟨(R Z560 u76 76),Z5476,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1556 29),(R Z7544 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2603 113),Z4211⟩,⟨⟨Z934,Z5806,Z934,Z934⟩,Z1824,(R u124 Z3031 124),Z4467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5118,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z6410,Z1158,Z1158⟩,Z2203,Z3501⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z5321,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1410 u92 92),(R Z6868 u64 64),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2457 u16 16),Z3852⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5533,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1595 93),(R Z7660 u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2708 113),Z4262⟩,⟨⟨Z988,Z6006,Z988,Z988⟩,Z1844,(R u45 (R u29 Z3121 29) 45),Z4519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5164,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1205 56),(R Z6490 u64 64),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2239,Z3618⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z5372,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1474 29),(R Z7117 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2512 113),Z4126⟩,⟨⟨(R Z748 u16 16),Z5602,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7762 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2787,Z4330⟩,⟨⟨(R u28 Z1004 28),Z6082,(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u109 (R u103 Z1911 103) 109),(R u126 (R u124 Z3291 124) 126),Z4587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5067,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,(R Z6202 u104 104),Z1042,Z1042⟩,(R (R u103 Z2024 103) u104 104),Z3357⟩,⟨⟨Z244,Z5230,Z244,Z244⟩,⟨(R u93 Z1292 93),(R (R Z6618 u104 104) u122 122),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2318 109),Z3719⟩,⟨⟨(R u12 Z522 12),Z5443,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),(R Z7504 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2554 113),Z4190⟩,⟨⟨Z905,Z5701,Z905,Z905⟩,Z1799,(R u49 Z2895 49),Z4403⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5096,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,Z6286,Z1128,Z1128⟩,(R u106 Z2164 106),Z3463⟩,⟨⟨Z291,Z5263,Z291,Z291⟩,⟨(R u28 Z1368 28),(R Z6798 u104 104),(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u45 Z2398 45),Z3793⟩,⟨⟨Z564,Z5509,Z564,Z564⟩,⟨(R u29 Z1566 29),(R Z7570 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2613 113),Z4230⟩,⟨⟨Z957,(R Z5951 u64 64),Z957,Z957⟩,Z1828,(R u124 Z3035 124),Z4472⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5127,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,Z6426,Z1180,Z1180⟩,Z2217,Z3528⟩,⟨⟨(R u103 Z342 103),Z5330,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z6958 u64 64),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R (R Z2461 u16 16) u64 64),Z3861⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5542,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1640 80),(R Z7672 u64 64),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2731 u125 125),Z4276⟩,⟨⟨Z992,(R Z6026 u64 64),Z992,Z992⟩,Z1852,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),Z4534⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5195,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 Z1214 56),Z6546,(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2247,Z3633⟩,⟨⟨(R u65 Z440 65),Z5407,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),(R Z7157 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2516 113),Z4135⟩,⟨⟨Z776,Z5611,Z776,Z776⟩,⟨Z1735,(R Z7781 u64 64),Z1735,Z1735⟩,(R u103 Z2830 103),Z4347⟩,⟨⟨(R u28 Z1009 28),Z6114,(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z1936,(R u126 (R u124 Z3302 124) 126),Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5074,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z6218,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R u103 Z2028 103) u104 104),Z3382⟩,⟨⟨Z267,Z5238,Z267,Z267⟩,⟨(R u28 Z1321 28),Z6638,(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u109 Z2324 109),Z3735⟩,⟨⟨Z550,Z5453,Z550,Z550⟩,⟨(R u93 Z1532 93),(R Z7530 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2578 49),Z4200⟩,⟨⟨Z920,Z5719,Z920,Z920⟩,Z1811,(R (R Z2970 u42 42) u60 60),Z4422⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5103,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z6362,Z1140,Z1140⟩,(R (R u106 Z2184 106) u110 110),Z3488⟩,⟨⟨(R Z321 u8 8),Z5284,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1380,(R Z6817 u64 64),Z1380,Z1380⟩,(R u109 (R u103 Z2419 103) 109),Z3823⟩,⟨⟨(R u12 Z574 12),Z5515,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1580 93),(R Z7604 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2617 113),Z4235⟩,⟨⟨Z962,Z5966,Z962,Z962⟩,Z1832,Z3043,Z4494⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5137,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1195,Z6458,Z1195,Z1195⟩,Z2225,Z3542⟩,⟨⟨(R u72 Z380 72),Z5351,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u28 Z1424 28),(R Z7009 u104 104),(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u49 Z2496 49),Z3880⟩,⟨⟨(R Z693 u16 16),Z5580,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u80 Z1652 80),Z7734,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u126 Z2768 126),Z4292⟩,⟨⟨Z996,Z6046,Z996,Z996⟩,Z1860,(R Z3233 u64 64),Z4551⟩⟩,⟨⟨⟨Z141,Z5207,Z141,Z141⟩,⟨Z1229,(R Z6570 u104 104),Z1229,Z1229⟩,(R u106 Z2270 106),Z3642⟩,⟨⟨(R u12 Z471 12),Z5420,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1490 93),(R Z7264 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2522,Z4146⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5638,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1751,(R Z7803 u104 104),Z1751,Z1751⟩,(R u56 Z2843 56),Z4366⟩,⟨⟨Z1021,Z6134,Z1021,Z1021⟩,Z1945,Z3320,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5082,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z6246,Z1107,Z1107⟩,(R u56 Z2044 56),Z3434⟩,⟨⟨(R u72 Z277 72),Z5247,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1341,(R Z6662 u122 122),Z1341,Z1341⟩,(R u45 Z2333 45),Z3756⟩,⟨⟨Z556,Z5459,Z556,Z556⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z7540 u104 104),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u49 Z2589 49),Z4206⟩,⟨⟨Z930,Z5742,Z930,Z930⟩,Z1820,(R u124 Z3026 124),Z4435⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5110,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,Z6378,Z1146,Z1146⟩,Z2189,Z3495⟩,⟨⟨(R u72 Z328 72),Z5314,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1406,(R Z6855 u64 64),Z1406,Z1406⟩,(R u109 (R u103 Z2423 103) 109),Z3843⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5523,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1591 93),(R Z7617 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 Z2662 124),Z4254⟩,⟨⟨Z980,Z5990,Z980,Z980⟩,Z1836,(R u124 Z3086 124),Z4512⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5143,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,Z6474,Z1199,Z1199⟩,Z2235,Z3594⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z5358,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R (R u28 Z1435 28) u60 60),(R Z7030 u64 64),(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,(R u113 Z2507 113),Z3885⟩,⟨⟨(R Z722 u110 110),Z5592,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7747 u64 64) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u126 Z2778 126),Z4314⟩,⟨⟨(R u28 Z1000 28),Z6066,(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R Z1867 u104 104),Z3246,Z4567⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5211,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u72 Z1239 72),Z6586,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u124 (R u106 Z2280 106) 124),Z3649⟩,⟨⟨(R u106 Z503 106),Z5430,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1496 93),(R Z7361 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2528 49),Z4156⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5657,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1756 106),(R (R (R Z7816 u64 64) u104 104) u122 122),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u56 Z2850 56),Z4376⟩,⟨⟨Z1031,Z6150,Z1031,Z1031⟩,(R (R Z1971 u104 104) u110 110),Z3333,Z4707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5061,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1039 u92 92),Z6186,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u103 Z2015 103),Z3351⟩,⟨⟨Z194,Z5222,Z194,Z194⟩,⟨(R u93 Z1281 93),(R Z6606 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2305 45),Z3691⟩,⟨⟨(R u12 Z513 12),Z5437,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1505 29),(R Z7493 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2549 113),Z4186⟩,⟨⟨Z883,Z5679,Z883,Z883⟩,(R Z1791 u39 39),(R (R u56 Z2864 56) u64 64),Z4388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,Z6270,Z1118,Z1118⟩,(R u109 (R u106 Z2116 106) 109),Z3458⟩,⟨⟨(R u72 Z288 72),Z5258,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1358 u122 122),(R Z6730 u64 64),(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u45 Z2386 45),Z3762⟩,⟨⟨(R Z561 u76 76),Z5494,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1557 29),(R (R Z7545 u64 64) u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2604 113),Z4212⟩,⟨⟨Z936,Z5810,Z936,Z936⟩,Z1825,(R u124 Z3032 124),Z4468⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5121,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z6414,Z1167,Z1167⟩,Z2209,Z3503⟩,⟨⟨(R u72 Z334 72),Z5322,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1411 u92 92),(R Z6873 u64 64),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R (R Z2458 u16 16) u64 64),Z3854⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5536,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1604,(R Z7662 u104 104),Z1604,Z1604⟩,(R u113 Z2713 113),Z4266⟩,⟨⟨Z989,Z6010,Z989,Z989⟩,Z1846,(R u126 Z3199 126),Z4529⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5182,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1208 56),Z6534,(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2240,Z3619⟩,⟨⟨Z406,Z5384,Z406,Z406⟩,⟨(R u29 Z1476 29),(R Z7136 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2513 113),Z4130⟩,⟨⟨(R u80 Z755 80),Z5603,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7770 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u56 Z2796 56),Z4332⟩,⟨⟨(R u28 Z1006 28),Z6086,(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u109 (R u103 Z1912 103) 109),(R u126 Z3293 126),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5068,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),Z6206,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R u103 Z2025 103) u104 104),Z3359⟩,⟨⟨Z247,Z5234,Z247,Z247⟩,⟨(R u93 Z1293 93),(R (R Z6626 u64 64) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2319 109),Z3722⟩,⟨⟨Z524,Z5445,Z524,Z524⟩,⟨(R u93 Z1528 93),Z7506,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2555 113),Z4192⟩,⟨⟨Z906,Z5708,Z906,Z906⟩,(R u103 Z1808 103),(R (R Z2942 u122 122) u125 125),Z4418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5097,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1133,(R Z6290 u64 64),Z1133,Z1133⟩,(R u106 Z2171 106),Z3464⟩,⟨⟨Z298,Z5267,Z298,Z298⟩,⟨(R u28 Z1369 28),Z6800,(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u109 Z2409 109),Z3794⟩,⟨⟨(R u12 Z567 12),Z5510,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1567 29),Z7572,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2614 113),Z4231⟩,⟨⟨Z958,Z5954,Z958,Z958⟩,Z1829,Z3037,Z4474⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5129,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,Z6430,Z1181,Z1181⟩,Z2220,Z3531⟩,⟨⟨(R u103 Z344 103),Z5334,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u28 Z1418 28),(R Z6970 u64 64),(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u80 Z2480 80),Z3866⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5554,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1641,(R Z7684 u64 64),Z1641,Z1641⟩,Z2734,Z4278⟩,⟨⟨Z993,Z6030,Z993,Z993⟩,Z1853,(R u126 (R (R Z3208 u110 110) u125 125) 126),Z4535⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 Z1216 56),Z6550,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u12 Z2249 12),Z3637⟩,⟨⟨(R u65 Z446 65),Z5411,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),(R Z7166 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2517 113),Z4136⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5616,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1736 u42 42),(R Z7790 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u103 Z2832 103),Z4350⟩,⟨⟨Z1016,Z6118,Z1016,Z1016⟩,Z1937,(R u126 (R u124 Z3303 124) 126),Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5075,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R Z6222 u122 122),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u103 Z2029 103),Z3384⟩,⟨⟨(R Z269 u8 8),Z5241,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u28 Z1322 28),(R Z6650 u64 64),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u109 Z2326 109),Z3738⟩,⟨⟨Z551,Z5454,Z551,Z551⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z7531 u104 104),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2579 49),Z4202⟩,⟨⟨Z921,Z5720,Z921,Z921⟩,Z1815,Z2999,Z4426⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1142,Z6366,Z1142,Z1142⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3489⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5298,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1400,(R Z6840 u104 104),Z1400,Z1400⟩,(R u109 Z2420 109),Z3826⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5516,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1581 93),(R Z7607 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2628,Z4236⟩,⟨⟨Z967,Z5974,Z967,Z967⟩,Z1833,Z3044,Z4495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5138,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1196,(R Z6462 u104 104),Z1196,Z1196⟩,Z2230,Z3581⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5353,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z7011 u104 104),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,(R u49 Z2497 49),Z3881⟩,⟨⟨(R Z694 u16 16),Z5587,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u92 92),(R Z7740 u64 64),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u126 Z2769 126),Z4294⟩,⟨⟨(R u28 Z997 28),Z6050,(R u28 Z997 28),(R u28 Z997 28)⟩,Z1864,(R Z3234 u64 64),Z4552⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5208,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u72 Z1230 72),Z6574,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u124 (R u106 Z2271 106) 124),Z3644⟩,⟨⟨Z491,Z5422,Z491,Z491⟩,⟨(R u93 Z1491 93),(R (R Z7271 u64 64) u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2524 49),Z4147⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5642,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u106 Z1752 106),(R (R Z7807 u64 64) u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u56 Z2844 56),Z4367⟩,⟨⟨Z1022,(R Z6138 u104 104),Z1022,Z1022⟩,Z1948,Z3321,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5087,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z6254,Z1108,Z1108⟩,(R u56 Z2047 56),Z3451⟩,⟨⟨Z282,Z5249,Z282,Z282⟩,⟨(R Z1354 u92 92),(R Z6670 u64 64),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2338 45),Z3758⟩,⟨⟨Z557,Z5463,Z557,Z557⟩,⟨Z1553,(R Z7541 u104 104),Z1553,Z1553⟩,(R u49 Z2590 49),Z4207⟩,⟨⟨Z931,Z5746,Z931,Z931⟩,Z1821,(R u124 Z3028 124),Z4447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z6382,Z1148,Z1148⟩,Z2197,Z3496⟩,⟨⟨(R u72 Z329 72),Z5316,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1407 u92 92),(R Z6857 u104 104),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2424 109),Z3847⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5526,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1592 93),(R Z7626 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u124 Z2669 124),Z4256⟩,⟨⟨Z984,Z5994,Z984,Z984⟩,Z1837,(R u124 Z3095 124),Z4514⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5147,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,Z6478,Z1200,Z1200⟩,Z2236,Z3613⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5362,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1468 29),(R Z7087 u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2509 113),Z3886⟩,⟨⟨Z724,Z5593,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7753 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2779,Z4316⟩,⟨⟨Z1001,(R Z6070 u104 104),Z1001,Z1001⟩,(R u109 (R u103 Z1899 103) 109),(R Z3260 u125 125),Z4568⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5212,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u72 Z1241 72),(R Z6590 u122 122),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u124 (R u106 Z2282 106) 124),Z3651⟩,⟨⟨(R u106 Z504 106),Z5431,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7369 u64 64),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2529 49),Z4167⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5658,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R (R Z7817 u64 64) u104 104),Z1761,Z1761⟩,(R u56 Z2853 56),Z4378⟩,⟨⟨Z1034,Z6154,Z1034,Z1034⟩,(R (R Z1972 u104 104) u110 110),Z3335,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5062,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1040 u92 92),Z6194,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u103 Z2022 103),Z3352⟩,⟨⟨(R u1 Z195 1),Z5223,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R Z6610 u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2306 45),Z3716⟩,⟨⟨(R u12 Z518 12),Z5438,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1506 29),Z7495,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2551 113),Z4187⟩,⟨⟨Z894,Z5693,Z894,Z894⟩,(R u103 Z1796 103),(R (R u56 Z2865 56) u64 64),Z4400⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5092,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,Z6274,Z1119,Z1119⟩,(R u109 Z2121 109),Z3460⟩,⟨⟨(R u72 Z289 72),Z5259,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z6778 u64 64),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,(R u45 Z2394 45),Z3763⟩,⟨⟨(R Z562 u76 76),Z5498,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1564 29),(R Z7551 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2605 113),Z4216⟩,⟨⟨Z941,Z5856,Z941,Z941⟩,Z1826,(R u124 Z3033 124),Z4470⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5122,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1170,(R Z6418 u104 104),Z1170,Z1170⟩,Z2211,Z3505⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5327,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1412,(R Z6877 u64 64),Z1412,Z1412⟩,(R (R Z2459 u16 16) u64 64),Z3855⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5537,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,(R Z7665 u104 104),Z1606,Z1606⟩,(R u113 Z2714 113),Z4270⟩,⟨⟨Z990,Z6014,Z990,Z990⟩,Z1847,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),Z4530⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5186,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1210 56),(R Z6538 u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2241,Z3620⟩,⟨⟨(R u1 Z408 1),Z5385,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),(R Z7144 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2514 113),Z4131⟩,⟨⟨(R u80 Z757 80),Z5607,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1712,(R Z7771 u104 104),Z1712,Z1712⟩,(R u103 Z2827 103),Z4334⟩,⟨⟨(R u28 Z1007 28),(R Z6090 u122 122),(R u28 Z1007 28),(R u28 Z1007 28)⟩,Z1924,(R u126 Z3294 126),Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5072,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z6210,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R u103 Z2026 103) u104 104),Z3373⟩,⟨⟨Z256,Z5235,Z256,Z256⟩,⟨Z1307,Z6630,Z1307,Z1307⟩,(R u109 Z2321 109),Z3724⟩,⟨⟨Z531,Z5448,Z531,Z531⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7511 u64 64),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2558 113),Z4195⟩,⟨⟨Z907,Z5711,Z907,Z907⟩,(R u103 Z1809 103),(R (R (R Z2967 u42 42) u60 60) u62 62),Z4419⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5101,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z6350,Z1134,Z1134⟩,(R u106 Z2177 106),Z3465⟩,⟨⟨Z300,Z5279,Z300,Z300⟩,⟨(R u28 Z1370 28),(R Z6805 u64 64),(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u109 (R u103 Z2410 103) 109),Z3799⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5511,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1568 29),(R Z7577 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2615 113),Z4232⟩,⟨⟨Z959,Z5958,Z959,Z959⟩,Z1830,Z3038,Z4476⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5132,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1183,Z6434,Z1183,Z1183⟩,Z2223,Z3536⟩,⟨⟨(R u103 Z345 103),Z5342,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z7000 u64 64),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R (R Z2482 u104 104) u110 110),Z3868⟩,⟨⟨Z671,Z5572,Z671,Z671⟩,⟨(R u80 Z1642 80),(R Z7687 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u56 Z2747 56),Z4280⟩,⟨⟨(R u28 Z994 28),Z6034,(R u28 Z994 28),(R u28 Z994 28)⟩,Z1854,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),Z4536⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5197,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1219 56),Z6554,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u12 Z2251 12),Z3639⟩,⟨⟨Z459,Z5418,Z459,Z459⟩,⟨(R u93 Z1487 93),(R Z7169 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2519 113),Z4142⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5619,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1737 u42 42),(R (R Z7795 u64 64) u122 122),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u103 Z2833 103),Z4351⟩,⟨⟨Z1018,Z6122,Z1018,Z1018⟩,Z1940,Z3317,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5077,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z6238,Z1095,Z1095⟩,Z2041,Z3385⟩,⟨⟨(R Z270 u8 8),Z5242,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 Z1323 28),Z6654,(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R (R (R u109 Z2328 109) u110 110) u125 125),Z3739⟩,⟨⟨Z554,Z5455,Z554,Z554⟩,⟨(R u93 Z1534 93),(R Z7538 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2587 49),Z4203⟩,⟨⟨Z923,Z5724,Z923,Z923⟩,Z1818,Z3018,Z4428⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5106,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1143,(R Z6370 u104 104),Z1143,Z1143⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3491⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5302,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1401,(R Z6847 u64 64),Z1401,Z1401⟩,(R u109 Z2421 109),Z3829⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5520,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1583 93),(R Z7608 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u56 Z2647 56),Z4250⟩,⟨⟨Z972,Z5978,Z972,Z972⟩,Z1834,(R u124 Z3083 124),Z4496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5139,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1197,Z6466,Z1197,Z1197⟩,Z2233,Z3582⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5354,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z7015 u64 64) u104 104),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,(R u49 Z2502 49),Z3882⟩,⟨⟨(R Z695 u16 16),Z5588,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7742 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2770,Z4296⟩,⟨⟨(R u28 Z998 28),Z6054,(R u28 Z998 28),(R u28 Z998 28)⟩,(R Z1865 u104 104),(R Z3235 u64 64),Z4554⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5209,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u72 Z1233 72),Z6578,(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u124 Z2276 124),Z3645⟩,⟨⟨(R u106 Z492 106),Z5425,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1493 93),(R Z7312 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),Z4151⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5646,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u106 Z1753 106),(R Z7808 u104 104),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u56 Z2846 56),Z4372⟩,⟨⟨Z1025,Z6142,Z1025,Z1025⟩,Z1956,Z3326,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5088,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z6258,Z1111,Z1111⟩,(R (R Z2052 u8 8) u39 39),Z3452⟩,⟨⟨(R u72 Z285 72),Z5252,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1355 u92 92) u122 122),Z6674,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,Z2382,Z3759⟩,⟨⟨Z558,Z5464,Z558,Z558⟩,⟨(R u29 Z1554 29),(R Z7542 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2591 49),Z4208⟩,⟨⟨Z932,Z5760,Z932,Z932⟩,Z1822,(R u124 Z3029 124),Z4451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z6386,Z1154,Z1154⟩,Z2198,Z3498⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z5317,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1408 u92 92),(R Z6858 u104 104),(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2435,Z3848⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5531,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1593 93),(R Z7629 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z2674 124),Z4258⟩,⟨⟨Z985,(R Z5998 u104 104),Z985,Z985⟩,Z1838,(R u124 (R (R Z3101 u92 92) u122 122) 124),Z4515⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5148,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R Z6482 u122 122),Z1201,Z1201⟩,Z2237,Z3614⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z5367,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1470 29),(R Z7099 u104 104),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2510 113),Z4123⟩,⟨⟨(R Z746 u16 16),Z5597,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7758 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u126 Z2780 126),Z4322⟩,⟨⟨Z1002,Z6074,Z1002,Z1002⟩,(R u109 Z1905 109),(R Z3261 u125 125),Z4570⟩⟩,⟨⟨⟨Z183,Z5213,Z183,Z183⟩,⟨(R u72 Z1244 72),Z6594,(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u45 Z2297 45),Z3656⟩,⟨⟨(R u106 Z505 106),Z5432,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1501 29),(R (R Z7376 u64 64) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2530 49),Z4170⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5662,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R Z7826 u64 64),Z1765,Z1765⟩,(R u56 Z2856 56),Z4379⟩,⟨⟨(R Z1036 u92 92),Z6170,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R (R Z1974 u104 104) u110 110),Z3337,Z5058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21172 ok21172)
