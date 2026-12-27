import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 1153056759033544792) (lf 57349)) (node (lf 85837127663780156267462668) (lf 7527136358968959959068) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1130538755796418572) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 9076770936559321677832) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292645) (lf 131954281152576) (lf 97318390292645) (lf 97318390292645)) (node (lf 126458200129670) (lf 140754333909014) (lf 126458200129670) (lf 126458200129670)) (node (lf 62129722466349) (lf 9003056021156922195982) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 9297861653864642740240) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 138552156323916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7584096329) (lf 1044936279022436408) (lf 7584096329) (lf 7584096329)) (node (lf 1153054011597586608) (lf 8707691947592964833302) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 810733705035423876) (lf 7084252369413516525592) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802102669491) (lf 8855355999663247949896) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866572952) (lf 140753863868443) (lf 123159866572952) (lf 123159866572952)) (node (lf 114852565098911132447113276) (lf 9002893910262034235440) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 6510092313) (lf 1572928) (lf 6510092313) (lf 6510092313)) (node (lf 16980091053) (lf 1130531059349127182) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 5534689831825006821388) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3195245) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 131956428636256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270217) (lf 1130534359360454692) (lf 14564270217) (lf 14564270217)) (node (lf 139104127393965) (lf 9002758786880050085908) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3288473613) (lf 98965710602256) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880016) (lf 9298023798844391161900) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5570600981) (lf 1071964473856475204) (lf 5570600981) (lf 5570600981)) (node (lf 139104664461493) (lf 9076843001849941131286) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026202252887867526) (lf 100065759117336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 738675560167014408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 9076437670186895654920) (lf 1728667) (lf 1728667)) (node (lf 9445881521099733975230) (lf 9076870037741356564528) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (node (lf 125356406513796) (lf 138550008840236) (lf 125356406513796) (lf 125356406513796)) (node (lf 4362543153) (lf 828747553519894548) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 8707691942095406694412) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 3539321) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524510375) (lf 100067235512366) (lf 97318524510375) (lf 97318524510375)) (node (lf 6241755205) (lf 1062940781927301158) (lf 6241755205) (lf 6241755205)) (node (lf 16175194287) (lf 9002893894868871446548) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 8855211853688846254096) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 7896125293534955274286) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 1108004265991782488) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 8707691955289546227748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5972893717) (lf 1277980) (lf 5972893717) (lf 5972893717)) (node (lf 864792845495992472) (lf 1130534357481406472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980386013) (lf 8707538817509052563464) (lf 16980386013) (lf 16980386013)) (node (lf 9482770506746634698944) (lf 9076843020541638803512) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1171591) (lf 3195205) (lf 1171591) (lf 1171591)) (node (lf 7181033515) (lf 117659824472116) (lf 7181033515) (lf 7181033515)) (node (lf 11953940561512800755716) (lf 747682760361295894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1080992019110461640) (lf 9076473702282449567758) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 131953610063926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1044931880975925296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584161841) (lf 6493992586751244533782) (lf 7584161841) (lf 7584161841))) (node (node (lf 29139004465157) (lf 9371765723749927010320) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 9298077847537477845046) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401625) (lf 1130534364192292972) (lf 5973401625) (lf 5973401625)) (node (lf 7852466233) (lf 9002983976757023670310) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007061) (lf 105563585773596) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548443) (lf 792718755963994124) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 7231952413996934955016) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 9076843027138708570180) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 1153051262549065832) (lf 155659)) (node (lf 990878240020267148) (lf 9298023790048298139676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107765) (lf 140754333827084) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 9003056017858387312648) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3490139) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 117661166649416) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899512329) (lf 1130500274499485732) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873101) (lf 6789077440436839301140) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140973581) (lf 95667175669776) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849709) (lf 139654083887216) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513262256455483408) (lf 1130534360702631992) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 16443662547) (lf 1153022669743390742) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 95667712540696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 9371954913417183887446) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 140754334695542) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345000124) (lf 9076770958549554233392) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 4630618117) (lf 4630618117)) (node (lf 1297089473536000016) (lf 1835104) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 8523358271) (lf 1130534357884059662) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 9076473701182937939980) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 139654083887216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 1130538757407031332) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368015970476) (lf 8707655917696434176020) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 401425) (lf 112159850332176) (lf 401425) (lf 401425)) (node (lf 12282405043) (lf 8855355984270085161004) (lf 12282405043) (lf 12282405043)) (node (lf 7852302357) (lf 1107993270875504708) (lf 7852302357) (lf 7852302357)) (node (lf 134706416615604) (lf 1153051257046138902) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910037) (lf 7527046284777389129752) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 792718755695558664) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 6493920521460625080328) (lf 1810525) (lf 1810525)) (node (lf 141304359002337) (lf 8707746009480191049784) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 1324114369164197927) (lf 105564793733166) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 141300197744817) (lf 1130522263658627092) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577847527) (lf 9076680866765797359628) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524477583) (lf 123156980039726) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 1098969578946330662) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 9002983966861419020308) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 7084333429808762830864) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 7527091336166825705524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650899) (lf 140754334449752) (lf 16577650899) (lf 16577650899)) (node (lf 1144050111280234678) (lf 1153040262869221412) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3825410057) (lf 100066027552796) (lf 3825410057) (lf 3825410057)) (node (lf 516157) (lf 1107970729612066824) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 1153003977105915912) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 9003083065844430651448) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 139650057355316) (lf 11745452171) (lf 11745452171)) (node (lf 112163609419908) (lf 1130522263792844822) (lf 112163609419908) (lf 112163609419908)) (node (lf 131957033582792) (lf 9002803819577788989454) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1215980696489771014) (lf 6346364587667236257808) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 35737416622125) (lf 117660629778496) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681615) (lf 1071953478740197424) (lf 16040681615) (lf 16040681615)) (node (lf 132507192107185) (lf 8560036930209727168534) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86321931657363) (lf 8855337954478412857360) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 9371954895824997842998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973286937) (lf 1108015258624950299) (lf 5973286937) (lf 5973286937)) (node (lf 1693417238545760312) (lf 7231952435987167510576) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972878684850667668) (lf 131951865233436) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 882790748511567884) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 8781478916191355863048) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522827) (lf 9076861041537218084932) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 9076870070726705397868) (lf 1204357)) (node (lf 1946361873) (lf 9371864809538799108124) (lf 1946361873) (lf 1946361873)) (node (lf 12953559221) (lf 747682759824424974) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803498022609028) (lf 3309923) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577765) (lf 117661435084876) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047159881) (lf 1130511269615927332) (lf 7047159881) (lf 7047159881)) (node (lf 139104396091621) (lf 8707538824106122330132) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288473615) (lf 109960827043856) (lf 3288473615) (lf 3288473615)) (node (lf 106114751766673) (lf 8855220876281263800364) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473472743178256) (lf 140749837656120) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 16309182643) (lf 9076680872263355498518) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 112160387203096) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418983) (lf 96767426125872) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 8707493781512778776584) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 9003056039848619868208) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069726666756) (lf 95669054717996) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575607) (lf 140754333843470) (lf 12953575607) (lf 12953575607)) (node (lf 9003074085041038983332) (lf 9002749775282748817420) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026184060967) (lf 100067101294636) (lf 61026184060967) (lf 61026184060967)) (node (lf 5167996939) (lf 1130500274633703462) (lf 5167996939) (lf 5167996939)) (node (lf 69826572574767) (lf 7969822183543728963604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316510998665) (lf 138548129792016) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308953267) (lf 9371954890327439704108) (lf 16308953267) (lf 16308953267)) (node (lf 12544308436063285182484) (lf 1044953871208480856) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8523800663) (lf 1153056754604359702) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910025) (lf 7084360455804573614104) (lf 1677910025) (lf 1677910025)) (node (lf 3825639449) (lf 1130511267736879112) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 8559955857719852957704) (lf 6510321693) (lf 6510321693)) (node (lf 141304358772929) (lf 8707836081472738623544) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 123156980039726) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 1130533258775068692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781927) (lf 1153040261258608652) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 109963242962996) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 140748629696550) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211053) (lf 9003056024455457079316) (lf 7584211053) (lf 7584211053))) (node (node (lf 7748434236364146507923) (lf 7084360451406527102992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 8855301945472603127860) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 1130534363923857512) (lf 1777753) (lf 1777753)) (node (lf 7986913385) (lf 7231952430489609371686) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122774184073) (lf 117658213859356) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 698136016963354636) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 6789194527430081380360) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 8560262135479863541828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 3375445) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761481) (lf 1130533258909286422) (lf 1761481) (lf 1761481)) (node (lf 16040960235) (lf 8560117990604973473806) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387275) (lf 7379382255796850196496) (lf 96216999387275) (lf 96216999387275)) (node (lf 62126769446959) (lf 139650862661696) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845455) (lf 1107982275759226928) (lf 16040845455) (lf 16040845455)) (node (lf 141303419347177) (lf 7969786155846221561878) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339658901) (lf 9298077826646756917264) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796951) (lf 7896125303430559924288) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509769) (lf 140753327317100) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 8781478938181588418608) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 9297933718055750565916) (lf 1269787) (lf 1269787)) (node (lf 2056371) (lf 1044920335097200652) (lf 2056371) (lf 2056371)) (node (lf 140752589668568) (lf 8560172030501967134728) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326221) (lf 8707908156658962727000) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 80273610948740) (lf 3309861) (lf 9076897093423981297774) (lf 80273610948740)) (node (lf 6509797393) (lf 1409068) (lf 6509797393) (lf 6509797393)) (node (lf 12685058221) (lf 1130511268139532302) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 1153055654153191432) (lf 7852564517) (lf 7852564517))) (node (node (lf 80396297311661228071944203) (lf 3228009) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130304812884133) (lf 139651667968076) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270277) (lf 1130531060825522212) (lf 14564270277) (lf 14564270277)) (node (lf 139104396091565) (lf 6493992585651732906004) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175837705) (lf 138548129792016) (lf 26939175837705) (lf 26939175837705)) (node (lf 864788446912544912) (lf 7527091331768779194412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 1044942876092203076) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 9076770944255903072278) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145159) (lf 138548666662936) (lf 118209782145159) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 698136016694919176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 7969633025762309292040) (lf 2056415) (lf 2056415)) (node (lf 141304358887647) (lf 9003074054247129382960) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 112161729380396) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325175) (lf 747682760227078164) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 7969786150348663422988) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 3375481) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637770711055) (lf 117659287601196) (lf 34637770711055) (lf 34637770711055)) (node (lf 1925323) (lf 972868789379727398) (lf 1925323) (lf 1925323)) (node (lf 16175194347) (lf 1153022669609173012) (lf 16175194347) (lf 16175194347))) (node (node (lf 96766755192972) (lf 7084324422609508073488) (lf 96766755192972) (lf 96766755192972)) (node (lf 31339638579237) (lf 8855301942174068244526) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856315822162) (lf 1130533263338471512) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69826975031351) (lf 7969786163542802956324) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945346057) (lf 8265006119719660945432) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 1130531058946473992) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369933) (lf 6789077433839769534472) (lf 8389369933) (lf 8389369933)) (node (lf 141303419248833) (lf 1153040264211398712) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 126455515504774) (lf 100067638165556) (lf 126455515504774) (lf 126455515504774)) (node (lf 1153027620231119024) (lf 140747891441684) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7584161865) (lf 9076861010750892507148) (lf 7584161865) (lf 7584161865))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 105565330604086) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464516) (lf 882802294390292528) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210993) (lf 9076861015148939018260) (lf 7584210993) (lf 7584210993))) (node (node (lf 3556941843) (lf 8855247882485865283600) (lf 3556941843) (lf 3556941843)) (node (lf 103916265447573) (lf 9298167918430513791028) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401625) (lf 1130538761970434152) (lf 5973401625) (lf 5973401625)) (node (lf 7986815033) (lf 8560172046994641551398) (lf 7986815033) (lf 7986815033))) (node (node (lf 119307280507017) (lf 139648446742556) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558540946620442) (lf 738675560435449868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827031) (lf 8781442887394336833544) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 1153040265016705092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 84122371432583) (lf 3539285) (lf 84122371432583) (lf 84122371432583)) (node (lf 90671650296583557193433100) (lf 109964048269376) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430052487) (lf 1130537656955863062) (lf 14430052487) (lf 14430052487)) (node (lf 9224444023324234301610) (lf 9002893891570336563214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 6346382602065745772560) (lf 11745239183) (lf 11745239183)) (node (lf 62125695672337) (lf 138551887888456) (lf 62125695672337) (lf 62125695672337)) (node (lf 5167980561) (lf 882806692436803640) (lf 5167980561) (lf 5167980561)) (node (lf 1153054011731837160) (lf 9076590800270807924758) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 702645114753925252) (lf 8855446040869469945872) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 30239992635415) (lf 9298167925027583557696) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687688) (lf 1130538762373087342) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347548) (lf 7969876242132420296752) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269907) (lf 7527082315773431414812) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 1071941932861472780) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1594336947366314084) (lf 1153029265873731592) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3424531) (lf 9003074076237361938520) (lf 3424531) (lf 3424531)))))) (node (node (node (node (node (lf 90117) (lf 3277079) (lf 8781713156148537688168) (lf 90117)) (node (lf 103914386137229) (lf 7896071240443822080028) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 140746883817484) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 1153040260990173192) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 138551351017536) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 747687708499165220) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 9076861011850404134926) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 9371648630159615164432) (lf 9346855575561) (lf 9346855575561)) (node (lf 11216124835161333661712) (lf 139651667968076) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6510157841) (lf 1130531062167699512) (lf 6510157841) (lf 6510157841)) (node (lf 7986913395) (lf 8781478923887937257494) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 8264843990133075312664) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 9298239987019668127816) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 140753864188020) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 8560262124484747264048) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 6510092305) (lf 1638472) (lf 6510092305) (lf 6510092305)) (node (lf 16980091037) (lf 1062934733740933134) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 9002677717688710758412) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 138553498501216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012041) (lf 1098968479434702884) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368016167116) (lf 6789194534027151147028) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3288473609) (lf 100065222246416) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564863632) (lf 7527172396562072010796) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7852466245) (lf 1130534361507938372) (lf 7852466245) (lf 7852466245)) (node (lf 138554908754148) (lf 1153049058022850582) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 963870386017198214) (lf 105563317338136) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 1130493675550572552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 1152999579059339272) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 9076897059339120836656) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049348) (lf 139649520484396) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11806208975238779568176) (lf 1130504671472320532) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577798375) (lf 9002839847275296391180) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 3187075) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524510351) (lf 105564793733166) (lf 97318524510351) (lf 97318524510351)) (node (lf 7315497029) (lf 1130533259983028262) (lf 7315497029) (lf 7315497029)) (node (lf 16040943791) (lf 1153029266679037972) (lf 16040943791) (lf 16040943791))) (node (node (lf 82814444134824463330082835) (lf 9297933711458680799248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 8855355985369596788782) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967054551) (lf 1130538760896692312) (lf 14967054551) (lf 14967054551)) (node (lf 135805189939383) (lf 7969876235535350530084) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759285257) (lf 94568469331996) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717040857240) (lf 1098953083653939208) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101304989) (lf 8781325793804024987656) (lf 15101304989) (lf 15101304989)) (node (lf 1157564758318907584) (lf 1153049060304551992) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (node (lf 125907840344261) (lf 792718756635082774) (lf 125907840344261) (lf 125907840344261)) (node (lf 131957033582820) (lf 1153003977508569102) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046286980976582788) (lf 5756068777307456864272) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715618958) (lf 139650191573046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097415308) (lf 1130531061630828592) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577312605488510992432) (lf 9076536757075279380502) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3557007381) (lf 8855301925681393827856) (lf 3557007381) (lf 3557007381)) (node (lf 6936804533563976614036) (lf 9371864823832450269238) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794713) (lf 1099008059235991579) (lf 794713) (lf 794713)) (node (lf 7047159865) (lf 1153040263003439142) (lf 7047159865) (lf 7047159865))) (node (node (lf 119309428007049) (lf 109961632350236) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056381) (lf 1130500272888872972) (lf 2056381) (lf 2056381)) (node (lf 794713) (lf 7969822176946659196936) (lf 794713) (lf 794713)) (node (lf 3260681) (lf 1153049061109858372) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1161938600137375748) (lf 3522845) (lf 9076897090125446414440) (lf 1161938600137375748)) (node (lf 990895282651873428) (lf 9371810766343270563868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 698139315632504846) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 9076842994153359736840) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 3318163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 123158724870216) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 828752501791981604) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873069) (lf 7231799298206673846292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973577) (lf 98965710602256) (lf 1140973577) (lf 1140973577)) (node (lf 106114751783057) (lf 139654889193596) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271052548505616) (lf 1098979474550980664) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16443662515) (lf 7969876227838769135638) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044238889312262) (lf 98966247473176) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135802102669479) (lf 9372026971011221946454) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 5239505895649074839560) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 1153040263674527792) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483200005) (lf 3440941) (lf 2483200005) (lf 2483200005)) (node (lf 10625756967207180632080) (lf 1966192) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 4228309039) (lf 1098963530759962638) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 1153003977374351372) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3342703) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 140748495478820) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298226494919463764140) (lf 8781442893991406600212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724190736521) (lf 117657408552976) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 9298077842039919706156) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262711205956) (lf 1130538759554515012) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 138554908639412) (lf 9076870023447705403414) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13745439023113) (lf 8855211858086892765208) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 1130500272620437512) (lf 4362543159) (lf 4362543159)) (node (lf 794717) (lf 6789068426640514777096) (lf 794717) (lf 794717)) (node (lf 141304359002305) (lf 8781532985775163473976) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1543577607) (lf 1543577607)) (node (lf 1324114368627269638) (lf 109962840309806) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 141300197728441) (lf 1044920335634071572) (lf 141300197728441) (lf 141300197728441)) (node (lf 1958119) (lf 8560262104693537964044) (lf 1958119) (lf 1958119))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221927) (lf 138550143057966) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 1130537658029604902) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762366017710) (lf 1153040261795479572) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013723795) (lf 7527055287578597376016) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 8264961099116549947444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134423) (lf 1062977065811017832) (lf 14430134423) (lf 14430134423)) (node (lf 1112522164304265398) (lf 8781695104366632828964) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972893705) (lf 105563585773596) (lf 5972893705) (lf 5972893705)) (node (lf 499763) (lf 1130538755527983112) (lf 499763) (lf 499763)) (node (lf 1135030266232406172) (lf 6493992579054663139336) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3195139) (lf 9076897063737167347768) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852274697) (lf 3211601) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772016811) (lf 105565330604086) (lf 15772016811) (lf 15772016811)) (node (lf 1026932878649892996) (lf 1044920335768289302) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131957033566408) (lf 1153018271159943182) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9961448974183116652550) (lf 6420151563962208682000) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189365777) (lf 123158187999296) (lf 26941189365777) (lf 26941189365777)) (node (lf 1958111) (lf 1130534360165761072) (lf 1958111) (lf 1958111)) (node (lf 141303419363561) (lf 9076545764274534137878) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516071190675) (lf 7896125277042280857616) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 9372026953419035902006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729113) (lf 1108015261108060268) (lf 729113) (lf 729113)) (node (lf 1024123) (lf 7969822198936891752496) (lf 1024123) (lf 1024123))) (node (node (lf 7969822186296669536392) (lf 139648446742556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056383) (lf 1130511268005314572) (lf 2056383) (lf 2056383)) (node (lf 123709958095064) (lf 9002839845076273135624) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178765) (lf 9003083072441500418116) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 9076897092324469669996) (lf 1138823)) (node (lf 4362313753) (lf 9371909845535072895004) (lf 4362313753) (lf 4362313753)) (node (lf 12953559213) (lf 792718756098211854) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 9076861008551869251592) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 123158993305676) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286921) (lf 972867689868099620) (lf 5973286921) (lf 5973286921)) (node (lf 132507057823949) (lf 9002686729286012026900) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 139279) (lf 112159850332176) (lf 139279) (lf 139279)) (node (lf 132504104607917) (lf 7084360466799689891884) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 140754334187576) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1153029266813255702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879239) (lf 117657945423896) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015642742935) (lf 129752774959212) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 9002641686692668473352) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 9076843016143592292400) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 1315106070263537668) (lf 98967589650476) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575599) (lf 698140415546802196) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 7231871351402665394188) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61027123601455) (lf 105564659515436) (lf 61027123601455) (lf 61027123601455)) (node (lf 1679563) (lf 1130504672680280102) (lf 1679563) (lf 1679563)) (node (lf 13503584177088541573222) (lf 8560117993903508357140) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 792713258540826760) (lf 139647641436176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308920467) (lf 7084369475098456277038) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262711091220) (lf 1130531064315183192) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8523800631) (lf 6494001601647080685604) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 7084369463003828371480) (lf 3825410071) (lf 3825410071)) (node (lf 4362543129) (lf 972862740790706184) (lf 4362543129) (lf 4362543129)) (node (lf 761933) (lf 8707529810309797806088) (lf 761933) (lf 761933)) (node (lf 141304224686305) (lf 8781623057767711047736) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 131953073193006) (lf 127005875364007) (lf 127005875364007)) (node (lf 9445602264933595545776) (lf 1071941933398343700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892519) (lf 8707908114877520871436) (lf 1892519) (lf 1892519))) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971431) (lf 112162266251316) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 140754334040102) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946225) (lf 9076843000750429503508) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 7379508356586416799760) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 9298023803242437673012) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 1099005862830047336) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 7969822193439333613606) (lf 7986913369) (lf 7986913369))) (node (node (lf 101715094462613) (lf 123155772080156) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 698139315498287116) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 7969786148149640167432) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 8707836088069808390212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3391829) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416805) (lf 131953610063926) (lf 59926672416805) (lf 59926672416805)) (node (lf 1892553) (lf 1071941933532561430) (lf 1892553) (lf 1892553)) (node (lf 15906726059) (lf 9002839848374808018958) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 7895891089861657165840) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688721) (lf 112163608428616) (lf 62125695688721) (lf 62125695688721)) (node (lf 130856783528078) (lf 1130538758212337712) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057856689) (lf 8560081966206000955414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516071190661) (lf 9371864802941729341456) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 8855355995265201438784) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 140754334613612) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056435) (lf 9002839867066505691184) (lf 2056435) (lf 2056435))) (node (node (lf 237595) (lf 9371720694350722990108) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 1130531059214909452) (lf 1400987) (lf 1400987)) (node (lf 140752589652184) (lf 8707745983091911983112) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162383) (lf 9003056061838852423768) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1089541) (lf 3326245) (lf 1153056760509939822) (lf 1089541)) (node (lf 6510092317) (lf 1425454) (lf 6510092317) (lf 6510092317)) (node (lf 12685058205) (lf 972862741193359374) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 6493893502061884063756) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 131955757547606) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 1062939682415673380) (lf 15638012101) (lf 15638012101)) (node (lf 132507057627309) (lf 9002749779680795328532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140957193) (lf 139647641436176) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880044) (lf 7896026213243641315372) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309182611) (lf 1130531062973005892) (lf 16309182611) (lf 16309182611)) (node (lf 958517) (lf 1153040261929697302) (lf 958517) (lf 958517))) (node (node (lf 819738705199775878) (lf 139648178307096) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 1130481580922486792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 8559928836122088685576) (lf 1826971) (lf 1826971)) (node (lf 141304358887615) (lf 9076861030542101807152) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 98967590576260) (lf 117659287601196) (lf 98967590576260) (lf 98967590576260)) (node (lf 17114325167) (lf 1130494775867523092) (lf 17114325167) (lf 17114325167)) (node (lf 7986864231) (lf 9002803818478277361676) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720907) (lf 3408249) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 1130522264866586662) (lf 1663115) (lf 1663115)) (node (lf 16175194343) (lf 7969876226739257507860) (lf 16175194343) (lf 16175194343))) (node (node (lf 96766755192968) (lf 7379472327789397770256) (lf 96766755192968) (lf 96766755192968)) (node (lf 29140480991253) (lf 9371810776238875213870) (lf 29140480991253) (lf 29140480991253)) (node (lf 12617996333166656897046) (lf 1071975468972752984) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140204310421687) (lf 8560081973902582349860) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48932092846103) (lf 9298023787849274884120) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719513) (lf 1062934733338279944) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241755165) (lf 7231799291609604079624) (lf 6241755165) (lf 6241755165)) (node (lf 1157564759124345056) (lf 8707908139066776682552) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1122439) (lf 3522881) (lf 1122439) (lf 1122439)) (node (lf 126456052375686) (lf 105565196386356) (lf 126456052375686) (lf 126456052375686)) (node (lf 1153027620096901296) (lf 140754333892628) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13282160193960349040712) (lf 1153051256375050252) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010555477762724118670) (lf 109963377180726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990904631520952460) (lf 1130511270421233712) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194665) (lf 1153051256911921172) (lf 7584194665) (lf 7584194665))) (node (node (lf 29139004497941) (lf 9297969740255699828752) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 7896071254737473241142) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 140753058881640) (lf 6510288983) (lf 6510288983)) (node (lf 7986683961) (lf 8707745999584586399782) (lf 7986683961) (lf 7986683961))) (node (node (lf 119309428007063) (lf 94568469331996) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564861) (lf 1130493675819008012) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9002803816279254106120) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 90673421184014633310388236) (lf 112163071557696) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1892567) (lf 1107970730551590934) (lf 1892567) (lf 1892567)) (node (lf 1941613) (lf 8560262105793049591822) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 6641530507245635469328) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446929) (lf 117661435084876) (lf 62126769446929) (lf 62126769446929)) (node (lf 7584096333) (lf 1130511270958104632) (lf 7584096333) (lf 7584096333)) (node (lf 1085498367919587504) (lf 1153018271696814102) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 810733705035423890) (lf 9371954874934276915216) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424633159703) (lf 9371954901322555981888) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687640) (lf 140753461534830) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050675347516) (lf 8560172052492199690288) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269899) (lf 8264952078723155656732) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 1130534357749841932) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 8560262102494514708488) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 9076861052532334362712) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 9003074085033454960744) (lf 155653)) (node (lf 121506572181645) (lf 8265006121918684200988) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 140747891376140) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 8707908112678497615880) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577771) (lf 139650862661696) (lf 130304007577771) (lf 130304007577771)) (node (lf 5973286981) (lf 1130494776941264932) (lf 5973286981) (lf 5973286981)) (node (lf 110016382146554406048989228) (lf 9076897040647423164430) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140973581) (lf 1179664) (lf 1140973581) (lf 1140973581)) (node (lf 106114751783085) (lf 131955757547606) (lf 106114751783085) (lf 106114751783085)) (node (lf 7583899665) (lf 1130533261190987832) (lf 7583899665) (lf 7583899665)) (node (lf 111830139851395719213236274) (lf 9002839852772854530070) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832447000599) (lf 1245208) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 9371909871923351961676) (lf 105015777091735) (lf 105015777091735)) (node (lf 761939) (lf 140754334679156) (lf 761939) (lf 761939)) (node (lf 9445872513900345131228) (lf 8707836077074692112432) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1409392645) (lf 1409392645)) (node (lf 1297071878934036496) (lf 1671244) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 4362592311) (lf 1130533258372415502) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 7969669056758351577100) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 139653010145376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906181) (lf 1130537657895387172) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007368016167084) (lf 7969786154746709934100) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 139273) (lf 105562780467216) (lf 139273) (lf 139273)) (node (lf 1466419) (lf 8855337969871575646252) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 1098986071620747332) (lf 5973254165) (lf 5973254165)) (node (lf 1135041812513980596) (lf 9003074039953478221846) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870385950048390) (lf 109961363914776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 747682759421771784) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 5534689829625983565832) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 7969876246530466807864) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7231862348606289805445) (lf 3211577) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 98967723868206) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 882790749048438804) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908967) (lf 7969876222341210996748) (lf 1908967) (lf 1908967))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221931) (lf 109962840309806) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167947789) (lf 1071947981182058534) (lf 5167947789) (lf 5167947789)) (node (lf 17114718439) (lf 8560262109091584475156) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 9371720687753653223440) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 9371954891426951331886) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577667287) (lf 140751984590875) (lf 16577667287) (lf 16577667287)) (node (lf 1144050111280365782) (lf 8560262117887677497380) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 48929945329673) (lf 95667980976156) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565532897432) (lf 1098963530357309448) (lf 105565532897432) (lf 105565532897432)) (node (lf 16980353229) (lf 9002686722688942260232) (lf 16980353229) (lf 16980353229)) (node (lf 1157563658807279808) (lf 9003074058645175894072) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1237127) (lf 3293509) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 131953475846196) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 1130500273559961622) (lf 112713432342661) (lf 112713432342661)) (node (lf 1080992019110461640) (lf 7231916388498450808846) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 83572547584016) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 109964048269376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958091) (lf 1062946279485440048) (lf 1958091) (lf 1958091)) (node (lf 132507192107241) (lf 1153011674626949142) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3556941829) (lf 9298023783451228373008) (lf 3556941829) (lf 3556941829)) (node (lf 9002857885867424759972) (lf 8265105215404137693238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288921) (lf 1099008061853302892) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338862825560) (lf 9076861025044543668262) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 828746454143238280) (lf 112160655638556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 828747552983023628) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 8560117987306438590472) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293449) (lf 8781713136357328388164) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 1153055660595642472) (lf 1106053)) (node (lf 990895282651873420) (lf 7527172387765978988572) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107757) (lf 698140415144149006) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1153049057083326472) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803497552822404) (lf 3514795) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 131954818023496) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166948361) (lf 1130504672546062372) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639757) (lf 7969669061156398088212) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854089) (lf 100065222246416) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607919) (lf 7084333445201925619756) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890715664) (lf 1130537659237564472) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 16577880275) (lf 8560172038198548529174) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 9372026976508780085344) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 6493884492663606050824) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 8707908134668730171440) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 2064508) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1130537656418992142) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 6789140486433576091660) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 3375473) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060971) (lf 95669054717996) (lf 61026184060971) (lf 61026184060971)) (node (lf 1044953874296242312) (lf 140754334023716) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007367613317292) (lf 9002803822876323872788) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97316511015053) (lf 123154966773776) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308936883) (lf 9371864818334892130348) (lf 16308936883) (lf 16308936883)) (node (lf 12544200349672228290580) (lf 140750642962500) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2023543) (lf 1153052356557783062) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301653) (lf 7527055291976643887128) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 1130504670667014152) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 7231790284410349322248) (lf 6510321741) (lf 6510321741)) (node (lf 141304358904033) (lf 9002893914660080746552) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 2617319431) (lf 2617319431)) (node (lf 1324114369164140550) (lf 112161863598126) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 141300197728433) (lf 1130531059751780372) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040911015) (lf 8707836057283482812428) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458762415) (lf 100067638165556) (lf 131404458762415) (lf 131404458762415)) (node (lf 112713566560397) (lf 1107976778201088038) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 8707908119275567382548) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 8855220860888101011472) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 7379562419573154644020) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650839) (lf 1130533264412213352) (lf 16577650839) (lf 16577650839)) (node (lf 1144050110474928310) (lf 9076861023945032040484) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5973155865) (lf 109961632350236) (lf 5973155865) (lf 5973155865)) (node (lf 499755) (lf 140747891343368) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 7231871349203642138632) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 1153055657374416952) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053937981860438154) (lf 109963377180726) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 125357748953220) (lf 1130531059885998102) (lf 125357748953220) (lf 125357748953220)) (node (lf 7449976939) (lf 7231952417295469838350) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997189231337482) (lf 6641512492847125954576) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 62125695688749) (lf 131954281152576) (lf 62125695688749) (lf 62125695688749)) (node (lf 1826959) (lf 1098975076504469552) (lf 1826959) (lf 1826959)) (node (lf 132507192074417) (lf 1153012774138593302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516339626131) (lf 8265060158517142978576) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 9372080996614564446262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 1108015258960576620) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 8560118009296671146032) (lf 1040507) (lf 1040507))) (node (node (lf 972878684850667656) (lf 7379472334386467536924) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 972862741059141644) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942040) (lf 1153022668803866632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195149) (lf 9076897070334237114436) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1153055660864077932) (lf 1204359)) (node (lf 6509797401) (lf 9298239962830412316700) (lf 6509797401) (lf 6509797401)) (node (lf 12953559197) (lf 1130504671069667342) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 1153051256106614792) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 131955086458956) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028745) (lf 1130522264732368932) (lf 7047028745) (lf 7047028745)) (node (lf 132507057823917) (lf 9076473705580984451092) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288473615) (lf 123154966773776) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 7527082324569524437036) (lf 132503030833297) (lf 132503030833297)) (node (lf 712787) (lf 972885282054144068) (lf 712787) (lf 712787)) (node (lf 2007157) (lf 8560262110191096102934) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 123155503644696) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 698134917183275016) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 6493893499862860808200) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 1153049059767681072) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 100067101294636) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 738675560972320788) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 6789194529629104635916) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 109962706092076) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 882796796832153638) (lf 15772262603) (lf 15772262603)) (node (lf 13503521126143666995246) (lf 8707691946493453205524) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724123619464) (lf 6420241635954756255760) (lf 79724123619464) (lf 79724123619464)) (node (lf 1089971177462849682) (lf 7527091332868290822190) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761367) (lf 1062968266563715099) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 6789194542823244169252) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893719) (lf 9371765728147973521432) (lf 5972893719) (lf 5972893719)) (node (lf 11511056563710617616408) (lf 1130522262853320712) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1024093) (lf 9002677715489687502856) (lf 1024093) (lf 1024093)) (node (lf 141304224686273) (lf 9002983986652628320312) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (node (lf 100067236438150) (lf 138550143057966) (lf 100067236438150) (lf 100067236438150)) (node (lf 1153027620231151800) (lf 1098963531162615828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 9003056020057410568204) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3359103) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 131953475846196) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 828759098861748272) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211049) (lf 1153049057888632852) (lf 7584211049) (lf 7584211049))) (node (node (lf 29139004465171) (lf 7527082309176361648144) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573461) (lf 9298077846437966217268) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401673) (lf 1130537662458789992) (lf 5973401673) (lf 5973401673)) (node (lf 7986913337) (lf 9002839861568947552294) (lf 7986913337) (lf 7986913337))) (node (node (lf 119307280507029) (lf 131951865233436) (lf 119307280507029) (lf 119307280507029)) (node (lf 417835) (lf 1130484879725854732) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 8560081958509419560968) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 9002983993249698086980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205143287027277830) (lf 3424597) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926672416781) (lf 138550679928886) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646727) (lf 1130534358420930582) (lf 1646727) (lf 1646727)) (node (lf 16040943787) (lf 7969876223440722624526) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387271) (lf 85771570872336) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416605713) (lf 123158724870216) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510190665) (lf 140749300785200) (lf 6510190665) (lf 6510190665)) (node (lf 141303419347121) (lf 8707655918795945803798) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516339626117) (lf 8265105194513416765456) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 9298077853035035983936) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441666201) (lf 1099009161364930670) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056427) (lf 9076626843361478115376) (lf 2056427) (lf 2056427))) (node (node (lf 221203) (lf 6715398554930970476572) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 1062934733606715404) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 9002893888271801679880) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 9076843038133824847960) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 872488965) (lf 3162407) (lf 1153056760912593012) (lf 872488965)) (node (lf 4362280977) (lf 1474612) (lf 4362280977) (lf 4362280977)) (node (lf 16980091061) (lf 1130522263255973902) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 6789041407241773760524) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 138552827412566) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490495625) (lf 1130533259848810532) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590605) (lf 7231871355800711905300) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288473613) (lf 94567664025616) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 9371765739143089799212) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 133055269986450) (lf 1062957274601717828) (lf 133055269986450) (lf 133055269986450)) (node (lf 8389566517) (lf 8707908120375079010326) (lf 8389566517) (lf 8389566517))) (node (node (lf 963853893275631750) (lf 94568200896536) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 698139315229851656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 8707502788712033533960) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 1153051258790969392) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 125356406571173) (lf 123156845821996) (lf 125356406571173) (lf 125356406571173)) (node (lf 1144019871287656622) (lf 792718756500865044) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7449927719) (lf 7231952416195958210572) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3424633) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 131952938975276) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 1044926383417786406) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 8560172037099036901396) (lf 17114734831) (lf 17114734831))) (node (node (lf 96766755176584) (lf 7527046280379342618640) (lf 96766755176584) (lf 96766755176584)) (node (lf 33538930286629) (lf 7527172397661583638574) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1130534362850115672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 9002803831672416895012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1677893641) (lf 8855337958876459368472) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 1130533257969762312) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369885) (lf 7969669054559328321544) (lf 8389369885) (lf 8389369885)) (node (lf 1157564759124345024) (lf 8781695115361749106744) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652230) (lf 109963242962996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1613893) (lf 738675561106538518) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 9076897039547911536652) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 112162400469046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062962225558880396) (lf 972874286937866288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722695729) (lf 9076897043945958047764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946361877) (lf 7379517363785671557136) (lf 1946361877) (lf 1946361877)) (node (lf 134702591025317) (lf 9371810780636921724982) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 140754334580840) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852597337) (lf 9002893904764476096550) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094446217) (lf 98966515908636) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 747682759690207244) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 9076590792574226530312) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 8781695121958818873412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370119) (lf 3408215) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238059478307651596) (lf 117660629778496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761415) (lf 1130538756467507222) (lf 1761415) (lf 1761415)) (node (lf 68727060930637) (lf 9002983963562884136974) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 7084252365015470014480) (lf 11745222791) (lf 11745222791)) (node (lf 11215908654132681342992) (lf 123158993305676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510190609) (lf 972878684984377400) (lf 6510190609) (lf 6510190609)) (node (lf 1153054011731837104) (lf 7231952421693516349462) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 810731505810817156) (lf 9298239956233342550032) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 9298239982621621616704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311374549144) (lf 1108019659154571380) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675216444) (lf 8707746005082144538672) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1286173) (lf 7896026204447548293148) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 1098963530625744908) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 8707836055084459556872) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 9076897081329353392216) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 9076861061328427384936) (lf 90119)) (node (lf 846763051944411276) (lf 8855301932278463594524) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 140746884603916) (lf 4094074909) (lf 4094074909)) (node (lf 133056612319460) (lf 8781695088973470040072) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 684626317392527492) (lf 3440987) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 112163608428616) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 792723704772952100) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091627) (lf 6493929535256949604372) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175854093) (lf 94567664025616) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524526737) (lf 138553498501216) (lf 97318524526737) (lf 97318524526737)) (node (lf 7584096273) (lf 1071957876786708536) (lf 7584096273) (lf 7584096273)) (node (lf 16577896691) (lf 9076626829067826954262) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256632912558071889926) (lf 94568200896536) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505339063) (lf 9371954907919625748556) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 140753998405750) (lf 761883) (lf 761883)) (node (lf 9445872513900345131196) (lf 9002983982254581809200) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 2483134469) (lf 2483134469)) (node (lf 1297089471120080912) (lf 1753174) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 4362592303) (lf 1071941932995690510) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 8707538819708075819020) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 3162479) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 138554572243056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 1107975678689460260) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855504637150434525356) (lf 8560081965106489327636) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473609) (lf 109960827043856) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 7896125292435443646508) (lf 3691421747) (lf 3691421747)) (node (lf 7852466197) (lf 1130537660042870852) (lf 7852466197) (lf 7852466197)) (node (lf 138554908754100) (lf 9076861016248450646038) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 1130494775062216712) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 6051198663690790535176) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002353) (lf 8560172056890246201400) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1105927) (lf 3277113) (lf 1105927) (lf 1105927)) (node (lf 1324087980348203014) (lf 100067235512366) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 141300197744825) (lf 972862741596012564) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257831) (lf 8707745985290935238668) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155303) (lf 112161863598126) (lf 105015240155303) (lf 105015240155303)) (node (lf 7315496973) (lf 1130534359494672422) (lf 7315496973) (lf 7315496973)) (node (lf 16040911023) (lf 8707836061681529323540) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 6715398548333900709904) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 7084369478396991160372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384919) (lf 140751985139800) (lf 14564384919) (lf 14564384919)) (node (lf 1144050111280365750) (lf 8707836070477622345764) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 48932092846101) (lf 98966515908636) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532881048) (lf 1130537656016338952) (lf 105565532881048) (lf 105565532881048)) (node (lf 14832738461) (lf 9076473698983914684424) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 9076861034940148318264) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3342661) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 138550545711156) (lf 15772000427) (lf 15772000427)) (node (lf 125358017413317) (lf 882790749182656534) (lf 125358017413317) (lf 125358017413317)) (node (lf 128108541542600) (lf 7969786151448175050766) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961448974183116652550) (lf 83572547584016) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 112163071557696) (lf 1450033) (lf 1450033)) (node (lf 1663119) (lf 1130533260654116912) (lf 1663119) (lf 1663119)) (node (lf 141303419363565) (lf 7231871356900223533078) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83417800140907063963435012) (lf 7527172381168909221904) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 8855401025763917086774) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 729161) (lf 1130537662727225452) (lf 729161) (lf 729161)) (node (lf 1693418338862694456) (lf 9076897053841562697766) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 972861642219094152) (lf 117658213859356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 1130504670935449612) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 8707691939896383438856) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326217) (lf 9003074065242245660740) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 1153056760107286632) (lf 1138821)) (node (lf 8117414155484147122316) (lf 9371846795140289593372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 738675560569667598) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609030) (lf 3162467) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390243469) (lf 138551887888456) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 882795697320525860) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 8559964871516177481748) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973577) (lf 105562780467216) (lf 1140973577) (lf 1140973577)) (node (lf 132503030849681) (lf 7379481350381815316524) (lf 132503030849681) (lf 132503030849681)) (node (lf 1513271053890682896) (lf 1130538758749208632) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16577880243) (lf 8707745990788493377558) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 9372081019704308629600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 6789032397843495747592) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 8781695110963702595632) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 4630814725) (lf 4630814725)) (node (lf 1315079681447600132) (lf 2080894) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8523341871) (lf 1107970730014720014) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 7969732107153134878732) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 3408241) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 98967589650476) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 792724804284579878) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7231952420594004721684) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 131951059927056) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282388627) (lf 9371909854331165917228) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711205908) (lf 140754334285892) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7986896951) (lf 9076897045045469675542) (lf 7986896951) (lf 7986896951))) (node (node (lf 48929945346069) (lf 6715425574329711493144) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543157) (lf 882790748243132424) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 7969660047360073564168) (lf 8389402717) (lf 8389402717)) (node (lf 141304358904001) (lf 8560262128882793775160) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 1543626759) (lf 1543626759)) (node (lf 10847144912193109417990) (lf 117659421818926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197695665) (lf 1062934734143586324) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023655) (lf 9002983962463372509196) (lf 2023655) (lf 2023655))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 105565196386356) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 1130538757541249062) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 8781695095570539806740) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 9371729694952907980816) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740181) (lf 7527136372163099492404) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 1071984265065775208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372058511608756486326) (lf 7969786164642314584102) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 48932092846089) (lf 112160655638556) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 140754333794312) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 8560036922513145774088) (lf 8523620447) (lf 8523620447)) (node (lf 3227907) (lf 1153056756886061112) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760533807327459983364) (lf 3342673) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 125358017388676) (lf 1062934734277804054) (lf 125358017388676) (lf 125358017388676)) (node (lf 109412288176133265261412394) (lf 7969822180245194080270) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1215997189231337478) (lf 7084234350616960499728) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 35737416622097) (lf 138551351017536) (lf 35737416622097) (lf 35737416622097)) (node (lf 1958031) (lf 1130537658700693552) (lf 1958031) (lf 1958031)) (node (lf 141303419363505) (lf 6789194535126662774806) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86321931657349) (lf 8855355968876922372112) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 9298059838636526469184) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 1130538762238869612) (lf 6510288921) (lf 6510288921)) (node (lf 2072827) (lf 8707691961886615994416) (lf 2072827) (lf 2072827))) (node (node (lf 972878684850651272) (lf 7527046286976412385308) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466523) (lf 1130522263121756172) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 7969876220142187741192) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244301) (lf 1153055658179723332) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 1153056760375722092) (lf 1204363)) (node (lf 4362313745) (lf 9372080982320913285148) (lf 4362313745) (lf 4362313745)) (node (lf 16980123837) (lf 882790748645785614) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 9076897037348888281096) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 103915460010125) (lf 138552156323916) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 1044925283906158628) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091597) (lf 1153003977911222292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1140957193) (lf 131951059927056) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 9297969755648862617644) (lf 132504104607889) (lf 132504104607889)) (node (lf 16309215443) (lf 1130522266879852612) (lf 16309215443) (lf 16309215443)) (node (lf 1024117) (lf 8707836062781040951318) (lf 1024117) (lf 1024117))) (node (node (lf 118209782145171) (lf 131951596797976) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 1130480481410842632) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 6789041405042750504968) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 8781713125362212110384) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 105564659515436) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 1130493676355878932) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 7231916387398939181068) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 25841409253391) (lf 112161729380396) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 1130511269750145062) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735787) (lf 9002839851673342902292) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 792713258540826760) (lf 6641602564839673528336) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482805) (lf 9371765740242601426990) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 1062968269717995608) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 7231916400593078714404) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 7896071238244798824472) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 1044920334828765192) (lf 106115288719541) (lf 106115288719541)) (node (lf 761885) (lf 1153002877594271752) (lf 761885) (lf 761885)) (node (lf 141304224555201) (lf 9076770962947600744504) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10134560903) (lf 10134560903)) (node (lf 126456052433063) (lf 139649654702126) (lf 126456052433063) (lf 126456052433063)) (node (lf 1153027620231151792) (lf 1130537656821645332) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274569) (lf 9076842996352382992396) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 138550545711156) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 1130504673351368752) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856913457) (lf 9003074038853966594068) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946329107) (lf 8264952072126085890064) (lf 1946329107) (lf 1946329107)) (node (lf 103916265447589) (lf 9371864822732938641460) (lf 103916265447589) (lf 103916265447589)) (node (lf 729175) (lf 1108013062084804712) (lf 729175) (lf 729175)) (node (lf 7986815065) (lf 7969876236634862157862) (lf 7986815065) (lf 7986815065))) (node (node (lf 101715094462601) (lf 138548935098396) (lf 101715094462601) (lf 101715094462601)) (node (lf 352283) (lf 698140415009931276) (lf 352283) (lf 352283)) (node (lf 17114603743) (lf 8707655911099364409352) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 9076770969544670511172) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277828) (lf 3490133) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403915789) (lf 139650191573046) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909065) (lf 1098963531296833558) (lf 15503909065) (lf 15503909065)) (node (lf 15772246187) (lf 8707745986390446866446) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 85771570872336) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446957) (lf 131954818023496) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583932489) (lf 140754334122032) (lf 7583932489) (lf 7583932489)) (node (lf 141303419314353) (lf 8781442895090918227990) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6641530511650192507012) (lf 8855401004873196158992) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 9371909865326282195008) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622395033) (lf 1108016360619688046) (lf 123709622395033) (lf 123709622395033)) (node (lf 2072701) (lf 1153022671488221232) (lf 2072701) (lf 2072701))) (node (node (lf 1286299) (lf 7084360458003596869660) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 1130533258238197772) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 9076680864566774104072) (lf 876645) (lf 876645)) (node (lf 3260687) (lf 1153049062452035672) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 6509764625) (lf 1490998) (lf 6509764625) (lf 6509764625)) (node (lf 12684992669) (lf 1044920335231418382) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 1152999579327774732) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 139652339056726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638143177) (lf 1071946881670430756) (lf 15638143177) (lf 15638143177)) (node (lf 139104127590573) (lf 8560036929110215540756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 139277) (lf 95667175669776) (lf 139277) (lf 139277)) (node (lf 8855301943827497320592) (lf 8855301941074556616748) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973368901) (lf 1130533261996294212) (lf 5973368901) (lf 5973368901)) (node (lf 139104664576181) (lf 8781695096670051434518) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386017198226) (lf 98966247473176) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076626847213796245654) (lf 698140414741495816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 9002650693891923230728) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 9003083061446384140336) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3506485) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642884) (lf 131952938975276) (lf 125355869642884) (lf 125355869642884)) (node (lf 1581121) (lf 1130500273425743892) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 8560117989505461846028) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 138550008840236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996997) (lf 1130531060959739942) (lf 5167996997) (lf 5167996997)) (node (lf 140203907735727) (lf 8707745989688981749780) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 8264916043329066860560) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 8855337970971087274030) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384979) (lf 1130537661385048152) (lf 14564384979) (lf 14564384979)) (node (lf 140204310323383) (lf 9076590807967389319204) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3825410069) (lf 8855446045267516456984) (lf 3825410069) (lf 3825410069)) (node (lf 105565532897460) (lf 1071941932593037320) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305037) (lf 8559964864919107715080) (lf 15101305037) (lf 15101305037)) (node (lf 1157564759124213952) (lf 9003056044246666379320) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 112162266251316) (lf 3154485291) (lf 3154485291)) (node (lf 5167980613) (lf 1130493676490096662) (lf 5167980613) (lf 5167980613)) (node (lf 132506789388489) (lf 1153055654421626892) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781442908838841073806) (lf 117659958689846) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097464460) (lf 1130522265537675312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194609) (lf 1153055654958497812) (lf 7584194609) (lf 7584194609))) (node (node (lf 3556974613) (lf 8264961079325340647440) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025301) (lf 7896125297933001785398) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401673) (lf 1071986464089030764) (lf 5973401673) (lf 5973401673)) (node (lf 7852597305) (lf 8560262118987189125158) (lf 7852597305) (lf 7852597305))) (node (node (lf 119307280490633) (lf 100066027552796) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 1130494775330652172) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1153018270757289992) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 9003056050843736145988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 90673421238059478307602444) (lf 123158187999296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1892487) (lf 140747891458070) (lf 1892487) (lf 1892487)) (node (lf 68727060930605) (lf 1153040261392826382) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783705509597364358) (lf 7526974222785304559632) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914795126800) (lf 131955086458956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7583932433) (lf 1130522266074546232) (lf 7583932433) (lf 7583932433)) (node (lf 1153054011731804336) (lf 7969822184643240591382) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 810733704834072708) (lf 85772107743256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 9372081002112122585152) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008925627905540248) (lf 1130538762775740532) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050138345532) (lf 8781532981377116962864) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1946329101) (lf 9371765730346996776988) (lf 1946329101) (lf 1946329101)) (node (lf 4362575917) (lf 1107970729880502284) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 9002983960264349253640) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 1153055659521900632) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p37714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c04651818c9e0e8602d8480873f0e7c1f283a0a2ff00c40959154a2fb187c333517b855e45e612580e7104245de45b87f4a2eb180c8b9c547090145c6008800d033545be006819ca2db092c890807286db18e4029824c86d30db41ee8368a2d7019c83e508f8baa17ba58bc5dd0d7a1e7a395c43b211d068e0d18b53081a2c4a0d1c40307fa0ffc58b419f834600540cf4727807608ea0bbc14502ed1ab639585ff0e4d1aa635685fd0d5145a62e087b30bdd459e3b585b9015a433c341827d1167233c416c8b3105945963178242a2c719c43655161813603628afc7070c561c9273ec437073139be73e8e6e9d0305140ce4e738bf639c62fe86ca9cdf39bc738875d1ce539f674087630ebe39f2740ce7b0ec23a02817c2bf0eda40ba44ec853113945768ae8e4f0ebe392a8aec7630ec239528adc02704ee08c28acc14502f9455e04d80fea2ab026c06e51538ee21dbc3df474d8e0e1ca23a4c7490c061d328a8c627229f1354237514d932e087c550514b8b7e435a8a4c9d50422265a865c433219545062df846e8be726e48a045f18be6162c2f851478b86435a428c8e107b2217442849b58e6e1cc44da51458c921e5c3a351438c5611ba8a0c9950422274a89fd13f2282088c4c75141932a44fe10f821d14fd08360fb820c9307260c111821f0432260289ed13d043a085c4bf513d931e08444e5513b8136036a89cc1fb03ee036a7c9c113023e04a470d4f759eea3e4a89bc265003144d61ba824ca26710cc228513181ee04ea7fecffd0ebe1d747db4ffd9f961d8c7fe512f86520fe2896c36b078d366e0898d9aa1870764861512b8eaa1d4c7d75129808205e2893c64d0c0d44960d8837b00da448e1269121a0621f722a0c14d0a82147288fc05904b14476046808f00aa04e288dc71b0e2e256a88cc071102b205488bc8c50fbd20de45b8836a22b196c1259113a0622252888c8c31065443e46187dc91ab235446b8870a21b33bc3a88cf2a217098c16d51099a1a0cfc62b510782c61c5c62b51058a56440e4668875917e21d2880c4a721ff00dc23650fd8c0e1dcc38685a6a1f70dcc49150f981ee006287bc1ff017143d63208662a1e71c2c39150f1884e110a45ec8cd0ece1f563ea88bca1df16bc3bc50ed8af611c42c050eb8b26169426d47d38fa6219a874c37515b51dee3b5877aa1cf07fc47b4e89837a06c40e48e888ef31dac3bc50e5a1c62e7c0d48b9ca1c706f40d88c32a1c31dac204877aa1bf190433050dd8e4643563b990d4a1b7183c2438460a1b31fbc40b50d78baa17aa86ac7090b4d434e19f8611005608ca868c263014203fa071c14502f1037e06f800f01c5433e20686830efd1e2e3b884350bae1ec43d08649082e17043c590cd8ce20602864c5d72191432e131830505c143263b887b1218f10d43d149b9843e08644bf4983a18e260c10b89b8a18f084410e8a04a18b17143c541818ede1e243c587070c4a181a0bdc17b00220602002c009000a1314059445b806a18b422cc35d0481024622d83db08b1023e048800d011d430e02b808e8f9b010423447cb80161f343e550c1860a416a85ac54d21693e4e7c18f6d0eb63e4a7bacf751ed61d647c44f758ec61d5c7ba50bf88761e9285ec62108cd42ee30882308fff0e2412d47d19032059c3e887fea173151424047fb8f9a1fea85bc64704b142d61cb909ea167187c33150b18c9e1c1c1c6874aa15f0cc41fc50ad86520e6a855c017033942a60a281a08f4b1dc43d248479152211a853c0430031429631384d108dd229e46188a6984f30a461385a6a14718bc021846a8ff71fec0b3486591162192850c8c51029427e383874aa13b051c1fc481b8fa6206a051c1fb01450b1e16382c107f1426e2df90998966136a84bc017034942560a5819aa12705140cd48098b862022848c26305c141ce0fb9072a11f1dc42ee86c90f454236329825ca117105422b47ef916e1fba844c41708ad41c60fb90708ffb22a43fe48a3916e228a843c7070e4521062df84da8fb71f6c42050858b82420e20e90818ede1e2a83fc8c510c141f6329825aa0f70004309868520f3118483bc8a3116e218a43dc8d710f520a64658828a0eb21ec46b88c691032234440487f8faa21fa833c1f720cd41ce2e39071882a0832837c86511162062836c41320a940862e39020a0d720f445f8806a0cf1724833506990c2231444b506788460832832c71908121df2831c6710d49418641e88bf1199417e13182dc8cd717ec3a346698cd217ec33548b18fb223423ebc7d7116141262059048a0bb40a4463505b88261142828c40720a141661de9024a0af0fb4172505584c60a92829c76f08421a843c650378ed640da828c76b0b7a1c643be480591962012827d041088520ee465883aa09b155c28a852ea09719fc13e50498b7a19fc3bf504786524116131841907f1410e3b583af0e32110c3bd90419192215a81fc51d0b4d40f620d903b82e2082a81cc20d0412106c0be50378b7a1df281ac62b08d940ce409903191862072447c8e10886216e3ed885a8f931f2444785f8a05f1e4c46e8831916620c2816c43b08661ef2815c1450031232646588c8a053235c46a502787ba0e6a812c41108a1408e46a88d710a940860fb80d71013107c10647d98fb22022105c1f70415407e33c83f30b4d) (ReplayFast.packedGroup 6 0x11aa958c1b313094abe2cb85ee8feb04543fa52ad80b20232955c05b01194aa620a820aa54f13cc259809f01b54a961958150a54700c404552a18dd6198294fc05901154a7632191e8a537193412d801925330cbc0a8527da4fa49b294bc5f508c103a60a080e9252b45dc00552938b2e17aa948c05922494a3e262802924da1424946c86d10c52b6e1b98adaa517189c9255271806e016c93852898dee19a2943c05b20914a1601b91aca507131423052818c3a49fe3728664a4fb1f1c42f527b8022067293cd06924e9444e88992748aff17542bf522b80a248aa93bc639049549d6307865aa4e7192c2405271890217ec236526f83ae02323fac0510fe93d2e37086d91e9549b626290daa4cb12ec00c5249a3aa19a291dcaf52332278a90dc30f0cc9484605d8018a3ab1ee404851998b8608228c8c6eb0cd1459e3668668a257435c2ea8802a24b0b2c867c64d04b1419630e8660a097194c24050498c8a120281cc04b2249407e0fb903891af18e492448cb8c16486a462c6492475230e2069166917f1dd480f48b7881a412a45ac03124c9227e0f091989127012491548918c824842446c6d323a92226026919e910f04b48c848858ea244aa441c76b219d1e2e3c590c88f031dac3c0420183e608023cac76d0f291e463b6879090ef1dac824485d8ed641923bec76b0ef91dfe3b5877e8f271db43c9409990ba0262405c85d1015212e446884a90a7223443b47f190a61fc23f3c8530fcd050e45f8142907b22fc41e47f991961fe23e7c8cb0f9d1c1646b87048cdf235c337484d91ae2132436c8b710d9204645b88108fdb23143f647c791861f1a382c8b50e0919be44f866e8bf3224c2fc484f912217e22c4c8870b1121364418588909722242c447f9910a16221ecc84d07b11fa642783d88f9f212c1ec41438ff2050a04cc7e90131002e3e7800a8f8f1f1c005518b8f0618948c5526b8c0a1a928bac06522e9456e30a915a962f1dc458b50c58ede4312860c4332181431e3b890c68fff018c3ff480983ee20220a8c1f902a11c4e3b987128f3f1dc43cf47a18ee21e823d1c7710f45081e0fb8206841307dc104420f83ee083a33cc7750cf11e263b787888f0f1dbc3c347858ede1e123c6c76f0f1940de2079036a43f177490f52138c9e484a8d2c0632349474602f91d0a11b019c84650538b8a414a934c3ed07ce0e6a933c197003149960988086a4c7076491f50b18bee1ad2454c54d21610aa602c82c904b10a8e15183df0551200e2c784f28fef1b0437d418b8316200c45487f701d11fd615787f504954986097919ca4bf0444482525d812a03aa92dc01701b1496607c8138a4af12842a291808fa71fc43e98460a4ab19c435151cd8c4e4732823c437208d494e19b817ca4a30164887482590a62092927c44f078d0dfe1bf83f8a49b07fc059524b8966137a91ac6492469492615886d72229491e01b84a7230549161c480632125490e1c583c4a483096c12c837f058d48fe2a3857c90e7232c439509f8ca20e2c84f523d8292169a91dd1930e8948e615d824aa46f18e48ed52358f2e1d128f9c10300e146ce31291b2835f012c91991f3035d48ce00f81c500e548c607d8018a45f076c2be522d871245aa915c639233d48a60328e80a44f183c31a86d70cb5470638391b98c564702887c65123711fce88787f2a44b0a2c1fc52238ce21e0c351489d8fce227432d5221913a1f9a90fc6c9217d48760f0857ca4371b7432d49bd937a16043d986ac835f05040d78188a40b07749025219a24201b28b9c06522e5485e269846aa42b13b42d3521380ca15342404009801203aa908c6ed0cc91fd641088b70fea03ba450c8c51141483e25985a6a41b03ac905c8c30fe5475613a861309924752904c81d05fd481e0ef920580660232901c24b11571ad441288531155468631091a0a40300f423651ff8f5a47f62eb85eea3f709d426480b4a3f300240c351f781f2023a424c8d710920f628fac1a70af947ce40188a90fc547c632291caa3df043415780752242091a8f6c4350f5e115a8f5c6010cc547a63838744a3cf187433886e50d4d47960ef91e3806602228f0c1d10119477e30f86430cc544461258301103b444440e51dd8c8e12a48d84801918620028edc3730499473601e91cca3b30d7c1e3435986b20d3c1fc51d7896613ca8eac66d0d090e1e1af817a87030e041c3919aa3a700e481551738c8a127c8b951d1859242da8e7c61d007a126c8e6c4d508d5472e31091baa173190c24f90b8a393028413651c78b82435a1cac391072a0fe28e2c1cb00e9470e322849b236147061af8728a37f005c07051bd8c3a198a89ac63f226901de33886a680eb01d40008076a377126c33051b98716096a854c1d3215146de3788662a36b462435151b38e0e1e0c39151b18c42199a8d7c49b235b188423651ab81f204ea88bc4ef0275218688b8860a353080c0bf51a1808246828d3c6f70cc5469632387fea34718848d0c4a508d9448e0db8373224601d28cfc2af049546760f1808ea3370a4c14183f8a3330d7c0be51978e921d2c32490c8a32b165c26c51458c921e5c8a291938c0a1b2a8c8c293231f080c8b0518d8562092a8c5c6a52313181439150ff893a43fa8c3c7070c56181a8c2c62b2201222e0d880728fcb222c3f2518383b2)) (q (ReplayFast.packedGroup 6 0x1fc76c8e59054609c40e0899ca62b07440eb8fc7067e3b6293ecffb24fa00dc01993191fd149f693e8ffb262a3a0c02b80251f364cbc7b29325090612742518fe9200e18e437092791cb2026c292902b1db14cbe94f922d1f8e128c9825315a4fa3fec07293250946401c98a8f65245a494a888c051055e18e4888532580ae022a14bc29704754c5602d8483262949f693e923ba4763a0a93ed27d1cb200c402a808b264a3d94961c48300aa12742518fe92586401a992c05524fa396401880870116026c7fd849d0ca645ac00c8fe904b210dc197839d03ba4c62950c641254149f67fd923b1d0649f402a80a5004a3e6c0458037006a3fa47a682a304e2121408e893aa4fb0294992849d1fd2137493e5325804a04747cd531f8c8e188c12d82590482411c11f523b804a497c7cd4a8b882611444dfc3e70549002e3f7800a804b4c7c01247f1a5be3c9a015c62f047d00960158f6500b226fc76c80251cb200c4098808b093a1284154cfe901d314947fd402585523a0c084802b1eca26fc76c8025012a01643f885e31ff6128482585471e4e013c07447f1937e3b640ff82a91d06042401280950fe212f42628fe9006e1274234402ba63e00ac08081311cb24c947fd89bf1db207fc2f18a8b24754c7601b8468a6070a3c11f402b8056401c9928ffb137e3b6402d931c80574c947fd802b24a5439e72c8ed9040e0414873402b85523a0c4df8ed9263e4c940158f4d26063fea015c6391ff601440158611265e434c85d8fc704de4cc444a903104960aac15d831d20224cce3779016a663196c366932d06454cbe31c8813214240c444b824b0cb60aac366876306423f1c996c44f202d4c962509324a65708cc7a6532984de0a3c85d8f4ca64f00d411d532594464c7e24182a9263e3fec2488485200e3fa402d90490c424ad444893238bb2475a98fc483263e401c990d289202d4c7e24184871fd2016c01b9185011a404c0f1875f1f8d26fe01989bf1ff6077c02d930f89420232968d1a11fd14a3e02c8086937f00cc4df8f2703a2015c0438101026239642f1808d1517120c24e84a31fd24a3c80349bf806626fc8038a8b2597016c9684a8b8bc6060c2a8813100b6128c82485d90a9e16342ce90d709be2a2c95a84851fd126fe2f181b50aa2124496582a900b64c3c7b292910ca6404412c86d5061e26fc2388a8c937f016c8258085225626fa987c05b261e4c5624e8004a61f09140c19205261e3f1a965c4910bc60aa474181130aa200cc02d82a9011612740028f6525224b2a8cec0870fa3003c07f42a9825e015498a82a91fd200dc253808a85534c5409782a9003600d401980311e9a3b6472c861b0942023c8ce81a703b23f1c793833f03fe05043e88232a63b4c7498b42a9825e0154045848305514c7601b84a901154c567fd812f00aa4c547f48037263712740455315a62a4c662928ed8a62f14947f45315825e0154019808b010e120c0ee82a91f8e3fa425493058ec6401a154c12f00aa0aa480392d18946022a56fc3a5073e0dcc56f42a9a5a218cc31c82a91ec94b4698292d0a627015404353118ec63fea987c39f15b54c363af9012a60b00c4097805501164c1424e8fe8a6170b2407f5305a6163d3402a8031025e022c241930525864c1c7b2863305514c2e02a8031025e022c241809b051e037411f85fb08c60aa47f492c31ec94c260b8841b0b8e082a983c02f0c22196c44b907f2142118411884bd04de45fa982c6e11f36015498252c38c724b0c968812b0116021c98392750dc24c147cd5307912a40c42508ffb0a4a3b640ee81d11f8e4afc793530582561b5480882cf22ad4b4622e8e5909ba131493c86e11f3604bc08f8928a58700d401980311e9a3b6472c926d24f2219c36a86e11036404480b8f9b21a60b3c09792c31f8d00167f48e83000a02040188e5909ba042493ec4c5125100167f48ffb1d0622d47cd800524a71d8c7e35113805e494c11940059d064b4400248b58c72444a002cfe91ff622d40438e5909ba04042f1927d098a49b44d38afd10c617c43f7844f000a084c573530388b64c063ae90129087120c24c8fe90daa49d21bec483092a4124803433b8fbe1f748509031046608c4125824d080a0cec12f842b0f9e210c1be44e3809a48ca26ec4dd0b1e138a97fc65301f2096297ec69b0df54bee16c864d04b94be616c90cea4f349e493652f78e9e146c3878150830f05040d68186a5eb0cdc0bd52f387761142978c6e1125d19ce145867325c14bbe1948362a5db194412c52eb84d6181a077c5950b3a13ca076c0ef000e03b2974c15100314b9e15a86b4a5cb180435152e38cea4b8604e826ca5bf013c07752dda4da131496652db8ec63cd23e9c613012a00a413a87d301694b66320861d0dca198a96bc61d21e94b5630f90f4a5a7130c86d52d1810a044c48252cfa1b64b36946850aa59744ac48a52c98dda43d2963c02d02260254262924c90df015c43752c588720fe2961c44f0dde0c8293ec05124f94b06269846ea57f014c91b52bb90c621b42f18508a4f7025493680292576217a437d27b010d1fc628480b30fe221ba95ec1b513094aee3e3813f033923ce2b7855b11e5444e91586e122254ae62df84d8a4fb0254014927ca4db00a493652b787b60e8a94ad29501d54ad601b92b38c42) (q (ReplayFast.packedGroup 6 0x1ca32bc0051c2601340248f6523a23a0a14bcf650c7a092a149c1cb1ff503ae0028e13052603ac7b2864723a23a0c087923b052e3fec03390b7108a404c2918fe90c42126c32b4845908a42ca32bd21b124d0a5e24f932081d73f1c80880051c26013431e82971d06043c15d824b1042208c8bb87e501d6000c9a2806d0912124c0e18fe91ff6468476c4297a02218f40968fc7000a384c09281c92476026c0028e13009a3f1c89180751e4e1f7402e903104960aac07f4293a65a48ec6b78d6b0cae0a4c4438f650c8e0a5a443c0051c2648ec32b828f1e9a00841379011009a18f48b680051c26013401087df0fba4284818822f049a0cdc1b783be8fe7191424d917c8caf1fcc44392df0cae491c7b252df800a384c00d8021047e3d32923d0110c7a0014709804d268a3a0c09683190556092c41187e522db04940384887a4761fcc80880051c2635bc6b585fb0c463d3401082971eca4d14741812d0646211637b90168fe70014709933d108a3d3401088871eca47448d280671d063c9c85b92470092043c15580730fe64b7a443d011000a384c026863d268a3a0c096888706323b6415592bd22d94d1631e804d021e4d0e15d934180e24484125533d87b60f741d29011000a384c6b48d6d001a006c01e803b00723fa47a68ed90c36191495e933d1eca013431e80730fbe0cec850818304660e8c99fc337077d4cf60028e1323a242dc12d91a51d060aac1b78f270092043c03980e70fb94cee7fd9013093e45f299cc0051c26046436c84c50a154c3e3229305893e199a95ec0051c2606ac0e292b19e4e45cc7fd527d800a384c8e890b71d060aac02480950206491c037920d0fb9491e0028e1313be49060028e13234a45cc7e381cf1ff548ee0028e13238644762448fe893bf06c47934845851a0d5c11d47eb893611aa3e3c65304b1195e3238d6f1ad60a5e0339240804b0094147823f0e4e17ec2fe834d24820b1c009825704da0e0c1fc402586ae0a5a002c005004a016c01886571f8e078c9874025804a001432b8fc703c61f1c01b84a722391f1e0128f9b1cb204844ef8f271fd200a4262923b108a3a0c04a804f00b6277c7938e59000a195c7e381e3004a3e6c902808d1db200d40a08f4d04e21f1c3f580b4908b001432b8fc703c6277c793802500aa48140468ed9006a06a44228f4ca477128400249df9cb200140128f9b248e3fa44ef84830956401c09084c524da1b8496651dd90da142a4efce59000a491c7f480251f36460c01a8f4d054609c44dec4c509ba2ada3fac3731341195e8ee89bd000a12ac4ef8e830cae0e940128f9b1ade35ac09c803123063c9c95881df0fea3b647b293050c8e3d348be833f06d228728eed23b13bf00144de84ab00aa277c018812b0115277e72c8055000a26f425580251f36481c76c89df03fe3d341518271067e276c557841b040d277e72c8ed903fe26f41d280051ade35ac01a93050c464af4120823f1eca3c9c1cf841906e6081c4ef49bd937a401a834c46120d2196a8bdc05122f526f600284a1004a3e6c002875f202646147f48657090e1b8493c8e59006249d444c8837137a3d3431691dd1eca0164045823f020209bc2208302a3bb00947cd80050ebe404c8c28fe90cae121c37092791cb200c493a8895206222d48ed8e831e4e015409581d9011126f632b80251f3600143af9013230a3fa424386e124ea225c850901724fa434c01782331db20cdc1d881df1379195e00291dd200e195c992c4a11445477600280251f364c948ee8f650c7a40448b984ef1e4e3a0c0298373055e091a8eec005095618cc02c91dd1fd2481c8be8ed9266b14a48095325800a12ac2fa8d6f1ad6207c41090a122ee4c947b2805923ba4c147f492071e9a4b0c76c5325800a00947cd863d202245cc2778f271d060abc08a92dea62b009c1388230a58700b419f8232a57b12ac01a9182a3b7014c8ed527d800a183c3068fe9230a404a8bdc095020e45ea0bbc62d048100166b78d6b1ff605dc7a6803500b64cd480380051eca45ac93e865304b2411c95e527da66a401c0bb8f4d006a3fec93e8240800b4c5424e9335200e4c9402d92c300094cde2c5854ea62b00947cd805b266a401c370932515ee1bec3258f9b0df61fdc27782591d064c547b2533582ee3d34998c62309461914333532582ee3d3401a8ffb09064c948038623090a11b47f4532589223fea98cc18f02a14c561578ac4a4df015c9375305806a016498f53018c4608fa95ec23f24fb18b498051f9a142225c32d4af5a45a3f1a0bbc177006e127457a91ad200d2bd60bb8ffb093a26a62488a22933b188487f40e7809e482c40091f901cd05de4d4817703ba26724d4cfe926323fea0bbc1771e4e4af47fd499d82ee3c9c7fd8fc703763fa493e80251f3612144c280850882178c5728af524924c12422cfe9045a3e6c72c82a309ba09c426289a882ef3fa493e81011ff600947cd8057133a4c9472c812b1d06178c9988fc70882073498a880f108a4cbc0fe85251db207440bb9093066e0dbc1da5315805e186c850852504663b6419b931522b14cc60eb8fe91ff6121402b9331245a3d92998c0251f3622d480384a301194cbe22081cd04554c960128f9b005e186c13882311032219494184851ff52676116927d1ff600947cd80330062) (ReplayFast.packedGroup 6 0x1ff600090070c5e010c3b1875d1f8e116480946b5800a384c02582d1004a39648088001200e1844359c01d0c6a046c36a85f7913a01c2258c62f008611b21bec005092a384a168c0051c26000424a90068133150c29f85a6804b000480380051c2612540028e130962012c0268f271eca48b40028e13096201347b2865300923a0c0258f27008e02640009007004a3d34308837d202218d46b78d6b1f8e17dc7cd86d722d6096432d8437071e0b4444b889b07f242843f290bb21a601d41378ed9020200e48c745f7800a384c25880491d06026c0268f65008e04b498544b18132000480380251e9a18441be90110c6a001470980730fca226c156c6d50cb503ae25e84608133000480380251e9a18441be90110c6a069c07580990fbe1f94850889b0466196c19b86d707623e6c80b924f1f8d03ae0028e13009601347938f6503922bd204cc37d000a384c8e98070804b0df40028e1301323a0c02492c101323a0c8088001200e18d43ee87e5004a229c44d8f9b0dae196c2fb92e68133026401d80610136006409f80eb1db20df40028e131ade35ac27382ad1f360a3c8aa916103fa171c26c87f122ca053419b8f27009606ac039816705671ff43f142ada022000480386d5000a384c17381272481026601d80610136006407280eb1db20df405290110002401c31a80051c2635bc6b58101025a3e6c36a81bd00ea1f9444d92750cb63fa4304809900963c9c0a692148133404400090070daa18d40028e131db206f403a87e51136196c2fb87e110da1f7445387df027e35a43e586b50a16143c35982b3055a12c42f0879101322382075c03b06fa404400090070c6a001470992d11d06026c0308019028a3c9c02591d300e21f9444d92df0daa49d432d8fe90c1a03ac80952df800a384c01d92d11d06018404d8019028a3c9c025837d23a601c43f0886d0292000480390111ade35ac3f882050daa142c25e913aa5a300ec1be92df25a23e6a96fc0051c2601248088001200e18d436b82b5021a01c43f087e5106e226c17f92750cb609bc7f4860d22ca0d8480952d1800a384c024837d004a4b060858070804b001470980490076000480390110fba40c40128f6524fb0aec93b437d800a384c01080231e9a3fa4317837d23a649f414792dea4fb404400090070daa490637d892ea42b4b043f851d3800a0494709437d8002401c00d80051c2600847a680231fd2007c76c80eb2026183408090110c6a1b5432d889910da142c28784bd214612642f18ffa81d718bc1b0846f019e090a012c001200e35bc6b5828f047e0094316930d1f8d00060028e1301d63e6c0918000852f186c2308231097a09bc8aa40ed808240d2000c0ed01d63e6c80880051c2635bc6b580610db20a5c000804b009a3c9c7b2917324823fec24980750fbe1f8490a907f214221b47f4837d1e9a4c7c01d93391cb10df60028e1322e63fec2498061108a49f472c8ed90136474a14bc0eb1f36404407686d900c219140028e13052e3b6400f92bd00da1f743f09031100220dc16b8f6525a2120c1be8493091214d47fd8fe922e61884793814103120dbc236825d007a010c1558e591e9a4cee13882fea5a340440758f9b000a384c14b8ed9003e4af403687dd20620b5c7b287e110da1f7c85080ed0db201846b78d6b242a3fa499c8e5924fa3d3401d931ea4fb0014709801f0c8a186c1198525068a4cea90ac7e110da126c28584bd21790a5e0028e1313be0a5c00d802100463d347f48623231b126c23649df800a384c249848925a23fea14bc0eb1f36404407686d900c2001470980710fbe1f743f0907f206220dc43689df1cb2026c01c82970032051479349df93be00fc0208f4d108a3fa24efc50b097a13147f486210fd50a5e0c1901101d63e6c16b8f6501da0184322829704b11fc6273921485af18f48c64297807203ac7cd901101da1b646b78d6b05560bfc180826f087e1fc42208fc713be0b5c14b49df840600e404d80610032051c0b4816d07f20b441d183c08fe303e48b040ed81d63e6c80880051c263a0c15a810d01da3f1c4ef9031241649f47b291a50fe14cf6285932190da1f824efc0ed1f8e4c840028e1301d63e6c08680490fba01c403680051c264af476c89df1fd246842498ffa93bf0014709848d1ff645cc4ef5321800a384c00d8021003e3d3476c92b18c460d6c12040ed800a384c0758f9b021a404407680030046007c7f48ed923423fec0e792b10fba124c03a52b1800a384c08682b50092483293ec63d1111195e1a08656a48f187c33040ed81d63e6c80882b5000a384c086804924761f7490580eca4770014709806d039e06dc958521b897a476e30d84608ccb18f400e81032685195e30c823281d74c843328f4d0906001470980eb1cb2007432b811b00e21f7c83f884509363fa2422c61b2505199632286651fd2211431180051c2603ac72c811b098a137449483150cc5199691d88450c4603ac72c80051c26191408d849b0cca0c5449344b5896a19e28b6c6450cc9211631180051c2603ac72c801d047e00344228f65247649f2891c32907392116311823f007e3b640218fe9047a21147e3835d26692116808863d1db23fa40758e590cae001470983a5038621143ee903123b63c9c26e84c5134e221e8b981ee908b0014709801d0912)))) (q (q (ReplayFast.packedGroup 6 0x247e38e830386043c24d88f1110e3f1c7b28f27073e0dcc4ae47fd800a384c76c801f00123f1c74180490386043c03687df2142434c7a687f38c5e010c96047058c5e010c11f466f8fbe428419d860925bd0cee01d823e85fb09bc19d843f1db2001470980091f8e070c0128f65003e3a0c024810f00da1f8441b866f1f360abc17e466f9db20014709801f00123f1c1378e830092070c087806d0fbe42841be8f4d0676104c14790e686773b640028e1300123f1c0e180251eca007c7418049067617d4087806d0fbe1f748509031233e092c7cd82ab09c60c7c13780b106fa3d32271d333000102c60028e131db2007c0048fc71d0601240e1810f00da1f7c3f6826f051e396404a80b102ae1f2a1bec33f045d0cee76c80051c2600247e381c3004a3d9400f8e8300920004087806d0fba1f94818889b06761b341be8f9b0dda401c31c84950cb50df60128f651d0600049159010867700147098ed9003e00947b280091f8e3a0c02481c3021e01b43ee903100020cec803864109c63e6c157824706e60df479344e380123f1c0128f65000a384c76c801f1d0601240e1810f00da1f74818833b200e0c84155824706e63c9c000864106fb45cc7fd852523963fa219dc0051c263b6400f80251eca00247e38e830092070c087806d0fba40c43f992771f360aac1904009800a384c76c80251eca3a0c0248009200e18e43f98f9b06763fec24b84e30fba1f94818889b0a4a49dc7f482ab0f92196c3669017089e0c8476c8009200e1fcc7cd80251eca0cec7fd80051c26125c27187e5113618e42928fe90f92196c80b844f0d9a00947b280051c263a0c0248ed90012401c19d8ffb092e138c3ee903124ee0aac3ef90a10fe63e6c00f813526520c6a1bcd1131d050cee0028e131d06042c2a88009200e1fcc7cd80251eca18e40028e13074a007c741804900021abc6b6837d00e21f7c3ee907f214240c493b824d056e0dbc19d83790cde3fa424c87050f931824308860d1e9a23848094705a02e113c99f80051c26007c11984b11e9919be30784610a52148425f8767117219bc38287c886773a0c00490070fe63e6c0028e13003e01240128f6506fa01c43ee9031074a18e4126800106de1f7c8508d691ada3c9c03281db0a8e0684939801109323fa493d860f1cb20cec29493291e9a404c316823e8fe700947b280051c26007c7418049021a48ac41187e5055312540384009a57a001470980091e9a007c74180490ffa3e6c08686172026187c3f9930f05511ff600086ed0ffa3fec24f86688ffb1ff4310931680130004311800925923e6a889c0050216384a004d2bd0011149e41184830fca01c2004ce83004a3d9415780051c260434311801f009201b43ef87dd24164c3c7fd8009000a384c00f8e8300921f2c04a8e59007609041ae85272025185e30c834500da205411942ad807e4ac2012d2f1200e00947e391a51e4e001470981b10c2e2612012c61725e2401c01280051c263a0c1568f9b021a00043268049261a3d34010923b0fc220448898f27036e46ec19b833f1db24cd40bd5113800a384c0e4806325e2401c0028e13055a3e6c9868f4d00423a0c024810d24761f7c85086572026187c30b8025000219348dd8337067e3b640a291131cb20a8c138813711d1444e98f80391fd2186c889530da5e2401c012930d0001185e9789007004a185c7f492d58c421ff230bc1a725e2401c01280051c263a0c1568f9b021a0124000802325aa404c30b93111f8e4c347a6806d0fbe428411983451db207842918ffaa62300147098023000248ec3ef90a10cae4c4296ad2f1200e009496a533583fa110411252d5a5aa0002385c70b06694c7e01c801908de030c0bf51bb800a384c010810d009201b43ef90a10cae404c30f82330c3646ec7f453119e9a4c3631190f4a35300e48d452dfa5be4b0c7a652f19d060ab401280051c263e6c086813b25e14b9e12c904704b54b7e317862d266a3fa24bbc96908e225da968c03d08d14b069889241893211b290ac49908d147ce3089314a3a718bc021846ea31f10c482c5011a00e1bac80b402580021b0401280008bef18442fb46758cea09b23fed0f50001116600086ed000a384c30485fd0c46187c3658f4d2026177421c8021046208cc1a087a104de3f1c227831a85a318142fe8728855b0004149c2cb004b1934033825880034044000900705a21ff47a680250c2218d4156402588b23c9c16880251cb2404400090070c6a0014709889b0fca210c741805d0526001470980251cb20b4444d87e511152bd630886350dae47e498a4843803a01248f947fda022000480386d50ffa3fec57a87e511360b448088001200e18d493a865b1fd21824021884295eb116479382d1004a39648088001200e18d40028e1315ea011c149c04d022e3d9403a86d524f23fa414991658a8e12648254af585a2001470980251cb2222e00e86b5822e01c222cc2d1000a384c0128e59003a012c44586b51e9a0014709804b05a2009472c90110002401c31a87df0fca41fc44d86b324da18247f4804308b23f1c3b18ffb1087210c23644598d6a3d3400090070fbe41fc0128e5924da3fa402180051c264044168804b0d661834809860908b1238602184588ffb23843fe8fe891c314942918ed92026227601f836102ed) (q (ReplayFast.packedGroup 6 0x50e07480b3000a384c741804901623fa4011837900e21f7c8508009004a3d942fa8639200e0ab47a68233066e0f0c0028e1301623fa401180b31d0601241bc80710fbe42840128f650c72401c31987dd206200041b7824705560abc7cd86ed08b2198a074c0b3000a384c741804901623fa4011837900e21f7481887df214200240a980251eca00046b48d6d1f8e03a4166822b06de0e7c1cd832f049a091c3cd8183064a0ca42fa863905560abc15b82b9200e01947cd91730dda0c840be8ffb0f3200fc28f8e591e9a0254119833d028508ae26683b5001213347e381a703aa3fec3cd8379016600147098e83009202c47f4802300e21f844088523202613ac004814506c2134c2b183ab04551e6e00480b3000a384c741804901623fa4011837900e207547fd852320260d840d3814501d23f1c3ee9031004a3d94000824723de1d8c1558f9b200e01943768321026a1e6601c921102fd13367e380b3000a384c741804901623fa4011837900e21f7481880251eca3c9c1b99237200e13347e380251eca3c9c1b980051c2606dc4c642cd9f8e001470980251eca0b340e487990f361fd4793479b859a0ed43ccc0051c263f1c0e482cd01663a0c02480b11fd2008c1bc80710fba40c400480251eca00041b7839f086e10e412691ef028a18cc31c8f9b200e0194376819d0d9611c42fe8660859b3f1c05980051c263a0c02480b11fd2008c1bc80710fba40c40128f65059a3c9c1cf8373246e401c266c1ed093e29b2166c0e91f8e02cc0028e131d0601240588fe900460de403887e110221f748188009004a3d94000814503aa3fec291901309d60d842f184d3265e3e6c80b82cd0dde13343cd836f049a1d8c31990070d96187c271c6050e51134e00481fd0f3205fa266c001265e3e6c80b82cd09c50ed6004814500ca066a1b0c4eb016600147098e83009202c47f4802306f201c43ef90a106c20022074c0051c263f1c0e4843f01663a0c02480b11fd2008c1bc80710fc220443ef90a10012134c1da84cd028a177c11581fd01d207547fd8523202613ac3cc817f06c30cdc1b04799800a384c0588fe9004602cc741804906f201c43ef907f08c24284004803f00723d3472c80af0461134e7e3843f09a603a40128f650f323c9c1cf8373143d1e6605980051c263a0c02480b11fd2008c1bc80710fbe4284004814503aa3fec291901309d622747a68233066e05fc2a5c0390269134e0028e131f8e072421f80b31d0601240588fe900460de403887e1102207f411244cd800a384c7e381c901660de400483b5028a1334478847508e20672266c00906f20ed47e380b11fd207547fd8523202613ac26984cc89d702c47f480090c3622747a6414387b2050c3e544d3800a384c0588fe9004602cc741804906f201c43ef85232026428400485630752255c1b0c23306c23d32266c5630aae257c0ca8974876b3f1c0128f651e4e0e7c87d40e9816600147098e83009202c47f4802306f201c43ef90a1001203a401f8f4d0c364bd411940e9816600147098e83009202c47f4802306f201c43f18847001200947b280e9066e0ed40718f26876b06dc1b983b481d305ec00440b3800a384c88e80b1801200947b280051c263a0c0248d691ada02cc0588ffb2342401c0748f4d0042040c88982a882071844010863900921f7c3ee90a1206242ec119889324ee09341938405056e0ae4424882704f903a6004804101623fec31792408163002474180051c2603a4803810f13be02c2074c0051c263a0c24b810b016302c400291c51c2502c6058900701d21f2492940e98fca226c3ee9031016639640048041004a3d940028e131d0601240008d6b0c72125c93b865b05561d8c3ae86cd1f8e404c80b862b237211bc301860509a61334365879921a902ce00480410162401c0749035202602cc3ae8ffa816702c48038009008203a481a90130c1a00147098e830206025400e804908da11a431784bd1e9a02cc3ef82a881670014709801d0fda42840598657046607f47e382fd866e061e0f0817a81d303a424c8ffa81d302c480384830ec63f1c0128f65000a384c74180490162401c31c88430fba40c44448f9b04960aac3f2889b014a1f2432d86cd202e113c09a8320816300243108041231900260128f65000a384c7418049000235bc6b58ed9003e00247e381c305fa040403681871e4e02c431c900700ca45cc7fd85251fd2188424d927309d613942a585a701d204dc337c6ed23e103a601e921681633a0c0028e13009200947b28ed9003e00247e381c305fa040403681871e4e02c4803866f1fd245cc074466f9db200947b280051c26007c74180091f8e0bf402481c3020201b43ee9031233e3e6c058900700021bb496a40b180123f1c0028e131d06012476c801f03860bf4080806d0fbe42848698f4d01621fcc7f440b180123f1c0028e131db2007c0128f651d0601240e182fd020201b43ef907f0fba40c485090d31e9a467c7cd926d016219bc72c44e38f3610f217eced9000a384c0048fc7038600947b2801f1d06012417e810f00da1f7481887fd233e092c7cd82ab09c60c723fece83000a384c02480251eca3b6400f80091f8e070c087806d030e3c9c31c900722e63fec24987fd262d061e3ee880106e6061a3fec7fd200e00147098ed9004a) (ReplayFast.packedGroup 6 0x3312608c5a50b36164c2d08c110562309a9f8ccb5055e305a9f7c4c709862fa28fcd1f921754fb60fc81fb00314fae1398bd8a7b7088c9ed46898d121a4c30353e9a0ce00e49db53e788ca12b29f2c21b0442238a9f1c26905c14f8638f87210c0d4f7e30185fb0e511a4683385c90846082c01c846f22861a443c653dd896613641e6c62b01da11b413fc0d3041d09ee13f83cd04f54f6e10c89caa7b312242438e0ca7af37e424a8fe2a7ab0f1c1ce53d388461e229e8c5150ab214ba9b1c5c926c54ede2e493b6a79b43cc1b15355875e4d529dec17106d141861ff82e927990d2e830834a85c717249de42df85c60f9c16f538f88364e3a9e7c06109014f3612f827ca797029409a53c9a1aa14729e0c7ad0d7e4f029cbc741272d4f1e2e19012a78b1e444ba9035875e40d29e1c7310a794f0621d87a290fb21f44648a6ca77f170c81e53bd82e24eda9ddc0cd20cd4ee62e085d70f5217ba9dbc423041523062e088c0a76b02940a99198a767033410453b1862e47529d7c7b90be14e1e2e09386a75b174c2f653ab8b5e2172461c25f05d6230a9d4c71d06914e9e28c8150a74b10cc18e53a38066022a9d0c4170f6e0d829cfc41721014e7620883bd08a94e6e057827ca733484c825839aa6a74d4c4665397832a0e729cac4350f5611529c9c4bb01454e46219830b08a14e3e0b88206a71b18a411f536b88664daa9c5c40b110e1c7440588d326c94e263db87892102138e31284e30d4d4e1e3db9080a327180c8c953858b721dfa9c1c70d0a394e062e191fca6ff17043db908ea6fb22f481b51fd8f6247f29bdc62904794de62e1908e91634d944588200a6ef16fc8ff537581f20b821a3c32707520d1a9b9c41508a920be41787d904014dc631686290f194dbe0669072a6db10cc1868456a6d70c2c82c53698ac614ba9b3c25f05da09f29b2c6830b721e029b1c4232101220e2dc8882a6c312cc26c53558e360ffc9aa885708860f441e7827d069220f44155355905220ec9aa535f88864d761e78348a6b71b0407c84f2a6b3155c38b87668a7b14542ab853ca6af174c2f7535584fa0f541a440778c4a01da460c7b3211d1f6e3ed88c0a6a721d4297532b89764caa9a8c6950d16181a9a7c07f027947be2e891eea69b10a43c852f388624bca9a5c7f50a794d262e788dea68f0c4c8f65343883e032c103816902de1f242c78079003244dc8d2933f825e028a46ac5150aae1cc429788d50f214ce635e86fc9ff710847fd53358b7e17aa996c0c726594cce131830701f21b2421d82e0a65f1ac43c9532d817a0062995c0f301454ca62cb84dea63f17c42f585d70f794c5e4268875262312fc295530d89b64be6313846ca5eb413c3be52f18fb621e296fc32725ab1c7488952c98b6a1d9c423877ca083110c820877ea563170c95852c18f5a17c295ec5d70f5217b2958c809041600e406081690031444e2049112a50f05fc0f34ffb8b823fea93dc5c30415494e35f843b05ba017c17051c5883e471291dc25101ea0b6a91bc80b10f1485e42d88c09ff71ecc7fd520b8f6617c28f7c7310f2147162e187c8a34b032c8d251bb8d5a3e428d2c207054a0a7c0b7911ca31b0a7c88ec6290481444e1a4883d21f723343be50ef886a104c3d5845721cf419c2e4829521012576209830512b941c60659066a06b1c6c3b3502b8b82423a812c5d30ae617b280bc58d21ad404e2b990d6a02317fc28f50078baa17b2793c5c31e4d3fee34c90809fd3277c46f4fc791be1c5c46c88c921dd3e6e34d80cf05493d962da885c9e9b0d7c3564c79978e06c463c4f278f72423a76cc41712bd3a0e83083489cb72364464885c9cb30dac709c3ed054135be1f382a09adb10d43d884569ad316d438b877c94db1c5c81b49df8ece25d63ea88da8aab117c2aa8fd692bf0c2c4aec43308ad255e21982e091e3170c95448e18e721e4246fc42d0e661e42443c4050b6602bc440c1630401211e3ea88cc8ffb00d404647f59102237a3f9c62d04791fa682887190fc723343ea87688f93032c106479b853e099c35147998c4a1c9428fc6050d4513ae21883b72049134e01f823a899b28fc05789d488b31a0c72d43b58b8641c21bcc5c304190d8621883bb08a90cf630d9314859b074474042bf806a08fa15cc4a3250d0ade30f86211fcd0436024810d00d90ab60e192c3102a01d2123c03902f9081601c817f03ee08142d3422b80ba40aa0a1c24301ae05ea074c61100421f7c3ee90a1206242ec1199277080a097c00240b38042046488c91f28163045c03a40058c72013493b80b10499000600284ef000102c6193842b057e20c43f440258c721844370865a8013017c97c4005800a384c0588fe9004600240128f651d0601240008d691ada02cc1bc80710fbe41fc85080e90286069c0f08ffb0a46404c2758461113a3d34118822b200e187c87a86ed0dd604ec2f885e3125908ae3f088110206158c0578226828703a405980051c263a0c02480b11fd2008c1bc80710fba40c40128f650286467c1268f9b06de08ac803860f048e4cb41e0424781d202cc0028e131d0601240588fe900460de403887df2142002419b835b265508ae0128f65000a384c7418049016602c47f4802306f201c43ee9031028609341b780e90fbe428400482ad1e9a0f0c30d83370465))) (q (ReplayFast.packedGroup 6 0xfcc1f0918b0d5a504611a829ea81f503c3ac8cf0a81f1d7c9fecced236633d2247c1f9009a012c6578c630a8e06941cb838919e21d6466a4187a7da006c66e810d17c2001c30486270c52189466c8ced27fa01146708ba9091e321c0fb940f103208cc32b8337030e3352a07c86510894ff66768cd9006614a461e53f98f0633d2086c0070c8a18740868662a7ef1804355524d839602c28adc61d0ccd41ee1ba8acc89c307e41f483ef033a06940ed839a847b124c511410d8de233d2003d3ed021a33945f0823d19b213840218c8704ee00dc5d4801b22b6205c40c87ef0fca41ec67084c70236125405a800700e141ee25285a50b26137c85e44e1806e2ea466e8493006e2ea40208c3d19ba07140218c8727fa456a11ec10d17c233949f683e107e60a9430984c909c209dc643803f187a08f4613c52519b908f601f8c3d184e08f4316852919d9309e01a8ba90472309c247930f19c1309e01f8c3d006a2ea400d846110c6219c3f787e7184e045c03780072499309e01f8c3d006a06f45d444e18b26169422e84e1021a2f8467283e107e60a949fc49bd8242131449e410d821a4fb49fb8bbb006a0f841f982a520f634745fa8c27137950360f191f6a7ef04349f6907b1a3a2fd400d91fb193600fc9fb8d4b091e50342778d5f0dae18d493c540d821a4fb483d8d1d00362fd48fd8c9b007e4fdc6a5848f1846210c3ef907f24d94fde68e91fb1936188c3229305189e34742928d36a3f70cf440c88650912211283dcbf50036010c01b8041184e326c5dd8c4f023241ec8fd93f71a6e5014637940d00da01348b28cc0a81b07e40d3940b8a8e0672a02c04b035601b29fbc1c5092602c28fdc7df214208c430485a50b26137c233507b806e2eec08c804319360104627907b0fbe42848f9849b1a9541ee2418075038a126469b48a1812a041c05a410d87c20fcc15293ed1142043483d82750b4a164c8fd84df098e04849fb51fba0f609d40fb8037006647ec62281ff13b547ee2c985a5006e13848fd507b80362e5401b803500662fa46138bd9280a2fc4320907b281612ac8be540b97a62fa42928beca0f72f4c83d8be8a80b42ec40c886525a50436a0293ed003607e40fd86df024e04348538be927de184c2449409a59a1182086d405024e1b7c03488a127da006c1f083f3054a07dc6138bd90c2a502440b8819106e1f9418184ef17a204dc086821311f15026613823117b1501626385a50b26137c08c827500d20f841f982a527ed4ff640c87e501614fde09e893ca7e713bc09b520390c201c23e9c4c90fa541ee2948bfc91430fcc90182ab27da006c1f082a520f622849f993f704e61854118881711464ff45df80371a414ff69fb861504e619b43698685280600dc9f753f387c20fcc15282ab114216942c9845d09c24fcc9fe940382422e529fec035023a2f629f9c613003609cc118881711464fcc9fc8bf8a7e7184c22e866d0da6500a450c01b27e61b4c4508b95006e00d45f48c2717b2184c17f823127f7428441a48a18da609d417f883511424284446915b27ef4fdc021803717414fde5d78035191d4fce2d2859317f22efc13a93fca0f70fcc1f4920305ba0aac9f6801b20f6309c9f986150462205c41b81270dbe0bfa83dc3f307d2480c16e93ed07c20a942d281f90b2607ec85384e1024e00fc0fd81f9214e0aac00d907b27ee1b4ca0293fb04ea0bfc41a883911421f94446806d188a069c0d581c318ce33e4a03c38922e1501636981fb03f2429c03887df0fc241fc41b9404a7ef2fe469091fb84ea4fe283dc1fb03f2429c00393f720f601d43ef87e120fe1fb441b940717f247ec69054078da6501617f827517d2184c9f78460a0f7012c0fd81f9214e069ca02907b033a012c83d922d280e151c0e181cf188d41ee369866d17ae41ec63354078da619b45f28cf920f709d4264907aa80b012c6298c73038648b468353f7800e4fec9fb93ff891234829fdc48917d14fde369827505fe20d43f693ef01694fce00d8c2717b2327c08c86d305fe20d441c88a10fda1f944468c8f008230d4645806d000e131c05a4c8b83f2069c0e181ab191631741c4819aa4074fb41f083f3054a480c61393fb0da64ffc9f99405174204649fb881d19054fde90183e107e60a949f693fb0da6309c9fb8abca80b18549f983e107e60a949f6920327f61b4c3368c2722b6205c45184c70d094fce1f083f3054a4fb490193fb0da6309c1f083f3054a4fcc55e8bdd27ef4fdc12c53ff87c20fcc15293ed24064fec61393ff17b2185401b86d30cda006ca028230a7ff164c2d293ed006e13841f083f3054a480c9fd86d30cda309c9ff861522b6501640b88a328074fbc3425401856a041c17f53ff806e4fe464753fb984e4fea9fec03727f94fee5fc85a503ee164c4ed93fb18a601049fec4e127f234829fdc1ff17f14fd60fb93f4a4074fb41f083f3054a16940fc81f70b2607ec853803f09c2480c6908bf918a6132413a93f583fe27ba901c5930b4a07ec0fc90a709c24fb401a83e107e60a9433686d327ea2e5490187c717b94fd613a93f527f3132455b53f78c8e1bea9fac27527e61f1c65a53f385622ab240ec2b10c7a013417f881d04954fae2a2839ca4070ac431e804d2405309e61393eb17e9309e13882751935304660882b5055e) (q (ReplayFast.packedGroup 6 0xf841f481fb05ba2efc1588a0d214e126c14f8ba104e22c3a506cb950b4a164c26d8baf098a2b1a053c10d024e2ff400380a717ba01345068c5d206601c43ee903105ae4b645fc4c5d941a029c5ee804d021a049c0fc81fb214e334462e8bf900e2448416b4a0d814e2f74086812717fa07e40fd848909262fa45f690a719a246848b98c5d17f22f4c5eb81ab045d029e0538bfd0c8a2832668cbfd1856001a506c4830b4a0fcc2cd83e903f6055416e8a0d09e527b664786d9267508be026921905ad05569408006814f04340938bfd000e029c96c801d0c8a07e40fd8155003200fc117804d00e21f743f0903110da0b5c6908c53098a14a42928d751a76127c92386cd0a1508be0aa81fb03f2006401f801d198a32d461c86d9098a4cf403a9405038a31848b98cb882ab00740aa8cb519060cf4837884482ab007402680710fbe1f74850903105ae327c19e8d20814f04340938bfd0c8a001c1f981f907c207ec853849b053e30ac053804d02a9029e0fd81f9214e18740538155998a320c36c8271164a1bc466840a7803a01c43f0886d0fba40c43ef90a103f607e485381f705ae327c138822f13da00640208c530cc2055436687cb014e142a615c6e523e12ff6058810d07e607e41f081fb17e22edc65e811921b2353c5fe8d19214e0a7c6158c9697fb43646a7804d02320074262848900e21f7c3ee907f206211842fa888917f943660268119003a07e40fd86d905620b5c4108823106e1f9417f807104e2122464b90a71a31427e099891ea06700740118be892930f841f48450927325244a6893905da258a4a6c2e905e225024a4c935129a0bdc4a44d878c3a47ac3534d838fbe428419e8d2c9af7436405a4cf18c8e198a639d03304953176010801d17b12ff62778c1e8163001c5fe80b1090604340fc81fb1836189c8538c5d172a2e84138802723e6205c3f784ef1732228425e846698bb12540584c2b84e213bc09b890697fb02c40fc81fb17fa429c60dc495090e2eba5fec0b1021a07ec24a8b95177e2e8436b827123e6048440b883728020bfc5cc82ab141b04f407f46b59a76489c68a40b1821a1ad409386e1016204f4497438785fa319a058c6b5000e04341c38bfd0caa16940fc81f70b2607ec6158c1b1926429c00c8d1509b612b401f926d098a311c4338a0d02ba1f9c0584c1b81662bd40248d3b09de306a615c007021a0e1c35a8bfd0d9a31cc6158c5d193e18d493c8c8f0932288a62ec655000e043435a838717fa30ac37f86cd024e31cc0fc81fb214e006401f92dd1a42311431a8c5d0cb618346788d249a171c9467ac6050d5533c6003878303f607e485391b31a521d6467c835d0d59317600e8897113641fc3f280b1280a069c17e8c5c9857049c63981f903f61b9c61587df20fe32ac853926d1a5931760fc81fb18ba429c9368c6698570074058884300e2069c02582fd185531ce8f980b315ea2064024804b0fca02c40d382fd18e630ae2778c0c97fb049c3668bed18562f64308802119ea1f7c3f290a1113608cc5fe865b17d218d431b849917f233c42a2927297fb1b3419b83e10b26489c93a871b17f218cc31b8bfd0ce21b9c67881810d5933d663b8071034e012c67a4c2b83f207ec31490a700322fa400d803f17a630ac63b9405034e33d617e8bd698571f9444d8529244e49d45fe8bf90c6e18e43388bff17ba1c1c89346b599ea2efc08686d70d6a2ebc6158b9499eb001c5e686e70d6a2ebc5ca810d0b4a164c26d86e1098a04849f9896e985749b4262812125991ad65ca810d000e0fcc0fc83e103f6429c14f8ba104e22bd45df86710d6a1b9c5e649a78a8a427a35ac62703f207ec35386e1164a119400c4387821a001c1f981f907c207ec1c386b5172a2ebc31390a7053e2e8457a8bbf0ce21d745e28bcd0f061b9c35246b5821a001c0fc81fb0ec61d743ab89a7214e33c435a8bfd1a16328c0598af5009a01246ba8cc918560e2c97d4cf197fe329c0598af5009235dc2778c2e8d6b07ec0fc90a72366301465580b315ea013435a4c77824e01d24d3cd251a5a46cc6944387800e1d743ab8387178a2f348d98bc8870f04340038763070e1d5c3ae87df0fca41fc44d922718ee33c431c89a70dce361c35a8d82934f008c3078461097a269c9368bfc99e31f9444d86e124e931de6bb8d7b236635d21c3c0230a4a148c1c3924d17c90e1e6788119016201c40d38c77009a07dc6648387187131de63b8cf183ee2f4c5fe835f02f6069c0e9807300962f5a63bc1f70162069c0dc8cf1248a05ec1af8c7699e348b46194cd583f207dc01f8178934f189435a8d772446361a35ac6250e0e46cc6bd8cd1091f19c4893418788e2288a086c187021a3384003875719e21d749fe4187821a33849f68187091e12545d4448f806e121c66c42fd83f2502a0c3c10d19c24fb43a6801b19ba2f842d281f70b26061c01b8035006633646438c3d09b649b42628867103608cc8698cd503c6269c0ad89e4830f043467093ed0e9a061c00d8cdd17c2001c5d4848f0d6a503c17e8cd48e9b183c3088cd90086321a17ec7df214233d4678874d19b20bf401f8c3d0a5233b4383835d0e510bf600d81f7190e011417e82328e9b006c0218041190e30f41198337068a1d346764cf58fca226c31b865b0d9a1d446768cf50f06) (ReplayFast.packedGroup 6 0x1b348a28d7097a3192c37691cb0cc634743049282972b330400e804917a2210c3ef87dd20fe2f4c818824d06de2e525e9c5f50c7218fc6a58d6b2426126c9418d1c97a312542498d4b22e634da5cac1f900ca061c0d24b35857618f48bc45f7892a18e42fb49ed956e278e05489e4937b4a342304977892a288a4b5c60b0cb51f1e03387c6914f16942cd84f2914347cc17fd3fb05fd1fbe1578aac867b0ac490482d6822f002c08b8061173106be1b98ac0822f03945d4813324bd041600581af17c2045c0828ba900aa304a0d7c123023a04445ca805517a10436017861b021a0cf20aac48b144504368378460801704340d788a10b4a164c00588f909b625dc32682590012055409083f303f20f840fd8019006a00cc14f89bd114e49b443188670fde206c8f98c0f258e30d2453c03503ee229c4b58ab4937b1b8424386c1114e2af20d7c0070b4a164c00588f909b625dc96c810d02aa0fcc0fc83e103f634642628019006a00cc14f8c97189609c49fa415592ee001c0d7810d114225dc004864d04b20aac00581f903f6055447c8be9090e1b845e8811503f207ec00c8bd911f22fa4017860f00662f4c4de910f17fe18dc93a889711321494850883717da08cc18081e3066e10fc1e349bd80662f4c5ec83e107de2f941b1833f15a202044904977801607e40fd8155021a002c4508977166a16942c988f909b60fcc1f083e9053e4fb400d80330f8e0aac17089e3024227b407c89bc93db34646478d2113da4fec8f949e397e22fa424389e2966b20cc47c88a7166a121c5f88271192d2cd647c88a703f207ec00c801b0066278c0908271098a325c7a592ce93c707dc5ec8bf117f22f4c30d92270a4a225c5f690a1094208cc0b189e292ef002c45080070c3a191c5eb48a7914e2fa2450c3f307d222844bb82dd143525de2778976914325dc003810d0016228459a86450c3a2f5e2518666966b13bc59a8bd719060ac464f4bd791f22f5c65e8cb5198a121c57a4bd7856234846a784870dc218e493c4b3597ba0ac45fc497787c20fcc450829f001604340038977166a30445eb8bfd180a47cc40c886511f249b49f84c05983e0abc65e4bfd99060abc6074bd7a3ce1b948f890ea966b04344bb83e907e60b6c1f088a1053e002c00385a50b2623e426d8b3517ae2ab41388c8f090e325a5ebc5a50b362f5a59ac10d12ee04841f483f305b60f84450829f001616940fc81f70b2607ec26d8b3500312f5e8f384f2966b25ac562497787e60f84450829f0016043400385a503f2166c2c981fb17ba2f442798019006e136c5f4897723ce22d45f849778b4a164c26d8be923ce121c5f8496b810223fe47b8929015e247247cc1f903f600dc00c48a784e2323a450c00b106707e40fd8154835f4b645f8415787e60fa40fd80ff09de0b720aac035003102c61a08aae814f187437290de801702c4086800703f207ec0538019003605545f88bb7024e002c6a786d91066189c8538041192e312c1388157097a22844538d31038a31dc3ef87e1214220dc1be82ff1a020aac846836f07120e2c6358d570a6e06ba453c49908cd228625e848308cd055e5f881fb03f2429c64b82710032010462581270036055c2498d3122ca31ac450940482af2fc40fd81f9214e325c13880190082312c093801b02ae31ac8b28d31038a31dc450c7df0fda43da419c10d016205540058d4f0db22edc0938bf103f607e405380190036346424484c523f6325c01f8c4b1066055c635483383f607e400c801b17e247ec64b803f189613142448127245a34040e188a682af012c0d58bd6801704340588155176e049c5f881fb03f2029c00c801b0b4a07dc2c9800b09b6346426291fb192e00fc6258009026e07fc47f400b800e19c4058815517e207ec0fc8019021a0fcc1f08627214e0a7c64b827100161a9c3738d5a801701046258bb7024e2fc400d81f7097a13bc09b8c1f11f2012404a88a102ae002a0aac00725b2001c30e81fb03f2029c00c801b021a16941f9859b07d2164c2d091c309b6055491687c7261e443c170854f20924bfc4198127090625ac6908d151a52319c36c853712ee1bc4696496b8b3616842a783e90f4a2cd45f68d41098a25aa59ac48307d2166c3d28b3517fe35dc63d84c50db2012c0dc8bd78a164c840374b35890625ac2628bf917ae1b6429b89770de230124b5c96b0e6225ca419c59b0b42153c2d2859309b62e545d78b9f28062ecc5e484c50a6e25aa0aac0070c3a029c3298155090620cc8e18155179a12246964b0f8926122468a4155a38607ec0fc8019021a001c511849f02aa2c3c3788c051a22351c0e78c771b0634b4655803f0a4a3162587c0a70ca646f40034155800e1874053865302aa198a506c29f0d51229e99e8c76906b311c0e78c4090671bc433041558de22f32053c10d07e607e41f481fb17fa029c5ca8ba5024228340aa82dd177e0ac431e86d9161e429c5d0802704e20bfc41a88332142229c8588230961f2e945ca85a507d2164c1f784db175e12142628bb3217245cc5e483a3173e0dec59a4155941a120c5fe864502a928360538bfd0c8a07e40fd8a0d161e429c00c8baf007e05545ce849f0a4a2eca587c00717fa283437286710c3a16941f983e10b260a7c61584db0d4d28360538ba5172a2ff408683f303f2))))) (q (q (q (ReplayFast.packedGroup 6 0x319a0f8c6e1007a009401d8039000e0e5c6478c45182e184402480710fbe1f94850889b0466196c1a286370c6a349469481f11a410e5e370803d004a00ec01c8069000e07dc1cb90db097a04ec06f826f17221f7c3f290a1113642ec9139275186a18dc29485f6972301c403a8049037a302a1cbc86720fe1f9c44b807100ea49d4024804b034e18dc6068c2f072e45c23a6c15f046517de64f8ca7194607c633887070c4a449a081c8930e9a2fc401d8c87007a33646158025007230f400381bd00ea1f7c8508529046633b419b93f90d59009600381f70202049c0878cd9182613bc67486350daa49d444b907f2142308c60880de800b224c00680050202049c0878157182500165f8889300720034615800500e201d4026804b034e30e463082fd038a32e2002cbf1112600ec01c803d185602943f2889b188200940268004804b1f9444d8007195e32d45fa8c390dc219c4325852924ea332431b8625199a1c1c30340058c221f7c8508233217610143f2889b0fba40c40f880250bee49dc5c886d504be040c0024c41991e321c6418c058c1e1b8431c865a912730ac5f8800703f207ec0ac8c41097a13546378c4f188e01c43ef87dd20fe40c461190db196a224c00c80611809313e5f88c2b188231bc0ac8c4f18b931be00381f703f6040409380d9182241bc6114c5d988e01c2627c00709aa12f43ef87e520fe226c61190db004a32d2623c1f903f6311a620cc2b17e207e40fb81fb01c244e41378101188242ec40c87e500e2311e0238018988344e4080800703f607dc070829b04de05646438c830dc2013431c833d00e2327c3ee87e52062226c4499275188130ae5f880070036008c0109151185531062778c0498572f446474c23897a135486d8cd89823001c137829b2176321a607c1f703f63042602c1f703f6305c6028c0e9823006c011802119b2321c602c4d5053603825ffcbff17fa06025ffc59b07d20fbc2d087130f061e825fec6710f2e1b9c3654bf98c7a0b5c12582bb18252fd665e8cc5244e32d25f8c00b020a01a45f88bf519c12fc6005806100ce04140348bf1180a2fd624a8061026f11d409b892697e30fa4005806107e6019c16d810500d2427a5e8c03b17a12fa630e91b697af017c5eb47cb8c3a1bcc8f587ca8a9703e42a544cd899a2a525f2c62708cd2f760ca81e897b31bcc323906497af07ec9854bd383a2021a5e8c629053608fa5ddc12b025e002a5cac035097d2e4e09784f28f971bcc30e86a68cdf1bcc30e916c8a43187498744c187c2164c35486a70c4a1e2225fc29127190b3e2418070844f18fc81c4097926e02bc4aa402b87e60f840fb81fb01b6037c01d82a0800f00ac0038bf5012e00f40fc81fb00b60062015c00717ea025c01e82cf184600ac64d8b9303e22eec010810f0092089c0ac8cc1097e01c49a281031abe19bc6a544bf812e001c5fa803d177612542498d4b234634da113c2cf0056001c5fa83f307c20a8409d829282b307e40fd80670031025e0158c9b1a3a186c01785930b4a13641678c23000e2fd45c981f103ee07ec5ca810117a22eec244804900e20db43ef87e104de41fc850881101c2476c1198039098212fc2028c4f0a42057c0b181590f96025c09d82e704fa209c11385e110992f461f983e103ee07ec0188131054203825cac5930b4a136468e82cf184600ac64d800717ea0a4c89c826f00622eec087848900920db630d802f223208c2167c02b1936001c5fa85a50b2607ec1b68ce5025a0a4c1378061172a03fc68e84d905560b3c164802f0c3644e46af8cc1006218f45dd804d18e608c25cac00717ea00f40fc81fb1067018400c436d83f207ec03080190056001c5fa83f307c20b9c150829302562eec080803d007234746278489037a288c03a87e51136149469b849f1a9613bc9138d5e852716940fb859303f6037c06c803d09b100ae0038bf503f207ec01d801900c2308c1498cc1000e2fd41f983e900560a3c67282db055e286a149c067052500ae01d85a503ee164c0fd80e100561362149c00717ea03a601d93ec816719143314007800e0a4c61185a50b26029426f81f903ee07ec03090a71a3a13144f28019007e0db2003c8331776007408d8293172607c464d8b951a9612543088007198201343598071016603a2003c2931846029402f800705921f1a5cacc9b172a34745e885a50b26029426f848321792f4624d8a22972b20cc5dd801d02360a4c611848923f62114672886723a21f9c6608843809a01c2419c293184616942c980a509be0fcc1f081f700aa001c09788431a3a131441982a713da23fa59ac63d0daa22462439278852722441498bbb1086347426281090906128c2508d4b1a6e4aec93648918b4a164c05284df05262eec2cd80e51086347402d800709e607e40fd80190066313c59a8d4b1122187c2948d64966b13142438af29087016c47c436d83fe313a149c0a506da0a4c033800a8fd701040bf429386da03942d2859b052613ca1b6ccc10092042404a80a5166a357c3f5884322420db23f5c5a50b26137c24a84891a96347431087eb001a19bc003436d812a04240248cc1166a357c5ca8c6f003a210c3ef87dd20fe48341578ce517a60db45e88d4a97a70aac00e85a50b26029426f836f06f600045e88d4b24da34748e98c9b0bee) (ReplayFast.packedGroup 6 0x4f92083c1070fa5305e21090e698270c547cd4c1180ce4bfa607c04d24f921160138844981b01448cf48e1885a2382605c5d523ad2ffe2ea88b497fb16fc9254bf9805e476a5fac64917f90bf603282fc856f187415b4bf1882e4e525f6c1d324890b3602b82cc97c310349b247c9883e1f225e4c5c125792f160209240977f01948b24bbb8806410a270cffd0ea21d643ab8fb486ab0d5427044c18c5613025dbc417270d2ece2e493d2975f12a495a4ba980ce412a5d2d0a3239a0a7a5d0c20d27d20372470c5d111c12e7e2eb84390f410f3623385c707992e66327854909012e4694584da961f107c95849a781964e3a395c7c50e5523ee5f78bed0b4d22d62df85e8914f13cc2c785e891270bc487848898f6a422241ac4191c260d92410c4031ad1185e30b84f28e17010497c46e58b8e0832332c4b109b9185e030915689a3132c26885a68bef019c24c8545209517d601c8203237e46a2270c1470e151306020846e870f15143a4437d8c4a46d209bc065242604da156c3370d59092603281378a8e138208bc60f0916235a002c117000a04dc5d9859b0b2617ac2f18a2882b301545dd4117822e04de02d813727d9055e2438a22822f001400381f7022e2ea40ab8483093e12645db8baf0dc2183c1248159003600e401d8b9d174214a45e28625055a0df444b92270cb62efc31b8671224e1c1c5e4437da0fe428486d80eb097a09bc06f42ad800e00140ab848309322ebc24f8bb70c1e09240ac801b022e00e45ce803b174214a45e2862500ce2ea40fc932d0192445c5df9227112e428411983370d5a1ca43c186050dfe1302124c499175e127c5db860f17521b842418ba50c7222d493a8b99112a40c42778061174a18e42418ba903f22efc46b82b100a609242388b9f06de0692125c39d2119055e5118005022e001c8e6852118362eda09bc00d0062002a075c02f0c3608c2053c06102ad001607581f903f620cc0538483000e0014322861d24fe229a053c0eb03f207ec00c8137000a001c8e780eb02b2029c02382ad17a2092a156c6450c3a1b9423a86608497049c12581f703f6327c690802106da01c413787df01c241fc90d424b83ee07ec36c824b04de038425e82ad05ae477441042ad990632d4010920323b5092e19e8c8306da32d209bc00b000a018400392d9114d029e09b84830496018460980eb02b232bc0268005000e029c6748bf9057620848bb82ad020a49745f042ada39e122466c41378496018460980eb02b232bc0268005000e04dc66e849f014e33a43328be1181e4d1209bc24b00c201a41568105026d0ab6125806518c606e4075815900c232bc02680050c8a001c60791cf00e633643ee90310a462fe46768ce90dca11d4923424ba7da03ae006800b007a03ac66c848901d60034005803d19b200e461e80051446127c61341f1843625fa075c00d001600e401e801b000a001c2d2859b0c8a07c412280eb22e6127c94084f302ae040451193ff21c608ba075c04d0c8a00ec01c803d00360034003861d161e03ac1258c35024e01c41b687df0fba09bc83f903123b60b5c25e91e718a5092e01e8b0f009a00ec00d800706fa1f7c3ee907f20620b5c093824b0a4a11846498d3b097a0db413791e6849700ec00385f50c36092c64f82ab05590df60938070855b18741f085930ce21b9430386cb17fe1a8c06a86a481d72c3c0268007188a323c68a80eb024e48cc11786170fba348469290310ce2181c3838d290c7e22242778c1683e3049c002800d001600ec0f885f7070e00f441a8893055a071403a87df21420df42928cf886fb0034005803d0076006c1be8525191d0df600388fb06fa195c1378d251a5a1bc48c542ad9a2a324c67e861b055923ee30d92c29137226c476815d11f5226e0b1815f11c5224e006800707e607dc1f492d922d61f1c17092ff11ee05740b188e70772248241ac005001a002c00380390c8a2fa462c46b590ce1f9c03a45f783e20014006800b007200f465a8c390a4a32e41c3c49f144507c6002800d001600f4003861d261e2c3a075c1c503e23452002c069000e2fc40028483239a306c07541f1834e06ac1c340eb800a2fc40038483239a122468c4005800a17dc65e804d17e233840f88d190046001c0fb81fb0d6a0034030812701d6307c0388c970fbe1f7414d907f206203848cf84bd252d1ad60028bf103f207ec35a8c970e9b00ec00c46b597e217dc0028cbd19c201340f88d190046049c03887dd20620b5c6a787df20fe01a40fb836d23b609bc25e911701bd17de0028bf119c207c468c8159007200ec6258c970c36049c15685f71a02012c635940703b6149469845f7800a2fc40f88d1902b200ec64b861b0072312c011800703ee01c41b687df04de41fc85084610a5208cc25e8d53066e037c31287290d5a18143c186a700d20e5e88b86fe81d707c468c861b004607dc0fd812700e20db43ef826f20fe03ac07041f1800e040e313803d229d009602688d6800b2fc46158893007a00e401d8005004a040c37081f109de0e5c30785f7244e49d464f8c530c6e0ab46bb8d07244e14a42928d75134e1ad22fbc00d112e226c85087e500e201d402581a70bee30cca0382fd106917de3a68c8a872f323c62286111a4218d432d8897113642843f290d300ea501467c81a7280e)) (q (ReplayFast.packedGroup 6 0x7dc3b8843906520fe40ba8c9f04fe08e48bf8206993f003400782c301fe0314103423988361af42ee84390f4a0ca40ba873b0e7e07dc3b89415193e08e41b591b30c3e1fdaa0ac00d001e03fc062813ca827286c1748a18a81f0d9c3838ce5a2ee3392a02c5cd0a71500e2068ceca8030054006817e911f10a444791ee9ce339c49b34eb39c7e07fc7594077976601dc9b1511d854a00fc88e53ff8786024292dc3bb012143d621884569ce3496c4134641a1ea190473853fd983e417462751138e32444a1c8c391058d4fee32c8a228e4b18b43924b598e2e1c6c5ac47d180aa1f4404453f981a205bc10353f5871a0f029f8c035010d4f9600b801501fd220620385b711010c7618e8456a72f171c0b79396a7c729fc10b89d2a7a70f9419d4caf883e32ba9d2c169276d4dee9d284548fe71fcc9bd8786a70b19fc9c2434987fa0d229d4c67f17754e5e0698208a72b0a5418f538da446360a87ec64f21f94e1e28a845f0a554e1638c877a98bb1a6c62e5369a76e4fa40be5063a0c619c497d536588420fe29a1c14d0b4d4cf631486a2a6771cdc2ab87668d8b17743038c610d8a1e92997c699248e1e1a401c58b10054ca621b905ea61f146c389530b802e004406d5303802e036a835c16320d54bfe01880daa5f717ec36552eb865e0e7296ac4b3059613ca967c8d923dd4b263838746a58f058c38d8348a587191430351218b8a1a5c2599120a06b155c81a525ba052307a8d4c03924b646a233ac70727be1d1a16ac2d50ce90f561ea833904f14af60af8eb6a51718a494552bb865e0fe295ac2a1256300ec94bc62304814a2e01a8240a5074144940d05d23dd49fe31182a2a4fb058c9d452798d821bf293bc5bd02c64b5292fc61f0e494976219830508a541ae8358348a49b004400a8086a22716f48895247854a0a840bbc03b02ed3f1e2cb84da971300ec01c836296d310747e3845496cb2e245b28b6897131ccc39b8b88a48b10cc1868888a4831ccc4ef523387fe09f2918c00d02f1488e009800d01b9486e018929ea433106c904520da39600d41b14bf989062fe2904c17106764e3a901c6c123ad47ee6458606a3e7188c30f8368a3d745ac16f51e78c0a18043a551dd8c4a1a928edc6510e9547461349392a36b34048da51cf881a0be433f88b711661dea71acf6f1e6a09dc71a51cb86c645dc11f51bf8d861b1c30351b78c021a928dac2df27c6094400c4c8b8ee6322a8b6c03900760da286fc5dd22da185c2c784bb19253f1e86f8bb28ceb028433a4d959f8e043c6ca427f8b8e106c13f51a38e0e19ac391519f8fea14e28cec5190b4d45e61b3917721b90cee8bb833b06c545de1b1862d06cd45b62ee86bd0966185a8b2c06503414546206827d11661e028a7c3650c5232f28a2c40d1ad144e62e286970f19160e2c1877e833701740cd50e3886a438a890d24b09b2446601e9160a21f10d43d7939c9873130c5fc45838b061e4a5f0c40d17c222cc61c50f78c9e1d1a873d04525da0e72871c7af1a0d365e08d8d96a1bf0d7c9db50d9a2ae003489d50c58b924edc1af878c86a70fb41a982a098c71dbc20c8c630542164c1ae878ca16305749e850a78c9a1b2a84fc4190e421a7c3c350778f6a0242837d35120cb32e43034b658e622d92825c6c9243e1944655504586520e62821c41902ea03441035039810e3ff40198206a067231c81488e09ffb00c40434e1ba2061de26cacd950236386a7e3cd95021236327cdd0f50cc6190c3d24f4ba1a2455c1524e1387da0a7a6c1c031011135de391836a914719b445186849aeb01548ce4d718c861d1a698c6af1a6135ae21791ee9acb3ee478d81b71c05357e32491930e8d356e17082db0c9a016412d4d538ba2307a6a7c0d71a97171c9254d4788061df2623c419188e0d8a6a0c69b054534ee3c693e104d709ac65c4d378cb21da2698c72d0f4934b6396921e9a53470c26e4d078d7a341a692c697218934862ee86bd0c2d152635f85489a3b162c9944d198eea099c1fc4caf81ae32ba68ad3cf09e5344601d80dc9a0f17743d14d0181fa48c267ec1f90656411267cc57503d933b638b856b259109fe0ba827e99d3421c1b245a583f61694279847501fd3396391836699bb41dc3424cd982da05d400c454983ee177425985c70a9133463168722999b109c5284cc987da0f7c1b24cc582d60062660c32d0e2532f61b28367007e08fa65cc4b90cf132d61958018995f171c1074c618e7e3182655c2dd192e0b82653c64f0e9515263b890bf0b4e193c38685490e950a4e2c985a50526137a651c03d0959324e1058c930419327e97583f8993700ec9804c9780be096a649c03901b9323e106820b00724552645c32d07f1321e2ff85fb0e95320e623836a98c710646314c77846e0a8a639c6bd0df131be01e846e98d717743cf4c6780b20952631c2a1069b0d341fc4c618e76181a61cc683187112d613384b498bb107c06b82a498b320b48304c5380764c0a627c67d2709312e382823f006a12b2623c3ed054d310615182a704c60c8261cc0ad04f930d635c86bb0c0d30ce20d820a985f176427941438072050a615c9a726851ace24a86b2914f1754453496b8c7225aa613c5ab26d1308e2e78fc6879b18ac1e64c1f885e4cba5c8c4b317212536177894c983710e49cb47d38446) (q (ReplayFast.packedGroup 6 0x13ac238801122ca003c8b580a700de1d242b185df21da1ed420881a108e6018427684e70df6195432f91c3069e0e9422380ff04d6417c3038f4f09b2163466087150be634427a7c01b0e92158ca1e47d383421f4a67ac5ff19e93486008832d04fe1a242e54c6f8986184ca04434f8022348469485cb04fe45e401f943084ff0fc4196903e8343018403785df083606840b882e3040e1efc82c843322ad06862ef90ed04fe106c0d086fb095a4294313846f09aa08320d0c27f08e2018427684e700de177c3788c6f0f6a06841a78a8b2182455a1a7c4eb22d60184223834f20be455a688c93312464d244ba87688343139c8e18d1109d61d248b58563083601849809155040e05b40d090df1c723ce40138f4e869f111c1a74d118b8e13621a7c41b03ee0184103820d069e16441fc80a119b131be20d87bf279217240b68c3284ff177c876827f02ea106c68886fb095a31bc1034d1184fe006c008800f083611c403084ed09ce01bc2ef86f10ac64f243da84eb208634448b581a1287b3d3c86fc1291f13437c486891b122624643418c229e9f374c7c48f4f1de2049411353c983ee1efca1e85c927921e32a1ec1f70f7e454c2e485a6a87702ac4e15439a3ce321c355543797120382a1ac0c900314c661959318a7ef17ec9fb5433801e003407f406f80de1ebca12d425144150c686e83649aef0dac86a8d76a85f0234a16c031027150ae01c8cc4a8534fbc003542794f6086c4e74e5988323962a12c21b138107c60f8898f042a272a0f8c22103e1508e0a487f098df189c63753cd88324f32a10c033198a0232a0fc32b06d5506e019836aa83328841d58a1e808b05cc02249f188020ffc20189f0a82f07740eb92e8a58b016c01a808a93c702b44f14357922602bc47a434d86ae0d324d2c77106524b124d0c9a10756268a4c1c50309ea24a2477c56f0ada26923e9c5df0fa6260c47e821511dd505631587229907106401e80411905454631a865a9a5334a437d50f38902180c28e503b814e1fc27a9c32b02d60542752d3db121e086c47a4a7985ea2862161c5af1a8d08e67a982c280df08e420d87a70f5e1af42ee806f23ae3a9417384f30b1e12ec879830f062a40f41e2903b19b211d410680a514f216ac110915094f329ec27a8a78a1e71af42ee806f09e6163c3d7903d227d3a9603786bd1d4a1ebc11c90f2a54b32d41fc50f38bba13cc2c7903d078a177427984bb0b1e106c879820f019640ea879ccd900b604ea81dc41b0bba083c19d80c507ca0cac19687a50032193c23e874a9d4b1ebc7d94ac383de07942a3857885872b0c1618ab29a9f0f943d24d21971245b487986250c3e1bea653c6030bf61c8a64fc69b1a9d1fee20d938f2076163c690406f8f5e01bc7d9841b019603dc07992a48973241451082ef143501be11c841b0f4e1ebc25c83e50876327c07b80f30ff601bc372c0cd0dc91fee20d812d254901be07980f70202106ca0a8171271e40ec062858d211a482400c815103b6178c037813fa8262882037d38f22fe05c40d381fd066e329c7528f4f1ba601340378469282e288a037c01f090611c403781a50fbe04fc3fd54158ac603cc07b8cd92829505e6e984891ef1505620d85df040e02948bf90ed282a2884110898705d22622a0ac5ab1d4a374c0de9151930e26444c4899904be1c5c3419150a54b33641034c9f897210ec64f50df920e13f451c4f539ea628c417789069ea70ba417a89088a9338e413b8f38897308e435e85dd0f4a12e42a44ca782e24e3c8bf81e68973106c07c80f701e620cc66c8c33040e163406284b90032484c95245498d7a17743d2841b0472327c2a480fd01f6329c7a94fb39f6628827a9c5dd0d7a1ebc11c87a5193e152407e80fb1a223d4a7d9c22312093d4e20d8cd90c9e484c103874b01ba00c42a281e7227d344620d84b9194f0cb43838cd906d634441034c9f8f5e106c35e90df271e44fa419c41b03ee18148e48c8a8e7f289427e89048e773dac7a982b11f6512e62388ca6870313f457942c385d62492136c567151108e635e85dd087207dc20d877106520fe416191d7070208e4279858f097209b48cd820c84db09b41878c9284730b0c1c085dd0d7a1e9c21c87a5283608e439f873b08361dc40fb832907f21ebc64f816d236a5054419826ca82b0b0c2ee86bd097213ca64fc3810bba1af421c87a528361cfc39d841b0ee207dc19483f9281e0e2c16f94171a3220ce9a88c61046e0a8c065913e870312ec64f42c38f4e1af42ee84390f4a08e439d841b0ee207dc19483f901425054161838102da20ca1c0c329083607dca0794170702081aa0bc26d0bfa35daa0ac1f708361dc421c832907f202843d386bd0bba1e94a0d82390f5e50540b69417283244fca0ec0cb0279505e02a8018a82b07dc20d877108720ca41fc80a10d7a17743d2941b0e76503ca0a838d283a44fe2ef913f282e2392a0ec0cb01ee083c00c858d02a1506e194841b02e20ee4a0754198d7a177421c87a50e761e9c0fb841b0ee20ca41fc8239282a05b40508832a82f088448754158652106ca07838d1aee17f48e491b502a216346194d77847e35da11cc1750472327c2c78c32993f1af42ee84f2847305d435e85dd08721e9439f873b08361dc40fb832907f2327c11c9351046a034415142398836) (ReplayFast.packedGroup 6 0x3cc2aa87bf08361bbc22883e519b20cea2aac98509e308544e0447fa88608d21e6c547287908d61a880a100de177c11a83170dea1bdc1878b3708fe04d41e690ed03e212b4066869088ff04b483381f0879b107440181350f8e4f240f8871f079a4f749f493b7017605b440185df0b023d2c932847f00ca1d141cf84f10aa92cde2ef80a1046a0c5c03787be8e43331407044f184422612276c429084e109459b4235814204f409d80f701e6139c11a841d09da17247a544ed89da1a5c3c1916d01c113b637d864509da09ac06491ae89db1074070943722da1c8483244d799b230ca11ac23500de448211ac0a108221ed411a80f701e613c433d800509ce13b409e845107ca2e248e5914f0c4a511426b90dc8e7737bc2438dfa89e3028411a80f90f6a1044278835100de1bec32a864518c64dbc65c8d290cbe0324608930120ca13ac2d5856306ca1c549e994470e7645e446388cd20521f543b483ad2692266aa23c98d042a2722631c0a10df6191411a80f301ee104465c865f20ca04f4631944599b250daa15c9fd0ccd1cee52a8a750e7626629e9c987146228d439dc3ad0e7547ee2b7898699731bec3da841108a20f9465c5179881a1df2662c01702f1318e208813d27a61142278c3512889118e27984bb01c10d46050806f0bbe118c37386c10d761ae437784f1077a0ee43df8351027603dc079843d18c64f8409e942b050e39621a8c4630dce177c278806f077a1efc360944705aa0d44a124ac3827a02822e5c41d286e03841f2841d007a09fc01d93e10b2618c48fd44f1a88e118c27884e9014203cc07b86ef0dce177c56185cb134e50922e5c419134e1ed482c8a8b07ca0fa406785cb285645e2561c4630dde511c05080f301ee01bc2ef8ac30822416409e83e51712331419d544788c6510e37782349f1329ac4708a84846b04ec0504045846a0112672c013001a0382609cd6b143515563a48af115b22b9c5748ae50e6615524c1c16b1305118e2ef806f08c62b0e3df82e32849118e05083bd062e04f409d809b01ee118ca1581ee88c710440508317027a0ef422883e5171204ec07b83e7013613ac2ef8ce51826118c2ba942b1585118ea15846299cb10440508317027a0ef422883e5171233940b889a72395339620880a1062e04f41de845107ca2e2409d80f701361ed40708ce5053650ac1b14ce599ca1bec4fe930499cb180ca158ce48a77173c2e68a9e8143028429d86ef10063e242ef944321d914ee45f806f0bbe40fc29d82e30f7d14ee81f81711f12154403783bd09d6079498481830a8e14ec4824da1824a044c6d0406380c63a02a22c5df21d9510e81e903ea88304546ca5265985e11f4932543f8b32168c2794cc9898233226c5c1270242362a7c4c8bf1f1207bc0b8903ea87b019424054318026003406c51398ca6181a235c03d08d541be6178480a0cb0fb419690649f1344e47c44043808611a2133c60704ce41ba9f3c5fb09014f2620e878ca6330f941ed8364a313005c00880dca2cb05240bc5139877a22fa053c0a70f7d44ce2e4878ca243177c3df40a78b92029a050c4ef0141437e2089132a18b125457a49b789620a3c26e40a180c202847c4831309d626dc219916b20bd3d2e66c820a936f02847c4831309d61ed420c806f1e96455c33d834f136d3e262ef806f0f7e3e2489f4351877210f41a84a79944229e44824f4f8c521aaa69dc67b0009260e28c93188143177c05088bf1e9e01bc69d87bf130640fe07f8904a077194c3444351883a1dbc0fb85c907f20d443c64f8985c63a927a7c0a10701260e1de81711585239e4dc88e68703260c1c089269b1b146c6724d77a146119c3e6862b06d134ee20e85c5224244e434b93dc9a431724833809b1741344631291890d5532e64fe8667190732f4301872293fb187c311836491cf23dc10a88e6936f24cc4918c2312611fd638b89308343068423445f3883a43122b2c5650aa626da021c043190517862f989048b4b1ccc4fe435388320d4a231d1cb03ca0cac0d2427f883a029e9f0878c8143178405386f70dea11c427684e700de177c3fa844f061a0c4c20887b508921f1ca199161014212b426e90ed0b964f942d2827f1a2207541cc8f8901ff08644e040a188e211cc03084ed09ce1c1407f85a5014232e4645860708c618ac2e58cc106c9344666091788feb3a942f0c41b014e1bd423984e70bc21ed42e4878d27c234ec33c82670631178620d80a708e201bc2ef87bf089e0c4c45f817124124c240f781e5065215440c18f890a77178427e8b0315f62b7428a88e10fea14ea45fc9050fa7087c4c241a1883605d401e8206814f029c27684e7034241642198617120a0d3e092811f025236320d0c1a11d4909ae2e284d8814f0684238847309da139c03785df0fa610443da84eb21da45ac053826b069e1bc42568627214a11bc66092fd047e35dc0bc814920761dcc344434f89d645ac05387b50822018437d865f23860d3c22883e508664f947a5817923950d3e27587490822177c223834f09b213742c8809b22c24344952434fa276172c1a79301198235dc0bc814906be4c3c45f860699830cac13f434fa1a20a92135c7d309d645ac05385df21da1ed420881a108e211cc27684e704d61bc469084ad27ce189c02080430b9643741b5426b8fa6)))) (q (q (ReplayFast.packedGroup 6 0x131c13a8b288d0b2d0c357933f16661a142fd862d114a2f542508b4928952f5602d85a3258a12040978c2e96932ccc99f86850c5a22945a186af0cf616642c8876f0ee212845a486f917aa51b422785eb0f7d2f5669f852918925194a354b4989861b4499f8afe914b1b44357867b19b61bec67784c3170212842918cde8d0b2d0c01a86d10d5e19ec99f8b330eea1dcc303823f0d0a0a3c66d86fb098611cc5c046858e4a00d411f826f0b3216443ba85a307ee43f4305805b09861a14452886524da4b4c600802d0eae50dc5ea84a1240d2d0e01a86d10cda19ec5998d1b0c26130c5a18ce3169208fc629826f19ba2fca5a4c67b0da2346c2618b4319c6016c01a83f507e2167c316944509422d24962801902624caaa22cd551a36312e2918d329687346c357933f16660b9c37d8b81094234cc5a1862d0a4635525a1cb33267e2e0417386af07d644e46258cbf20be0ac45a14bd380ae2f4a9a0c04d2229210e4308842823304640269340a7c7359c3a8945300011c9639294449e9f1dd43b78f4e99bb33749f1533d8eea1dbc99e54778eea1dbc31482910d5551d63928d2aa8e71dd43b9876f17a218a45f986070cba1a8aa32c3e30b220d6c0ee946502f604c4106547182f605f4065924ca7c700a49f1546f8e3a2b4aa36c75d0ec63432a35c75f19fd2b6e636839915b551a63b987710ca20e2c3a354678e2e2be2a32c03506b60774a31d24d02f943a61cd90e885971dd43b882cb214d50de3a894371a7d51366ae87511b094f765998a22a7330ac4562533f8b46164426d8bd109b143fe1b9844115b12d268c1920702a12cce2418b33267e2d249ee803500b6023487f923103c6495c9cc50ffa67e43fc5a453dda8c243fc68d533fa67e518459993dd1a354cfe5998483092e12c48bbc7730ee2345c392944d1a551c963ac875119f61c9469346858cda1b3c3424b4996664f745d8433d8dae014419e4b33890e2cca412c70306f617e4412824e966751842448bb9006a2ccc314862d1aaa3534241805b011a11742d183e307d616441f884d9090a130c6999183240e078c92b8c6d073a31348bb8d031ab20ddc1a18b48966751842448bb90906016c01a808d258a1dd41fa85a30ee60fdc2cc83eb0b220fc42cf913921fa181c11f8d590c9612146999183240e078c636839d02a2340c1bb8019265a4cfc59954618c464b0a3a7c7730ee2193c3a753eba2d64fac5d45443a88634343ae8cfea8bf008c96951398eea1dcc89c52a3a5463412a2eccfb1a361d7c693545b8eb634caa2cc6e10daa33aa668c7730ede3342a2bc7730ee251563288744a8a3514465d87251996514c3a88ccea8a71dcc3b8944ca8a31dd42d183f70b3216443ab8ccf21fa18b43ae8ccaa1ef1dcc3b890f6a89f12445da544d8c9e15143a2544b9a4e1d7468b47258ee61dbc39252218cb64884421472586ba1c92369c6d306795126369812706794b0e3ba87732585511e01d828f025a4552a22c7750b460fdc2cc859121fa34aaa21c7630ebe34faa1bc7730ede1c8a9f1c4c908c14f7624184b08e9f15143a753d387c60fac3b78771278b11443de4d718ee61dc46b852318922121c68b4d0fa462343c3af8d7ea4631d6491850ff8c5e43fa9cccd2b27131d6467d53539d4a4f8c48a499583e2265453f821313a5499668987591b1148ae932922b19fd2cce6718cbf07ea0fac16e8d510562338c68183e307d611442208b32a61f17ac8a953018a8e07640cf4c058eea1dcc31786069197232c6598c0519f5232e3ba85a30ee60fdc2cc8591119643f4303864b26021d646955301a44e1d646bc48cb8c5218b446586390ebe332a465c8cb25471d7c6b352658ec61d5c68752318ea23432915c7591a85486e65d8cdf245630724dec4c30c2626f42884cc5882e33128f0c2730461474602882af222938be1398e2e92df47444be868312dd4746340867f12e1472e20a8206a22b18e488a51af8b7e423a8d2c4130626115a8b6cfb3145105de1ae81769d97015c01991e0838f0fbc1f483988387070c70181c71b6d070e0e781c31d9541e619f83411dbd2236264802920f22232890cde3036a36e2876c3db07ba484c5d48398a1bb08644ea5065a0ca25a427a896ea0cb140c27e8b809e9750049d14dfba8624a8a4b3c5010a0e259a694c01524612afe3408abe998b1edc3c44cb9882e1edc22b4c9b917a351a561c2f7088517ce20b87b51a490e9e1d38442885b0ebc44743518eda097c4288c1e846b3d9438e9352814f017c85b40a18bbe08d403780a70142113c37a85f30f7d028611a83510bbe01bc3df80a1085a2b0a631c13124352e2607d91d0966f0ccc9874adf87e6001433d83e1054923562e09388852f00bc14b48338ba2235235cc41f23491a460c18ade8b970174740458180ca4e6223fc429278910b605d85c9083604ec07b8f4a86a308d405380a10f6a4dbc223813b09de04f4a0e80bb018a04ec07b842d01f220cc37d8c9b08fe197c391835088ff19148be8350885b2f4468883518836336465a836a867710b459940a78142029c18a941d04690b564ec8215133508d61a88554814f01bc2ef82350dce1aec35c833b083a1ed405382350dce0cec37786b90d761bac050847f01e60b5409e85cb04ff171413f433b846a1bbc1a880a100de177c09e813b01ee) (q (ReplayFast.packedGroup 6 0x413e2db8f4f8e3641325d0c5c908464d8c6928ba08f0f108434c878697431a645d04dd38f6a1a649cf46bf8d7e0b826ccc423041d33162088cc49aff277c9a64d438b8e4eca66ec71719a3100c97a4ccb8812413c7b24cc586520edc1b34ca386520edc218839898a315dc5114c4b86d607841b24c3b8a4a3b7a617c30520d930b6219910a98530c5c0484c258b824eb2607c413268d30161388e4c97f70c5c92d48dfa482237a5eac5d50b4d2d2618584ea8a5b201c43a852c9683104422b43838062328a1bfc38306fd2cf62fd86010d4d27764ee815d133d2cce02c92048553012408782a895e7012c5794b038c22196a579c021036e01ca563c41526d926b64d68123022236624d6ce670216374a3bfc40d0cfe16bc3bf494b84262612086c4c50219186637d82a316490bfe30c827105fe4c5246bc6591455232e0428a22912318548f04867a84a28a2351c67125f61a8a421c5c119891f9e32791868e4b344c3b18d5c8d0b1d7ca368d3e860334e43b18d04851f16642c8930e820f49946ae4025809a5122004d3dd001211cc6024009804a1f1c0338bd5004a44e4304800928c2041c599828f1a36338c01184c308c2049c36f92cc851f009489c862d0f8e0aac0049461020e01a499f8b33051e130c1808cef15e61d44256945319e50c06a2f88670fce218c41b80230db6049c1808075044226f2147c025227218b4a30945d004a45ac1c59474804b0024a3081071666009414786db0c161a1466d8cb723a2013460c88d709de348a342c0091666041ca308025051e1b6ca2f907f112e25ac658945111950a3e68d8ce3197e008c30984c3024e01c64218460804b0024a3081071666009468d8cbf0046184c261804d08c2219c3f3807128c2041c99f810f02363084a238bf2804b0024083933f16661dd43b886db0c16009465b896b268222541559031051e131c5f58c53288e17ec60c8c0f1a461b2c3778d2e851f51840838069267e2ccc57984ad0aa245da012cb33020e002436d945f20fe225c4b584c3267e2bfc93a863519a61bbc6634009a8c2041c59987750ee61a140128d1f1a9a008c262860f17ee00ec3928d610c96181c3168d670012330c42f8ce7051e08ec294875f18a20d6c682485f8c72049c3709220801300943b987750e4a358432586070c5a359c0838d1f004651846a68b330f8e019c89280090556339c61281270dc2012403887e1106e148c29483010ea234e4628843f00024a8c0f092428e4b0094a308d4d020e0fd41f586af0daa1c9466187c710be339c37d82e1024e03e4497485f804a1c9466187c70d5e2c02392c0250d0a347c2628bf728c23534307810700464cfc599804d268a235c612944719cd00963429461020e4cfc599877317a218a4a3b933d1e9e4d4489c864b0e4a13145f98bfb17c62f7c30780248e4b18a4a3087251a351a1699f83f507d61a1468f894b0c5251dc357913919b60b7465b82b1158d1a163429461020e4cfc59987730046217c6a6862928ee4cf47a7935128e644e467186330c9632fc6a882b10231217e083802300d2518434284ad267e2ccc3b8860f21b6217c83f9031112e2c0c448933d135a1b348a84891820e22446618639009a09341b787330e9e0002448d1390c5a4f8a342d33f16662bca1fbc4c315e5041ea30933f020e1a141fb8bbd17622f4499e89ad172e1b3431a8890935b4cfc3ba877317a218a499e86070d9a18cc325889117f5252e3ba87731a3e348c31488a58c96181a1fbc8a5267e1dcc66883f70eba1d5c6b38d7f267a3d3c327935087ef1dd42d183f70b32164469c8d3f0c521d4487e8d42914b2ccc9924685820e4cfc599877507ea1dcc1f58d4d1a362ee45e8862928ee2fcc89c860719c6131465f864b0242354416e82b1167a252c2508477010a34cc5a085591359041e59987750ee61a145a481071a36354432586070c5a35549928c4a820f2ccc0838d23264a1dcc3ba864b0c0e18b4a25410780b600d41f583f1114a1f1c8b588fb020e2f568928b01859250fa47dc05b0942495c046918303c60e72083c8a50986041c89c862d1a7e4cfc2cc85910bd6178c57e4107914a130c99f81070a4634f2083c0351666168c2cc85910b3e002429485231892337c60e810711f62c040ee835b28e21c9a580ccdf07c60fac67f845108822b9a452c4c30db619ec99f8b330eea1dcc58088a50c96181c3168bd5199630a43ae8cba9853332c02d84a1240e14a461d4c0183c602325eac63909861b6c3058af30cb6128444a8899206221b4277921b0a46142c677811518592c0626186db267e2ccc5808bd51a7a300469e933f0b3216442f585e312da044c08f8c29288e2fea600c10102622fec01485e313792f562508af29603130c36d87730eea192c303862d267e2ccc2cc85910ede2bcc57f8b0109421bbc2f48afd0e2e158c69f4b498d0a1dd43b98bb91782192c303862d16872f1c3a8875d1796514c5da46858da21a145dc8bb10c6a2d0c5d58b4911222e5a5a4c6af267e511ca1f4b438d0a2ec426186d10d5e19ec99f82e7114b1bec57f46858da21abc33d933f166600d45a1868505ce1bec45284c315fd2296173860b00b61b4435783f507c60fac2c888a516920b8460c87c723a232da5a4c12b013644ec043801902d2082a452c2e70cf60fd41f182a517d6) (ReplayFast.packedGroup 6 0x6bc31b86dd05ce00243ba87730986121c5c0820f0df6329430386490ea232a231bc00907ea0b9c1f182a10eea1dcc64c827309861b7c59488a50df506be3ba8773035d0ab602f80a70b22168c26c800907ea0b9c1f182a10c760ab431b8639090e130c5918273195251a4642463b80120fd417383e30542017c64c82730da50ab624382ac85ff00c404642ad8dba184c10784c300121dbc834802d1e9a30da107c6dd0c2600bc13991f8814f00243b78c9d1a9a1b84017861b090e029c1079275112e42841568232841f18dc31c800128d2330a053cd4d00121dd43b986311ace029c0d7c6330c0d029e0048c9d0c3600bc93a889721421c6c119405f820e00243ba83f50ee60f8c0d7864728d2181c3348be922fa182431086eb0dee0a8417f80a70c76288c02f85910b46136400486911922347c139872522fe083c2638bea8e4b168c2cc8bb1024e4d6c48e46918b22168c26c8489090a1a4469c940d17791a4602f80090b461664261820f174609cc9ad81291279083e00483e30b2248148bf820f0d2209cc381c27517b51a4600483f107c60dac3b789ef1656441c58a463b801232246758ce719b633bc679866d0c761c0c4278865187214a42448c3f16662eaa17fc1070cd21baca1f41af820e464432281af238619a45f4917d0dee0bfc337ccdf19b6148c67742ff87ea0fac16e86450cce182400483e3054219a436685910b46470c26c802500b641bc8bf82ff0d2235843378d230da7130c55b46918d22330c65b8bdf090a2232348c2b10ace2b1217fc0091a7a325465d8d3f17de0ac409082fe804b0fd41f582dd00120f8c15080250d221b4c242848917691b4e55a92a304e64e64661469180120fd41f182a1178234f43378493156906bea2983f107d645cc1d1864500120fd41f191c325122fa48be866719560a843048691035e32846428c9d1952317c65282b10c7a19b40298824835f16442d184d907e20fac1d18771035e333c6618cb704e6130c5968733163106be39281af00a60dec0008d79025209cc36941af98ea06bc638472595822ac4158866e8d2316442d184d907e20fac1d1876f1962339c6798cdb18ca33bc261837b0e2e2d82012c009196e347c5d88c911a4609cc012466f801232841398d60835f0ac41398aac820f1dd43b9866f020e35743228690820f19bc0d78d49020e362432a8a23092a2f3c8c2944c8cdf288c697866f090e3572337cd2f0cde12245e7466f8c8a34bc0d78d4900b6481c8be8c5b0a5236120d7c1071b121d5c6ae86450eea1dcc303861f0ea63612083ca23035e3574a298d490c9e041c3ba877300b6181c5e78621091a34ba083d4531a92041c2498bce820f041c0d78d5d28a6352432791c322fa481461d8d2e835f514c4d48d48820f041c68981af1ae236243aa85371b0906be689876f0ee235743af926523463612083c1af1752041c6ae872524ca15146a44107835e44e4329810707d60fc430f86211b0a34bc2918d4921720f341ce41af87d60fc41cd92130731041e1f583f1020e019c0328398820f019c08390f71b11041e0328d13001232b40838bcf0042334c023913510461f9464081b700da01840878c30820f344c1fa83eb07e219bc67b810700aa016402b8c3105b6334c6408399055e06ba083cd13020e302400483e30ede0fc429b8d8506ca1c5c56b45378ee61dbc29b4c09801232b43b9876f066e0d0492f8d848a6f187c39141078a6e495c08345379a263524604853719a644e43378d730c3a4bb493c86689ae71c946a446918c42181a29bcd7307d60fc4122839921ee32041228d491a2616642cf8d890a9e14dc3484d739a92344c9098c098eb636225ecc03300ae07440444add8bf61d12337cd130cde357493292570ec63522337c66f1a261dd43b9876f15ba334c5d78d890c86181c30f94671b092ebe1f583f10e5a43a256ecc6317b23022337cd130b460fac2c883f127c62ebc69784851a9245cc92b866f19020e746c48d7309b20ddc2618adc975f4f8c2d18591006e2ebc965866f0262137a566c37715994f8e6ae84911a92495c9324c099ae6002465683f50b460f8c2c884df18120a9c263827716451c2e26f870b213122c620780af1161228613888a0a7bb1dbc3b887bca7b302fca1a5211818a4842744ce891b5606a46dc49a393ba268c1d7899e93bb0ec41d98ace8c53057c4ee448f8c52123a074c0e9001545be008916e9c9b393426384c31c89393672684c51fa511fe398847ea7af1c5c2da8832a767098c18382e0a75b175c3cf539f8b2216642f7537b88721e8a9a6c40f0401448e2189122a68f0edc85653458b9e307a99fc433060a417a99ec0cb053d4c963d590c6a2470edc8915315a6f602421a8c42f06a14c3e07c82dea5f71bd496652f588660c3422852cd882a4bca951c009192a32442918ca4a3c30fd48f0526d819e136a921c489144549062da851502be08d2729c4c51ca548861dd90c0a4371cc43b24e219c4213147455089877a30a27e7c7ab21113f367e68fcf201e1d547e14fcf8ea21d7c7e74fcd9f9a40743ac900c9adb0c442098d6ca3c3002415051d1810a04ea8c3d3d927ad30ee2918c3a985b0c146165065882a1142627c403189d259e83284fb12cd1afe21d86bea2ef01bc68351518d2e4d8a885c3b708a941b65d986f50f19))) (q (ReplayFast.packedGroup 6 0x32fa1bbc5a30b3244e43e3862526b6353436f8af680db002464c80471a060ddc5dc802100da32fc02686150c9a356489a881f2142195c6aa8691891218ec68d464d8ee60fac3b883f10c33484c32783990e8d1856023837700da32fc68185f787d60fc45d78d5924262b6a036ca2317721854036824b8912346a036d1391a0631b40db804b0012326401083eb07e218ac6aa865710321f940368493021e34cc61085f70592092a30acd0324262ea42a3945b1ab1178e422886111150dde023837705c2340c2f192131ab21d6c9808d328bc70fac1f8921307350dde1bb80091932011c68183e307d60fc463685e3066e0d941b180ed0066346c956861b005e0e6465f80530466204c818913521ee35622f1cc6d06ee002464c80471a06168c1f5859107e2178c1a0833f1aaa313407680331a364ab41cc8cbf06e61854044813117e6136c2628a6e8c2b00cc00a817c8bc70ddc02382e118da340c1f583f1073232fc1b981b3135d0b8694882e086ef011c0048c991a060f8c2cc83eb0b220fc41bb81d103b20d8c626820b1a6617ac19f85e313f607fc9098bf31ab2318c65f839b06ea2d2a1bbc5991446011c0048c991a060f8c2c883f106ee346c30a8d330bd607a42f180ed06ca35541a08a628c2b011c0048c991a060f8c1f881df06c6313419f8c6d1a060fac1f892571ab20e74566437798da002464c8d0307c60fac1f884851a66495c0ef8d59073a0d8c6268377067e296224bcbf3239a3532053c4971445017e15d80512229011e511810700be011c053861500120f8c1f8861919c6326465f844f0c9a1a445dc9453091204940108d591a36089c31d8c6d03b6151c90e912c8c9b113c2d185990b221dbc3b88d33090a124c68d8bb900b600dc2f5864c8c33011c02f81070c321aac2488cde8d57113c14746198c2a186434886ab0c761b4e24a848717611aae24a8b428c33121ca298cdb19e618ec30c46918b46166493084f28c9b1f0404586f506db04c41b6463b8ee61dbca0a46158c2a338c51184950922121c5d58cdf19b6514c8c2910c8c331d446774615889e1bbc9ee4389892a513a053c04700be041c05383890dde0b2a1c4cce30712288c243849500ce336c5d5803718010e2666f875728d233ca053c05f008e288c05382e119c6121c66d40a7814e0b8658087c6814f0fac1f88ce3092a12443298bab19be50fc01b88fb192d011e02380a7006e4be4053805b008e0b84053436d89be11a2170c0370b4616441f8859f24de4814045815108d24f6426f4119892232ea053c04700be041c00480a702320ab44bb8c9904e63532156c009174609cc5de411982320b9c02c80a70dc20ab427786fb15790ab608c82e700b2029c15682e117360b9c1fa83eb05b61fbc5d342e1a87e1dd43b991270c562d0a156c6e105ce12540938b251276445c37d41198232029c0048c991a9a2ee436f8615024e00841188817106e21b4181843f25a212f428685df22a5046605382e700b2168c2c884df035e04646a68bb917e61b7c2638127165224f49f986fa8233029c0d785910b46137c1738059001204645de8b97098e2ada08cc6e105ce12540938118835f00240d78703193906be139827117ed046630c93f31275029e17380590eea1dcc3b78627239a1a9435586cd0dce40ec05382e707ea0fac16e811900122e9c6428cc7218a2f7a08cc0090c7206bc1568ba319422f6c24a82b1003a0462156c61104e21a445cb41af956a2ab424a82b11781029e0048c9917722fcc6a88cbf024e09c440e405980120fd41f1829f239a4782023c05f00121dcc05380591932346c0d7826f055a2ee4244812706da011c024804b009a30846368cbf09de0e24329825d1aa24d4407c86d912d10ab61fa82e707c6002414f826f1932186c017864d197e08c44099031055a078c0ee8d330a4a3132156c03100b602240958c2114463034242863f1a66514c6ac41af80be016468d80091932029c17381070b4616443b78771144612242428bb91a66078c0d782ad287e1f440958bf309b609c42628a38855b1b9c83141af87ea0fac8fb82e10dce06bc00483f50b460f8c2c8876f09b628320d7c05b07ea16641f583f10b3e00c431d81af05b6194c5d49251245a096c47d854e835f00c41f8859f0256026ca0b808880b3041c05381570dc200246488611035e09c45f58059196e0ab45d88691892a0cf6010885e855b00c465b805b011604040958c19222210fc9ee86e7287d01660048c91035e09c45f58977176200c402c929f011a078c91888ca835f002464886e1035e2ec424a8127004242ec40b8819106e21b43f2830300ea088428741af87ea0b9c1f18009035e0a7c01882ad1a46193465b805b01160404095833d1831193601883f10b3e2ccc02c929f24de054499642ad87ea0b9c1f18009053e00c42cf86e70c760ab432687ff1666016494f80bd253518ee3ba87710c961b2a31bc05522ad0ab617383f507d613bc16d41af8dc206bc5d88ab52462078c09482ad0dce2af2156c05b05ce0fd41f582ad0ca609649ba808e855b348c0048c9105ce0fd41f58cb705ba0ac419e8935114230640958bea835f0024648849500422c9485d86e72142348c44b86351605029e05380091922347c13983f505ce0f8c1508a18814f16442d184d900be002405382ad0c62) (q (ReplayFast.packedGroup 6 0xdde05680ab13e50db61b68fb10ea63f121b6c7550eb63fe21a2c96f127a250433e89428687004c00680da86830ff4216433d85d243c2180c71b10650b8630f908685974c444264197832e1e8215ac26327660c1c16d9055091e0a7a14cc263018203ec9c942978bae1ec421a87a0851f1cc478c42898bae17043d081970f45092e38c83af193508d624485e281070a2414c83f880fb020c03e801880e3008c2448070841f184c24486b508c106be04d80390455065e32490cd2101055633888a48233119406984da822f16fc2f740eb831a06449ec405f8e9626943a24059807a040c23780478c561e32012c047004a017c0758a2300120f8c1f583f1022e484c1e6839b0bf64c043698bc506c618ec125849500b1045e1f583f107321d3c08b863b0232121c6954119890e18ec9c4411787d60fc41cc874f1a1d03ae02380eb00bd04369408820820f1454076c5b5046903ae32983f107d60f349f5405f804a011c3ba805f24561f9ca2140b1a5da0e7412a405f81da017c0128047001203ac64a8cff1a2e44e405887df10d6225c915921318d22bcc5da82e119be489c69e84ef183a1b8408a850b2886130c3128d388163002464a802f0c2241fc8508233016218941a040eb804a011c00480eb0ec63232075c05f01da00940238107021a44e43b1860919f600bc08b80eb0dea1bbc6828d09098618d483440eb805e045c304876f17060b2c68486350eba49d48348d0d112e18948508d050d0603aa08bc6cd05963424367875d1a0a1894686410d80be03b40128047020e1dd43b8811719f6335c08c810d02aa1b3436b90a71a11055666b8cfb032e06bc684815515ea2f9a0d7ccd719f600241fa85a307c616443738d050542136413984c31645065e3ba8771214e2cfc68482b50c6a2bd460a930717cd043666b83e307d616443b787710dc204345f381550d82065a0aacd09287e18d4983411999ae168c2cc8bad0f8e1b840938af726b6249a08bc763004903b6023802500be03b438a944281db03b467f8d0d091644e43158cfa81db1d8c69f92310eea1dcc31586070ca248aa02fc02502320e2402f8025008e002408c87710ede041c1f183eb07e248aca2180ed022e4f12076c0ed06c6457a08bc6cd0012045c3b18bb519be325465d86110679045e915800919fe323466b8bad196633ec30893410c72013408b820f055634245fa830080bf009402380090232041c0aa81af0d9a1bd437783010c160a3c67f8c8d175a32cc684946d00be01344b586b301da305444b8be719f641fc850812d00720a5a147c3010b461644342876301da345c26c83f6835f041c3b787710f7616642c885ea82ab011c004828e80bf18e4581889520621844028805f049a34241ba83731af2484c63a411982aa041c08c86f5004a288c2d18591246200dc02d836d0115046602380251446046476583eb07c611440d7834308821d8c66f41af80120fc41f18363035e2b3a08cc3eb07e20e6450f81190687124467f411982320dcc2488c68851f0f8c1f8836315a206be147824a832f114486b87c082ab0094023800907c61dbc1f8819702aa3b2c1b186ac82ab06bc3ba876f02aa33fc65d8c69257e207c83f90a121a631240768d17005e03ac13791dd06834b4c69c41558ec6055400483f107c60d8c147c76f0d590556076815519f506be0048c8d0ec632520cbc04728860092058ccff068234fa02ccbcb175a0fac1f88497174d009602c810725120164023810700120fd42d1877307c616443b781af051e497c01293d30de20a840cb80b10686092c8d084d9068a0ddc2448cfb0682349a1bbc76f15f22ad438c82731acd0d160048c91193a12241fb434380120fd41f182a115a22abc24482ad04e6470c64842ada386347a0cbc34317562b4424491c319b502c60048bad17460ab40588bc6804b041c023876f0ee60a3c92f92c30c4218742fd86690dd619bc2d186cd004a1f1c033906f01f2065c1bb81ed06890dde2c885a309b200245d18c951922327409384930702008c4de4197804a1f1c5d4916b00120fac0cb8195236a006c1a28ba3192a324464e88ef024e124c4de434580120fd41f182a1068a12341bb8bc70912349a246ccff19f612345d6437786822abc4cf892100d60ab21a2c00907ea0f8c15083451a72347c2918d66868b09cc55a428f87c60fc44fe92c2835f0164023800907c60fc40d7853706c906be02c9285020e011c14783eb07c611449ee86f10b22168c26c800907ea0f8c08393dd0de20a8437585a30c8a016c837917f035e28ca147c7730ede0cdc92f828f00b6481c125428f87d60f8c228828e8687002466b8c89068233ba125c009049632346528343186d092e8848341068a310a0d7c009035e32245f1827719cd01b654b840d14710166023806d1446092c0048c991a06338c1f183eb07e217dc02c8341067e35546268ecb01da31b468d837708a232fc1cc90fe8bef016c0048d0319c60f8c1f583f106ca0d8c0198ecb01da02346368d1b20b20ddc65f904521fd01663b983eb0ee20fc402c8d1b06ee186465f8d0307d60fc46ac8497873641ea1bbc3eb07e22ea42428d330a8e4faa125c0091932340c1f183f117720ddc1b28d5506822b44125805999c6002464c8059155e09cc138849686ef2ee46818ce3024e1a4449383770bee) (ReplayFast.packedGroup 6 0x313673992a0989307e484e479b8f360a8a0e2c1c51d71310e97c909898834f94a19817c987f11c40124c3b8812101c5044c3997ea424a61bd17101c5010e233862b008530c6735810f1bbd309e01d913a9843139404c4b4783f246724d9c0370082079a324c77104c619224d7c41f0415252e4d9894b135d06660cc9266935f0ecc1d789ae9367252c4d983b1168d2d4e38d871716a52dce28384fd16e50eb61d68ad8983b163499b467186520e8a297c7170a5d0cee214842f067506e67dc8f09037237b232bc03309b5064e32b8670831f064c0c748ad883e163428c88ad041603440be4c1b862641da40dc81b207d1b1618292210d89306627d8916830f13d40c34c1589fa2a5a606c4fd14f5063e0c7801891bf1c5c1d688de9037206c4824c098e3630069a487330752277a40dd02109fa28922fcc81b0bf12fde60b80910baa07842f6481d8bfe20725fac015001a05f25f9c03328c52fbe3d98ba097d744649b045678ace1c6c3b44be7802a12021e5c82907952e2e38d815f184d2d9e056868104f92d6e5bb873316b52cbe5c5873316cd16962d28b2e97c708644e846c584c61b125efc3950e1e476a5edc5ff24d51e663cc924697a715dc99a48b7883e4fe2459c8b3116d2c6e82e8f648d8b1b24362933e942710ec8bb45a58e662c6a146c5a514250a06140828d07f12e065c08a9e96bf2e143998b5e979f05c40f44b278cfa19fc5934bc782de03448e540d981b22ed236bc3050d821bf436b86fe978b1dcc8574bc1a4e6302a5ddc6c117fe127c37f40d581aa34025dacbfd25f2426a36bc30d0cf6001430e84130dae098c865933f0d16191c64b86070ee60dfa5d8c0250fe12ebe3d891ae975b12cc3578616974f10e45d1c7ad1a0d2e6e96887cd23312e5e22e852a8caf0c2432b456f8ade2e0e1d8881680bf322c02f4b818e6629c25b0c56b0e2e1f8c53648458e3221125a5c3af1995018e89180630da52d0e21a8fce8e9b4d443a64b3f8b92374a594cd69164b41749a442678f0e1a6484f871f186a099c32e86f89647250c37c4b198f722b1a581c7b712b909ee052827a960318ac23343f58d6e0fd2579c5dd15e5034e06180d300312be6908906695ef187c30e881295eb05c44c1938f2422064c03c81e68d0b17243424ac5886a1ebc5624af38f421e9435e87c48d0b17743424adb831a06449084ac38e622b0a568c5dd032d016621185c900b2136c02084c108de189c4094acd80b649ca562c31721152b0e1d88766958317542f64abd8e2e1c4a2f6c5c10f6e17b2558c5c115612ad62b38a2295631ecc2f64aaf8e320ba42138cd0955b11a4233800d27cd283602d808893f71c54409428988760a224f9c5c10f7927be398919f23dd26f619483b918351fe63fc92ce8f0344143c049b78e2e44124d2c7b923490ad618382b4933f021409e496f810a04d24b5c7b10be120662e185ea8b0b104489745318a621614299474d84c60f7419782a10e9a20623aac755138d25a634c87a726c51a36346860692970eac1d683a91361250e0309048928317043c6493d82d2484249dc05b0946481249ac039260605e2493c3ff158523be2d78e5b269123562e191fe9197108c6904197886a105c2e28196916309a405148ad883e0832452c3e520ad160e45688af205223242c147d1892a1f421c6c1db071a0f0a44bc12b1ff9225636886db1f1d22363ea85888f0b10bc81745f78bee1e12445c41b0dc902563538812804f02540134865819a352a430c8cd11a620f442d935e909f0ebc2018bbb21c20f3c741484d8aee435a422c3af19a10e4e7b087831ec50e3e1c9838f07f120de0278095252920963c1837c903f00cc76580190292153a40ec6050d4d20661849054902f16bc38c88bd10b9204e21191328fff0eec3a447e789121f4609280748f2700d495647559eca275a3a7c1f9265a2b7a3a5c9c11296288215ac43704c60b6c128876f08420ad499681f925750ad6210876f086e098c56f90af05691c9610191a88d73269c35c40838012020a08cc5c702311c4e2dd88b08e07058c8274651862a194216bc04d05ad0fd63d383f48dbb00cc5e946d788264972369c431268d1a3e1f191e0896b1a3c25a46cf882e2352362c43b2095010e5f2804284cf30d413346b587de3302148c291136d1ace20293848d570b2496a469185ee4ea2343c4390d890f56207927c87970f2c1ea434d80120d32342c417086a065a33cc3310e25065e3d58197264919c621190530d42035c657889d188119be3d38d248caf098c62e42898f520a22328c0cf1a8119363b793648c9310ec1fc4615883e4cf2118c43b0c29009e0138d7b046118ee30d80708c3315dc2f846158d920b72305c4230b9241b2304c57121ad17de20e87288bc713dc51145a38bae4f022ccc5b50e2e155c64d45378ae217c2285c5cf0f25136e2e48d9889b3136413b82751e79136671882731c75125e7a08f6f04e23902247c7b9235d123624681c1039607346d5448d891a378c0df8dae891b07240de8eb08917122c24681b1037a3a32246c48b1b5e06a46de448b8382072c0da8da488cb07240d88efe87a3233c469882d10b648cc1e88442885b1a0c80a43f7a282435a1fac68707ea1e8c2c5859721020f7c33c43f587b60f9c840858f0cf10e2606080d100310e066ca94411b15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12442498df09b0b01940ce407b810201ec00c4d0b8c4a342a6bdc0b1073135e610081531ae707a40f280850af132760c8818d26591a663da8c29193a1a623edcd350fb6159a6aac31125e51fe606786a11aa909ae2ab851523de1fe446c84af10e62e5c1354d718f6a42226b3c30f0d824c3a6b0cb4727b13576259826a9aab17149254cf199e207240d98dc299e337a40d88f028da70edc19489fd0cc633c432186d28f0b097c176878501ca4f2c7384605a41a079204ac6050129352e07b93d89a931c0c9788d349a8310fc4334d3f8bba03e469f470b819a12cc238870a84ff1a7413f4d3f8d92475a121c4230b924dc41214cf9810a33e24efc73113be35aa35cc30704c61ae269ec0f923a1347e3c1914e8f871f0c68f4d39825a200a69ac407258d34ce20388810e3641aa697c881246e1c0a682cd05117534ae43a87029a4f01e400c4d2586524862493c85b075e249a691c2f726a9224e1d7889282d705ac0b980189a43172481e8d1fa6c6138c5d9426584ca4caa623c3690f06311a29ec5d10e6214f483a8d6890fb1744398887d0a79346e3819237110d345e2e087b70bdd14be28a852e821b10a40864d13a4e6200a687c6bd162e200c37f80f7217131663418c59110534363418883015e316662c88ce9a1316cc8264d0590e61c0a681d1930a3933fe8e2874a99fb1c6442793b507a133ee38b904c99ef16cc1804cf3928613ca290c6fd0a421bfa630cc61173d26c620d8c3302da484410647f98eda14543fc435386a6491a4c0c98102c626c2636c64509591e6e3cd83ed18d933be1c4880899d71cdc40b4cd9830a29ba4fcc15d02be27e2648c28f14491ce647081850e711c8601c8720946345bc8ac4939882a257a425c18514d51e56463931711991afe217879485eb0bd449c456594a60bdc518428f84420a3a278c3b725dd0a3e10f856514420a3c65585df086a1afc2ae8cef09e215ec66c85cd0b5a438c3548ceb09f6324455388cd11a21dac34185150e2e21d469a9311109533be14784f10d0a32ac14786bf21c613ec5328c8b154d33ae27d8a3e8d7f1afc4954cd98f562da235fccd9158a1afa626c185121915966778cf3121e32ec65581f12086032c53e8315189a11bc6758a6b033e06142b285df0af638942628f0a99e733bc0f8890f195641c452d8a7d19162a0a677c28f181e222235fc4fb153510ee1838771087633f413184190d7e494c078874f265a50449524ceb851e10e48bb4ce787622542147c221051d32861f683df06cd2e0e8ac92eb02f90a3e14788be8e731ce49a5428f851e222627d8a2a851f0a3c51046bb8d761bfa147c555082a32ac2ef828f0c2a491497a83a5144e15745c18749033e15ec4448aab14ea1cc40c28f189113328453b888914853286650873128052e0e9228a2d062e13ac20a855d25ea0e945c18cdf8e6228ba5c1c6151706500c519428f851e289a444c73728050a3e2ae85df11121d240cf828f14ee061439b894d8af63c62147c415062e16b466888d910e60a3c2e487b5276e1e240a9871527a10a3e66888db10fe17341478a75030a1cdc29e428f99a213d451188d91192067c2ef88831942032c8e58139027a15ec03d894d051d33464708cd0851f157466f81b3051d222618b843109d622246738aab191629a2673c43120ca0e942758cdf99be236446d88730faa339c53385151715339e398935899bf337c6b58a5499bf15743988d6b1706291266cc21513a1335e39b8a7699a706143988a76999303dc6644cd19ad6291a667c68116f9332603d813a998f28fc3418aa6922311c44884cc387fe28ca660c30f01f247aa65fcc4902f932ee27d8a80996f03c407a801884a3002412846158616098c30a80cb06990ad607c82b499671ab47cc4caf881a2ca2656c913043e2642655c187144932a68a68916994b13ec5544787a76e1dbc20a81f70862161462493688d330c5c3da84170f0e1a641528177054132862e791fb11be28d2592c98d164a29b230ac4150196185488e91ca993b0f9c4444c99a5c60d6264ac0ad287532465538883147d323627d899698ef08544ea4c4d8d2a31da55fc40f0812271a4a2c21513ad240e33e8abe86ef0ddc48180af12892a1e54a8501150d2d9e3758c4c8caf0be45b342f58cae040417a4155a326055236bc7b90dad2f3e1de8bce8b0b10c42c24c8b8ab2490244bc5c31099127624e927080ab015444b4c3b860a437a1a6d0c104c610cc1828adf08260d321e8c3ff07a12ce60d3862890bf125442f4b1f884e2932588c4270852295a586c42714a528361d5934920460cf61ff833c929b03cc66c46578cae2ce417c8b0c8caf0bcc1758b1e85eb0bec4a682f51621136e32b8a0c8487090c01f803b09b5195e018865682ab39cc0aa41a393e230ec0d1425184c609423a6c0050e9a2b7a644c4e11fe53216218910a974b428c5d282a095ef2bdc3304c75994e3f32638c6ff0dfa1874238847b0ccd31b6312836a986310c45e241159862049c08a8da28663104c87a425184a20cc407483f8984f0c141318413184d1d3633d802a86630cc4129874c869b0d3414f4c698c3a49fa632c58b2329318e1f68151226d317e8e98cc88cd717fc3354c5d84ca028a33cc5170e7a19e2613cc2f184e0a820e2d2b50549070e0e18ded038a3ee262dc5fb25c9) (ReplayFast.packedGroup 6 0x29ba5e7c0f11106231c814935b143608b462c8f88941b2aac53a8a83141a4d6c50d47cf84d6264420d82e301e228dc52084030f9d2e16078899105c609ac20d93091c4a0af45c28b97179e29ec0868a98979f13ec3418ae118462aa25cbcaa709f62a5a5c2ce3b153528d651a8a8496d31cc466b4a35843627624fdc9d504362a024c8c0f12849257e6c48ce5212e038246eca830436275a25bce5b14f90dc653d8223122509ae0788fb282e32a14111891a81e305c4147841104d62d2446e9245096e0dc49b78cab1d62324407848dd82e209ac46e936f192232344c848dd91ba05c4147826b18ee34fc64884fb132123760b8828f082209ac4af85df0f760dc49dd8785992226121b8c1710aa909ae45f817184d60dc43c28171239602949b58b852612286c15e82ed14551e161b8826b0eee10443c2910f062e4bcc4e1840f1063287c5948a2e8f9f28d45214785945609ac1b88a1926d608b450d877f05da233443a87848d4b18743524785938207fc67d4371a07e05c41de85df06e208b429a8d2513f62f3c0f284a10af10dc698483bd082210fc97a8371122e133627e8a9486e313ec2838c94857b28fc27d8a3884d709ac1718a2c84d728641de84110bbe40fc9b58a1b045a097c29a85cd0ac609ac6b8910f18520c5c4eb8aab25e607cc205876d0e6210bc6b5874914ea236446d87cf10fe4f0c0c183711ab63edc0ef80a084d709ac5b48a2c84d740fc2b18a19145a4dac11685150b9a14d450d83bd0822177c135832906c2347c15e89d51552102c6b588d911b62014439887f2786060c6bc8b9709990af6135832908220d841de8d1f231e0b9c9b5822d0a2a173429a8a1b04be0af44ec8ca508161e1215ec42f183e1ac446d88dd10fe20c49e182bd0306091465147858bbe2a642e2924b172e02940758879101635e2135d36b045a14541358aa90e62334446d887f280909ae4e0936b143608b42e683bd082207cc20584fb144a09fc517842f0d6214041a88a23064a021465e87850e2a19ec1354d398d7a01bc58b8d3928721bf245ec8bd22f1244605f891101ea4f649a780189a4b0ef46924b978b8a1e345cb8d5c96d310d45f887ab077a2da41478ed911cd356e1de8d7291c329d455588e115392b4607c8ad099831a0c33f8a94995301e465a920c88370ee420d4c9594f64dac4894b1d89664d6a568c6c9100529b653689ca93db32544f64a13a10e32f2395c5df14261caa4fdd38f2612462491181a4924724cc9a48922931b32ac2ad8dec81e303c44cd9033131912de18691ec84d31b0466040f1932226644418986817f09a407884b7017e028a352c6631f3618043528c64929b356c09d427f8bf617f413f4787989a239238fc71f237d19ce01a941a8b9f1cc458e455d895619a2147c22d1436261410f828f0b9e19cc2ae8ad109d519ce648828f1d06177c2e7828f0822157421883b708aa1eec64888e71cd61e1c83993b7085e19cc0a985ab13f620ca2aecc91051e3a0c29a8749033e157410f85df1cd6243439881851299173e1478411043e173c8f68ad1862e24122e7c28f043e32445688e830bbe32a44738e71204241cc2e78906851f08842ef913f0e220a3c53d4c85882232122eec7710bba483a758d36f1bd908b61168a269a631b8c6988764845b061c11649c39386276251acb291469270e4e189d7195e2722488c13b027201e49ec450b8d12492a116cc431436142c1168a25077a260c208891108e2349e51182798a0228aa116c81b077a1044693891314720864175825f139e0b8c0b8938f152e01b40528d6905da233c54a882d221e09e454c822d16524bbc5374d27a61240fa64cd0dd122d2c9648c821913ad251603f8d269223422418b845107ce028403f807900324f6499548df835e07b22e7c0a505d9142e62189110a16158c65585f326de22cc18b841123da0b5427585cf164a25fa2e7c5cf042a237c4e448b3928a2662285ccab0be6104450d85df10361784738907303ee171c1058c991cd610bc2ec84b30c2e1abc28588d9119245144594c9988221dc421a87af0bb6431c64c8454922324446558e83a6de155263bcc77132d22ce4c3821f120d0bb612f82ed11661dfa738c999043e2462488ce71122e14044884e718bbe141c8a64e6b9236087c4cd4c4390ce289a133c0a104cd219e4338caa90cb171c43280cd1885396e10d89d08ca3033c18a899f0ca1219e2ef8de910cd37b664889929bd3222c89f93091d49259e4b38ded0442086c6f48a9b132627449848e3b89f62a426f4cded043638ec6f489d49c7711c4718c501144537b66f68a7c9c4b260c9c7847d242137b6a128de9911632aa6e9cdd305e20ba451f4dd395020bb451b49678bbe289c89f8ea505c64c243e2856312cd106e194841b02e24e3c56d8604970b0c5c82c83e5077a1044904496790360bd418f8f8b0aea259a5b6c0b119452c562ef87119116265219ac711066902ae05580a916292d6e3988b5a92c31cdc4b046658e6e2db22ccc3ab0b311946067869b0cca194258ec5a50e6e2c725b1cb850e6e2d8a2ccc7370b31370e0189160972f1c545cb4daf80fe0774974434b9eca1c740b1834a97b72f6c28e4d99831a4baa6cad32b21f204d2385c5c70e151cee248873a9b170f7495b4d89802200340d244939bce06f475a4491890a)) (q (ReplayFast.packedGroup 6 0x1f642d7843504f2288c0428575271622040b180a50a66117451284ad0d4a13720cbc1651459060e0168183062e065c966816500de0acc1c982ca832f05940168183062e01b40cb83bb032a10c49798cf907ba0e7439685ab00de28745118a2d0e324eac46687d513821d940b184870a65065e0b2819683070594016806f0bbe089c9b784150f760d840c18b9707271014418422782ca01b4016806f0bbe1eec0cb83bb032a10c41b0925b07ba0c2c1cc80b100f20896a0081e4832f01bc4e182b3081620c41654165805a0404037841702ca17cc18b92450f6a47b49798c290fe6065c9db805926c62ecc0f081dd03a61c5433a8f1b211a0e4c7ec8f491c0640040178226832f28740b883d70e36300450f417195323024537416781f2255a0b2c02d00da05949b78171144a13d427d8a8c82cb01b4016806f02ce176c21a8bf10f56065c3d083a50e5a060c512871b0ece059445d418394ca13ec52f4167805a01b40378167044a060c1eb871b180213ec53943d793b215e453b42258776065467c8d26830701b40378167143e1c6c1d4832718022a644ec85c502c634d4699883f014a214c298845d2131059e532850108e22972036c02d02ce0c5c112806d00de060c56292cd09ea288c8e882b30596220c46380f920520f5c54f88ef14e10f5e15e8cd114ed0b2e5558c0914e90ace5338a69195e29620c1c1830566438c29d8883118e40a49c589d113b214548f783d303e90ace4eb8d1b1539095e3b587170a2a358c165422580da12f4016810100de105c0b38317248a1ed48f692f318521fcc3a483a5044a4edc02c9363176607840ee81d30e2a4f7c7ec8f492002380c78d8257005e089c1c9422580de287438d84250e3610b44ec89df1389059e444806c82cb201444389c080db00b4037816526de059c0368ac5062e4b3452f8a97153223bc537406d82ce00b40b2936f0d5216ac0fe8101087e069c0378a5f00da2a5454b8a910e3a14544c8867f119a089443a8811150e14ac3f080850fce1ab47084167805a05949db81530d0a059c9b785ab15222a6438d8833180210bc5378a4d06164b320b3c06f005a4dbc52f4165805a01bc0b382b3030605942d5826b17f61ebc29d8a2702c61c0c28a810710e22aac43d87310a7105964f3806f005a059c15981830a2a1c6c2d58101005a10fc0d3806f0eaa275c4668107057a089443a87d502ca2724407852b17f641fc3d790db243627620c1c5ab138e102c53085df14ce27fc46688d110ea1f543ec852f03fe0f5c52c83bb17f635e43d7818310fa29a21ebc71716524cec53483a50f5e30a2159c06f02ce00b415989c1144e058c0838a2c84d7058c1eb8a9d04d629c21ebc1630342041c53a42b38b56299453389c714c20acc33f877f157e021446688cf10ea20b429781ff26ce0f5a0b3c167005a105c4e0847907762fc49c88a270e0621c48148c13145d16b6219830b01f2253223cca27085b068450f442594e2300454f43d794360b0e18591aa856729942808a5c83eb1c6c2d6876b0f2a4eaa0c3c71b270d00b60168a2080eb1a0c667402d943201d40c3802c82e34edc83384791279059e0378a1c80eb2194512402d90ca05c45128563144e088c2d5806f0bbe182c016891912160af41258425121900b63058865284a07f403785df005a13ec03a84f5144601bc2e685ab07fe14540b381f50ed60b0c38b8683118e23344678875105a14ac16584c507ae504c13e41f587fe29541d7871b05d2097c19e8857105221cc29584c3098a09f20b3c30f1a7901d635686a9154e1f1438b842c805b1ab42e682230b56069c533876b05861c5c28a88c7119a13d443a8a230a5e0b2c2958085005a07d45e18167056601d2305c2230b56509403793b702a6182c4858f4f075e21e4439885b11760cf481a8d2d1211182e9db816915f213d423a8a22884b1cb421c8af2874f10941d341718446182c513853b00de158c0b8847f12151efe7a78a688c171f0429d886500de177c2d5860b0f7e1ab42b187c3141a0b0c46388cd10ea1dac38b8d81059614545134a0d95562a7423f8a668f87297c548847f15310b0e441946f0585182e2d59425276e419c0a9893d00f203dc09d830f0c162c4438a8a2f1066289a3e0c86500de177c3e187c10d521ab45cb8717198240523e1c865284a01bc2ef87c28cdf108c33749ff9ad2299a432cfb300fa5092299c71d1eca440c299407d8dca0f7c6a18169272e03349958d9500fa21924c8c06f0efe1df438e8a6492e7063400c45659ba615923e7c7cf14b5219e0bf81f924791f3e10d89c68e570ddc4b9455b885e0c02171c71b05c50af62ad82bc8af302bc19383a91a65106e398873713fd0b8e1d4933a857b0ea4675426b87524b7a0d0c3270341041e2a9810683430ea46a4406f8b5603c4037913f00de1e1403780f1162901be13589910ac6106c98482e301e201bc53d8a9714de0eac38b8c9b0e6e310a037c0f113224c2413585630f9e0af42ef872b1446068422f88670af201bc7ec472b88360b8c9c79309207a34e42ba8af4857b09ac4c8938f0f9e106c98482e3014a03c415e872b14f62a5c0368a6f152a0bdc6b483ab0cfe0f42395c0a5172e13ec3958a8118b2286a3e7c7cf170a26449c780a5207a163c2c5826b08364c2417180f1141a10345e78a991652) (q (ReplayFast.packedGroup 6 0x58210ac215034e22fa10ac165130a1b14016416582ca177c10a80a10d0a0ff210ac1650d0a40fa0b2c21502ca095c176936f1381085610a816485db0bb40b281a7051e087c48542ed82ca0bb426982570b8e07dc9d588cd10ea17742898b8a89a7246410f816485db05940d388e682cb261417684d321c640840b244d3814240fa176c02d21c6134c4c4802d083626644c3899711ca0bb446180a520e632b2269c02d0aa9106e9b78160841f083c4524227a34a0c4c1f38226851b106c14644cd8a0e133225bc30920bd082639384d3041110ae3728994880f05744c0434d8e621cdc5ae433b82c60cea1a3c16308be0cee2968886857b2ea46b342b388be288a130c18d253105c61878d6701f247445d440f184c205c40b080a10442085415985af01e24dbc4458a5a81e3058405085df132a271c078828e85670acc9b793bb04d50ace2ef88b30be626520b8c17119160982135c2211505099e9dd816082e30584050826704c208840b0817127762a0a133d36f0be622ca078c0f1019e0d32130c0a1130908664c4898f075e2aba0b8c0a103e10586050878481970cec59d842b16b90286016816101420c1c69e40a1819600b40508533062210d482c8a1c819702840b080cb0b6200b40b88311057a2d0c133417182c2032c0b881fd04c105c60b880cb03fa086c0b18cbb020e08620b8c161019607f40b8826188e212da0b8c02d062a058404280cb027a03fe0528d2e814300b407f816101420c444cf80cf02c903fe05080cb01fe09840b8896684c307f43e741719436028406581fd04362a045428d5311b2232427d8a6d043103fe0b880a1019609845408a49150a2a0c07f905084c3086c06541718142032c0fe8777043213ec4fd40a182e200b40b080850196098415e826b0142299c2078a59165229a2135c02d04c20af40b08171019616c4133c47104d50986065817103fa098450d87cf146a08b46b588d911921402130c1610196086c0b881fd146a23745248471085e414494084b682e305840168085019607f4297817104ce1f3a0b8c02d02c2021418a813d014a14bc06581fd08e234bc25b4161944605c4016933302e214cc01684350622416450e856d005a0c44209843508a20e945a18c0f019615240b086590fd22d0c51641618196101c2b6802d0622104c21a8451074a2d0c15e8c0f03e60acc539832708562a9c3b5871920a2205c88988c7119a1cbc39a8161109220f43ea8261068e1da485d86110bf115262b680cb14a619643f48a548a771f5469b45338196086c510417182e2288a280c1fd043629b446e44f5864e1f6a0b8c53b0a6600b418885df0a0213d43dd817101220ef453244f5805a140427a87f9152914ee29980cb043638c45404533944600b432884f5144914be18a8698819700b40658315138230aca0e450394221fe450b40a18142422227ed0d5166d0bc621b91ea81970bc401684130622270461580cb040e2f1c099816908ff099487c42f190ca0bc4222ccbb14f50bc6a12802d0196107c103816902a6269c45b907110ca177c23f82f1154e2a5438e85630f8a1ab422284c51cbd0bc60169071116e032c4d386b9083e081c0b4847f0f9216a42ef82f10f8a099400c80f712de288c334846911ae117c7f142f1952e293458f82f1108911fe0168a5f04ca13d400c8a2301ee25ba23cc30724b111162da8532885b155c23f44258f1e2d6a1a5c40706950ff62aa8a2887b31044369435387da0d4a1ebc5b50a5d0e9e2e88738841f515c10743938e32213a05bc4c3016d0db61fe83a686af16dc858428180120a0219ac3fd11250b2e20a9390857b104c6aa42b384de00b2157c14f0669099605e826484af069c6484255a40e207a113c421265d083e1f68bde81730ff443040b78046083a001c0b9000602da10cc02d284e1fe446e41f586da00020b8caa9154e177c3dd925b11de29ca0b3c663095903fe82e934480db059c9c8402d94320b2c238817100da00b40378a2701fe07d45168219020e054c95485c70e7d086620685ab13fe1c5c4668875209a054c27e92a90b8e297a0fac02d01fe05c40368a2700de1ab415989311216041c0a992a90b8e3d944668875118e154c2e6871d0a2a16ac48982bd0d0607d4486825725f6360207fc17100da289c07f806f044e2c94083816311e905c6036802d00de1dbc20b82b30f6a17cc10c81f7276e419c5638ba117660d84465922304aa02741aa83f9086a0abc0378a1d0ac613f40b842af8ac624843b781f720ce1ed45d0809d082e2ecc9db836106aa0fe421a8715158e10141ab825f072611140f08f8b1ec60abc73f43938ede07dc83387b51742027420b8bb3276e0d541fc843526c619ec052809105ce09f4413902912450d5e4a78c01128d086603682cb05660e4c01685f301be1ed41ab89e31806301c2b18e510aea10143da841704322f8c9228361138a272412f832705c610ac3ea83d886af01b416582b3072600b42f980df0f6a23d41ab85631ca234bc2ba892a872701bc11342b39456141c159431d8f560c72165ca230a060ace036890484f309e42a482751c5d09e67a38c051f09089e4858219138d065e6c481e48307237c0f7416787be059a036c563030600b4871802d00da4dbc0b2ca2b09f62892036c19700de01b40b2802d030628744e093ab11a2) (ReplayFast.packedGroup 6 0x90e12f82f30bae1c645f091cf14f602949cb8bd31769087e2e180ed883e082c061c153014102b606e8075121e242448b93811236174458d8c1e814314542ab80ec80eb01d452a80ad01b901d606180750142087c12182ef0682235455542439232087e05080ad9182030a050c02d1546030c03a816505de0d040168aa512d219bc3d38a3d15262ecc9b180ad0e2a19ec830882b10ea02849db40c3843e030c52a421f80ea030c0788aa7075e0cd442c87d50e36155c3b48659112e2a3a061c0750186087c9dc822d844e295a061c0750186089e2e8842c818701d406e93b702d2054c9f4842306f2172421f81f701860bbc1138bb326c64e541d785571eee227c7c542278ede0cdc29a87a915520cd442b88730f7e16cc10d8a9881874ee448d40758186064c03a421f805a2b220c9cf2701b90596016892c80eb030c03a8165043e088c5658075085e030c0b2821f0446171c954815320e6029481085d112322a9c0c98a408447171c954816920e61e3c29a81f70ede086a10fc0c302ca01d4016821f15910886384851c843f00b421785c72552054c83980a52042174448a8aa1147a064e1798c1f0aae1c6c180840511b2277c2c383cb06a1059606181650326295403a80c302ca064c4788153085e33dc54b4193866e1edc0834165805a01d4583802d14a200b49db8153085e33dc54940c380ea14d4061816100de2a0c3d9915082c34e5c2e3878f03ee01bc44b91af176a1ef401293a50435030e061816112ca00b45bc8b75112e13e45b74161918201ba061c075066e01bc0618b750f1e225c5b78b9b08be1ef43568b531fdd030e9db815314f629242d9855a80eb01d40618165161641cc2e392a902d214d40fb876f0be6086c0b04165a04210540c984350be60c72061c02d00ea030c5bc896516fe4ddc2eb8b7d17a614145b740c3805a01d42e3853503ee1dbc211816516f60de49db80c302d22fbc0168b7b043712cc2ea85a7042b340c30b4165805a4ee45754107a76e05a49f48bb30b92401c44f86cf182e024206ec02d145102860a98d0880eb00b403a80a1020e0374871816481bb10540fb876f20ce4edc9f487b501ba2ecc1b0809d06aa0fe421a8f2702c1041e0168107005a08544608b7a842b235403740a1805a02846078b3f02cb3c9c5c740a1805a0284083cb7911aa2dfa050c02d1ff625a45bd4075814201d40b28106832700b49c08aa282cb0cdc9db815302ca1b3c016897b171a2e1c5a28b310b66101412f8657105621d47a741658f56348203ac0a1063e0bd419b81650d522dd4590807516a632ca0b2ca8500de1ea469040a18142041c9db90ef02c21edc5fb4161805a2a92083c0f127022c2a078c02d160d0286541802d14fe4ee4542406f95d600b6016821b044201bc4bf80a102c2350c078806f005a088426940f181420584037802d044210fc0b285df01e2265c4ca899b1bd2099c8108429131626643488986814301bc45f402d805a01bc0fe8554805b01bc2aa806f005a106c45f402d80de44fc0b0888b14b6350c0a9802d0e1629f2016c107005901be0508214805b01bc0808193043e2c940378193043e26e40c9802d04461ed4113422380de064c9ed821f843e088c4cc8223005a408460a42238202177c2e48423044608b42f987b5167e32ac647857b131a044c73f422d820244fc111c02d20422cfc606419380de064c08085071931064e03787d305da1332037c193044601bc1298193044601bc11685f30f6a095c0b088e3005a089e11383bd183508b60c9822304a201be037822d08362462116c22d00df1db42ef8267051e2cfc2f992450f6a01bc016824304ae32ac5d988eb11da23a451387150af623cc217840504be277c7a48d451ad60ce44284299958622e445d902910764d743c8428f84ce243a129c901014222ca111c22304a623da135c0f90bb211f42598d610271094e050855484a3177c47e80a11329088e1118251083639c420d897d05da13ec4b84251844608b64b280a104d5088e1338904832705940c9822d13b2087c0b28aab02ca088c59f802d133508b60b289d90326087c0b2822d099a064a116c2ed1335088e0b28a84832705940c9822d0446064a116cb7f0836285a111c0a102ca099c16a419382ca246a069c1f70d82034a06bc0d703261a8461741f1883e07dc14c86c10612098c21b8bc5096e094c12893510541034e2ec932301fa171c2598c3f168e11ec2d380d30a2e142a0b2c22303e201bc0b2843b103505960f8828f02ca177c111822d01e21fec9a941998332153a111c1f102ca177c11180a10e220582111c1f100de05942ef935320420dc42ef935300de408422241f1844602840f885010442262a280c1f102ca296a111c1f102ca296c111890a841f340490f86c9041d134e385899288571c2c6a1426b84d626ea176d021005907c60b282ed0142177c0f8899485db07c40b28ea483e307c41338165227e00b483380d712d20bb41b8c22318320dc2176c1f120ce059489f802d12d2035c53d8b7309f6258a10cc14902f9085640d802c83e308540f8856f0e5a095c0d381650bbe44fc21583db15e508560f8816504d507c60b28215043207c48108161227d07c60b281f08433028440d8215805a266410a81611a7e05942d7802d0432261a10ac02d227e05960b282151a7e)))) (q (q (ReplayFast.packedGroup 6 0x5c6011860f10bd05862e18c3281ff289c6a080ff02e2090c2eb8187075e092c1748bd32772288c10f8d0502c10ba617493b91a362a5a174c3af05ee1acc33f839303fe0f42125c0ff02e2090c0c383af0bae092c5e993b9139a1d5410f82ec849703fc0b882430d9a09bc4e786810aae0ba42bb84f71399061e2eb82f707fe061c2df8bd3277217ac2a88a5d14ce087c4ff86590cfe166446688cf049629620c3c6cd04de297c340855705d215dc0c342e997921aa4356821f1ff1092e3ea87d7087234c2121c0ff02e228741d782430e06352443c83cf124d090e17b834113d505c607f82ef02e2090c12582eb27722a9a125c5d70b461eb496091ff26ee45a430c85510b52092c5118a970a2a0d1a125c3af10ba092c469872d0e6e216c5cf833d148d090e12182e927722852174c5d722d2275a121c2ef13d20ebc2d187ad258247fc2a885a910ba092c469872d0e6e216c5cf833d13e905c607f82ef05e6090c0b888c1155505c61a082e9118205c452a42f381fe0bbc175810d13b10bbe17782f32772299a179c9c714ca168c9bb8a451a1a297a177c2ef14ce230453242ef938e29a43bb842923de2364464821f206d03fe51382ef01fe28b2177ca1d05d62702176c8cd0abe14ea175d0511a56233215ac02d13a509ee2df926c844f0c5415a40ff851e09ec07f802d1452170453287f9109a297c0c3c4f714b903fe11382e315522a7c0c38a5713d603fc23c4187805a28a42e08777066a215c42690d710e615443818503141e16cc0c342e3805a4ee451442b5a65a04f2113c02d1452170411382b5109a2a2215ac3af044e2a6c32c82eb056a0b8a175c659075e293c2b3921706690b8e4e884f514e109ee13d8a3285ab00b48e38a2884f700b4514827b2772290a13dca3b0ba209ea147c02d118228a213dc42d1475099e11c8a2284af095c133410b9bb6042c7344267991213847df875b2015095e38a888509c23fd43b08fc084a701bc51393c722d909460948f7284731cec248849509123f4210fc7170e362b5a091c1230222367a107c6f1038907c632c8aec81db0374061c5c300de404c513406f80de02e69df80dc80df01bc50e40a1861207c436080fd23d501be05c806f01ba030c4788153014228b2061c8f102d205bc21987b710864dcc44f85f08173288405c806f01ba089c2d18a2e8173083c07680b9043e030c10482fb0485087e570890d047229da107c0b901da0d34542821f14d50826171921706d903b607680b9041e2084423820881db037405c820f0eee1ab43de8b530812170c0768a85121e2a0451b87310142155c2da8d6905f219fc45e8153119e41e48cc882d04f5090e1138aa8841f288405c80dd041e29e41a08a2e841f01bc21b85c303ee107c13190210416054c107423985f60d02107c3af0e36082445d883b10e60d247a783250b66193454b420999be40d205cc209047202e406e806f041e28ac1d782fb143219fc67e86b284132bb411c8719017203749dc85c300de1ab41078ab305f21acc46687d50646082405085571e7a0cfc7c387690aee1964572423981ba088e9dc8a2c8173037411189250472245c48383af0e321acc17b867f07a24ed405c423981ba4ee4498422381ba01bc107c53503ee107c58788b70c920054107421f87521c6c2ab85d11fd1086e0168aba820f15043f8406f80de03749df8a4501ba01bc10d810711e2054c9c093bf048629a2083c06f01ba4efc53380dd04364e0403793bf14d2041c46080dd10862edc9df822309c5041e06e93bf04361edc8108b3f020d086e06e93bf00de087c10d8251021a29a210dc21f047203742e193bf00de14d40fb8a670ede4edc83381691182086c53284ff14bd09469df8a5a847303749df806f1215087e06e93bf00de175c11c825104a6087c12b937717a629942828a5c84af297c4618a32843f170c20f820b02a6155c10f882084a7094411c80dd0bae4efc0378253169e4ddc5e98b510a0a2d32129d3bf04a6230c58942538b724efc9dc85c3083e082c5a9815323fe41345a888750cfa23343bc425181ba4efc9dc806f14cd08e606e85d7277e4ee4037895b12a2100c11c893704a225549bb939717a625644a9867f0cb22ed417480a520c220a44578bad0dc5094606e93bf00de256c2018239126e16e462c8883014a23348cc887502a6446c826423981ba4efc037895b0b86107c810820b12aa446c0a985b90efa08b62ab821fa2060f5a056c02d14c501d640e851c80e7120c039406f843e01bc056807516222d2c177822c843f02b403780c3844e246a056c0ad11aa030a0b0c55f1a6d030e05685c300de01d444b83af0e32030c4108557084e2c34466853b1495030e1d7843f0142332c0a989af05e902b6016806f00ea3334528891505de2d2a037c0c300de3c9c056411d8e622582061c06f015a01d44878a490e32030c11c8a3704be2f8453d9377150a10bc58d91ee818701d410f806f815a01bc016833700ea04743bb8b5914a2245451e82eb04be2f8454985c701864aa208ec02d0eee14d4607831316b21ab4966874902c23e8c48a8111023a048c7428e5d0c6e385a0b0c02d16c902b603a80dd015a058452440ad81ba02b40b08074848710bc9eb4161818623c2056c0ad01ba01d420485351502087c51b8243150a17440b093fd14f5) (q (ReplayFast.packedGroup 6 0x1b418580ad012102fe1258e34815b0c2c1698549086e41949c883dd07c20f8c1cd839d05b202b405f810507fa03ac6cc89450265041609c93d9029a03c62df84b317a902b621b939107ba0e6c16c8413082e066c05687b901e203d608280f4843719fc33e8ab681e310dc1858b49027604e401888fb0d5a07d2056c30b2722105c2098b49086e4194078821b056a02b49c583008a9310dc91d42d385a649a20cdc6e70d51046e137819b0e5500a601484c50912046ca04453b8c7a48e2299c1bd03623a5a297cdb703523722203c40702be27da023c46717ca011a296c69d0d1907ae3e68469006e07aa14fc29f2516048a28cc41905461e6c14f4517808a416a288cea7037a3752213c4271435142e7dd84c71c7d14263318c6d0cd113ee1e384fa875b0ecc1d644fb93463a221b1c47d08ea15f217ec2fd21c9011602280dc862b36b42438db086232da45c04307825e2b344014291944613dc142c9d504262a02140cfa9098a390213dc09921e508e653d8213139d08de66c8a90808b471402283110e95059e51186690471011613d80dd21ae03742df8291046e1064142827b05020c54132830723e231b4022847502ce42cc65a816b06d50c1e25691d308ea05ac0f781e70772362465a914306d50a4606e8285238a0c442388362846f11c41424167a3a608dc0b34285850a037413d8a232296435c2e0829109ee2a5a148c2e7062209ec511914b21ae28842d48281062a0c1c27b8b1f0cd208e4422804314bd09ee142827b05221fe427d436381fe2882142c315145509ee1888a21062a28ac06e8311238a15cc07f8419062a15dc14287bd0bca0a0413d84b10086033c09a84ef00c20d8c240427b81ba15dc1488285004a179c140827b09f713dc5124363994e193c6a78c4a86673f743688fda84f7033c875827b026a16743f84285850a0a4662880dc850b0a0406e8577235e0c543348573238a0a1407f8043230d0a1606e857706220c5414082850cd215cc8e280430d5a14340f8900c850b15dc33491868503037419985c1202630ac14080ff0a110a061998285010a13ec14081df05210a0627d80dd066610849dc812f0262021403f8079062a0c1c18884850a0e16542cd8c5d128a32d4a108f53031a0d8c21e828089f70374097813103c613ec2838c5c8a130c445104291862a04c4623829106a3288c51284f714550cce06e812f02620214615807f062a0c4419986690f7a17c42b981e303be076428484690a1e3174285841906a1142e356850d0a15143e2c792ae8a1b03fc5a9450ba01a055c7f745098b7e045c68e85972619141e2c792928a07307480945018b7e3f1c99a433381ba0214098807f176a0c4418a8333010a2b9c51184f715010cce18880dd062a0ccc98f81d903be078c8098c2b01fe1064132835180fe01e44a28cb506a10cce042812f01ba0ccc03f80790bce44ac132879724e6063c60e43338bae021403c85f10bde15cc689428581ba17c40ec81df025e04c42e084210bde42043c485950b2e1a7c14280a3128a05447a983330e5113ee03f8079196a0d540f184f58b1a1654271c5eb01b913862fd8c8289a7155c28a89ee899b4efc4c244b782be2b5224bc51902f9124e2e985730bd912467ce86db1f291096212834d16ed12162f889f30bd5117e36f8fa087e7113c6f2438f96824ffa1a2c15d1579060e095818284fb102c417827c85830b041c7433d896617540aa84f2867316fc5f58bfc863f50c493942ed8bf646da16ec5bf26c107ee0ee91d883370ddc0548a10820b240c51c867f152d03d66638a9481d30d145db8339063e1a0419e40d5830a29ca00dc2ed01d207e41f081f7086603540808cb701ea056400d800b08a200e401e898521ca04140cd83b7167104160028c3d173a311436f833e81ab0bb40fc81050e9a035456f410585da00ac07482ed000a19ec1f081f728620b745db81fb020a0014497891d0cfe24c2176c0e906160bb44c2821112090bb60fb89c085bb07dc2f040e981ba03a41f9859b0b2610cc17684ef0bde113c16e42ed81d20eec8b541fb8f724db2074c3e1272203f422f802b05920c1418681fb11f203740fb8dfb21d6166c68b86a9092100ae00580e9005507ee07e845f0b2607ec0058305061a0374809848509020bb42fd860121d61a9c248d429144907ee0fd81f9003200e406e84858b26435c09b81e480570fcc1f080050cf600aa23cc57701b900ae01582a10525117e2c98445909a0372133c4ad04cd10ee3f18778885b3aa40de8dd6884737740d88ef88837124c0e481bf1b65101631086270e010116063804481df49cc07743d1994e45f21e7ce57098a3f8216dc26301f230b416d8437077d0f2e36f86d90dc2400a1d7c025168d0ea628c93a718c60f741504371890a288a1b6c3dd1c250d560eb8dae86a336347a94349880641021a3c08500f225144c19272867f1224637402d805a142219ec02d12f10ce6016896c866b00b42884323805a143a114c02d04510c7e016893e863b00b45024301805a2bf217dc02d0a190be648d89d9042e2a1217ac09b02564bfa179caef05df084c4eb41998e820662176c7cd00822ed2175c5710ba64cd2174c4e90f4909d63b987750c0d09ce311866282470f6c4df410b8246042a125c2e7092e09cc13a8e2c84872ea40c3c4e70131) (ReplayFast.packedGroup 6 0x2d9c61a819b0c6109a606e81d703c609a42b68983128a17c426987970aeb03cc8954269877203740f183a50ada260c4a285d321ae099424285a90b8209a4065813f145a3374510456d80f2021406e81d703c6435c80b8f53128a03cc689426d86ee09b22b3c0dd03c6452a2afcf5325320efa1aad3fb145502ee06e825303ba170c10583dd2332078c05d901706a914ce1f383db0acd14161598ab51fa9120e241865a805b120c016433589060cd2191c48306451186241846089f313e451143d78a0a288a1bbc55f1445083e37b820e867716ec19d42438aae0f5a08dc3770235048e09182428a5f0edc2b645038a6614ba269c5730a0503a633d80e8885310a426941998bb60662203c4071301121e24392dc8a7708742ba433f80460cfa276c12b1b850146028853a84e7191c13940d78162035a065c4ed0195177e8b480dc8bbb482c06e45cf808a1d3a2e6c1052791171e3d693ac8b7b170c8cc8033203d15960ef81e319510c866e9856514910c6e18d8045064115a62b48a228b5b04946cd45ab8d5203d480245a58bee420227bc263082610cc1fc406b80d6288a1ebd3d707ae1c5c2da83c910ea43ea1e5c0dd118203743dc93bf09ee044c1e544f78f72186420883bd08aa0f949d7857309c24f3a1e5c10101be27b470f423b879613dc11d45099baa1b546ec44f78daa1b6c7cb411b82362cb2245c4ef0dfd11fe322845b830e1202084c1091b2e3872210c3b319cd0fb689e8575121d0f3e0df81b31d1d058e4f08163159d0d9e0f7848d13090d4e0f3848a854b004400a808c84873ef436c8f6c8443142413341f19582037205bc7f1030e0882058c0dd008a02c4063937f269e33fa058c045016e02c409c41238dc216aa058c0dd205602c43c180b7008a04f49dc810521ae11fc56f85a526fe1fe48e28ffb08421dbc2de85c7109a404c0ec81e3144619a492b87f10486053c1cf836701fe07c421283cf15cd03be65092a48163037405b8045020a16949bf87f91ff610844a082a507da2894022813d0546471486b845b01de288c09180f901ee0d4c140918301620e64a0c435389ee131c2618e371c7a110457640ef933e1d2a05bc5ad0b7a03bc0958353016d171621686d11bb206f47554353820a0374426898521ae3fec022849f09de28ac1e58895085902de06e810501de435c02280f70e9e1dbc05b8333830e15f205bc0ef025616b42d280dd034e288c0228ffb020219a42778a2b0cb20f2c1998f8d016e3752077c5bd01ba10842d6894104ca041402290d70276171c42690130b6225140ec835301de05422dec0dd020a4dfc2de91c5008a435c09d81df0e9516f608280450ede03dc23f874f284516b606e80a5053616f42d685c48b8f03742e2d37f19fd16b6022867b000a03749bf82650ff2471408284210ede213480985ad205616c43c18019283e03fc52d89cb144634bc27b8b708b7b03747fd8a2a8b6301e489843159446412418a45afa05603722d6c04521ae077c09d942308fd16963fc85a50d3e11ba2d5c6d51ee1169621080dd0ff2450c4a04579a6c615e2203c1a7080d167675b81bd1bd5047608e892a8b37175458e45978d5a2ce410f8eb68b2b24cc498810d12490eb61d689a08213043c0848d8e8b0f1014236457b8502130c71e42998762158439885d1053115e6841817a863f0ce4925831f181512562bc900d092a40722bcc5790ea21d748004579a01e1d4c7fb44958eae3ffa055d37f01b9025e0558096891327b447f4315862a122424a8ebc8917122c4c24575842623d22b7c6e1201115b6194843116d9159e8c6812289e3104427845638f6630922adc609004915563dc86188aa71c6c56a454980c205ac72c445f87622b5221dc309212104ce099898487fb098c16943e199a626d21aac07906a90f56398866486970004368845e864b173c2d242db943a058c4e042d380da16b2125ce93036236d210dc1b11b65056e2ff8adc826705ec246406d86160374036821b23aa28aa036c30b00da2d241c582db074a037410d82d3026601b4396815b13b6092c38c937d0aa217c43dc8a3e82b70c94099824b0e320eec10d82d3130a0d2c57f815b13d10d2e099824b0e320e9406e82d300da1cb43dc85f10aa24df445e85b913c9086e125821b064b037403682c324ae452a16ccf910daa3e7a10dc30b00da2d2410d90c107160b6a10dc1330e320b4c10d90e111a21f644e08a25110e28620adc15b0e250b4e0998433061601b439692cd20ca26141d2824b081233b2125c24b01b90ad62bb899f010a060c09d406d81ba01b4125c433061632e4516423b9f1a1b447c741fd8aa210ea082c5c101b901b6125823b169201b408281fd077605ec15a87770d5a057476f42b596921ddc10f424b80da0eec4c2423b80da041411d83bb03fa0ff211dc06d020a1ee42258b490eee1ab40fe83bb02f616f41d2830b086e0aac080823b15aa1c6442e88cd11a220f43ec834b07aa058c44083251d5a315c62a83f9114209c41318b61135508ee5a487770d5a07f41dd817b074a0c2c4c2871716c205743708eac820b270406e81050f7228ac9b78615043604cc38c840901ba04143dc877700da4dbc30a86a9074a2d24185877b119a1f548a385510d5a1da43708f9882672d2450e410592722702056c23b0e4e00d409e406d8616))) (q (ReplayFast.packedGroup 6 0x44f4487466d812e19a2332c3b7082214c40c580dd0cb2041419491230e86503c69491e3190a179c3dc826713fa19822c7d2d1263a04f2298c1eb031619643a54525900e202c43a88d3206e351c2928ab50a61162e0df81c103523bfa0f5c25f09d5062e06e85bf020a0dbc29a81a70ae60ee44c18195137a07ac33281ed128a17c4049826501e6013c3de825f231d013e89591910202163c2c593b126b61bbc09f866d0cde013c0c5466f9cca0dc4733466d9de626a4778466581ba15cc0ca83b903da2f7402d93a28cb73f541e88fd08cb3170c06e460587720ca430283db1af518f604b809081b3005c00880d888ff018423f45bb8b7e04ec09e805d27b2175425981f926850a4e69d82928adf1b7c2b7459b84c610dc8238cbe861b17542df859b0dae480c360830d0f72401c5dd80fd00360ce437f8693258611fa2cbd0991722440409e4583824e1b7c19f452982f6165a292c2b31401148e3358666895315a41598dee8187037408080c2881b329c12b406f80de289a0e2d1a508260f9c0e2435f98c21adc9bd427d8202075e0eb827d14f50c5e2ea9273254d0b86387874483f7495c20641898e6e1cc45b54073884a085c14640518cda014431e82bb1155012e18b8f3903f6372c11e804b03f6372c18b8f39039601ca025c1fb1b96012c0268ee11e6606249168f34831307ec6e5804d1e66194c0258ee1062e3ce43b0875b1e7a42d479f407381ba01cc79d83171e72062479f87531e7a1d6c79a849b1e6e261417084a906be471c35644a9862e07ec0f342e1862e3ce40c48f3f0eb63cd40e985251d3106260398f3b062e3ce424d8f370a4601cc79d831723be03741708bc90c8e4a72039c3171e721d7479e87571e7e1d8c79a88a91dc2193c38386550a5207ec6e58267237218ac74c801f028201cc3ee880103120dbc9648723179203720fdc651062e3ce42dd86590b0607ec2548f3b062e3ce43ae87571e7a470479f46598ca20c5c79c81cd1e6919462c181fb09523cec18b8f3925b602ec4c241fb862e3ce42c184a31e761d7479e87631e6a3cdc2928e9906be07ec0f886ac8c631ecc06e45238a463cf22ddc1c11d31160e18b8f3906e226a479b899d1e7514a618b85571e710c5e2948dcb01ba0c5c2b88577130a06f40d88e9924523b82294c4a1062d10be0d88984881b2ea41cf4317862e3cec20689771b95103618b8f3b02ae3cdc8c292571e7a1d4479f440b83922612127d031049d0c5e322849f0816267402d83171e6d102e24f8dcb2486470c79b4317a2fa481c79e85291d3109f621f89cf04a6261410e891284bf02ac0228317085e03d432885bb04fa037417386310b06103412f9367014a0ed44e0840b1449160e41688cf11062892217c04514320114328936f0a5603745d785bb04fa0b9c517867f085e1ac42c186e327f60bac4e08877118e40a46a98a268caf056c5094651815628b2326c15d045916ee18b8a2a891f192c277848108b3339409a43139006423a185d00f0daa406a13ec30b143505960b28f19036238020b2c1cb036a371a04bc27d062e025c0b2855508b226142ea8f27062645a41a2445984fa0c5c04b81650baa1ee418688b50966116437486170932426a22cc5bf09324d8213ec317012e05943dc91af06260c5c04b81651e4e037c3dc891d11ee24a4057827d176e1164498427d812e0c5c49481651e4e23dc2dd8313123a02bc186891f04be0b9c33d86e9091e09f40ae8984891f0c5c04b81650baa1ee4189908f1a2e17c440193f70ae64f3a1a2c919122623d41a2890687971c1495c8bd11081025e06e848f01ba025c27c87b9032618644c2821113810c066ba84a1114d046e2e1811a815308444e740978602025c054411b80de409451340a9861a293204bc313062e3c9c06f87b921c623049d7864d042226142b983cb144e1ab408d842f0ca202a404b9283165519466978b550e2e397a08dc11b1a5e2d5a326cf2713c9191e2b885628c6f1ef408b440b88164e6a318c045143118562ea857721ae2b4424245b58c9650f2116c22d1ad107f60f281e7074a07f2295c40f081a276a1e4c1e503de257c2a081370fe204d218ec2b314121c5c2da85510a6a14542be852b10e221d481488cd0792282c30a85b50e2e14542958871205221d446683c914160c743d686310cfa281a1e4d1ef07921df230ac31d0c2a15442b98a03056616cc28a8637141218c433d867d140e423c35e8b23100518de9dc831c8c631c5c70d852a8c2b17c418e460b88260d82193c9b7104106862b980fe8177077406e80bb11e2270430580dd01760eec1d28a1f064e185424981a1144d185693b8a2c8c1702ec1de8a1c8bf317dc06e80bb0be6124c1de81dd11e20e949fd89c1143a28b48288719119a1f5455a87688bef178451545f38176178433480dd0776078c51385f30f621ffc1bb835516d23fd22f9c1e30bd717c406e429f87ce0a7a2f0c0bb01ba078c9d745db8f5a18622bac6c1125d075e489821714f502ee05d81d70abf24145108217138109a6159891283af03740eb81e303ba021403c8269202e157c4a2856da4e615d22b3cfdf06e23fca134c26901ba075c2b383bf0e82134a2b3c567010a03740ee807f08d209a40eb81e3202617c480b84d30b82157c92886ad077e1ef44a286791ace03cc1328803264e) (q (ReplayFast.packedGroup 6 0x4e0c2d384e505ca0c6c36686f5043e0c520b3c0dd057e025435680450aee15cc5568ba902e607941cf81690c9e43b410f9383090217549bc837900c2009410284e502ce1b3437a8315862a38249218fde862b0c540ab8feb1eba014473c431582ae3f9a0b3c21f0d5a16ac07a86a902cd025606e85730aee2ea402293b9276e07841cf864f23d2056c3a288c101290afe06e85770ae62ab45d4817304be011407f84250902193c1cf81e104c3058c18a417381ba15cc2bb855104be04c40ef919901fe0afc4f040a3808e03744c2804506520ee40b9808500f2028c2b981d903be118c30240a380f204c409780dd008a405c28380a3128a05ac13040a387720ca405188b107ce0f7c90681d121cd05ce4c2804707720374266842703da06440b99125182244aa0b9c3b901ba07b41b38173032a116427091d308de130498c90ad0aca176c0ad44e181ba17c425686f70ac9109e4c2804707720ca406e84cd008a15dc2b9854b1752109c34c84250f66120432784e0884f15dc1dc8329084e160432184e18cda13822c0c3b9065250ac33383db23e607541cc454b8652097c18d8463886e2ea42c08e7c88b32ea406e8045084a12042ea84630c9e03cc4b9839e884b018422c42018b6e08020fec1d515b646620b7d2431c09059e35681571fce3f9436a855281971cc48f789750ec9011e4c2816f0196059c0fe85b901ba17040f185730aee097c02283bf084e10742a580470b3210942f083550f661a622f0cfe12486382a2dcc0dd0ae603fc513841d0b3201141ff83a505ce223c517459981ba170412f828923fe0c6a2a5c0dd0b8201143a491e7190e1ea48ff86a72109109e94487cb210907f60b3898502de032c06e85730aee154402281fd084e2894516868315720c9e2dc82b30a2a0c9a213c25f008a110a1a4c51505661c5c3c041fd83c2078c06e857303b615dc1d285a503fa27444eb8599139107f651685b705ce1c5c0fe834906aa0c3c21343f781ba097c02281a115de272c53d8a372716296a0b3c16f01ba097c26683be819703748a3816708e203748e3816702de261406583f68a1b40144d48ff887ef03742e9825f090a404c568831a8197143406e85f1074a097c18785e125821bdc37a80cb04ce119c335800107ee2bc43998ad88a1b03741d2825f0a1a0c3c96080cb04be01141fb844395de2b9c3418ab287ef011417383ff0886215c4648a19228a28b20b3c16f130a0fdc0b343fb955a099a0b3c25f01ba17cc2f8854b08d2099c37b816687ef05bc4c283f70bfa097c06e80850be2152c28383a5008a0b9c2ea847521ae4fb42c885c1077e159418785db0dde032c21e84f301e6472495283fb0b4a110c42a88572052232441088e08b4b097c510456584be037430a831a87ef097c06e80850be2152c1fb8c6d234e099a2a5c00f001a36240f3816b077d143602280f4891f490c11e8fd2860f379c9218fa88413451c06e41ff81ba0c1c86b416f81ba261433a816f03fe23040ff812f01ba08242f883c98dde44aa104c20903fd0cee8f98369194e199a15fc25f008a28dc53d8a5b14fa0acc28a833a8413037409881df233207641878c6700f2021412f80452302120493985c70bf6329c15f836901fe14342128ad91f963cbc1b98f6683ff021409881ff0412077c06e91990cd20d541e48a2b0bc6273a1e4c25f28323aca104c08504be0374183931e83ff03742e090d703be04c4042866904be0c6c03f804506aa07fc20e8b890ac907fe06e93b90e9204c4833825f01fe10944f08e5703fe3b4a0cbc6030bf62cf42d2416f84be05bc18d89850d2219d41e4854b04be05bc18d898501ba19d43488577008a065c2ea80f926f2118a0cbc9850cea1a440b7825f063603742bb8197008a179407c8463099a08249dc80f5043e1aa43568fe724863842231c135091e118a104c6750d2203744c2857702de097c17384cd14561a4c510820914391a4e2f18afa84130d041048ae2879303742bb825f008a07941e692130baa03e432590bf026a0c4c4af93b70f7905be4c280dd0cea1a442bb80450d9a0c3c34987c70d321eb437786f50bce1ecc012874902de1a840f283cd22ea04dc2fd8ca70a820f2411f93bd0fe21a7a350c9850cea037434885770d9a1a4c34c87ad0bce1ecc012816f0e921bd437785e5061e1f1c022869d026a13cc25d80e1099a1ab434fc21f062240640008f6700a23a1234ec06101e6139c0b5801902d2219a0b7c74904be00440068d8921e612040f28ca7007205bc0b9813501fe14343f884251af9065e23487cd032d1a6606e804526f216bc847848f0df2200c9fb93ce8d2703744c286910aee19d437b86ed12860c4a348c675130a1a360f68367028a01940d2468584be1a1233ac98504be19d4342c31b01ba15cc2e9848515a2404a33ac0dd0ae617c437786f70cea19e61b3826708e21f3233ac0dd0ae6141c2e98b92880f05143f54401880e05ec5a98eb68313062459742818502131c2bd421b843606f40d48dc08437086c74843ff88020ffc4ed453b8316170c0bd8985047a06f429d466f92ee3fda29dc97724863b1485e8eba88ab11547ec92431c0511561b8823d1bf1062e32c818b130a14c429d84548cdb0f6c85644558a6203742df818b0cb219bc2188411076e13ac6bb808f08aa179c33682668cdf) (ReplayFast.packedGroup 6 0xb1c03183290cad132620480c3033e109c51380dd130a23c40a99381024a08243a48465094213065b48dc688cb061453b824314e911663a4831102263982204c0dd0b8618221cac21f02150b1e01c817d170645640a481470732515c1ca85a7058e466c33b92e0853328745168a2f08121c6414c442b83961192213c5c9083a109684780dc883b1edc06e43af8b7e12cc2ea847d0c120ebc9ec4393a3a60a8c3139254856f11c4056418b8bc6064449740ad81ba02b40c59012815b03742b980ad032a0adc0f68bdd01da3d2a15bc0ad07760a06129855e815b03742b980452026452c08285310b1e1ab405680bb041f083c10f83f4841f099c32a86ad043e196c9218dfe815b176406e8573032a404c2698741041e1d0c39e80450a6216c440c85f1034e07b45ee807f02a605fc00b81470159083e283806d26b61212056c1050d5a01148a5858f0b5220646bd83db07ce10c424280ad014a03849a8820f02c60e4c10f8f8682c71ab410f850d02c62bbc4f085252699058e2208a2509863eb2056c3db020a01148a5858f02720a7c27780ad017e1bc409f839306cd02fe35686fb0cce058c1ff8281017e11041b88b5309b20ada140cab70502110455943ff84f2393455b41638ca20fdc1ff8f7902c638e21ffc3710d5a3e043b08f6887ef3e141b88f7c87eb08f41b88df487db0eec17b43df807a04f21e5c09708ad0f261fa818087670fb44c2439b808a0242009c01301150e4e1b889a91ef50d9e7bc81571f0501de03b86a886c706cc6f14341808a1ecc2ee869722d21c042528c64862b15dc4c2430f808a04f409d81e700c224f2074c0e90d52000217bc09723a90b9e48280dd277e0b964c2821d14410b5e20d8de7035e06c478042c99bc206f475742c5878e04ba15fc2bf039206fc6d442bf9ba206f475142a5842208745004285808a04e213bc05b008a04ac27784dd0df608ec57f8277050a26a47e99257000202342fb875905010a1609584dd04ff0acc57f42779ca63f6a12fc0450279088e026852705ad07fe01082ce83230f5c27c8afe82c7132413b8ab682bf0f6c6b7412d8a8615fa051c73116c501f657480a30d9a01f42e18045087e04b40668d43277604f43de931f0a1e077c42084a70af904b654885c30f9228ec21f80a30d9a01f402293790f7a4edc3409067014a054c2f18cc902e6348c53040a381462c147938ae88147028c21f807d02d1028e4608b0480fb01f49dc8a9d2702170c3e480a31a86222c0a98ae9147619fc17b839314c1028e09680a30b861f2446a93b90d52170c3e48b27008a1c5c3568f9905ee2ae2096d38115d1028e0b993bf0bae011440c8cc90af901f646a8b04808b01f40228a26808f29f410989d0808b011406e85d31032028a022c045085604b40c8804704be0a12096c12d008b058c02280dd008e069c12f80a304460f1a098c97704fd011606e8571008a42f498e8d770f9a119c5f292d10c5604c428589771b1e131c6f34131808e2b4c0af871b1d6d04be152924302ae3792022c19101ba15c42e9804704be0afc02281ff04710116098812f008e097c02280dd05020b1437a86e906250b1614290670d510afe5128a2b008e069c12f80dd0e96170c2f786f70dea0c1c26182a59bc225dc7d3427f8a8e06c4130d2431e19088e23e817283ff011c0d380dd02620a942de41fda0ce1d2a0c8c0dd0ae24fec0b186cd0cd2097c02381a703223f0c1e283c70a624d5a0c8c0dd0ae2178c05181f701ba179c2b88025013212cc51241738b8626c20b1c25f14420ecc02340a3808e097c0d3874a80fb058c03e804704be01140518aef139614ac32640a380fa028c4e041638b4a01f4023804505ce0ecc1ff888f01460b8c4ec40a38426011a03ec07d143a03742d2807d05ce011402383b3014628bc1118c8b008d028e1a08cc3111d01f606e85c31362011c0d380dd06c6451a023c04702e628aa023c985008e01f4366804704be058c0fe825f008e037436680a30322179431b825f0d9a0c6c06e80a3130a15dc02385bf2026011425980f9079613cc36382c50d8649cc00a800d00f2365405281ff04532ba44f08d2f159d07fe20e86b527c2312a0fec25f008e03743668985014606442f286370b7e404c02281a104fe107418d84b301f21ad41e584f30e3e312a0c8c0dd235e011a09acbfd026a2ed20b9c12d008d058e69f831a826b0bb40068480825b12cc06e85d5235e1bd43778bfd025a13ca051c0dd2296011a04acae902c608b2023c985008e028c04a81730412011409a813104ce00f40708017032206549434191841207f209ac173041204d40978267032207f607f825f008a059a0c8c195136611c4234413581ba17c412f813507920c6a09ac30f01f204d4042868503fd05ce06e85f10dee159433441699442289c516810d145d039e073880d0451059e4f08acf15d22acc68d8ae6812b26140518047012a059c06e857303fa03fc0ed81d5032205cc2bb825f04c205cc06e857708ce4b445f2862b026a0fdc06e85e70bca15cc12f93b90f1a177c0ad83dd07b60c6c164839a812b261402380a30129059e06e93790b5e0fda04ac0dd0aee0afc2e180952512423a04ac0dd057e025435685c303ee15dc2b98aad175205cc12f816703c24664105812d07b60f7c1f18d8b0c9e12042ea9379002a))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa4240851707fa09940c78155128a3d4c27e812b0a6509062838045017602441cc82f700fe0b4c545851707fa060c05e815f09e639cc1a3824085a701142dc80850be202ec28585bf05ee01fc03c8615030603842b6809d015a13f4022809107320b4c8c98e731abe1c8c12b4615808a163c09c84ef04762bfc55a8e4c81bb2ac406e43ed87da037216ec2dd01b914ee29d80dc85ef0bdc06e404f809e037203ec07d01b905ce0b980dc862b0c5406e4341868203720d0c1a101b9046e08d80dc86bf0d7c06e45558aaa0372186c30d01b9182632380dc81b3036406e430186020372189c31301b90c5e18b80dc8b7716ec06e4605a76203722b6c56d01b90bae17580dc8b7b16f406e431f863e0372301d2b901b9171e2e380dc8bfb2ebc06e45f3a78e03722b1c56301b903c607880dc856b0ad406e433986720372269c4d301b9124e24980dc8be3206406e45018a02037229bc53701b9143e28780dc8a0f141c06e4485890a037219ec33d01b905860b080dc8bdf2e9c06e45ed92d603722f4c61901b9179e5cd80dc8bcb345c06e45e1a70203722edcb0301b917666b680dc8baf225c06e45d58dae03722e9cba301b917264d280dc8b872ed406e45c1a75e03722dfc5ed01b916e699a80dc8b5f182406e45a38b46037214bc29701b916b68d780dc822f045c06e45aba73e03722d2c8f101b9166e42180dc8b33302c06e4581914e03722bfc8b501b915de5ff80dc8ae7404c06e4571a74203722b7cbb701b915968fe80dc8ab747fc06e454b9ff603721bcc37901b90ed61da80dc8a874ddc06e4531a5820372293d31f01b9149636780dc8a1b471406e450ba492037227ed12b01b913868cc80dc89bf465c06e44d9a1ae0372266c78b01b9130686480dc8923426c06e448d8ba6037222cc5e501b910de2b980dc885715c406e441f8baa03721f5c7ad01b90ebe2eb80dc873b1ee406e43998f6203721c5c5ef01b90e262f480dc86c7179c06e432f8b7e0372144c1e90176079a135cb3d0162316a091c9a3078e048a12dc56f092108ae11e8ff0843343f427e420d80b608320e1c0dd09660ebc0e1420d81ba127484d812b1781073e06e80250b7e011407c826b1781070e06e85bf0c12210426f80c325f106e606e8045019a04f46a185bf21321c2c24e4147a296037209ac1352486055c70541359fc225dc6fb40e981ba16fc09a831f28620bb424040d197fa0372060c11d01d1028610c85a680b303742e1841f0416037405080d1083e098c02c8437189233ba02cc0d120fa0162050c0dd238a03b406083c701420344740841f207201641f8876f07d6515c1ce825b130a4f7c26640d7871208aa068c0dd238a03b45fa80d68143037420f85c3041603748e280ed17ea037467780dd00b203048e280ed083e07dc0088015249a051c0a2865304b610dc9ea838b01a215c405040d184b600942cd40a181ba471407683631309016606e91c501da261406e91c501da034406083c1041a0a2402c81c3187206e202cc0dd238a03b406880c10782252c106828900b20cbc24680dd01a2471407680a12125016606e91c501da034406083c1129608341448059083e07dc3de8649065e019484a41b99aca06e40e781bb1b910b7e93d80dc84a30874425420d81ba471407680d101820f044a5820d00b20b7c2b88a270d5a0ccc10f825086671ab40cf911b0f0e3c1216fc0dd0b86109406e91c501da034406083c112960834144841f04c600948108ba5025e464416f80dd0b8607dc199420d81ba0c2402c80c1238a03b406b8bf50506037420f82630b864f74816820d18920e22144c0dd238a03b420f85c317e6082a06bc0dd083e49ea02cc05901ba4714076924d26d1016606e85c321ae037402c8571083e0a24068838701ba4714076876f083e170c0fb820b26d2052448287f10622368202cc0dd238a03b406880c10782252c06b8ffb00b20e6457b812e8733037402c91c501da0f044a58645025d034606e841f0b8603441054191944a13fc515418b8322062c4944363873210ac1b14399839a0cba115c80901b9034606e822b01a22022115c0dd238a03b48ac80dd0182471407683c703ee10dc20f822a865f10ac890422b87320fc42cd40c181ba107c13181f711e20ed4182843312ba030406884c1186213649948c2d045613a422c923507460cbc68044d981ba2c6420f8305086632e4810826309821e641da80d121824714076898511e207dc947837f17da133610f8c788983037486091c501da0f0a22cc0dd238a03b42e181f70ba622b42ad85a686d710441b544498862409c979443598b646f2204c04502750e3e21a838e872f01141cb43f3a092003495943df9ed626a47b642c78986131c72440c3808a00dc1ef405f80be030c4c28097024a0404163808f0cd20d546df8e0d03660fca1b1c3631b790b1e080805f01ba23c45ec83b5035e025c33483550b59017e06e85c30c12017c141d37901b9017e06e80c308120ed410484cd0506261447881530072170c9c08125084e10540fb8449089e179422c805f058d11660808a2708ca1d24260931308b1017e0318ca30ca6017a266d22911e113260ad8ce8881303742e190d703ee10540808427024a03741da88f12702170c0618409099213341db844f0d5a2fcc10f8e18899b10c404b93150bca) (ReplayFast.packedGroup 6 0x4fdc2a08135135e1fc409d80bb144d022601a8155073a0fac31886f5011226140c780ef144e04c40d08346869b01bc05d407380e63fb40ab900a868f077c0f18ba924ae4b141cf83690b2a0c4410f81291f450af67c987f48343329c1d0413182aa00d40448985031e03bc513806f17ca1bd431883eb0de20e740d081e5026246cc3568135077201ca0d0c06f0b2a0d3c1a1803922760c5a098c18f0de2289c037867b0dea001431883eb073a0d8c2a8802503ca04c40d083b90e9201cc09a41a1874a063c513806f0c620fac1ce821f01760be42e88d7e826307940d083b916a604c20d0c749069a04d2098c1a1026208c20d0c10b121d04c6037864f017604d2077c035011226140aa818f0cf61bd4002863107d60e7422c8363004a2ea415e85b109024fdc653864f0a1a0994077825f0276089c05280c7053a0a6c34e941f034208a2077c50d03c6077c03f839f087a03bc0d08a2081df1064077408982aa1bd401a836302620d1c33d8005004a061c23d8088868f47d401a4131806a069c098857c82c336ec0ab8dbe826305541ce81a707661bc45f28035004a0d8c33d86f5000a18c40b08347013211f425d84d70d5a087c09883ab9c12055c6fa434780b647920b0c1a70766069c0b084e1135e342c9c6821f06763b049218db4867706f40d48dc482ab0554135818a84db1b543708f7e84a73dec36c8fdc8463018422d4155806a0d8c33d80250316011400281550113022409d41d1896e178c4fc415581ee116a044c04500b60e84007808d030e50b201ac089073a00d43348be504ce09b4047403581120e7420e8c5b0cd24044354839917ca0ff40aa841f09b213f4133826d01ee04ac41281d10462099c022808d1d9600d428c821e8463099c1d084f50a9e1d1c332821e81130224334808904620cec129865917ca099c26d852686770cec11883b2867702245f2826d84ce063c02d848105aa316a044c23117ca0fac1a38089001e094c513918104d9022602d80891b0600442de83b2854b0a94494423184620d1c042829184121d2a118c231010a26141048290846308c419d43478de20cea136c0bb03ae09b41598fd686772f94133433587b60a7a148c29104710b4e0ab8f4284fb09f47ab42b79fa23d1473d8027898a009a13ec1570c7245ec73a42419c8a055c72542318de219a208ec0450572250c09d40bb8e620be2039c0730239013e0eb82b30d5a2ad410f8fd4801f11c400784370be602ec246804f017f157c17b8354801f10dc118800f017e3f442388ab4817f02fc01a8240817f10dc02d8231031e02ec246804f034e128c9658645274600c405f400f88e2003a120c19b252d003e21b805b0a0e08c40c78603091a02ec027808b274600d400785170316130c17b81d6801f17cc21b8507031e180c246804f001e4bfc05d81a70c8a02fe24684e3020a141c30185eb0cd2464419d866705ee1bdc63480be8463123421b804f006e016c98d422f8dc21b7c7f8401385460ffa007c00f002508067d281571f5d07a619a928d17f107766f98f5b045e3f920cdc471017b19143338437091a02f405d805b23e6013c9d140bd8cd210dc30f86210336158c05e41d18ace26a40ab8fd483370fd46ff92431fa9063e21b85eb0ae6041419782310ae6063c0c184370bd6099c0e884d32366066c21b818f03a2134c32781dd0ae60cbc08282f70bda0adc335851f0e8d066e2b9819b08e20cbc27c827c8337123421b8267009e15cc197810512521fd42388504831f15cc1978105086e17ac118819b0c4a08040c780bb0ae60cbc08281e9279a34420f4c19b086e17ac0c780bb091a013c5ca91b31eea04a4482419b831e02ec21b81e90ae60cbc08285eb0462066a100c4370ae60cbc2f58105040208c63788434840315cc08286ad031e02ec21b81e90337153412b418f8ae60cbc0c7847117c9063e21b85eb0ae60cbc08282670de2187462d84710cc1060e02090a4827f267c04d813a817b1c5c516409d9b1211a2042c41f009f0214027809d008a04e427181050b72163c05d807f00f204fc0798945031e260c05e86ad06aa087c2b341638c9e103209fd181027d02f604e8085008a013c09c84ef0df6138c08285b90b1e17ac12080bb00f20a2405e8c1d027f103424040bd810a13bc05d8079230246cc056916b01e605ac10f80bd28323f247aa8fbf166a3eb205ed15d1c850276022804f027213d4042807f0572191407980ad031e19a42a785310a45013e2f5808505a64644042807905a649cc05685eb00fe013c0c7828902a60d1c05d80a509c604142d480450b72163c2f88241013a1b9c0b1941907bd0276042807905a649cc03f804f031e0a240a980a509c604142f882410b7228845128a2d1456100c62789c111a21f64100404f8bd60b4c04e86eb00f2021493980ad22d6359c05e80bb04820114027813f1ee9013e04e80bb0306021403c82d324e60904056916b1ace14c42f586eb09c604142dc80bd0336024c29a864b008a163c0d39213259239bc02783f7145a01142218a250756130c3418f690fde3d4204ec4e3020a16e416980bd013a021403c9273015a45ac022858f0482142c11884848a2f3fc41b88fda8a1717ac0cd80f507ef04fc1fb42d38176060c27e42418b7202ec042807f00f2011417b85bf01220e6427a824104d6)) (q (ReplayFast.packedGroup 6 0x172c77e403d84be0f1c1e1856f073a10c428785c90796180c2fa81bd0d5a087c76040178d9a044c23c80450202097c18a80170ade0e7430286ad0e02143c1e192b1094a071430184310796422c2fa821f1bea130c0f489f91b4d005e12f8479028200f401c817d002e1ab44d1821f1bd500f60a0831504be044c23c805d007a031406489a31b560b2426189f880bb050418a805d13ba3a2202ec25f008a04ec04d805d0032005c0a0816e802f18c41a0801682df0c54356821f0b3a06fc6da414188f20f1a089c4790942044c4c280450282097a089c479040205ec32c8425040206ec23c8bf502f6128412f92110292080c022813b0a1a19640ee800708b2044c3de87710b4e05bc1e08439189219dc07c92e082df11e4100817b0942097c022813b000e11645fa9211029219640dd81dd02261ef43b885a709d20c5421585cb02de33c436c845e837711e40bd84a105060e741e381ba84030c54250825f040208ac10781dd0942001c23c80450276106c10d809b07824fd402e8019070a053411783630f7a11649ee82e90b4d08be70a81bd1db508ae10784a1085611e402281130b4a04ec10d85ab0b76026c0cf833101c1083e2508045041e0e742d2850f0e0204ec25281c50136180c070420f894211e41e3841a84031284215847922de086a0eec4a1085611e418a81dd043645bc02284a102760c540ee821b00ba4edc12f809b01621dbc003801901c2053407841dd808a11e4250825f062a050409d80b10ade04142bc863101f20c820a0cdd7036210b40a08ef48377268c0b7c479008a097c09d82d71309044e2b786ad08f2261412f8113043e06f40d88ed71e4a050601c9158822715bc3568e110aa60e64022813b1bae1b8436c8e051c1e039e07c864081a3039c068815702dd039e068811301ce05041b88dfd06c63852089d2431779039e06884d908ba0b74003847f0282367421286690226039a0a0d24301a1039e37b813b04d103460038201041e050407380d105ba00f40d591ad045506ae16e84b3065e02640e84141855a3532073c20f040206ac7ed848f22e608e427384e51cee08bc107810f1fca123c1008fdb22e63c3c5d490491eb60aec0dd898501ce3afc00f814103ba20dc7be8e47008a01bc1a140e784023f6c107848f130a19a45d48f5b021e45cc787823d03c20bdc183811d051e289c1b981d701ce0c9c48c42398356083c24782011fb645cc20f822f19e608e48c884248473083c1008fdb128639dc087823d0b52041432c811d123224a449588f5081e0d22117c437037626120d5caad041e080423d822f079a1f340e090bd1d9a06ac78e422fa17a08aa107c2011be6381431084670c424804068420192ee37cc10089a91bf908061008547041e1f3410d81c0841f080429f8bbd000e03c2100cbbd000e074455641d58a7e03c20e8c0d101e200f423685ff0bf62f9c28e41c1930a10dc55641bb9e1e06c46f941b58d5226140bd821b036a3a440e084b703a227e478b84ab09fe3c7444d86e1008a3bd20dac985035206cc0da8eb51d8e15747668edb249e1ab47548ed70dc2154a072c985036607340e48e8d1b4a12844c281cd03663a340e48da5006e03941d28157079e19a417b81bb002200c42de8e21047106ee4c281b303924aac6d24037806e4852072c1b31d15038e1e386710789009e20f8027008a16e42c7402783aa19a40138267010a15a44c2402784ce009c0ea82b301c604ac2f5850101c9038e73d81571ce9009e071802681cb0224117820081c706ec02d80850ff9009e0138245048206ec02d80e3010a039417f820e8403393457f41bb81ca1022071c0e5008a04ec12081bb006626a41b88085130a13640da865901c63c320ddc9a906e202144c2824103823af2013c0e5004e080413e8085130a0dc44d48f59041206ec0e08e9c837700cc49d80e31ea206ec773427d86e208f46e6420188120214022942d2559009e072810104fa055c2048085130a09047af82b30f2608247a2802f05563ebc0138e4b006208040d980e31e290aae329805b166648b4762808d223e3c5401882ab028220dc72540278c3609c4013427d81ca01147ab813b0ca6019c0228f790202021413e8fd10dc21e4c7a1808d223e00c415588a11c8909f60428045255a42dc018925884830754334420f8202090413e82b304e2083c13e81570c360ada159c04506cd09f61698f44841f09f47e841d583aa099c17e80851309075610485070bd61bc430181d5130a0e742b482c5023a136411c84a9056606f40d8853b1d7630dc78541d58bba021408e81d5017a083a17ec4d90bd6099c02d81a7008a0cbc04486fb09de50ba100c201037e3b140ab8eba858b141c2f586eb0c06011402d8645266241bc10482f5002507562b183d0830304140c0407d83623bca00bc011002e02c49b180e0808f01f402341a193460b120aac25f008a04ec04d82e3016204143b7858f00c206849db80e10022055421b8481175243cc32787f1026a0fbc1f4813707460c420aac57d01de05520d0c061013602c401c80e103ee24f42be8155820a1dbc0c34131818611a2077c2fd130902ee3348045011208ec51540898112055201ac035017615f2044c035011248fc05dc67b0dea001431883eb0de20e74044803506c600940c781d503b22f941e691752426) (q (ReplayFast.packedGroup 6 0x29c1f5802708d2168ca1984950ba61e742c040a788e2013c2338b01217a02b421b866b092a095c1ce80a700860efa053c471015a013c233866b086e009c244804f08e22c0485e8437092a0e7431892d1263a009c0d180a6817b09e448e40a79b26393c0538e54809f10dc027800f04cd013e21b85c1031e0b742b18471004e02f4027414183360efa065c15b0bde321a039c3eb162d00d6065841f006a143c23c843719e61bb4039894300a601bc0e8904906860e0448240cb886e11e401a850f03ae10940d381d1038201cc06583ed0281075e20f8b170d7a193c68a40cb834e11e40e0843700a6289c039806f0aa20d3409a864f0902018417c88030a2a174421486af0d8214e443f88db0d7e292201ac1a708f207440e0843700a60a3c5138025083e01cc0378551073a0fac1b18035069a034406581350c9e1d14240870d0686075c17c93ef0a2a16cc3b685d10852169c29c831d095e21fc0f9858881970fac1ce828f144e107c2a886552092250c37b919106860af427981d705f2032c3b284af0a2a16cc3b685d107a622320e8c43700a601bc2d6839d0abd06ce28784f280e710dc029806f08f200940d9836300e6016c24e81d1213200c49f641d180b649cc24e81ab2132166434d84ec80e7495c23c84370366014c1f5828f03c60bdc0ec806f006e0e840fd82b9194e068c03941bb8e2e0f520d9c28f03c611e421b925707420ae463a41a38fea13e40eb411d84a23132006c32f03a2134497c811d0022003413d412f836604ba06ac0d5153501462618f511f560144736418d82ae3c8a0bec045011d03964c281bf01c905be012809882c3130c78841558c3a0e741358662826f151c064c5b501922efc8ba8aad026e16642a0832f176104762658be48193151c0aa811d019215f20aad26322ea15042a38ba92426092409a811d008a107c2da813b004a1fc418883630f3d04e6584873315c104768618547245e45d42a085471752484c124802501e2047417b818a823b151c5139175242650f430085fb026a04e4343811d069a361209cc547033e01bc2af411d8a8e06342be40c586360a5437c40bb82c225dc1304095812e1bfa03fc045027604e402d82fe80f3087c7d6405d8426087c95e89c680a711e421b811d086e017424e805d00f210dc23c8053008a083493980c502f9014e23c843700a60254064805d02aa02ec09584dd00fe01e40228ba924ae49cc13b823b15fe131c2bd82c715c20dd471940bb88f210dc02e8079037649cc05d831282ab083413583a080bb032423c8025086e011412f813b02aa01740a0806124e60ebc17184810c9e31ac3d280bb07d2033c17681aa80bb11e421b80c902aa030c97c805c82ab011409d839707d6050406192f909de1bea0a0c74902dd03260a0809502aa10dc23c81c508f20e5c22c8363008a04ec12f802503460324075869d03c9055623c8669012a10dc23c8155038b07640fd4155886e11e4022825f02762ea403084810c9e0e7c0758c9d02aa09ac07a80d0812b07140228479012a078c09d84370cd20184240826b00bb017451541c588f2078c04a8437023a068e022813b072e13bc062c0890df5001e02284790b1e04ec21b866900c213bc24084c104d6193c0038189026902560f1825f014a078421b84791a86032404a83bd0346135400381c5018a2b520e2c045073a161a0d1c09503c610dc2fe87ff077611e40d181c3873a16b20d1c66902df0c4409a409583c6097c022813b00a611e40b791cd012a19a42778a2b27f6094a04ac04502de19ec002847903c6097c8e684370d2e04742a181e304be033c0f08d43065e011409d8479004a10dc03087f1173204d418883b901fe02520b7c1e304be032406781e11a8610dc23c82dd235a01740b780ff14560e5c318809583460254577416f88f2009421b816f0b4207420b7c04503c604ec12f81db1ea6352a029c479086e014c22e8045023a16c416e92730df608ec13f405388f2055c921845d004a10dc02281010cf600140b784bd065e070c12f813b023a2ea4030927309021fc46ea8dcf27b2381c319864f0562053436c813502c20bec1bd8053049e21a20e1c16f037711e421b820c82fb011415c92730dfd05be23c808902ae490c21b816f023a38320b7c479011210dc022814107421aec135414188f210dc08e41138cb20e2a02ec04500b9001e00380450226017688b823a800f01740038017008a044c11d805b24e6096c1b180251841044e36680170cd1039e0e1857c80bb005c022916704761b7c36d8ce304b633841b1805b184249ca00bc4a108f2005c089825f00ba05ec28680cd145603d436f80450ade204c1e389a327be1b6c8598f6c80bb005c02e8a2a818b27a46978b0480bb011423c8985022601741e3814080bb017412f80450276026c23c8017130a044c21585a50dbe1b6c06285c522de144425280e705ba1764070405d88f2005c4c2811300ba28ac0be804502761b7c2e2816f1bbe0e64073417d808a0f1c4d186df1ba10176022813b04be11e400b811302f600e40fb86591456011436f86d11756377c02e8dd882df01146d48dd50db612da0a0c6df057d03160d881bd1d0d017622c84e90141005e24c8016807b0084448881503fd005e18a80450276005c3668113085611e4080833f007a18144d181b10592) (ReplayFast.packedGroup 6 0x11e4012801500820cbc219800f002616b403290590286112c06c831f05ba098c25882a081b319ec00280f1055e13dc06c8bda82870cbc860894901b20c7c5ed80f080cb01042d68015065e012401a8479001e004c182844f01920c7c176918b00ca0e841128480813b01041978565002a012401a8479001e004c1dd922101920274979836108b21aac18f8e7d073e0bb4170409d806a11e400783bb07ba118a024c03508f20122032c32f086600d40078411077a4e7461d914f08b212cc35a4015808200d423c8045122200540e74041806a014c009803508f2062a01ac013028e064401a8085120900fe209833508a100d6020803f006a0eec27592cd03de101c0f64035806a051c020800f0e92321c1cc85e908cd00d6020814700ca079c4d98035007e05141de8297001e004c26c8aad0cb2060c0a1817e80cb05140e985a500ca010401a803f052e051c0078013034a362404e84d9214a050e0a184ef047606240b14143883e17a42df8147008200fc007801323a213f4985839302850516007868c808300d4133403f801e01140378035028e00fc26c85e90b22164c133844f08ea07bc0f68145008205fc0d28c5f0b0900fe007814707f600d627a800f0026012424d85d70bda00d40ad8220806b191400991bd001e05a40f6806503de05140d285eb006a11340b481ed00ca13642c98591083e051c0f7814503e2141c00983d90d5a08140bf803f02ee49a4153801301ea07d20bbc2c1216d00d6007816903da01940f78145023e289c009817725e60f6422484130e4a09cc1a78557006905de00781a482d30a5c02485070bd6126c322800f00260eec2278be922d6180c0b484ef0c824744616814282d30a5c00780130622058e1a58a2a8287030406f834e8093004c334400f802601240078143120a052621b8471004d050e2498143077a04a40b181692376004c0a4416982860ef4249821e82c7050c22784370bd505262388354828710dc0a384370cf1047e02282b5004d04760a49165225200e424841099e0e073478c40c1883a0e7414b80c0820f135c02c40dd85ce0eca01ecdc700023b8c01e8422814315f40134069802e15f2024c4710cd1008e00e84a11b8d007e23c8c7b18fa127c25084991e42371c7888611003a008436a8f311e560d8c22c84ef1cc201241548985046a1f7c0668e29214200e411984e5066e028200ec977003a007c771811d0212398408782a926420c8a00fc069020e3cbc3068977023a120c31c86351dd63cac03384ef224a433c6d0813b0ae900764bb84790caa00740118021003e38a47888ee31d2a18bc8e9814306b6037208ec125113221b4191897682131844241863509de3caa083cdc70caa041c1ae81771b8e25dc23c8985078e0ed40bd80cc820f3c844bb847908163c1a06ecf0700763c845e880010ec61d7c78c8f2f0c5a227411f8c531d2a1b6c1378ef9037e1104094830310721f943e88dc7230a12840ab8f10819b371c0de8e94818b038467290aa817b05cc3a5407d930a01f4104817b167236c40e58ec480fb097c2158017020613bc03e817b146202f478681b11be101f612f8017020601f46f881bd1d7901f62158c1109de040405e8b3900fa36c205ec45d04ce10ac12f83151822005c33d800500c2040432c80cd0a1a484405e81530b4a082c9db83c713460f8c67a81071d1102f603e8bb9284636c203ec023017a28c406280dd044601f206ec1b11e3d03160d88ee8817b144474f82231d9d017600981fd00ba037405e80470026268c022813d018a1284356821f0ab23ed206ec013130a0374210821d0762296a06ec013076613840a9906700ba289c06280730d5a087c721811f1232090c48d405d802616bc32c817b0c121ab405e80c51346017420040c580260f1a05ec013130902b69fb8cf50e8901ce009807321c602b42f783c0815b1af4009807321c6268c05e80ad07d60ebc2d187a326f60f6c0b186f3063203142a5811d144e0ccc180810901ba3104103416387d60ebc3d183db26f6171c009807321c6268c05e86ff0cba04740b18a27066604a47bb416387d604141e440dd8a522612065c32f019501ce05e8072819712cc87e40738a6210ac03980cb07d6341c1ed83e50bde1af487180ad075e168c00983c50a1e0b8c2799087093e50cc1b284bf0dfd02f61f58531008a343c2ad40ad87d602b40229338815b0fac1d780ad0cbe0d7c00980bd21c60eb205ec3eb075e02b432f835f002604740cf85a30d9a037405e83c51e020ecc32c8389094a12ac77e8db90b06184c01184c31dde1184376831910c63c0c13788a2817b0fac1d780ad0cbe0d7c00980bc823b0fac29b40dd87d614dc1f583af015a197c1af801301ba04741f5863c823b289c05683eb075e197c1af8013023a261206ec3c5017b025c1c740ad87d631ca027c35902f5004e00984790a6217742aa804f02d1029e07f8228806b0a8c05e4013806a004c02786cd015a17dc05340ad8bd6250c8c884fc814f013c01a8267028e2ab2009c035015a029c027841f01ba289c1bb801304ce058c1d0401389220ae432284550cce022437b8623002502b601a8147009e2ab204ac39d0129029e01a804f004e01bc0a380270686120482485fb08d6099c17a8031062d013e24684370b72013c23885e7009e11c45808437217a)))) (q (q (ReplayFast.packedGroup 6 0x1bec1b1867b01120014267816e806b00d4098405d801e12340504035804e003c073402f80ba28aa006c5eb094200340078547014100360068045004e00bc2778521001e0054013898500b600d400186690352481c76181571da900be00a805b005e0a1201bc71705e500d600a800d006a123408b931c806b013c013400d802a00340478015806a005401b897702ae37e403389850f9a140a033cbcd002a00940ea857c806f019c706864500ce38348ad80671c1a00dc33490bd1bf20344261807109de1bb408a813b125101c601a80671c1a00dc33490bd1bf203442618015025a01c45e686fd008a025c0d98025046219641524037806a0cbc00a803680e300d400a898480cf00d40018015085d00de096838a806b115401a8037135208f4706403788aa00d43378e02806b00d42468389065e42f201ac57707e500c60038984800716b400140298dc2048424340038bd600a40018dc912ee490c79190bd1e25000e0148015130a016c92b80371e260634038904902fa4cc477d8ee500ce04040018e2b005f00c401a4003805e107c262827105f621ac3f68003016a057404982551d2d019e00a808e8053128424c8f13002a26146e4849f1e4600a436686db0dc21b547948efb1e5a01142778e63021e24a42628e2b052a01dc06f40298c1e37240148e2b00ce140a038c6cd00e23bec022818b093e17aa038c6cd0dbe1b6479492d71e59019e2f58dc918fe320400a80711dda194c03385ad084a19640bd92e70e4101c64bb84991e2600540b88efb008a183c0928071097a0a0c49a40ad923608444ec40a78e0e137a048c4030122029c4e840918122084c18a804e812317742e080911441029e398853d048606b467640918412004c04882ef1331024605385c1004e004c08684710121029e0138073014e08244ec40a7804e01cc00982131335026e1ce857e8123011c4c9408d889e17aa045c08b1de61b5477b408b8db21b8478f406f95de272c326804680d314ac4f88aee80cb09b4129404f802a15f201dc44f071500d6046800f011500ae0fc800b27b200aa010c17b043e2ce46da8ead1d363a8402681cb039206c409380211d9214a4749838d1dba18fc12688230fca0b3c01a401b803603dc2e7841300a6111c68c80c7265a0bd4161804507320e740038985083e179401d837d0d5a3d3465390b3075207ac36592f70476062406a80cc8077014c223801b01ee173c063932d05ea0e640038985007605ec8b281eb009e019401384710e920c440b24065808a1a3c07b85cf06c61fc2027c00702f607ac2238399130a0a2c081808902aa013c2568471070e0c445e581b118f900ee209800702a20d4c9d3836b0b3e4894034401b88260bd4029839d000e261420f85e50136036c1a190d921a200e401d90c1184e13bc62d933f00360194a0383f10c4a0272029c4250cb201bc02983dd07ca115c02280df12ba4362037c39b0122037c18290d880a7109432c82f50bd6001c04d80530822104c2fa8ce501c20044a05841f0bca1ab400380851309014e212865905ea001c04d805301be0384390804500de115a04ec36b010b087c19d824a80df001c21891710a062612029c4250cb20bd44ae90d9008a03dc996845707ce014c08191d30541014e022845708621764212858d0bd6001c4c2841f0bca0f0c27783870a42014c0a88f4d06b6057c21a806f14560c44185404981aa0122037c537026a02ec0d883ab0ea23832029c547033d006e00d82630826014a032c01b04ea014e1bf8c9680931d240c48dc680830b745e88490801f00540428045004e267c00783830412029409f84f50bd6001c00980410a4e1ef4197804900a606640534053802a004c00380410a4e0cbc02483bf023d012600a8027008a267c042813b001e099c1c18209027e03848a191d302061522020c01505a9003e00a8085008a009c09f813b001e0a24020806102d501060a48015010a009c007830f01fe01144cf80a5000e08a2007c015023e001c00781950281003e009800f0c8a42ca007c015004e003c00a811f00820ee405c8027008a267c042813b035e001c0098527065e10d44af8e590c4602ca020c015008a047c013899f000e0efc56d80eb193a03fc0b340358cd204da00ac053000e0a02007c10508890036006805301090036003811b0abd001e020803508f2004c032800f001a005401a847900260124003866901921f1c1cf400780de0104003803508f2003c009809d01d2027401a800f08f2004c024806f001a02b407a81c501a1027601a800f02b611e40098669002a2314024800d0082104c30592f308b203240c584b5019616645eb81c6809300d40038041009211e400680be8093003c01a874900820c4400a8479002602749f29433009235646ab818b083e03c425982150b85027601a8479002619a40078749062235646ab8041002a00d423c801303160cf40d5406f801a0104003803508f2012405f800f099a15c41888749083a403a006c00d006a11e4020800f00261ffc032c565065e062a006c3bb001e0a5c188803508f2009400986690bf2003c0d3813506aa07046ab841f001901060298034800f00d4007801300de02e42d28415008a4dbc0ef92f3000d005601a800f002a01bc2d281e1059500562198013002a10744ae939d0b5a149200ac09d006a) (q (ReplayFast.packedGroup 6 0x46c4311869501a245cc29f85450056009400a86f706c61d340af87f101c620d44ee839500a224a2015c097073a31c2014c005012a006c0078013005200ac06e81a0805704dc04a8013130a1f3402184fa8053003c1338469000a50cc27e4027801e11cc322847b009e0fea00dc01b03860086007828f003600140c980df0026261404b834f0689006e009800505ca241200bc6ad13ba087c7b94011800a004c1d9400f800a004c04784a1001b17040098290801736141a940058052004432c841f000a177c0078985001600f40088659083e00142ef800f00562614022800d027604f4029801a8017002c039843f00410046005841f000a177c039800f130a011466485af0716138c1ce80110de2005c0b9801b0043084c02482f280372bbc037840f1395004620f84e3004200141c5839d001616bc2ef800f005626140228cc900360044040916f044e04f402392110df601a468880268043002c02280f3094204ea00dc005083e0e2c1ce84e30016003c0228cc9004200d4373801a8043008401f812b005d012604889d8805f001420f800b07160e74366804519920124017403f808a139c09d4021801601146648019000a107c1c5839d09c600fc2ef800f005626149ad8021006a1bec2508473027a012c0708d11136209644ee83c700fa01e410f8f731bd605c47aa404b83f24d4434a868b0431008620f800500160114664838b073a138c3738020809305cc02e4047808a445a01fc0050056002c20f80451992030c8e9914308de18849f686270df600fc27184a7002e04ec09e817301e613a400c80e10d1e48f472c403f800a030c015846f008a101401ec659073a0172002c02b00520014171803f001a011409e813b00a600f201fc029000a0e64171803d808e0172014c471001500160228005001a04ec015813d00a6107c089805c800b0114014813b01f203cc09e80050f7a02c4082876f083e1214007802b130a002c664803d02e61c84070801122de439401f80b70b9900fe015800f0016107c022813d016233240b98721130a04ec07980e122de4394008810509ce01c201ec7bd0162002c00b8b3d22c6003c0228d87024628aa014c005083e01d42424021801e006e05e8016800b003c015800b008a332420e8005033e3a040ce814b06de07ac218806d03f2006c3548c5b20221a8c20980831a3209648de8607006a189c010812b03d61ab4023800f130a0114515821f1672019416c8e2300523b42010c6ad008e003c4c280450041006e20e800b083e003c002819f03d61ab40228cc9033a07e4218836f029645bc023802b130a005c2718591003604f409980c5245a112c1fc82870041006e007819f03d6002c356804519923a0402389850036087c5158b391dae1b6c768401b8946002a002c41d008e003c015800b0036001401e817b002e13d401f83c3253201ec13280f5036900fe356817b130a162c10f80e51d6d00f602381eb009628ac3a4800f00560114026803d00920a3401f80a5015e0a8c192404d801e00ac4c28237009a1d24033404b8e92003c015898523a600dc0258237009a019e00081a90cfa119454e404d801e0f845c0404b8e920c4401e403f81462d7a01ec04500021b7c77c40378e922bfc06a818902c20002002c00b0036107401580450cf61aa41be8c5b202210d400283fd04ca447c3a286a300f600d4095803703d60cac01e8083088e128412b403d8056011428c81531456003c4c2804500ce022a01bc413001e011414f803f25160f0c1b683a280371074023802b008a04ec01b803d09de055400d403d808a04f4052800f009607ac3a480490079012e005800f02f6005c1a94049930a0a345c081bb170216dc0ae835707aa48dc9a6403d808a04ec277834a806f0b0c20e8047001e00ac4c2800b008a33240808037194e1ab441291e903d60354024818904ba3bac0e4804d1e0e0d7401e40478056002c0228cc9083e196428685f113621aa400b4037801e261401b81eb01aa2aa44ea8a9b10fa2a9a00dc045027603cc09e800f005626140058cc904761aa41be829b053a14340638037196a006c1b2403782f60212015c00b083e0114664800f065e00ac2dc81170372165c01b80cf27b201d424c847326c201dc344852d2316012c08e814d029e011c020809c808f01140dc800b083e012c2dc8075022e00dc664832f0b2e4f640a6849926c2033c239802b00ee1a248c5852d05d601a4013c027008e0bcc19d822c8097002c239832f083e16e424c9361008a3324015859727b201dc3448075027613bc24f80f9097a03c40228a2b04b2012ca2c86d91aa1012e00480450202336c02585090c7632c203bc7730a3603c203ac4a1001501c6354876f00ea169a033c465144d0176007874a806f0c540054035808a04ec00584a109f9009e10f8173006d002e0128027006a19a4027805d001e0114322807f260a0184277861d01e6139c37e8363168e11fc00c800b02b200e40774035808a00d403b813b09de13040384035804e019c01a4077804e019e0068363004a013c007807f0a7e05643f84035804e04dc027803500ba003c02280bb027613bc2a2813500ce26140d8812f035201c42f283551b6237547038f4d0db20eac2a981eb027101c601a800f008a04ec03080bd0341019e022813b09de04f4013804f0916) (ReplayFast.packedGroup 5 0x12e00580f4800b0014947404993da005a023c005188101160028bf28087001449a4041800a1b7201fc9ad002d00f6002924c807700149f84037800a4f9201ac005192500be0029154805b002c8a48016805700140434029800a023a013c00b0d51008e20f85a68043084400b401f843a005a00ec217002d006e0888016803316bc01281f7096602640a34015820a065a003c00700c5004e005866880230014076400f85be091c1bc4003800a000c0c28c4d04222722000c001000a00c40d48a27030a313410889c9084e1192000c00500221d24003819f18fa31ec018800100be003c0788513028e15445138211015a0e9c4e4400f8e92001c0cf80110062003c0468108801f001400880970e92001c0cf80010316004c00784ff00463c82009c05f015200c2000c0050022025c4978749000e067c01880190026371c00a832f083e000415c8f2080031b6c0008b9509c6007c7714019800a1d24003819f0022025c4978929001e3c8436d86d500060004795841d01820c143514013883e1d24018832f007607247834011800a001c0cf80310e923be4094892b002212f40098dc7002a00b4435907f00323c445fc80411dc500662b08f19094a3c84370801c802b15a42be8f18802700143a48007033e3be40948011083e004c8eb82b90c96016c79084810dc2128404d892e802700143a48007033e3be40948011065e24ac018801309222e4488085611e31004e003805480230014003819f0e923be4494800f1e421b84005892e801f1d24003819f001e000c002800b125e107421a80010cfa24c2007c005001619a4003819f0062003c27f899d006e361c21a92d90bb61074180400f8e92001c0cf8311024a371a006c00510dd002e005841f001a004c90184b3001e03ec07e8015002200840fb80d3009e046424c84730032006c16e4021800a0ce437a85ac802b064c1864011800a004c00782930016107c90180fd01f612cc197800d002a013c0088119093e11cc00c87f7003701dc3444015987e061a009c00b0d820084184801305e210ea009c005001600842ea801301f603f41d9800b0cb2041a007c00b06121b0497e869b23860b72005c00b0026006c64f85ad073a1d2a005c00b09de00541ce8097001e045400bc00512090056002800b0026261414783b305ce0a0c1e386ef0972005a005c0050026003c00a802708e2136427e865928664f940bc800a804f0014013801500e6004c147842b144e0b942ca4027802a025424f85c0802b001400a8029004e006c20f85eb0cce1bdc04486230546141c30b4015800a00a43e380270026261400d828f001e1b348be804f0cce))) (q (ReplayFast.packedGroup 4 0x368a001c283001a0054513801f076e069c69490a9000500562d681a7003e00346948e81002a30ec2978003144d005600681a70086007c6948e81004213342cd8015000247a40034021800a012402580271c4e36440db8e40802700844e0400d88e2013c00280131c1a4fec02e4005803e00ec0148005001a0a5c0158cc500ad00ae00f803b0b36003414b80050b4a00a4019842b0082289a006c01f007600142d2859b0056003410f8a27007a0e64020cb39053100f616d8ede801b001401581a7001a00ec513801f0b4a33140008399000500ce00f85a50ad600ec2cd81a7006500ae00f80050b4a15ac01d859b0052069c215802b0067087c3148ec8805700a4215801f0bda007c002803b198a1044014802b0ce60cb423b87468057069c02d802a800b069c01e801f00520114020803302f200142f08ca300af11c4000403b805211c400f8063014e10c4383805f082200ec65183b728aa0e64260929108a500ee00f806300be029c0d38057059a00ec278405fa7be017a031c1a700c6003400f829700c6000489180ab0d59018e2388029834e00a202fc6ad05a2105c20e818080030c44000405d834e00b200fc01f14410156029908a802f049400b405380be005a005c00b06a10056005801480a30f5c00b404f80d6005a026c10b002d) (q (ReplayFast.packedGroup 3 0x7c0018399001a0004003815b06520edc0028411083a069c69490871d020d946518cd507224bb2004c41107e2164400485af00020edc2648006800b00342b5801f00060e6402984eb000200140078015007e10ac0054015801e007c006817502da0ed4017806101ad003e006801f00060e6402984eb0002196400c400d803e069c00a800d0cb207dc20a83b50072125c00b80250046027c00780190069005e2388014801f007c2098003083a00140d386ad043e05ec007805300b200dc02640158006289c00f841d0732054c14c400d834e05ea001c1a7000605ec0018005003e069c00b805300aa377c219801b008e) (ReplayFast.packedGroup 1 0xc5108001000a00444c24005803a2702001c0310003007c00085a5002500060008005034e0144016400188e2007c0018399083a0034004800109d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37714 : (runProg 6 (evenMask 217) (s37714,get4 s37714 0) p37714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h40 h60 h64 h79 h80 h84 h99 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u42 := (R (R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84) u106 106)
  have good : Claims4 f s37714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R Z7832 u64 64),(R u1 Z3 1)⟩,⟨Z696,Z5139,Z696,Z696⟩,⟨(R u29 Z1503 29),Z6096,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),Z6867,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z180,Z3722,Z180,Z180⟩,⟨Z1122,(R (R Z5264 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6292 u64 64),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2750,Z7160,Z2750,Z2750⟩⟩,⟨⟨Z353,Z4766,Z353,Z353⟩,⟨(R Z1226 u20 20),(R (R Z5388 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2047 40),Z6510,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2892 u104 104),Z7348,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z511 u106 106),Z4910,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1390,Z5757,Z1390,Z1390⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6705 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3183,Z7649,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 Z796 16),(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1535 93),Z6148,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),Z6901,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,(R (R Z5303 u15 15) u79 79),Z1143,Z1143⟩,⟨(R u99 Z1853 99),Z6388,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2780,Z7224,Z2780,Z2780⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z4786 u20 20) u84 84),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1252 u84 84),Z5462,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u42 Z2145 42),Z6554,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2990,Z7386,Z2990,Z2990⟩⟩,⟨⟨Z562,(R (R Z4940 u20 20) u84 84),Z562,Z562⟩,⟨Z1411,Z5974,Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z6746,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3260,Z7683,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5220 u15 15) u79 79),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u16 Z1623 16),Z6190,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2602 113),Z6987,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z3864,Z281,Z281⟩,⟨Z1175,(R (R Z5328 u20 20) u84 84),Z1175,Z1175⟩,⟨(R u40 Z1935 40),Z6430,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u103 Z2823 103),Z7254,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4809,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5553,Z1322,Z1322⟩,⟨Z2219,Z6646,Z2219,Z2219⟩,⟨Z3044,Z7517,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z578 16),(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R Z1462 u124 124),Z6016,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2358 109),Z6774,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3314,Z7721,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3633,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u29 Z1057 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1735 u33 33),Z6242,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2675 u124 124),Z7066,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨Z1198,(R (R Z5359 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,⟨(R u40 Z2859 40),Z7308,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z476,Z4848,Z476,Z476⟩,⟨Z1353,Z5678,Z1353,Z1353⟩,⟨(R u60 Z2252 60),Z6676,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3068 60),Z7615,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z607,(R (R Z5077 u20 20) u84 84),Z607,Z607⟩,⟨(R u93 Z1487 93),Z6054,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u40 (R u16 Z2444 16) 40),Z6829,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨Z3353,Z7757,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R Z7836 u64 64),(R u1 Z12 1)⟩,⟨(R Z719 u80 80),Z5146,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1507 29),(R Z6100 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z6871,Z2522,Z2522⟩⟩,⟨⟨Z189,Z3739,Z189,Z189⟩,⟨Z1128,(R (R Z5271 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u40 Z1831 40),Z6356,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2763,Z7177,Z2763,Z2763⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4770 u15 15) u79 79),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1231,(R (R Z5414 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u40 (R Z2052 u39 39) 40),Z6520,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨(R u113 Z2927 113),(R Z7352 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,(R (R Z4923 u15 15) u79 79),Z536,Z536⟩,⟨Z1394,Z5856,Z1394,Z1394⟩,⟨(R u45 Z2312 45),(R Z6712 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3207,Z7671,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u16 (R Z802 u15 15) 16),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1557 29),Z6156,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2555 113),Z6930,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,Z3823,Z261,Z261⟩,⟨Z1147,(R (R Z5309 u15 15) u79 79),Z1147,Z1147⟩,⟨Z1860,Z6396,Z1860,Z1860⟩,⟨Z2784,Z7233,Z2784,Z2784⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R (R Z4790 u20 20) u84 84),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨(R u93 Z1281 93),Z5477,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u42 Z2156 42),Z6562,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7391 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4957,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1417 60),Z5982,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2329,Z6752,Z2329,Z2329⟩,⟨Z3293,Z7692,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5224 u15 15) u79 79),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1641,Z6208,Z1641,Z1641⟩,⟨(R u113 Z2612 113),Z6999,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z3874,Z286,Z286⟩,⟨Z1180,(R (R Z5335 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1943,Z6438,Z1943,Z1943⟩,⟨(R u103 Z2833 103),Z7275,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4815,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z5589,Z1330,Z1330⟩,⟨(R u99 Z2229 99),(R Z6652 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3048 u124 124),(R Z7551 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z5061 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1468 29),Z6022,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2365 109),(R Z6778 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,Z7727,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨(R u93 Z1082 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6268,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7115,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4736,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1203,(R (R Z5367 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u103 Z2019 103),Z6478,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2870,Z7326,Z2870,Z2870⟩⟩,⟨⟨Z486,Z4864,Z486,Z486⟩,⟨Z1357,Z5701,Z1357,Z1357⟩,⟨(R u42 Z2257 42),Z6681,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7633,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5084 u20 20) u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),Z6062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u104 104),Z6835,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3370,Z7761,Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z7844,(R u65 Z21 65)⟩,⟨(R u16 Z788 16),Z5164,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1527 93),Z6118,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),Z6875,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3773,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1134,(R (R Z5279 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u40 Z1835 40),Z6364,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2771,Z7183,Z2771,Z2771⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4774 u15 15) u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1241,Z5427,Z1241,Z1241⟩,⟨(R u40 Z2056 40),(R Z6530 u64 64),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u113 Z2939 113),Z7360,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,(R (R Z4928 u15 15) u79 79),Z546,Z546⟩,⟨Z1401,Z5907,Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z6726,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),Z7675,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5208 u15 15) u79 79),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),(R Z6168 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2574,Z6956,Z2574,Z2574⟩⟩,⟨⟨Z268,Z3829,Z268,Z268⟩,⟨Z1155,(R (R Z5315 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u45 Z1880 45),Z6404,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2796,Z7241,Z2796,Z2796⟩⟩,⟨⟨Z391,(R (R Z4797 u20 20) u84 84),Z391,Z391⟩,⟨(R u93 Z1293 93),Z5502,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u42 Z2160 42),Z6630,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u60 Z3005 60),(R Z7397 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4980,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1429 60),Z5992,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2333 45),Z6758,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3300,Z7713,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,(R (R Z5230 u15 15) u79 79),Z979,Z979⟩,⟨(R Z1653 u80 80),Z6216,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2616 113),(R Z7021 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1186,(R (R Z5342 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1967,(R Z6446 u64 64),Z1967,Z1967⟩,⟨(R u40 Z2843 40),Z7280,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z455,Z4827,Z455,Z455⟩,⟨Z1337,Z5604,Z1337,Z1337⟩,⟨Z2242,Z6660,Z2242,Z2242⟩,⟨(R u60 Z3054 60),Z7578,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z593,(R (R Z5067 u15 15) u79 79),Z593,Z593⟩,⟨(R u29 Z1474 29),Z6030,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z6818,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,Z7748,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3707,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1107,(R (R Z5252 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6276,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2708 113),Z7122,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z329,Z4741,Z329,Z329⟩,⟨Z1210,(R (R Z5372 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u103 Z2023 103),Z6486,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2877,Z7336,Z2877,Z2877⟩⟩,⟨⟨Z497,Z4874,Z497,Z497⟩,⟨Z1363,Z5719,Z1363,Z1363⟩,⟨Z2273,(R Z6686 u64 64),Z2273,Z2273⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7639,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z618,Z5100,Z618,Z618⟩,⟨(R u93 Z1495 93),Z6078,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6842,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3380,Z7818,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3495,Z7849,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u16 Z792 16),(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1531 93),Z6132,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),(R Z6882 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z218,Z3795,Z218,Z218⟩,⟨Z1139,(R (R Z5284 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u99 Z1846 99),Z6380,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2775,Z7203,Z2775,Z2775⟩⟩,⟨⟨Z365,(R (R Z4782 u15 15) u79 79),Z365,Z365⟩,⟨(R Z1248 u84 84),Z5445,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2122 109),Z6546,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),Z7381,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z558,(R (R Z4935 u15 15) u79 79),Z558,Z558⟩,⟨Z1407,Z5958,Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z6741,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3245,Z7679,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,(R (R Z5213 u15 15) u79 79),Z929,Z929⟩,⟨(R u93 Z1592 93),Z6182,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z6975,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z273,Z3858,Z273,Z273⟩,⟨Z1165,(R (R Z5321 u20 20) u84 84),Z1165,Z1165⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6422,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2816 103),(R Z7247 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4802,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1309,Z5538,Z1309,Z1309⟩,⟨(R Z2210 u35 35),Z6636,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3018,Z7505,Z3018,Z3018⟩⟩,⟨⟨Z574,Z5007,Z574,Z574⟩,⟨Z1442,Z6008,Z1442,Z1442⟩,⟨(R u45 Z2337 45),Z6768,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3310,(R Z7717 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5235 u15 15) u79 79),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1657 u80 80),(R Z6230 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u60 Z2645 60),Z7029,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨Z1193,(R (R Z5352 u20 20) u84 84),Z1193,Z1193⟩,⟨(R Z1971 u104 104),Z6454,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2850 40),Z7285,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u42 Z469 42),Z4834,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1345,Z5645,Z1345,Z1345⟩,⟨(R u42 Z2246 42),Z6668,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u60 Z3061 60),Z7591,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z600,(R (R Z5072 u15 15) u79 79),Z600,Z600⟩,⟨(R u29 Z1483 29),Z6046,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6825,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3337,(R Z7753 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z172,Z3715,Z172,Z172⟩,⟨Z1116,(R (R Z5258 u15 15) u79 79),Z1116,Z1116⟩,⟨(R u99 Z1800 99),Z6284,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2731,Z7134,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z336 103),Z4753,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1217,(R (R Z5380 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u40 Z2043 40),Z6494,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2887 u104 104),Z7341,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z507 u106 106),Z4894,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1374,Z5745,Z1374,Z1374⟩,⟨(R (R Z2289 u106 106) u124 124),Z6696,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3179 u64 64),Z7645,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5118,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z6086,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6847 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3405,Z7824,Z3405,Z3405⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,Z7833,(R u1 Z4 1)⟩,⟨Z714,Z5142,Z714,Z714⟩,⟨(R u29 Z1504 29),(R Z6097 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),(R Z6868 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z182,Z3733,Z182,Z182⟩,⟨Z1124,(R (R Z5266 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,⟨Z2754,Z7165,Z2754,Z2754⟩⟩,⟨⟨Z354,Z4767,Z354,Z354⟩,⟨(R Z1227 u20 20),(R (R Z5389 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2048 40),Z6512,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u49 Z2895 49),Z7349,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4916,Z512,Z512⟩,⟨Z1391,Z5784,Z1391,Z1391⟩,⟨(R u45 Z2297 45),(R Z6706 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,Z7667,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 Z797 16),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1536 93),Z6150,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),Z6914,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3813,Z244,Z244⟩,⟨Z1144,(R (R Z5305 u15 15) u79 79),Z1144,Z1144⟩,⟨(R u99 Z1854 99),Z6390,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2781,Z7227,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4787 u20 20) u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1253 u84 84),Z5464,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u42 Z2150 42),Z6556,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7387 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4941 u20 20) u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1412,Z5976,Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z6747 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,Z7685,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z934 u81 81),(R (R Z5221 u15 15) u79 79),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1628 u64 64),Z6192,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2603 113),Z6989,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z3866,Z282,Z282⟩,⟨Z1177,(R (R Z5329 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u40 Z1936 40),Z6432,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u103 Z2829 103),(R Z7256 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z429,Z4811,Z429,Z429⟩,⟨Z1323,Z5555,Z1323,Z1323⟩,⟨(R u99 Z2220 99),Z6648,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3045,Z7524,Z3045,Z3045⟩⟩,⟨⟨Z579,(R (R Z5058 u15 15) u79 79),Z579,Z579⟩,⟨(R (R Z1463 u84 84) u124 124),Z6017,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2359 109),Z6775,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3315 u124 124),(R Z7722 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1750,Z6246,Z1750,Z1750⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7067 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z299,Z4733,Z299,Z299⟩,⟨Z1199,(R (R Z5362 u20 20) u84 84),Z1199,Z1199⟩,⟨(R Z1976 u104 104),Z6472,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2862 u64 64),Z7318,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u42 Z478 42),Z4855,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1354,Z5679,Z1354,Z1354⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6677,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨(R u60 Z3072 60),(R Z7617 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z611,(R (R Z5078 u20 20) u84 84),Z611,Z611⟩,⟨(R u93 Z1488 93),Z6056,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6832,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3355,(R Z7758 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3458,Z7840,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z720 u80 80),Z5147,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z6102,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2523 49),Z6872,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3756,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1131,(R (R Z5272 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1832,Z6358,Z1832,Z1832⟩,⟨Z2764,Z7178,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4771 u15 15) u79 79),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1235,(R (R Z5417 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6522,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u113 Z2928 113),Z7355,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4924 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1395,Z5859,Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z6713,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,(R Z7672 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3530,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u16 Z803 16),(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u29 Z1564 29),Z6158,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),(R Z6931 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,Z3825,Z262,Z262⟩,⟨Z1148,(R (R Z5312 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1864,(R Z6398 u64 64),Z1864,Z1864⟩,⟨Z2785,Z7234,Z2785,Z2785⟩⟩,⟨⟨Z380,(R (R Z4793 u20 20) u84 84),Z380,Z380⟩,⟨(R u93 Z1286 93),Z5479,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2157 42),Z6564,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7393,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z567,Z4962,Z567,Z567⟩,⟨(R u60 Z1420 60),Z5984,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6753,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3294,Z7693,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5225 u15 15) u79 79),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1645,Z6210,Z1645,Z1645⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7016,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1181,(R (R Z5338 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1956,Z6440,Z1956,Z1956⟩,⟨Z2835,(R Z7277 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z446 65),Z4817,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,Z5593,Z1333,Z1333⟩,⟨(R u99 Z2230 99),Z6654,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3049 u124 124),Z7553,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z5062 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1469 29),Z6024,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2381 u106 106),Z6794,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3319,Z7730,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z159,Z3690,Z159,Z159⟩,⟨(R u93 Z1083 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1761 u97 97),Z6270,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7117 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z4737,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1204,(R (R Z5368 u20 20) u84 84),Z1204,Z1204⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6480,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2871,Z7330,Z2871,Z2871⟩⟩,⟨⟨Z488,Z4870,Z488,Z488⟩,⟨Z1358,Z5704,Z1358,Z1358⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6682,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7636,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z615,(R (R Z5087 u20 20) u84 84),Z615,Z615⟩,⟨(R u93 Z1492 93),Z6064,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6836,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3372,Z7763,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7846,(R u65 Z24 65)⟩,⟨(R u16 Z789 16),Z5182,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1528 93),Z6122,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z6876,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨Z1135,(R (R Z5280 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u40 Z1836 40),Z6374,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2772,Z7185,Z2772,Z2772⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R (R Z4775 u15 15) u79 79),(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1242,Z5432,Z1242,Z1242⟩,⟨Z2083,(R Z6532 u64 64),Z2083,Z2083⟩,⟨Z2942,(R Z7361 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z547,(R (R Z4931 u15 15) u79 79),Z547,Z547⟩,⟨Z1403,Z5935,Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z6728,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),Z7676,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5209 u15 15) u79 79),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6170,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6961,Z2575,Z2575⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨Z1157,(R (R Z5316 u20 20) u84 84),Z1157,Z1157⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6408,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2808 u39 39),Z7242,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4798 u20 20) u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1299 93),Z5521,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u42 Z2162 42),Z6632,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u60 Z3006 60),Z7489,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4991,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1432 60),Z6002,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6759,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3304,Z7714,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z980,(R (R Z5231 u15 15) u79 79),Z980,Z980⟩,⟨Z1654,Z6218,Z1654,Z1654⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7022,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨Z1187,(R (R Z5343 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1968,(R Z6448 u64 64),Z1968,Z1968⟩,⟨Z2844,Z7281,Z2844,Z2844⟩⟩,⟨⟨Z459,Z4828,Z459,Z459⟩,⟨Z1342,Z5606,Z1342,Z1342⟩,⟨(R u42 Z2243 42),Z6662,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u60 Z3055 60),Z7581,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z594,(R (R Z5068 u15 15) u79 79),Z594,Z594⟩,⟨(R u29 Z1475 29),Z6034,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),Z6822,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,Z7749,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3708,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1108,(R (R Z5254 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6278,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2714 113),Z7125,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4745,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1211,(R (R Z5373 u20 20) u84 84),Z1211,Z1211⟩,⟨(R (R u103 Z2027 103) u104 104),Z6488,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2879,Z7337,Z2879,Z2879⟩⟩,⟨⟨Z499,Z4875,Z499,Z499⟩,⟨Z1368,Z5721,Z1368,Z1368⟩,⟨Z2275,(R Z6688 u64 64),Z2275,Z2275⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7640,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5101,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z6080,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6843,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3382,Z7820,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3496,(R Z7851 u64 64),Z35⟩,⟨(R u16 Z793 16),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1532 93),Z6142,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),Z6889,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R (R Z5299 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u99 Z1847 99),Z6382,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2776,Z7212,Z2776,Z2776⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4783 u15 15) u79 79),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1249 u84 84),Z5448,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2128 109),Z6548,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 (R u42 Z2962 42) 60),(R Z7382 u64 64),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4936 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1408,Z5960,Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z6742,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3246,Z7680,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5216 u15 15) u79 79),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1594 93),Z6184,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2586 49),Z6979,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z275,Z3859,Z275,Z275⟩,⟨Z1167,(R (R Z5322 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6424,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2819 103),Z7250,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4803,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1315,Z5541,Z1315,Z1315⟩,⟨(R Z2211 u35 35),Z6638,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3038,Z7506,Z3038,Z3038⟩⟩,⟨⟨Z575,Z5010,Z575,Z575⟩,⟨Z1445,Z6010,Z1445,Z1445⟩,⟨(R u45 Z2338 45),Z6769,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3311 u124 124),Z7718,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3619,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5236 u15 15) u79 79),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1658 u80 80),(R Z6232 u64 64),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2651 u20 20),(R Z7030 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨Z1195,(R (R Z5353 u20 20) u84 84),Z1195,Z1195⟩,⟨(R Z1972 u104 104),Z6456,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2852 40),(R Z7286 u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z471,Z4836,Z471,Z471⟩,⟨Z1347,Z5657,Z1347,Z1347⟩,⟨(R u60 Z2248 60),(R Z6670 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3062 60),Z7592,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z601,(R (R Z5073 u20 20) u84 84),Z601,Z601⟩,⟨(R u93 Z1484 93),Z6048,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z6826,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,Z7754,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z174,Z3716,Z174,Z174⟩,⟨Z1118,(R (R Z5259 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6286,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2734,Z7152,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z342 103),Z4755,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1221,(R (R Z5384 u20 20) u84 84),Z1221,Z1221⟩,⟨(R u40 Z2044 40),Z6496,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2889 u104 104),(R Z7342 u64 64),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z508 u106 106),Z4897,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1380,Z5746,Z1380,Z1380⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6698 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3180 u64 64),Z7646,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5122,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z6088,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6863,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3413,Z7825,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z7834,(R u1 Z5 1)⟩,⟨Z715,Z5143,Z715,Z715⟩,⟨(R u29 Z1505 29),(R Z6098 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),Z6869,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨Z1125,(R (R Z5267 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u40 Z1829 40),Z6352,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2757,Z7170,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R (R Z4768 u15 15) u20 20) u79 79) u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1229,(R (R Z5404 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u40 Z2049 40),Z6516,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2916,Z7350,Z2916,Z2916⟩⟩,⟨⟨Z522,(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84),Z522,Z522⟩,⟨Z1392,Z5806,Z1392,Z1392⟩,⟨(R u45 Z2298 45),(R Z6708 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3205,Z7668,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u16 (R Z798 u15 15) 16),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u29 Z1554 29),Z6152,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),Z6925,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨Z1145,(R (R Z5306 u15 15) u79 79),Z1145,Z1145⟩,⟨Z1858,Z6392,Z1858,Z1858⟩,⟨Z2782,Z7231,Z2782,Z2782⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R (R Z4788 u20 20) u84 84),(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1254,Z5469,Z1254,Z1254⟩,⟨(R u42 Z2151 42),Z6558,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2994 u124 124),Z7389,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4942 u20 20) u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1413,Z5978,Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z6748,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,Z7690,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z87,Z3582,Z87,Z87⟩,⟨Z936,(R (R Z5222 u15 15) u79 79),Z936,Z936⟩,⟨Z1637,Z6194,Z1637,Z1637⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6994,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨Z1178,(R (R Z5330 u20 20) u84 84),Z1178,Z1178⟩,⟨(R u40 Z1937 40),Z6434,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u103 Z2830 103),Z7272,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4812,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5580,Z1327,Z1327⟩,⟨(R u99 Z2223 99),(R Z6649 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3046 u124 124),Z7546,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z580,(R (R Z5059 u15 15) u79 79),Z580,Z580⟩,⟨(R (R Z1464 u84 84) u124 124),Z6018,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2363 109),Z6776,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3316 u124 124),Z7724,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3639,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1076 93),(R (R Z5243 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,Z6248,Z1751,Z1751⟩,⟨(R Z2677 u84 84),Z7108,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z300,(R (R Z4734 u15 15) u79 79),Z300,Z300⟩,⟨Z1200,(R (R Z5363 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6474,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2867,(R Z7319 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u42 Z479 42),Z4857,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1355,Z5693,Z1355,Z1355⟩,⟨(R u42 Z2255 42),Z6678,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7625,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5079 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z6058,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,Z6833,Z2467,Z2467⟩,⟨Z3357,Z7759,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R Z7841 u64 64),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z5148,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1509 29),Z6106,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R Z6873 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3763,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1132,(R (R Z5273 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1833,Z6360,Z1833,Z1833⟩,⟨Z2768,Z7181,Z2768,Z2768⟩⟩,⟨⟨Z359,(R (R Z4772 u15 15) u79 79),Z359,Z359⟩,⟨Z1236,Z5420,Z1236,Z1236⟩,⟨(R u40 (R Z2054 u39 39) 40),Z6524,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨(R u113 Z2933 113),Z7356,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,(R (R Z4925 u15 15) u79 79),Z541,Z541⟩,⟨Z1396,Z5865,Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6719,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,Z7673,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),Z883,Z883⟩,⟨(R u29 Z1566 29),Z6160,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),Z6948,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,Z3826,Z263,Z263⟩,⟨Z1152,(R (R Z5313 u20 20) u84 84),Z1152,Z1152⟩,⟨(R Z1870 u104 104),(R Z6400 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2786,Z7235,Z2786,Z2786⟩⟩,⟨⟨Z382,(R (R Z4794 u20 20) u84 84),Z382,Z382⟩,⟨(R u93 Z1287 93),Z5480,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2158 42),(R Z6566 u64 64),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2999,(R Z7394 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z568,Z4970,Z568,Z568⟩,⟨(R u60 Z1423 60),Z5988,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2331 45),Z6754,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3298,Z7694,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5226 u15 15) u79 79),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1647,Z6212,Z1647,Z1647⟩,⟨(R u113 Z2614 113),Z7017,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,⟨Z1183,(R (R Z5340 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1957,Z6442,Z1957,Z1957⟩,⟨Z2840,Z7278,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z447 65),Z4822,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5598,Z1335,Z1335⟩,⟨(R u99 Z2235 99),Z6656,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3050 u124 124),Z7559,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z5063 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1470 29),(R Z6026 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6808,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R Z7731 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3691,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1091 u81 81),(R (R Z5248 u15 15) u79 79),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6272,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2682 49),Z7118,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4738,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1205,(R (R Z5369 u20 20) u84 84),Z1205,Z1205⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6482,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2873,(R Z7331 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z491,Z4871,Z491,Z491⟩,⟨Z1359,Z5707,Z1359,Z1359⟩,⟨(R u60 Z2259 60),Z6683,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7637,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z616 u80 80),Z5092,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),Z6074,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2484 u80 80),(R Z6838 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3373,Z7766,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7847 u64 64),(R u65 Z25 65)⟩,⟨(R u16 Z790 16),Z5188,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1529 93),Z6128,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2529 49),(R Z6877 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,(R (R Z5281 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u40 Z1837 40),Z6376,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2773,Z7186,Z2773,Z2773⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4779 u15 15) u79 79),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1243,Z5434,Z1243,Z1243⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6542,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2946,Z7377,Z2946,Z2946⟩⟩,⟨⟨Z548,(R (R Z4932 u15 15) u79 79),Z548,Z548⟩,⟨Z1404,Z5954,Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z6736,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,(R Z7677 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z5210 u15 15) u79 79),Z926,Z926⟩,⟨(R u93 Z1583 93),Z6178,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),Z6971,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨Z1158,(R (R Z5317 u20 20) u84 84),Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z6410,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2810 u39 39),Z7243,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4799,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1304 u81 81),Z5523,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2189,Z6633,Z2189,Z2189⟩,⟨(R u60 Z3008 60),Z7501,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u16 Z572 16),Z5001,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R Z1434 u20 20),Z6004,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6761,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3305,Z7715,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5233 u15 15) u79 79),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1655 u80 80),Z6222,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2628,Z7024,Z2628,Z2628⟩⟩,⟨⟨Z292,Z3880,Z292,Z292⟩,⟨Z1190,(R (R Z5348 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1969,Z6450,Z1969,Z1969⟩,⟨(R u40 Z2846 40),(R Z7282 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z465,Z4829,Z465,Z465⟩,⟨Z1343,Z5623,Z1343,Z1343⟩,⟨(R u42 Z2244 42),Z6664,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u60 Z3056 60),Z7585,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z595,(R (R Z5069 u15 15) u79 79),Z595,Z595⟩,⟨(R u29 Z1477 29),Z6036,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6823,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3333,Z7751,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3710,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1111,(R (R Z5256 u15 15) u79 79),Z1111,Z1111⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6280,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2720 113),Z7130,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z332,(R (R Z4751 u15 15) u79 79),Z332,Z332⟩,⟨Z1215,(R (R Z5377 u20 20) u84 84),Z1215,Z1215⟩,⟨(R u40 Z2041 40),(R Z6490 u64 64),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2881,Z7338,Z2881,Z2881⟩⟩,⟨⟨Z502,Z4889,Z502,Z502⟩,⟨Z1369,Z5723,Z1369,Z1369⟩,⟨Z2277,Z6690,Z2277,Z2277⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7641,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5103,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),Z6082,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6845,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,Z7821,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3498,(R Z7852 u64 64),(R u1 Z36 1)⟩,⟨(R u16 Z794 16),(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1533 93),Z6144,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),Z6890,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R (R Z5301 u15 15) u79 79),Z1141,Z1141⟩,⟨(R u99 Z1848 99),Z6384,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2777,Z7217,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4784 u20 20) u84 84),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1250 u84 84),Z5453,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6550,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u42 Z2965 42),Z7383,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4937 u20 20) u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1409,Z5962,Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z6743,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,(R Z7681 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5217 u15 15) u79 79),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1604 u79 79),Z6186,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2588 49),Z6982,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3860,Z276,Z276⟩,⟨Z1170,(R (R Z5323 u20 20) u84 84),Z1170,Z1170⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,⟨(R u103 Z2821 103),Z7251,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4804,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1318,Z5542,Z1318,Z1318⟩,⟨Z2212,Z6640,Z2212,Z2212⟩,⟨Z3041,Z7509,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z576 16),Z5017,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1451,Z6012,Z1451,Z1451⟩,⟨(R u45 Z2339 45),Z6772,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3312 u124 124),Z7719,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u81 81),(R (R Z5237 u15 15) u79 79),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1712,Z6238,Z1712,Z1712⟩,⟨Z2660,Z7034,Z2660,Z2660⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨Z1196,(R (R Z5354 u20 20) u84 84),Z1196,Z1196⟩,⟨(R Z1973 u104 104),Z6466,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2853,Z7290,Z2853,Z2853⟩⟩,⟨⟨(R u42 Z472 42),Z4839,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1348,Z5662,Z1348,Z1348⟩,⟨Z2249,(R Z6672 u64 64),Z2249,Z2249⟩,⟨(R u60 Z3066 60),Z7594,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z605,(R (R Z5075 u20 20) u84 84),Z605,Z605⟩,⟨(R u93 Z1485 93),Z6050,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6827,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3351,Z7755,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z176,Z3718,Z176,Z176⟩,⟨Z1119,(R (R Z5262 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6288,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2748,Z7155,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z345 103),Z4757,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1222 u20 20),(R (R Z5385 u20 20) u84 84),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u40 Z2045 40),Z6506,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2890 u104 104),Z7343,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z509 u106 106),Z4899,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1383,Z5748,Z1383,Z1383⟩,⟨(R (R Z2292 u106 106) u124 124),Z6702,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3181 u64 64),Z7647,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z671,Z5132,Z671,Z671⟩,⟨(R u29 Z1501 29),Z6090,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6864,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3417,Z7830,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z7835,(R u1 Z8 1)⟩,⟨(R Z718 u80 80),Z5144,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),(R Z6099 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6870,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3737,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,(R (R Z5268 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u40 Z1830 40),Z6354,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2762,Z7176,Z2762,Z2762⟩⟩,⟨⟨Z356,(R (R Z4769 u15 15) u79 79),Z356,Z356⟩,⟨Z1230,(R (R Z5410 u20 20) u84 84),Z1230,Z1230⟩,⟨(R u40 Z2050 40),Z6518,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2921 113),Z7351,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4922 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1393,Z5810,Z1393,Z1393⟩,⟨(R u45 Z2301 45),(R Z6710 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3206,Z7670,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u16 (R Z799 u15 15) 16),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u29 Z1555 29),Z6154,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),Z6927,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,Z3818,Z256,Z256⟩,⟨Z1146,(R (R Z5308 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1859,Z6394,Z1859,Z1859⟩,⟨Z2783,Z7232,Z2783,Z2783⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z4789 u20 20) u84 84),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u29 Z1255 29),Z5475,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u42 Z2152 42),Z6560,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7390,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z565,(R (R Z4943 u20 20) u84 84),Z565,Z565⟩,⟨Z1414,Z5980,Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z6750,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3292,Z7691,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z88,Z88⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5223 u15 15) u79 79),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1639,Z6206,Z1639,Z1639⟩,⟨(R u113 Z2605 113),Z6996,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨Z1179,(R (R Z5331 u20 20) u84 84),Z1179,Z1179⟩,⟨(R u40 Z1940 40),Z6436,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u103 Z2832 103),Z7273,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,Z5587,Z1329,Z1329⟩,⟨(R u99 Z2224 99),(R Z6650 u64 64),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3047 u124 124),Z7547,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z581,(R (R Z5060 u15 15) u79 79),Z581,Z581⟩,⟨(R (R Z1465 u84 84) u124 124),Z6020,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2364 109),Z6777,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3317,Z7725,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3641,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1077 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6254,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7111,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4735 u20 20) u84 84),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1201,(R (R Z5364 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6476,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2868,Z7322,Z2868,Z2868⟩⟩,⟨⟨Z480,Z4859,Z480,Z480⟩,⟨Z1356,Z5694,Z1356,Z1356⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6680,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7630,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5082 u20 20) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),Z6060,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,Z6834,Z2473,Z2473⟩,⟨Z3359,Z7760,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,(R Z7842 u64 64),(R u65 Z20 65)⟩,⟨Z722,Z5156,Z722,Z722⟩,⟨(R u29 Z1510 29),Z6114,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3765,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1133,(R (R Z5275 u15 15) u79 79),Z1133,Z1133⟩,⟨Z1834,Z6362,Z1834,Z1834⟩,⟨Z2770,Z7182,Z2770,Z2770⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4773 u15 15) u79 79),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1237,Z5421,Z1237,Z1237⟩,⟨(R u40 (R Z2055 u39 39) 40),Z6528,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u113 Z2934 113),Z7357,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z542,(R (R Z4926 u15 15) u79 79),Z542,Z542⟩,⟨Z1400,Z5868,Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,Z7674,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1568 29),Z6162,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2558 113),Z6952,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3827,Z267,Z267⟩,⟨Z1154,(R (R Z5314 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1871,Z6402,Z1871,Z1871⟩,⟨Z2787,Z7238,Z2787,Z2787⟩⟩,⟨⟨Z385,(R (R Z4795 u20 20) u84 84),Z385,Z385⟩,⟨(R u93 Z1292 93),Z5498,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2159 42),(R Z6568 u64 64),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u60 Z3003 60),Z7395,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z569,Z4979,Z569,Z569⟩,⟨(R u60 Z1426 60),Z5990,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6757,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3299,Z7712,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z962 u17 17),(R (R Z5229 u15 15) u79 79),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1650,Z6214,Z1650,Z1650⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7019,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨Z1184,(R (R Z5341 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1960,Z6444,Z1960,Z1960⟩,⟨Z2841,Z7279,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z452 65),Z4825,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1336,Z5599,Z1336,Z1336⟩,⟨Z2238,Z6658,Z2238,Z2238⟩,⟨Z3051,Z7571,Z3051,Z3051⟩⟩,⟨⟨Z585,(R (R Z5064 u15 15) u79 79),Z585,Z585⟩,⟨(R u29 Z1473 29),(R Z6028 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z6812,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3321,(R Z7732 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z163,Z3696,Z163,Z163⟩,⟨Z1095,(R (R Z5249 u15 15) u79 79),Z1095,Z1095⟩,⟨(R (R Z1763 u97 97) u106 106),Z6274,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2705,Z7121,Z2705,Z2705⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4740,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1209,(R (R Z5371 u20 20) u84 84),Z1209,Z1209⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6484,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2875,Z7332,Z2875,Z2875⟩⟩,⟨⟨Z496,Z4872,Z496,Z496⟩,⟨Z1360,Z5715,Z1360,Z1360⟩,⟨(R u60 Z2261 60),Z6684,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7638,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),Z5093,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),Z6076,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6841,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3375,(R Z7767 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R Z7848 u64 64),(R u65 Z28 65)⟩,⟨(R u16 Z791 16),Z5192,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1530 93),Z6130,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),Z6881,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1138,(R (R Z5283 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1838,Z6378,Z1838,Z1838⟩,⟨Z2774,(R Z7187 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4780 u15 15) u79 79),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1247,Z5441,Z1247,Z1247⟩,⟨(R u109 Z2121 109),Z6544,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 (R u42 Z2958 42) 60),Z7378,(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨Z554,(R (R Z4933 u15 15) u79 79),Z554,Z554⟩,⟨Z1406,Z5956,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z6737,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,Z7678,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R (R Z5211 u15 15) u79 79),Z927,Z927⟩,⟨(R u93 Z1590 93),Z6180,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),Z6972,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z271,Z3854,Z271,Z271⟩,⟨Z1160,(R (R Z5318 u20 20) u84 84),Z1160,Z1160⟩,⟨(R u109 Z1906 109),Z6412,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2815,Z7245,Z2815,Z2815⟩⟩,⟨⟨(R Z402 u104 104),Z4800,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨Z2199,Z6634,Z2199,Z2199⟩,⟨(R u60 Z3009 60),Z7502,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z573,Z5006,Z573,Z573⟩,⟨Z1440,Z6006,Z1440,Z1440⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z6763 u64 64),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3306,Z7716,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5234 u15 15) u79 79),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1656 u80 80),Z6224,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u60 Z2636 60),Z7025,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨Z1191,(R (R Z5350 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1970,Z6452,Z1970,Z1970⟩,⟨Z2847,Z7284,Z2847,Z2847⟩⟩,⟨⟨(R u42 Z466 42),Z4833,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1344,Z5624,Z1344,Z1344⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6666,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R u60 Z3060 60),Z7590,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z599,(R (R Z5071 u15 15) u79 79),Z599,Z599⟩,⟨(R u29 Z1480 29),Z6038,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2411 109),Z6824,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,Z7752,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3713,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1114,(R (R Z5257 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u99 Z1799 99),Z6282,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2726 113),Z7132,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4752 u20 20) u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1216,(R (R Z5378 u20 20) u84 84),Z1216,Z1216⟩,⟨(R u40 Z2042 40),(R Z6492 u64 64),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2884,Z7339,Z2884,Z2884⟩⟩,⟨⟨Z506,Z4890,Z506,Z506⟩,⟨Z1370,Z5742,Z1370,Z1370⟩,⟨Z2286,Z6694,Z2286,Z2286⟩,⟨Z3158,(R Z7642 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5116,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z6084,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),Z6846,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3386,(R Z7822 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u16 Z795 16),(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1534 93),Z6146,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),(R Z6900 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3801,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,(R (R Z5302 u15 15) u79 79),Z1142,Z1142⟩,⟨(R u99 Z1852 99),Z6386,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2778,Z7221,Z2778,Z2778⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R (R Z4785 u20 20) u84 84),(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1251,Z5460,Z1251,Z1251⟩,⟨(R u42 Z2138 42),Z6552,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2979,Z7384,Z2979,Z2979⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4939 u20 20) u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1410,Z5966,Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6745,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,Z7682,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5218 u15 15) u79 79),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1606,Z6188,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z6986,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨Z1172,(R (R Z5325 u20 20) u84 84),Z1172,Z1172⟩,⟨(R u40 Z1925 40),Z6428,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2822,Z7252,Z2822,Z2822⟩⟩,⟨⟨Z406,Z4808,Z406,Z406⟩,⟨Z1321,Z5547,Z1321,Z1321⟩,⟨(R u99 Z2217 99),Z6644,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3043,Z7510,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z577 16),Z5047,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6014,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2357 109),Z6773,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3313 u124 124),Z7720,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u42 Z1723 42),Z6240,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2666,(R Z7035 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z297,Z3885,Z297,Z297⟩,⟨Z1197,(R (R Z5357 u20 20) u84 84),Z1197,Z1197⟩,⟨(R Z1974 u104 104),Z6468,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2856 40),(R Z7291 u64 64),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u42 Z475 42),Z4844,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1349,Z5674,Z1349,Z1349⟩,⟨(R u60 Z2250 60),Z6674,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3067 60),Z7612,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z606,(R (R Z5076 u20 20) u84 84),Z606,Z606⟩,⟨(R u93 Z1486 93),Z6052,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,(R Z6828 u64 64),Z2435,Z2435⟩,⟨Z3352,Z7756,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z178,Z3719,Z178,Z178⟩,⟨Z1121,(R (R Z5263 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z6290 u64 64),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2749,(R Z7157 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R Z347 u79 79),Z4759,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R Z1224 u20 20),(R (R Z5386 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2046 40),Z6508,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2891 u104 104),Z7346,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4904 u15 15) u79 79),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1388,Z5752,Z1388,Z1388⟩,⟨(R Z2293 u124 124),Z6704,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3182 u64 64),Z7648,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z5137,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),Z6094,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z6866,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3418,(R Z7831 u64 64),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37714 ok37714)
