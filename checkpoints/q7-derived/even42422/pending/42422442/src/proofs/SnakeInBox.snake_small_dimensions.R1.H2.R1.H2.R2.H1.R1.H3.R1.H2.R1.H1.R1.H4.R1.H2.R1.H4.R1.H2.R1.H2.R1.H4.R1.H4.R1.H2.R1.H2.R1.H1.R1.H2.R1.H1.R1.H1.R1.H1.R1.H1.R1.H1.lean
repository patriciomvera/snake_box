import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28604 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 86871619387416) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 100617059360903) (lf 1107970729880502284) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728441) (lf 1108004263508508680) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584194667) (lf 936857585284857894) (lf 7584194667) (lf 7584194667))) (node (node (lf 95117487743109) (lf 94568603549726) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 1130504672546062372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704738771155) (lf 882783596853985294) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805928259798) (lf 1107999869891428408) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516339658901) (lf 95669054717996) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 140754334285892) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 828744798566744086) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178789) (lf 1071984268622545000) (lf 3178789) (lf 3178789))) (node (node (lf 972878684850667668) (lf 117661971955796) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288604825) (lf 11140382728) (lf 106115288604825) (lf 106115288604825)) (node (lf 1594336947366314084) (lf 127556637229126) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 140747018821646) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023044231) (lf 666609713886167052) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080995317913796782) (lf 891820483057057840) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96216999387275) (lf 116558836432926) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 891803996086911014) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002017000365523092) (lf 7969885230639977381902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862694456) (lf 936857587298123844) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 47830836387863) (lf 117659287601196) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 138003206504536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 101166076067876) (lf 1827019) (lf 1827019)) (node (lf 3244337) (lf 1153051261475323992) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 137998775795720) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548443) (lf 140748494503944) (lf 1548443) (lf 1548443)) (node (lf 15638241477) (lf 135254426697816) (lf 15638241477) (lf 15638241477)) (lf 7822122127965194256400))) (node (node (node (lf 10134610055) (lf 92369446043676) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160359) (lf 11007123492) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772246155) (lf 972854491231944716) (lf 15772246155) (lf 15772246155)) (node (lf 141303419347177) (lf 140750776483888) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26939175837705) (lf 8264925063722461151272) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605713) (lf 118757658394672) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804250415303) (lf 1153003977911222292) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 1153040265016705092) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 123156980039726) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1130538760896692312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 130853024677926) (lf 15101305045) (lf 15101305045)) (lf 3506497)) (node (node (lf 999903581552459918) (lf 16846028808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575901) (lf 134148203610120) (lf 4362575901) (lf 4362575901)) (node (lf 16040927463) (lf 9002758795676143108132) (lf 16040927463) (lf 16040927463)) (lf 6420241635954756255760))) (node (node (node (lf 13624254603) (lf 105563585773596) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 15838961772) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 101164599672846) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1108013059601662000) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 105564391079976) (lf 14161436819) (lf 14161436819)) (node (lf 16308920467) (lf 1130538758749208632) (lf 16308920467) (lf 16308920467)) (node (lf 5973401685) (lf 936856484565254164) (lf 5973401685) (lf 5973401685)) (node (lf 3277077) (lf 8781623065464292442182) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346057) (lf 1474612) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339638497305) (lf 747675606019325960) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457348696) (lf 118759604551736) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3318163)) (node (node (lf 810742502202318980) (lf 10403020812) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4228243487) (lf 972886377069330440) (lf 4228243487) (lf 4228243487)) (node (lf 132506789404841) (lf 8781695104366632828964) (lf 132506789404841) (lf 132506789404841)) (lf 100065222246416)))) (node (node (node (node (lf 1138823) (lf 7084306412609045069848) (lf 1138823) (lf 1138823)) (node (lf 1035927981531660455) (lf 738675560569667598) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 140750441922748) (lf 1099005860212703240) (lf 140750441922748) (lf 140750441922748)) (node (lf 131957302051044) (lf 140751448358950) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 702640716170477700) (lf 7822230222052832739358) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 1130512369127571492) (lf 1433647) (lf 1433647)) (node (lf 134705007239381) (lf 1044913185855242254) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805122822326) (lf 9076770962947600744504) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 117110136316053) (lf 98967589650476) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 1130522267014070342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311374647448) (lf 7969822184643240591382) (lf 119311374647448) (lf 119311374647448)) (node (lf 3309861) (lf 140753327751276) (lf 3309861) (lf 3309861))) (node (node (lf 253979) (lf 131955757547606) (lf 253979) (lf 253979)) (node (lf 833265998702641304) (lf 13288128520) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1925351) (lf 17181491270) (lf 1925351) (lf 1925351)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 891797948303196180) (lf 26940786647049) (lf 26940786647049)) (node (lf 126458200121478) (lf 13959790604) (lf 126458200121478) (lf 126458200121478)) (node (lf 1974385) (lf 1062957271447273520) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911371) (lf 1294366) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622125) (lf 1130522264866586662) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 1071971070053826574) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056427) (lf 8781541999571487998020) (lf 2056427) (lf 2056427))) (node (node (lf 84023517546404981246148614) (lf 1409068) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669491) (lf 130855843618926) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 118758262374436) (lf 2056403) (lf 2056403)) (node (lf 3506485) (lf 1153056759033544792) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651873420) (lf 137999715434504) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 114360349671432) (lf 1564827) (lf 1564827)) (node (lf 15906676901) (lf 134155988795496) (lf 15906676901) (lf 15906676901)) (lf 6420178585559972954128))) (node (node (node (lf 13355901063) (lf 94568469331996) (lf 13355901063) (lf 13355901063)) (node (lf 127554691580068) (lf 1269808) (lf 127554691580068) (lf 127554691580068)) (node (lf 182526178721860) (lf 7969876222341210996748) (lf 182526178721860) (lf 182526178721860)) (node (lf 1153054011731837160) (lf 130855843250224) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114908697059469) (lf 7084360464600666636328) (lf 114908697059469) (lf 114908697059469)) (node (lf 62126769446953) (lf 130852286480432) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 118757188632596) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 1153051260133146692) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145159) (lf 7084369478396991160372) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813353) (lf 1108019656671526939) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 13153894448) (lf 6510338135) (lf 6510338135)) (lf 3457357)) (node (node (lf 10773132750418941878276) (lf 138004279394312) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12953559221) (lf 972878680487821320) (lf 12953559221) (lf 12953559221)) (node (lf 16577847527) (lf 1044925280483147812) (lf 16577847527) (lf 16577847527)) (lf 94567664025616))) (node (node (node (lf 7453250302387237781643) (lf 117658213859356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 16846274670) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 127552879132686) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 1108016358136594480) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465171) (lf 116559507521576) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 114362363895876) (lf 64325255864357) (lf 64325255864357)) (node (lf 729175) (lf 1153040261795479572) (lf 729175) (lf 729175)) (node (lf 3408153) (lf 8781695123058330501190) (lf 3408153) (lf 3408153))) (node (node (lf 48932092846101) (lf 8265105215404137693238) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543145) (lf 972855590743293960) (lf 4362543145) (lf 4362543145)) (node (lf 123710025179345) (lf 135252279214136) (lf 123710025179345) (lf 123710025179345)) (lf 3473761)) (node (node (lf 1026919682631049348) (lf 828747552983023628) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292335) (lf 1107994367903711240) (lf 12819292335) (lf 12819292335)) (node (lf 1080992019110461608) (lf 882796790993518630) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 8855220865286147522584) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 891797947900542990) (lf 1384489) (lf 1384489)) (node (lf 696389) (lf 140753326931976) (lf 696389) (lf 696389)) (node (lf 130307833233580) (lf 1153049059096592422) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 774704907479523460) (lf 8264961087021922041886) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026049777679) (lf 1062939682415673380) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771093) (lf 8560117990604973473806) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913337) (lf 9003056044246666379320) (lf 7986913337) (lf 7986913337))) (node (node (lf 6641530511650192507012) (lf 100067101294636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 1130534361642156102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 8560181045397803286550) (lf 761939) (lf 761939)) (node (lf 3309863) (lf 1108019662711341172) (lf 3309863) (lf 3309863))) (node (node (lf 1269899) (lf 1835104) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 15838576648) (lf 499763) (lf 499763)) (node (lf 1876069) (lf 15973613678) (lf 1876069) (lf 1876069)) (lf 6198790635077291409424))) (node (node (node (lf 1006706695) (lf 86871887822876) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 10403102742) (lf 57727112224777) (lf 57727112224777)) (node (lf 4765294601) (lf 134149814779916) (lf 4765294601) (lf 4765294601)) (node (lf 62129722695729) (lf 140750642249776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 783705509597364358) (lf 7822194198753371848744) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189333009) (lf 1130538757541249062) (lf 26941189333009) (lf 26941189333009)) (node (lf 65426781003799) (lf 9002983963562884136974) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248813248) (lf 1062963874422947908) (lf 17248813248) (lf 17248813248))) (node (node (lf 87421443301511) (lf 98967723868206) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669479) (lf 135253890130038) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 135250937036836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522871) (lf 9076897090125446414440) (lf 3522871) (lf 3522871))) (node (node (lf 10551960965571011592206) (lf 16844718088) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056371) (lf 101158828245000) (lf 2056371) (lf 2056371)) (node (lf 9003074085041038983332) (lf 17181802604) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 6346436645261274316816))) (node (node (node (lf 22541666230281) (lf 95667980976156) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154485291) (lf 16845930564) (lf 3154485291) (lf 3154485291)) (node (lf 183625824583750) (lf 8707754992490189996044) (lf 183625824583750) (lf 183625824583750)) (node (lf 1990771) (lf 1044953867785797680) (lf 1990771) (lf 1990771))) (node (node (lf 13959831694) (lf 98967321215016) (lf 13959831694) (lf 13959831694)) (node (lf 91882494582086001678942224) (lf 1130511270958104632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 135249863294996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 972891882009591878) (lf 3195149) (lf 3195149))) (node (node (lf 7896026202252887867526) (lf 8265006135112823734324) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 76969035268104) (lf 35737953558553) (lf 35737953558553)) (node (lf 6376054815) (lf 15570108464) (lf 6376054815) (lf 6376054815)) (lf 3490133)) (node (node (lf 99517413531813) (lf 134150821412872) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058205) (lf 891820483057057800) (lf 12685058205) (lf 12685058205)) (node (lf 16577781927) (lf 8560118002699601379364) (lf 16577781927) (lf 16577781927)) (lf 7822203192758487072784))) (node (node (node (lf 1946296333) (lf 6420223629252828135454) (lf 1946296333) (lf 1946296333)) (node (lf 90673421238059478307602444) (lf 16846340214) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1089988771796639890) (lf 135249460641806) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 134706416484532) (lf 936856486981173304) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 46732801187861) (lf 123156577386536) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568007182266614972436) (lf 1044942876092203076) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510288981) (lf 108861718052886) (lf 6510288981) (lf 6510288981)) (node (lf 3440925) (lf 1153051260267364422) (lf 3440925) (lf 3440925))) (node (node (lf 10330573028832560988168) (lf 1490998) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974313) (lf 81367081844744) (lf 101717107974313) (lf 101717107974313)) (node (lf 141302345474265) (lf 118760409858116) (lf 141302345474265) (lf 141302345474265)) (lf 3162467)) (node (node (lf 10847144907794660253702) (lf 114359612309516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1581121) (lf 129756331606024) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 140748628820006) (lf 7449976939) (lf 7449976939)) (lf 117657408552976)))) (node (node (node (node (lf 4630585349) (lf 7084360455804573614104) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 1044920335231418382) (lf 57727112241189) (lf 57727112241189)) (node (lf 15302434948) (lf 639588116121894924) (lf 15302434948) (lf 15302434948)) (node (lf 132507192090799) (lf 1044936275599491120) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3154255887) (lf 8855301933377975222302) (lf 3154255887) (lf 3154255887)) (node (lf 131403384938639) (lf 137999849750566) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406084) (lf 7305793436785970806798) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597337) (lf 9076870042139403075640) (lf 7852597337) (lf 7852597337))) (node (node (lf 7822230220957683957892) (lf 105564659515436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 1130538759688732742) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 1153049058022850582) (lf 1810635) (lf 1810635)) (node (lf 3457325) (lf 8781695132953935151192) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020038606868) (lf 85221680726024) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 2097160) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852564517) (lf 127557845188696) (lf 7852564517) (lf 7852564517)) (lf 5829873768000938803216))) (node (node (node (lf 1543626759) (lf 6641584557038233780252) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999369) (lf 891797948437413910) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047159877) (lf 936838891842076684) (lf 7047159877) (lf 7047159877)) (node (lf 132507192107217) (lf 1062958370958917680) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187857) (lf 94569274638376) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 108862053597232) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415315) (lf 9003083042754686468110) (lf 135804250415315) (lf 135804250415315)) (node (lf 3162371) (lf 140751448604740) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879239) (lf 105564793733166) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 1130531064315183192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 107763280150566) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 9076897093423981297774) (lf 3350935) (lf 3350935))) (node (node (lf 105014031999119) (lf 138001863180296) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150015983770) (lf 118753161773064) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449927751) (lf 17181868148) (lf 7449927751) (lf 7449927751)) (lf 7084306408210998558736))) (node (node (node (lf 79790579942186610048679940) (lf 100066027552796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452171) (lf 2056400) (lf 11745452171) (lf 11745452171)) (node (lf 16107962577) (lf 8707836057283482812428) (lf 16107962577) (lf 16107962577)) (node (lf 16443662515) (lf 140751984590896) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 138002669436984) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 972858889278455828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408145) (lf 1107999870830952518) (lf 3408145) (lf 3408145))) (node (node (lf 13745439023113) (lf 117659824472116) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 972854491231649800) (lf 3825655833) (lf 3825655833)) (node (lf 14967038111) (lf 16509747248) (lf 14967038111) (lf 14967038111)) (lf 3359067)) (node (node (lf 125906229469349) (lf 17181925384) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 1062957271447273480) (lf 4362592303) (lf 4362592303)) (node (lf 925801) (lf 1153029267752779812) (lf 925801) (lf 925801)) (lf 7822230214356251344912))) (node (node (node (lf 86321394720907) (lf 8855193846986918133790) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884133) (lf 2097403) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 936839991487938574) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896951) (lf 8560181064089500958776) (lf 7986896951) (lf 7986896951))) (node (node (lf 117108257235091) (lf 6641611587432091074604) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 1130534361507938372) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 129752439291926) (lf 6510288921) (lf 6510288921)) (node (lf 3408159) (lf 1062968273274765400) (lf 3408159) (lf 3408159))) (node (node (lf 119309428007063) (lf 117660629778496) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107875993) (lf 10066509832) (lf 101717107875993) (lf 101717107875993)) (node (lf 1153045214564942040) (lf 135253084520516) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3482023)) (node (node (lf 96218610196615) (lf 1130531059214909452) (lf 96218610196615) (lf 96218610196615)) (node (lf 1441187619047702576) (lf 17181573128) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040943819) (lf 7969876236634862157862) (lf 16040943819) (lf 16040943819)) (lf 1179664))))) (node (node (node (node (node (lf 1106053) (lf 86871619387416) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 698139315632504846) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624304824) (lf 140751984590856) (lf 106115624304824) (lf 106115624304824)) (node (lf 7584194605) (lf 972891879862108198) (lf 7584194605) (lf 7584194605))) (node (node (lf 95118293082253) (lf 7084333437505344225310) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 882795697320525860) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530389) (lf 891790796242944014) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805928259766) (lf 140751448506424) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117108525703317) (lf 95669054717996) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 114362498113606) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622493337) (lf 114359276011542) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195173) (lf 1099005866386817128) (lf 3195173) (lf 3195173))) (node (node (lf 118759605084310) (lf 123159530176596) (lf 118759605084310) (lf 118759605084310)) (node (lf 7084382990303170461848) (lf 393224) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1892581) (lf 129755660517446) (lf 1892581) (lf 1892581)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 7896161310237346398232) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 10403086356) (lf 57728185999399) (lf 57728185999399)) (node (lf 15436792007) (lf 90169349013516) (lf 15436792007) (lf 15436792007)) (node (lf 131957436268718) (lf 114362363183152) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 87420906365063) (lf 8265105202209998159902) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664227982) (lf 1130512369261789222) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834291348) (lf 8560181040999756775438) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338057388088) (lf 7969885260326791331908) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47832447000599) (lf 123156845821996) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 127557308735592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 107763145932836) (lf 2056415) (lf 2056415)) (node (lf 3309873) (lf 9076870059731589120088) (lf 3309873) (lf 3309873))) (node (node (lf 846763051944411276) (lf 1269768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056381) (lf 91262686642184) (lf 2056381) (lf 2056381)) (node (lf 15638241445) (lf 17181638744) (lf 15638241445) (lf 15638241445)) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 16845668388) (lf 128105521160357) (lf 128105521160357)) (node (lf 15705137290) (lf 1044912086343614476) (lf 15705137290) (lf 15705137290)) (node (lf 132507057856721) (lf 118761215164464) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1224988445433233416) (lf 8855220874082240544808) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 62126769446957) (lf 138003205521456) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 101165002326036) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 8707908145663846449220) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488007) (lf 131953073193006) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 140754334449752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 135251071254566) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 118757658394632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 135247849455624) (lf 4094074925) (lf 4094074925)) (node (lf 16577798375) (lf 828752495148138532) (lf 16577798375) (lf 16577798375)) (lf 7084324422609508073488))) (node (node (node (lf 11476787339) (lf 105563585773596) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 16846258284) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 107761669537806) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 140753058463792) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 105564391079976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177462849682) (lf 140754334187576) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48934106603545) (lf 936857584076898324) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162391) (lf 9076770970644182138950) (lf 3162391) (lf 3162391))) (node (node (lf 48932092846103) (lf 105565330604086) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825639465) (lf 78068546912264) (lf 3825639465) (lf 3825639465)) (node (lf 193520556818524) (lf 127555697705016) (lf 193520556818524) (lf 193520556818524)) (lf 3375457)) (node (node (lf 1026919682631073957) (lf 738675560435449868) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953575607) (lf 1044943972181000200) (lf 12953575607) (lf 12953575607)) (node (lf 132506789388457) (lf 9003056033251550101540) (lf 132506789388457) (lf 132506789388457)) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 8264898033328603856920) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 747682759824424974) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 140750441922744) (lf 1108013059601661960) (lf 140750441922744) (lf 140750441922744)) (node (lf 1080994218402152620) (lf 8781623047872106397734) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774698310208405636) (lf 98966650126366) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 972867689868099620) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237781) (lf 1071934784022118414) (lf 121510599237781) (lf 121510599237781)) (node (lf 1112522164304265398) (lf 1153040264211398712) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626117) (lf 98967589650476) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 1044943975603830854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687640) (lf 9076626829067826954262) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326245) (lf 1099009164921700462) (lf 3326245) (lf 3326245))) (node (node (lf 1286299) (lf 1753174) (lf 1286299) (lf 1286299)) (node (lf 864792845495894168) (lf 1703944) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990887) (lf 14497218648) (lf 1990887) (lf 1990887)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 131951596797976) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 114359612375060) (lf 57727649128485) (lf 57727649128485)) (node (lf 126458200121478) (lf 118756651761676) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856946281) (lf 1071964470836232240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911367) (lf 6420241649148895789096) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365777) (lf 1044926383417786406) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426915254295) (lf 140751448162318) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419248833) (lf 1153030369411907652) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 87421443301523) (lf 7084360467899201519662) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 138004682899566) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 127554355527716) (lf 1728667) (lf 1728667)) (node (lf 3522869) (lf 1153051262549065832) (lf 3522869) (lf 3522869))) (node (node (lf 8117414155484147122316) (lf 91269867290632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056383) (lf 1044926379994693640) (lf 2056383) (lf 2056383)) (node (lf 16443547845) (lf 135255500439656) (lf 16443547845) (lf 16443547845)) (lf 6715326490739862650896))) (node (node (node (lf 13356032135) (lf 7084333436405832597532) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468516) (lf 2056240) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 182525104783372) (lf 8560172032700990390284) (lf 182525104783372) (lf 182525104783372)) (node (lf 1085498367919587536) (lf 134154378182704) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731948684) (lf 7822230227550390878248) (lf 9731948684) (lf 9731948684)) (node (lf 62125695639569) (lf 130850138996784) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804116164759) (lf 127553281785876) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211529) (lf 9076870048736472842308) (lf 3211529) (lf 3211529))) (node (node (lf 6715326495144419672198) (lf 7896026217641687826484) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 1108019657007087732) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 13288128560) (lf 794719) (lf 794719)) (lf 3359055)) (node (node (lf 10773348923201055662084) (lf 138004547862536) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953559213) (lf 1044936275599491080) (lf 12953559213) (lf 12953559213)) (node (lf 16040911047) (lf 1062939679261065252) (lf 16040911047) (lf 16040911047)) (lf 94567664025616))) (node (node (node (lf 1155085) (lf 131951865233436) (lf 1155085) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 16375832692) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16309215443) (lf 129751902421006) (lf 16309215443) (lf 16309215443)) (node (lf 134706483601589) (lf 140753461166128) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004497941) (lf 117659019165736) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 138002669535300) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401625) (lf 1153049057888632852) (lf 5973401625) (lf 5973401625)) (node (lf 3424537) (lf 9076843028238220197958) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846089) (lf 117659958689846) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 1044913185854963720) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490649) (lf 17181376568) (lf 141302345490649) (lf 141302345490649)) (lf 3490145)) (node (node (lf 1368103) (lf 882790748511567884) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 140750776483848) (lf 12819292319) (lf 12819292319)) (node (lf 128108541542568) (lf 891803990382477350) (lf 128108541542568) (lf 128108541542568)) (lf 105562780467216)))) (node (node (node (node (lf 872488965) (lf 95667712540696) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 114359612325902) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377182341) (lf 1108016358136594440) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957302001836) (lf 9076870032243798425638) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1171471) (lf 8855256897381701435422) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 1071946881670430756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 8781478919489890746382) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986815065) (lf 9076843020541638803512) (lf 7986815065) (lf 7986815065))) (node (node (lf 7822122132367603810436) (lf 100067101294636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424645268) (lf 1098987171132375110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696389844770111514) (lf 972891878788366358) (lf 12765696389844770111514) (lf 12765696389844770111514)) (node (lf 3326247) (lf 140753864622196) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 1966192) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 15972810760) (lf 499755) (lf 499755)) (node (lf 7047258181) (lf 16376266868) (lf 7047258181) (lf 7047258181)) (lf 6641512492847125954576))) (node (node (node (lf 1543577607) (lf 86871887822876) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061833) (lf 16845553686) (lf 31339370061833) (lf 31339370061833)) (node (lf 7047159879) (lf 135249326424076) (lf 7047159879) (lf 7047159879)) (node (lf 1657386792662138928) (lf 114362497417264) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 783713206245908618) (lf 7895981175048344272936) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 62125695688745) (lf 140748629696550) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426780905495) (lf 9076770939857856561166) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303352131776) (lf 1071971073677705284) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100615985504407) (lf 100067235512366) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 138005219770486) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 17181212708) (lf 1810525) (lf 1810525)) (node (lf 3359035) (lf 1153055660595642472) (lf 3359035) (lf 3359035))) (node (node (lf 10551960982613777399830) (lf 101165472088072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 107756703318024) (lf 1400987) (lf 1400987)) (node (lf 1892455) (lf 135255903092846) (lf 1892455) (lf 1892455)) (lf 6420223621556246741008))) (node (node (node (lf 1677860873) (lf 7896017197248293535772) (lf 1677860873) (lf 1677860873)) (node (lf 11745468587) (lf 13288824902) (lf 11745468587) (lf 11745468587)) (node (lf 183624750645262) (lf 1153030365653811212) (lf 183624750645262) (lf 183624750645262)) (node (lf 7986913395) (lf 1062968266563715120) (lf 7986913395) (lf 7986913395))) (node (node (lf 13959831692) (lf 7084369471799921393704) (lf 13959831692) (lf 13959831692)) (node (lf 1466419) (lf 891813891691561016) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 17181081620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 1062963874557165638) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551489900678) (lf 105565196386356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543159) (lf 882782497342062600) (lf 4362543159) (lf 4362543159)) (node (lf 778271) (lf 15838576688) (lf 778271) (lf 778271)) (lf 3539285)) (node (node (lf 95119098552453) (lf 138005084798984) (lf 95119098552453) (lf 95119098552453)) (node (lf 12684992669) (lf 114362363183112) (lf 12684992669) (lf 12684992669)) (node (lf 15503777959) (lf 8707691955289546227748) (lf 15503777959) (lf 15503777959)) (lf 95667175669776))) (node (node (node (lf 3020038157) (lf 6715371534432717832222) (lf 3020038157) (lf 3020038157)) (node (lf 95119232770189) (lf 2097179) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 17181032462) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 1153029269094957112) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840614172431630340) (lf 131952670539816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593222676) (lf 1130531062973005892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287332377) (lf 13959872534) (lf 53332287332377) (lf 53332287332377)) (node (lf 3473693) (lf 9076870049835984470086) (lf 3473693) (lf 3473693))) (node (node (lf 10330573028832560971784) (lf 8855392024062220468288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 114359141564424) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345474257) (lf 127556503011396) (lf 141302345474257) (lf 141302345474257)) (lf 3342691)) (node (node (lf 10847144912192706764806) (lf 972862741059141644) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 11806208975238779568176) (lf 130855843250184) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040960235) (lf 8560118003799113007142) (lf 16040960235) (lf 16040960235)) (lf 123154966773776)))) (node (node (node (node (lf 2483134469) (lf 7084369463003828371480) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 1071941932995690510) (lf 31339370061863) (lf 31339370061863)) (node (lf 125358554259588) (lf 7231763265011608305676) (lf 125358554259588) (lf 125358554259588)) (node (lf 132507192058031) (lf 1062950674377408560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3154370575) (lf 105563719991326) (lf 3154370575) (lf 3154370575)) (node (lf 855780147877691534) (lf 1130504672680280102) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117540287063797563540) (lf 936856484162600974) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597305) (lf 9076897063737167347768) (lf 7852597305) (lf 7852597305))) (node (node (lf 7822230220957885309060) (lf 116559775957036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424633159703) (lf 140750777180230) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 1153052356557783062) (lf 2056413) (lf 2056413)) (node (lf 3457327) (lf 9003056061838852423768) (lf 3457327) (lf 3457327))) (node (node (lf 10478164998020038606860) (lf 137998238859272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564861) (lf 747687700647411720) (lf 1564861) (lf 1564861)) (node (lf 6778560549) (lf 129756868477016) (lf 6778560549) (lf 6778560549)) (lf 6198808649475800924176))) (node (node (node (lf 2617368583) (lf 7084306414808068325404) (lf 2617368583) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 114359612391446) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5973254153) (lf 7969732107153134878732) (lf 5973254153) (lf 5973254153)) (node (lf 141303419363561) (lf 1071965570347876400) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9346855575561) (lf 6715398561528040243240) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605737) (lf 138001997414448) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748119) (lf 1153052356020912142) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 8560262135479863541828) (lf 3187075) (lf 3187075))) (node (node (lf 118209782161559) (lf 8855392014166615818286) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 1130533263338471512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761941) (lf 13960003622) (lf 761941) (lf 761941)) (node (lf 3375425) (lf 1153056760509939822) (lf 3375425) (lf 3375425))) (node (node (lf 855771350710796430) (lf 108862053597192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 127550328537096) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 17181884534) (lf 7449927719) (lf 7449927719)) (lf 8855193839290336739344))) (node (node (node (lf 1006739467) (lf 100066027552796) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 16846094424) (lf 15772016811) (lf 15772016811)) (node (lf 15034097808) (lf 1153049057351761932) (lf 15034097808) (lf 15034097808)) (node (lf 16577880275) (lf 1062977062656868400) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 7822284270745919422504) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 1130522266074546232) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 1062930883168043028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457297) (lf 140751448621126) (lf 3457297) (lf 3457297))) (node (node (lf 31337759301653) (lf 123157382692916) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542185) (lf 140746883694600) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 2097200) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 99517413499013) (lf 698136016963354636) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 1071964470836232200) (lf 4362592287) (lf 4362592287)) (node (lf 7584161833) (lf 8707755005684329529380) (lf 7584161833) (lf 7584161833)) (lf 98965710602256))) (node (node (node (lf 95117487743115) (lf 92369580261406) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 747687708499165220) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726246480931749908) (lf 7969741115451901263886) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 9076689898154307928120) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 7084333445201925619756) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573461) (lf 1130537660042870852) (lf 134702322573461) (lf 134702322573461)) (node (lf 729113) (lf 130851950936086) (lf 729113) (lf 729113)) (node (lf 3440927) (lf 1071975472529522776) (lf 3440927) (lf 3440927))) (node (node (lf 119309428007061) (lf 123158187999296) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703145) (lf 972859988789870600) (lf 106115288703145) (lf 106115288703145)) (node (lf 1153045214564942032) (lf 17181474884) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539313)) (node (node (lf 127005338443943) (lf 1062934733606715404) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187619047669808) (lf 1044953867785797640) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15772246187) (lf 8707745999584586399782) (lf 15772246187) (lf 15772246187)) (lf 85772107743256))))) (node (node (node (node (node (lf 1138821) (lf 6641584554839210524696) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 698140415144149006) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151800) (lf 1062977062656868360) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057873069) (lf 1062963872409681958) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293049477) (lf 95668115193886) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 1130511269615927332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704470319301) (lf 114358739140622) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928128694) (lf 8560262128882793775160) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 99516071190661) (lf 7896017206044386557996) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 138002669551686) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687700) (lf 140747555078166) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227941) (lf 1108013065641574504) (lf 3227941) (lf 3227941))) (node (node (lf 118759605084308) (lf 131955623329876) (lf 118759605084308) (lf 118759605084308)) (node (lf 864792845495992488) (lf 12348489736) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1925349) (lf 134153707094086) (lf 1925349) (lf 1925349)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 738675560972320788) (lf 57727112241161) (lf 57727112241161)) (node (lf 14362927238) (lf 9395634188) (lf 14362927238) (lf 14362927238)) (node (lf 131957436235950) (lf 972885277557686320) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 96216999387271) (lf 117658348077086) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 114360350629926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 972891878251495438) (lf 1761367) (lf 1761367)) (node (lf 1693417238545760312) (lf 8560181070686570725444) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 30238650327059) (lf 131952938975276) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957927) (lf 138004280246376) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 108862657576996) (lf 1826971) (lf 1826971)) (node (lf 3391797) (lf 9076897081329353392216) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 2056200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 828753594659684360) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 129757942218856) (lf 16443613413) (lf 16443613413)) (lf 6198817656675055681552))) (node (node (node (lf 13355835527) (lf 6641602571436743295004) (lf 13355835527) (lf 13355835527)) (node (lf 101166412513444) (lf 11141341222) (lf 101166412513444) (lf 101166412513444)) (node (lf 7315628101) (lf 140746883989516) (lf 7315628101) (lf 7315628101)) (node (lf 141303419347153) (lf 127557308317744) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1225005488064806924) (lf 95668786282536) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 62125695672337) (lf 127553751547952) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415255) (lf 108861583835156) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 8781695121958818873412) (lf 3482023) (lf 3482023))) (node (node (lf 118208171532423) (lf 131953073193006) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515577) (lf 1130533264412213352) (lf 1515577) (lf 1515577)) (node (lf 14832803997) (lf 17181229094) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 1351717) (lf 138003205521416) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 17180262408) (lf 4094074909) (lf 4094074909)) (node (lf 15638257863) (lf 891802890870849572) (lf 15638257863) (lf 15638257863)) (lf 7822194185559232315408))) (node (node (node (lf 13624270987) (lf 116558702215196) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 15973179502) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 13959806990) (lf 14430150867) (lf 14430150867)) (node (lf 7852679221) (lf 1071986461069115440) (lf 7852679221) (lf 7852679221))) (node (node (lf 1220629) (lf 8855392010868080934952) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 891820488761327684) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 8560181044298291658772) (lf 6510288983) (lf 6510288983)) (node (lf 3277079) (lf 1153040265150922822) (lf 3277079) (lf 3277079))) (node (node (lf 31337759285257) (lf 105565330604086) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 882783596853706760) (lf 3825639449) (lf 3825639449)) (node (lf 193520556818520) (lf 129754720993336) (lf 193520556818520) (lf 193520556818520)) (lf 3408225)) (node (node (lf 1026915284316102788) (lf 747682759690207244) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12953575599) (lf 1062958370958917640) (lf 12953575599) (lf 12953575599)) (node (lf 131957033582820) (lf 1153049058962374692) (lf 131957033582820) (lf 131957033582820)) (lf 7822284257551779889168)))) (node (node (node (node (lf 1204363) (lf 92369177608216) (lf 1204363) (lf 1204363)) (node (lf 1035927981128999046) (lf 85221681004558) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 140750441906360) (lf 140753058463752) (lf 140750441906360) (lf 140750441906360)) (node (lf 1080994218402152620) (lf 9076770953051996094502) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774704907479523466) (lf 98966650126366) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026184060967) (lf 1130522264732368932) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771141) (lf 140747018207246) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913385) (lf 8707908139066776682552) (lf 7986913385) (lf 7986913385))) (node (node (lf 117108525670533) (lf 7896026213243641315372) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 1130531063107223622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866671256) (lf 1153022669743390742) (lf 123159866671256) (lf 123159866671256)) (node (lf 3162407) (lf 1108016364176457838) (lf 3162407) (lf 3162407))) (node (node (lf 1302683) (lf 131956428636256) (lf 1302683) (lf 1302683)) (node (lf 864792845361676440) (lf 14496235528) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1990891) (lf 15570960488) (lf 1990891) (lf 1990891)) (lf 3383707))) (node (node (node (lf 882795696851353733) (lf 1245208) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 31338833158153) (lf 1130522263658627092) (lf 31338833158153) (lf 31338833158153)) (node (lf 5973270597) (lf 127552744914956) (lf 5973270597) (lf 5973270597)) (node (lf 62129856946225) (lf 1098986069003108400) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6420178585566483398790) (lf 6641602578033813061672) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 1071947981182058534) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426781003847) (lf 8560262105793049591822) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248944352) (lf 972891881875374148) (lf 17248944352) (lf 17248944352))) (node (node (lf 100615582834835) (lf 7822230230848925761582) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 134154378502260) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056395) (lf 129753378816036) (lf 2056395) (lf 2056395)) (node (lf 3359031) (lf 9076870068527682142312) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 137999849668616) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 1098969576328445960) (lf 1466539) (lf 1466539)) (node (lf 16443547813) (lf 17181769832) (lf 16443547813) (lf 16443547813)) (lf 7084261372214724771856))) (node (node (node (lf 891803995751956615) (lf 8855220867485170778140) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 127555698237606) (lf 16845832248) (lf 127555698237606) (lf 127555698237606)) (node (lf 182526178721804) (lf 936857583540027404) (lf 182526178721804) (lf 182526178721804)) (node (lf 1153054011731804368) (lf 135253889826864) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114358941237388) (lf 8264952085320225423400) (lf 114358941237388) (lf 114358941237388)) (node (lf 62126769446929) (lf 17181138992) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804653068487) (lf 129752305074196) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 1153052359644790852) (lf 3260681) (lf 3260681))) (node (node (lf 7895918115861830975622) (lf 100067638165556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 639588113840177160) (lf 3825655861) (lf 3825655861)) (node (lf 6510338079) (lf 1703984) (lf 6510338079) (lf 6510338079)) (lf 3457359)) (node (node (lf 10773348927599102173188) (lf 130852286480392) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559197) (lf 1062950674377408520) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 1098968476816900132) (lf 16040911015) (lf 16040911015)) (lf 6715398548333900709904))) (node (node (node (lf 1946263563) (lf 1277980) (lf 1946263563) (lf 1946263563)) (node (lf 90673421184014633310388236) (lf 16846323828) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134419) (lf 130851414065166) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615636) (lf 140753863868464) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 972885282054144068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401625) (lf 10066722838) (lf 5973401625) (lf 5973401625)) (node (lf 3375389) (lf 1153049061244076102) (lf 3375389) (lf 3375389))) (node (node (lf 10330428896601853558792) (lf 117659958689846) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 140747017928712) (lf 3825541145) (lf 3825541145)) (node (lf 141302345490641) (lf 108864805060676) (lf 141302345490641) (lf 141302345490641)) (lf 3514795)) (node (node (lf 30239724216359) (lf 1130511268005314572) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 118761215164424) (lf 12819226783) (lf 12819226783)) (node (lf 131957033582760) (lf 114360349753382) (lf 131957033582760) (lf 131957033582760)) (lf 116557896908816)))) (node (node (node (node (lf 1409359877) (lf 95667712540696) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 138002669092878) (lf 31338833174565) (lf 31338833174565)) (node (lf 15302557893) (lf 140753461166088) (lf 15302557893) (lf 15302557893)) (node (lf 1957999) (lf 1153052357631524902) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 100066161770526) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 140748495478820) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 9002839848374808018958) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986815033) (lf 1153049060304551992) (lf 7986815033) (lf 7986815033))) (node (node (lf 7822230220957885309074) (lf 8855301941074556616748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 1130537660177088582) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 1062963871335940118) (lf 1827037) (lf 1827037)) (node (lf 3457321) (lf 140753998839926) (lf 3457321) (lf 3457321))) (node (node (lf 10478020865789331144716) (lf 85221546491912) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516147) (lf 16375513096) (lf 516147) (lf 516147)) (node (lf 7047258149) (lf 16510484598) (lf 7047258149) (lf 7047258149)) (lf 7822104113566684741648))) (node (node (node (lf 2617319431) (lf 6346436651858344083484) (lf 2617319431) (lf 2617319431)) (node (lf 57728186064937) (lf 738675561106538518) (lf 57728186064937) (lf 57728186064937)) (node (lf 5973270537) (lf 17181016076) (lf 5973270537) (lf 5973270537)) (node (lf 132507192107241) (lf 972886377069330480) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783713206245908614) (lf 8264916056523206393896) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622097) (lf 138001057775664) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215151126) (lf 8781695092272004923406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303352131776) (lf 1098992671441977412) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118208171548823) (lf 7822284274044454305838) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 17181573275) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321749) (lf 11140464678) (lf 6510321749) (lf 6510321749)) (node (lf 3473723) (lf 1153056760107286632) (lf 3473723) (lf 3473723))) (node (node (lf 10551960982613777399822) (lf 138001057775624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056363) (lf 108856349163528) (lf 2056363) (lf 2056363)) (node (lf 7047274535) (lf 17181818990) (lf 7047274535) (lf 7047274535)) (lf 6641584550441164013584))) (node (node (node (lf 2751602697) (lf 98966515908636) (lf 2751602697) (lf 2751602697)) (node (lf 11611234443) (lf 16845946950) (lf 11611234443) (lf 11611234443)) (node (lf 183625824583694) (lf 1062963870664851468) (lf 183625824583694) (lf 183625824583694)) (node (lf 16577896691) (lf 1071975465952673840) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 8264961092519480180776) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1130512370469748792) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 738671705970737172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 1071971073811923014) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 105565196386356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772715033) (lf 891789696731021320) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101321431) (lf 15972810800) (lf 15101321431) (lf 15101321431)) (lf 3359063)) (node (node (lf 125905692598437) (lf 138005219033096) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 972885277557686280) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 1153022670682914852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 95667175669776))) (node (node (node (lf 3020136461) (lf 7084306415907579953182) (lf 3020136461) (lf 3020136461)) (node (lf 130303739125925) (lf 2097307) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610181) (lf 6125057700878335901710) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705476960436) (lf 936857586492817464) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 86321931657363) (lf 131952670539816) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740197) (lf 1130533261996294212) (lf 101716973740197) (lf 101716973740197)) (node (lf 729173) (lf 118757322850326) (lf 729173) (lf 729173)) (node (lf 3522845) (lf 1153052359779008582) (lf 3522845) (lf 3522845))) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719529) (lf 1044916484389896200) (lf 106115288719529) (lf 106115288719529)) (node (lf 141302345441489) (lf 129755526299716) (lf 141302345441489) (lf 141302345441489)) (lf 3285391)) (node (node (lf 10847144912193109417990) (lf 1130522263121756172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11806208975238779568176) (lf 134154378182664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726091) (lf 7305793449980110340134) (lf 15906726091) (lf 15906726091)) (lf 131951059927056)))) (node (node (node (node (lf 2483200005) (lf 8264961083723387158552) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 1071934784895041550) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 7305550241306580729868) (lf 1630279) (lf 1630279)) (node (lf 131957436268774) (lf 1071957873766367280) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 81604190059559036492267526) (lf 105563719991326) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071961176664260774) (lf 882796796832153638) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 7969876223440722624526) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852466233) (lf 1153055657374416952) (lf 7852466233) (lf 7852466233))) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 140754334302278) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 91270471270436) (lf 1810587) (lf 1810587)) (node (lf 3178801) (lf 9076843038133824847960) (lf 3178801) (lf 3178801))) (node (node (lf 85837127663780156267462668) (lf 85222083428360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 1062939679260966920) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 130856380121176) (lf 15906709733) (lf 15906709733)) (lf 6346382602065745772560))) (node (node (node (lf 2617434119) (lf 7822176177757792567324) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335525) (lf 1130522263792844822) (lf 101716168335525) (lf 101716168335525)) (node (lf 7046995977) (lf 891789696731316236) (lf 7046995977) (lf 7046995977)) (node (lf 132507192074449) (lf 1098987168514752560) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26939175854093) (lf 7084333443002902364200) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 13959913520) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110881991) (lf 9076897040647423164430) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 8707836088069808390212) (lf 3195139) (lf 3195139))) (node (node (lf 100615985488019) (lf 116559910174766) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 1130534362850115672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 118758396592166) (lf 6241820701) (lf 6241820701)) (node (lf 3408193) (lf 1153056760912593012) (lf 3408193) (lf 3408193))) (node (node (lf 999886538786652302) (lf 138001997414408) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 129749620228104) (lf 4362575925) (lf 4362575925)) (node (lf 7986798631) (lf 6789149506826970382372) (lf 7986798631) (lf 7986798631)) (lf 92368640737296))) (node (node (node (lf 9597722763) (lf 7896071240443822080028) (lf 9597722763) (lf 9597722763)) (node (lf 15771984011) (lf 15570526312) (lf 15771984011) (lf 15771984011)) (node (lf 16107839632) (lf 91268994875406) (lf 16107839632) (lf 16107839632)) (node (lf 16577880243) (lf 1071984262045827120) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 8265006128515753967656) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1130531062167699512) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 140747420860436) (lf 1777753) (lf 1777753)) (node (lf 3522833) (lf 8560262136579375169606) (lf 3522833) (lf 3522833))) (node (node (lf 48929945346069) (lf 131953475846196) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542169) (lf 9529573384) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348696) (lf 108863999754296) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473755)) (node (node (lf 125906229502117) (lf 698139315498287116) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 140750642249736) (lf 4228309039) (lf 4228309039)) (node (lf 7584161833) (lf 8707836070477622345764) (lf 7584161833) (lf 7584161833)) (lf 98965710602256))) (node (node (node (lf 95118293049483) (lf 92369580261406) (lf 95118293049483) (lf 95118293049483)) (node (lf 846771849111306380) (lf 90170355744804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400518164) (lf 8560036925811680657422) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805995245751) (lf 1153030368606601272) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117108525670547) (lf 8264925065921484406828) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 1130538759554515012) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509781) (lf 135249997512726) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473695) (lf 1108004269548552280) (lf 3473695) (lf 3473695))) (node (node (lf 101165338640532) (lf 131954281152576) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288703129) (lf 140747554865160) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214564909264) (lf 13960265798) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3252619)) (node (node (lf 100616656707719) (lf 1071941932861472780) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187618913452080) (lf 1062968266563715080) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9224444023324234301610) (lf 8781532975879558823974) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 85772107743256))))) (node (node (node (node (node (lf 1204357) (lf 6715371531134182948888) (lf 1204357) (lf 1204357)) (node (lf 819750800968704134) (lf 10403037198) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1153027620231151800) (lf 1071984262045827080) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057823917) (lf 1071971071664439334) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6346382602072256233604) (lf 95668115193886) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 891802896575283236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 117112149942421) (lf 972855590743572494) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 9002983986652628320312) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108257235077) (lf 8855247897879028072492) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 972886381565771846) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638552) (lf 7305739397988488773654) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260709) (lf 1071986467645800556) (lf 3260709) (lf 3260709))) (node (node (lf 237595) (lf 1736788) (lf 237595) (lf 237595)) (node (lf 864792845495992472) (lf 13153894408) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990885) (lf 135253218738246) (lf 1990885) (lf 1990885)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 8265105198911463276568) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061861) (lf 882790749048438804) (lf 31339370061861) (lf 31339370061861)) (node (lf 15436669062) (lf 108861046964236) (lf 15436669062) (lf 15436669062)) (node (lf 131407344877742) (lf 1044942872669356080) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938927759) (lf 131951999451166) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365801) (lf 138002669289510) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426915254343) (lf 1062963870799069198) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056435) (lf 8707755023276515573828) (lf 2056435) (lf 2056435))) (node (node (lf 47832447049751) (lf 131952938975276) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 138004548681836) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 13959987236) (lf 1728715) (lf 1728715)) (node (lf 3424565) (lf 1153055659521900632) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651873428) (lf 90170355646472) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 882796790993436680) (lf 1564843) (lf 1564843)) (node (lf 15906676933) (lf 130857453863016) (lf 15906676933) (lf 15906676933)) (lf 6346391609265000529936))) (node (node (node (lf 11208417415) (lf 94568469331996) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468516) (lf 16845684774) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315431437) (lf 7305793435686459179020) (lf 7315431437) (lf 7315431437)) (node (lf 141303419314385) (lf 129756331606064) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1225005488064790536) (lf 6715425583125804515368) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 35737416572945) (lf 138004279394352) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804116164807) (lf 13959856148) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 1153049061109858372) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 1425454) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 1071984265065775208) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 12348489776) (lf 1826911) (lf 1826911)) (lf 3391821)) (node (node (lf 29140078370853) (lf 127553751547912) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094009373) (lf 114361557778440) (lf 4094009373) (lf 4094009373)) (node (lf 15638257831) (lf 972867685371478052) (lf 15638257831) (lf 15638257831)) (lf 8855211853688846254096))) (node (node (node (lf 13624500363) (lf 116558702215196) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 15972917358) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309199059) (lf 118756785979406) (lf 16309199059) (lf 16309199059)) (node (lf 7852564533) (lf 140753326932016) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944596496403) (lf 116559507521576) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638464533) (lf 1130512371275055172) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 1062963871201722388) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375385) (lf 8707908146763358076998) (lf 3375385) (lf 3375385))) (node (node (lf 48929945329673) (lf 116560447045686) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953443865) (lf 891790796242665480) (lf 35737953443865) (lf 35737953443865)) (node (lf 193520556802136) (lf 134152767569976) (lf 193520556802136) (lf 193520556802136)) (lf 3440993)) (node (node (lf 1026919682362613892) (lf 85221546786828) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953575583) (lf 1071965570347876360) (lf 12953575583) (lf 12953575583)) (node (lf 1080992019110461608) (lf 1153055656032239652) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 8855301925681393827856)))) (node (node (node (node (lf 80273610948740) (lf 94568200896536) (lf 80273610948740) (lf 80273610948740)) (node (lf 1035927981531652230) (lf 882790748645785614) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1613893) (lf 1099008059235991560) (lf 1613893) (lf 1613893)) (node (lf 131957302050988) (lf 9003056034351061729318) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 774704907278172292) (lf 7084369466302363254814) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060943) (lf 1044925283906158628) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307415701) (lf 7969822180245194080270) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913369) (lf 8781695115361749106744) (lf 7986913369) (lf 7986913369))) (node (node (lf 117110136348821) (lf 8855256905078282829868) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 1071965573368102982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 936856484699471894) (lf 778333) (lf 778333)) (node (lf 3211559) (lf 140753461969006) (lf 3211559) (lf 3211559))) (node (node (lf 1269907) (lf 131956428636256) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 15570108424) (lf 516157) (lf 516157)) (node (lf 133056612319460) (lf 15839395948) (lf 133056612319460) (lf 133056612319460)) (lf 5756068777307456864272))) (node (node (node (lf 1105927) (lf 6346391615862070296604) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 1044920335634071572) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047012421) (lf 129751768203276) (lf 7047012421) (lf 7047012421)) (node (lf 62129856913457) (lf 1107993268392067120) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 711647915559436422) (lf 7084324435803647606824) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622121) (lf 1130537658029604902) (lf 35737416622121) (lf 35737416622121)) (node (lf 47834326425623) (lf 8781623034677966864398) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248944320) (lf 1044949475913433156) (lf 17248944320) (lf 17248944320))) (node (node (lf 118207768879251) (lf 8855247898978539700270) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 138005085552756) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 134151425392676) (lf 1663131) (lf 1663131)) (node (lf 3424567) (lf 1153052362060709992) (lf 3424567) (lf 3424567))) (node (node (lf 10551816850382935736334) (lf 10402267144) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466523) (lf 140748628738056) (lf 1466523) (lf 1466523)) (node (lf 15369543845) (lf 135255768875116) (lf 15369543845) (lf 15369543845)) (lf 86871082516496))) (node (node (node (lf 1677795335) (lf 95667980976156) (lf 1677795335) (lf 1677795335)) (node (lf 127555698237604) (lf 13154607172) (lf 127555698237604) (lf 127555698237604)) (node (lf 7449665551) (lf 7969885229540465754124) (lf 7449665551) (lf 7449665551)) (node (lf 1153054011597586640) (lf 17181573168) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114358941237388) (lf 98967321215016) (lf 114358941237388) (lf 114358941237388)) (node (lf 91882494649641645491191848) (lf 882806692436803640) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135804116066455) (lf 134150351650836) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 1153055658179723332) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551489900690) (lf 100067638165556) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558569) (lf 9395339272) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 14496235568) (lf 778327) (lf 778327)) (lf 3391829)) (node (node (lf 10773348927599370608644) (lf 138004682096648) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12685058221) (lf 140749836845064) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 140748494602276) (lf 16577781959) (lf 16577781959)) (lf 7084333429808762830864))) (node (node (node (lf 24740957921293) (lf 6346436652957855711262) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 16510050422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309182611) (lf 134149948997646) (lf 16309182611) (lf 16309182611)) (node (lf 134706416615604) (lf 140753998102576) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 8855446054063609479208) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 1130522266879852612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 101165136543766) (lf 6510288981) (lf 6510288981)) (node (lf 3391773) (lf 8781713137456840015942) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028832560988180) (lf 131953610063926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719541) (lf 9932275720) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890961617) (lf 13960249412) (lf 123709890961617) (lf 123709890961617)) (lf 3539297)) (node (node (lf 10846928735012546469894) (lf 891797947766325260) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 864796144030826654) (lf 127557308317704) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131957033566376) (lf 972868784883105830) (lf 131957033566376) (lf 131957033566376)) (lf 116557896908816)))) (node (node (node (node (lf 2483101701) (lf 6715425574329711493144) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 972862741193359374) (lf 22542605918217) (lf 22542605918217)) (node (lf 14228693124) (lf 78074720927756) (lf 14228693124) (lf 14228693124)) (node (lf 7584210991) (lf 972878680487821360) (lf 7584210991) (lf 7584210991))) (node (node (lf 2080514063) (lf 100066161770526) (lf 2080514063) (lf 2080514063)) (node (lf 105015105872015) (lf 91269867372582) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470204565) (lf 9076626824669780443150) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986683961) (lf 1153051259327840312) (lf 7986683961) (lf 7986683961))) (node (node (lf 7822230218758660702340) (lf 105564659515436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 1107994370387132486) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 1153040261929697302) (lf 1810643) (lf 1810643)) (node (lf 3391789) (lf 8707908156658962727000) (lf 3391789) (lf 3391789))) (node (node (lf 10478164980977407000588) (lf 137998104625160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1007679) (lf 16509747208) (lf 1007679) (lf 1007679)) (node (lf 7315693605) (lf 2097360) (lf 7315693605) (lf 7315693605)) (lf 83572547584016))) (node (node (node (lf 4764803079) (lf 6420223628153316507676) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128457) (lf 882790749182656534) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047012361) (lf 7305649320498383061004) (lf 7047012361) (lf 7047012361)) (node (lf 141303419363565) (lf 1044943972181000240) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 783713206178758790) (lf 8855211866882985787432) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446959) (lf 107762541953072) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 9076842997451894620174) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303352131776) (lf 1107999870696734788) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100615582834823) (lf 8855301942174068244526) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 1044953871208480856) (lf 135801968320663) (lf 135801968320663)) (node (lf 794717) (lf 101166210285606) (lf 794717) (lf 794717)) (node (lf 3506491) (lf 1153052362329145452) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572064459407374) (lf 107762541953032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056347) (lf 13959036936) (lf 2056347) (lf 2056347)) (node (lf 7986864231) (lf 135256305746036) (lf 7986864231) (lf 7986864231)) (lf 6715371526736136437776))) (node (node (node (lf 2751668233) (lf 7896026204447548293148) (lf 2751668233) (lf 2751668233)) (node (lf 15772000427) (lf 1704091) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353681) (lf 8560262104693537964044) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662547) (lf 1108004263508508720) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 114361558589496) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 828743699055116308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375377) (lf 1098992671576195142) (lf 3375377) (lf 3375377))) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 114358604627976) (lf 3825655849) (lf 3825655849)) (node (lf 15101321375) (lf 16375513136) (lf 15101321375) (lf 15101321375)) (lf 3424599)) (node (node (lf 99517145063557) (lf 17181138952) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 1044942872669356040) (lf 4362592311) (lf 4362592311)) (node (lf 1908841) (lf 7305793448880598712356) (lf 1908841) (lf 1908841)) (lf 7084360451406527102992))) (node (node (node (lf 80999653353768227677749252) (lf 8264898036627138740254) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 2097275) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 747675606690611214) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 7969885253729721565240) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190675) (lf 1376296) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 1071964473856475204) (lf 101716973740181) (lf 101716973740181)) (node (lf 794713) (lf 127553416003606) (lf 794713) (lf 794713)) (node (lf 3359007) (lf 1044953874765250648) (lf 3359007) (lf 3359007))) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719513) (lf 140747420631048) (lf 106115288719513) (lf 106115288719513)) (node (lf 1013431976714764496) (lf 130855037943876) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457393)) (node (node (lf 100617059377319) (lf 1044920335097200652) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187619047702584) (lf 135253889826824) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906726059) (lf 936856485773213734) (lf 15906726059) (lf 15906726059)) (lf 131951059927056)))) (node (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 1130534357884059662) (lf 57727649128487) (lf 57727649128487)) (node (lf 712775) (lf 7969633027961332547596) (lf 712775) (lf 712775)) (node (lf 1080995317913796782) (lf 1107986671322202160) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87420906365067) (lf 116558836432926) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 1130511269750145062) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9002984002601856041108) (lf 8560172033800502018062) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7047159865) (lf 1153056756886061112) (lf 7047159865) (lf 7047159865))) (node (node (lf 30238650343447) (lf 117659287601196) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 118761215713368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 11006246948) (lf 1827027) (lf 1827027)) (node (lf 3211569) (lf 1153049062452035672) (lf 3211569) (lf 3211569))) (node (node (lf 103914386137229) (lf 137998641561608) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 1098968476816801800) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 134154915053656) (lf 16443580645) (lf 16443580645)) (lf 6641530507245635469328))) (node (node (node (lf 4765048839) (lf 8855193845887406506012) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402149) (lf 1044920335768289302) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047159817) (lf 114358604922892) (lf 7047159817) (lf 7047159817)) (node (lf 141303419363537) (lf 1107994367903711280) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 26939175854089) (lf 7822203205952626606120) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695672361) (lf 16846028848) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881943) (lf 82473304375316) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 8781623064364780814404) (lf 3219847) (lf 3219847))) (node (node (lf 118208171532435) (lf 117659421818926) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 1130537661385048152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761885) (lf 127554489745446) (lf 761885) (lf 761885)) (lf 3473729)) (node (node (lf 999903581552459926) (lf 13959913480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 130849266073608) (lf 4362575917) (lf 4362575917)) (node (lf 6912794663) (lf 8560036937906308562980) (lf 6912794663) (lf 6912794663)) (lf 92368640737296))) (node (node (node (lf 11476770955) (lf 8855301932278463594524) (lf 11476770955) (lf 11476770955)) (node (lf 1053937981860438154) (lf 16846225512) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 131956429430928) (lf 9529851918) (lf 131956429430928) (lf 131956429430928)) (node (lf 16309182643) (lf 1099005860212703280) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 8855301938875533361192) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 1098979472403497016) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 1153022669609173012) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 8707836089169320017990) (lf 3195157) (lf 3195157))) (node (node (lf 31337759301641) (lf 131953475846196) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543157) (lf 738668406630367240) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457348696) (lf 13960151096) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490139)) (node (node (lf 125906229436549) (lf 698140415009931276) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309023) (lf 114362497417224) (lf 4228309023) (lf 4228309023)) (node (lf 860201) (lf 8707908128071660404772) (lf 860201) (lf 860201)) (lf 7084369458605781860368))) (node (node (node (lf 86321394720901) (lf 7084324430306089467934) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674276) (lf 828752501791981604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311307530437) (lf 1153012773601722382) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805189939383) (lf 1071971072872398904) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86321931657349) (lf 8855220876281263800364) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 140750642962500) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441764505) (lf 17181098006) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522847) (lf 1062977069367787624) (lf 3522847) (lf 3522847))) (node (node (lf 118757524684948) (lf 1572928) (lf 118757524684948) (lf 118757524684948)) (node (lf 101716973658265) (lf 11006148616) (lf 101716973658265) (lf 101716973658265)) (node (lf 1153045214430691536) (lf 118760544075846) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3424633)) (node (node (lf 127004935774343) (lf 1098963530625744908) (lf 127004935774343) (lf 127004935774343)) (node (lf 141300197744825) (lf 1071975465952673800) (lf 141300197744825) (lf 141300197744825)) (node (lf 1941613) (lf 1153029267886997542) (lf 1941613) (lf 1941613)) (lf 8264852997332330070040))))))
set_option maxRecDepth 524288 in
private def p28604 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c761d6829a8e1b1c7438650a1873e0a6a84fc5eb0b0e1a0284ec3e306720e7420146e38f0e1b8a84dc31703e50bde17f82f70771426606a8128a12f17147eb5095804a1062849c4c70a6110a62e18428a123171c2f5508f8276060a846c5c50b4217aa845c331041942262e385e4a10f18ec05a50858dde1be2841c25b077142060cf8118a0ff1954340507d8052106a83dc63b0bc941e62df81f29fdf171c7f750778b42106a83ac28b03e141ce2e48f950b1a187a838c58d0c4d12fe25f84bb0a61136614681f089af135c28f84d8a0df012c7e54c3989fe1d8623284d48d9f005c0098c3886831d84367433f867e0e941a0506d8b3e17aa835c0070006052a834c00302990c4e0228426861f0c4c1ce830ea0cf15042aa85769f63012c7d85065826a156426a50638206151424e50618982108a82fc5a10bc941761de83bf1211054e0a98cc302ce35820a9c16502d633220a7c1530016053a82dd05b20ba34ac1168d62a0bb08c411c8d20a0b72e3c5c2822f16fd41666dc8d3305d6334a82bc02303c11d5e1ed854d0ead0d261b0834906b6206a33ac36d06d22062338c671199235840ad8cf48ce319c46618163197d19c60b4815d19dd184e33a85870ce1183e30985850c1d1c663bc8718a0ab19a44ba5053834a035c7b250518d5e15f2827c5af03d141362438530a097017404350498caa19ba0e0c3a10736155c0e05047865a0ca41dc504587d60fb4107504387d20ce2820c0d7029940fe2c185850c3d40f600d8269039502b602e80ac8d13017404546858d0a162c3444e459c8e39243158e449eeb06347ba8530a07303f481c47818ba2083a2bfc3e51f7515f62bf85150af91cbe3c0872ea07719ec40f50398a8a0ff281bc6830d020cdc26950358666134a0d4c18b035140ce2ab8576a0630174044502f8322062c044502d88ce19827f9c05d015d395e72b8ff2a057095400750298b821872813c3e508054096812869b0d323a22812ce9b0d3e3c92811c5cb0c39408616b83b89d0b1a443478e84a03f0e841d9827ca03b17342c7501b8c461b223f6c0df097611c23bec7db0cd21fb2381c7030f121b2a390c77d0e411c763c3871ca033002c00680aea02f094c14d50158d1a364a809c58f20231a9c32d8530a01f0f641fa477f87820fda361c6c30efd4036805900d1a7e084c695500d8456087c68e500b9a3e354410c8d34a0130a6c31050078b821792802c6a70cae14c2801cc29017a3192048c53708950236046800501213d761f58f5c8eaf1d5c2b0500183120f7c08f81b29fff06241f0809b03693ff62b1875787f212d63b5876d0e8106fe0c681be881b14d4277855c823712d43ab86fa822b0454003811a881710341cd840a8d7f00a420b46bd80021afc35e4ffb8bf2110a7fcc06101153fd60248ff49fef1d9c375c7810dd53fd626785cf08553fce7288e190d2e398272bcff31c2e1a5472b4ff38d3e1a4c70f4ff18b4210527f7c32f048208327f6c595039510a626084289fd7121424985309fd30b7c1dc4fe785ae0cea65bc029022d32466488cb719661a7c64b4c91992232b434a8c8e99231a5c3498c909fcb00ac0074fe38b4e105250fc25304f91b7e3c486de9437287c50d85309fc316bc01584189fbf1e243814fdd868e20127edc4c308493f662e284269faf130c2144fd581b20ee2385c4c10d0d1b06360870a80d306440344fd380ca02ba7e8c5cb1f9f174c14e46ff83a6003a363c6ff0ac61b1c3b74fc1801a055237bcfc10ded1bf636286fc9f9b17cc30e4fcb8ba6109a7e4c5d104193f1e06e814a9f8b035c0a54f478a863d1a7e1c3d3034d3f063c687629f7f043407e800e9f7b03e4083800e9f77094c15041a78a8a069a7dcc5d308553ede2e9820e9f6b0f3420446d38efa1b4a7d7c18b1f5d1d2e3c6874a8dc31dd43704fb38caa19b2395c6c70e553ec62e9820c8eab1e343aa474d8dde1d92362c6c50e991c5e3b2878b0e2d1d5e36187569f5f0f340d44fad87963e1a393c7270f021bc27d5c13503053ea60c68191015d3e9e2ed8e5c9f4b17cc3054fa384a60a727d0c5c30bc93e7e2cf866f0b1617927cec5830d0517be2f786990d3635822f7cd630d3a36622f6c5ed0b0617ba7cdcd671b3e1a7c6d44f998b16163430e4f978b06161430e4f958b921a0a7c9c5c10bd91dde36287769f230f2c2014f8f87963e361c084029f170df47a54f8986860eb41524f8784a60a0a7c2c6910d1e35827c1c39f053918ce2ed86329f031a3c3468d989eff05fc17b81829efb1cf4377c78b0ddd3dee0e88f79879e09f27bbc0ab03813dd606f81be8e4b1e2c3924f7385aa0bba7b8c4e108c611e27b7c46309693db616b8f6b84a60f3c1dc4f6981ca05ba7b3c3d102020ff27b2c1a9034a0f4408b4f6385aa0c7a7b0c37903053d7e08481849ebb063409981be9eb7167c2f247718b56106a312c7010c471e1c38640b58c46162431240b38166002405a47438d8e1d0a35dc6bb0ee2160238dc7790e353d6606b800e9eaf06340e04f5588ca12727a9c73b1ea31e3437b4f4f873a0cea7a6c37b1e970f242014f49879e09fa7a3c3d303513d162a58562834f062c08181a687fb062c0d343fb87fa0e3c1fd4f43830e14e41e081989e8306242a683db0365159e15b86170c6515962b3850f0ac93cfe2fe83b30a61) (q (ReplayFast.packedGroup 6 0xcbc0238fc4a3c7197488051e187220c728efc5a903c545ee2a0917aa3bb07dc14e426f84a20ab4137472b8e561e128edc2012085476630391d78c0a163a87fc3e321fd47561ba84028f071d643c151d1810247428e9c1d10611474603d800ea39f074412251cd85ae0c323a9c72b0ea5472e2a18f4707fa008403e80f5001d4726280857ca38f16ac20c51c58b9a08228e1c54307f946e61e991b8a38311a407151bf814a0a6a37ac6f50ea546f63a18784a377115c2be51b98a8645ca8dbc27d236b16a40f351b38702060a8d8c1d1061546be1e5918aa35b119426951ab8106068a8d4c57d234f115c4c951a58aaa14042bc51a38086003a8d0c3050c25467e0248fc48dfb1bf422a519d8aae3d728c1c3ed2305466e2728564a333173c211519781d606628cac59d0c12464e2c485e4a3230c448c7c3ad04fd463608783fca3170f94204518989d23b8a240c4810a61461e2a190e6a30b048c18f517b8aaa45ea0cec3c30a7601d4078819ca307029c74251818a0645fe2a08578a2fb0e04205517b89fa15e28bcc5c704111d263a486f2a2ef16b40f15175888614c28b9c083035145c613e82570c1145be24e849922db00a48534399804e0e628b5c5a50cde16343044f4b87c60dbc7a551698922184a8b3c02703c145960fb829aa2c7168c0f151618a863eba8afc543035145760248424880f0f8c1bb8406a2b70fa483882a4a2b3166c00d5157806202fc02c41a1804204640c581a10a613d660208f58a2ab16fc0f8510181b20b8a38dc04322010e6606d811085270a4c38d83988d8b011486745138d8a144a3c4c0430f11454e0108f9b023145461e6840283930b9c0e4514f8c7a417a8a6c2290b320bac02c87030399452e2ac8f56a293000c0f351478cb20b8a840c0212101451610587390419450e023832f04190c1e01385ad060e079a8a0c025082d44fe2ca801aa27316bc89c513d87c63e2a89dc0d70602045a89cc02b083512f625e84b70a6103ce07981cca26f123c35f51358b5e4252899c5a12129125e0148496a263166400d510b847e442a26cc5bb09b144be18081e6a2570ba4895512d80923f62895c599039944a616b833c8dc3171418940f38dc203ca893c5c70b4617aa892c5c50bd5448e023910aa243174c105511f8c7a179200dc01b04c6072a88ec5ad03cd446e16b83e90679446628a84d4a22f160c2135115879e3e1a889c12f01c544462d181e4a21f147c2bb510d807e16fc26c507b8b8241ea885c5c70b46083410581e70e720792884c5af03cd441e1e58403220b0e9c14151038b5e0792383cfdf03991b863708706a2030a642e6820e8f130a643c444838916120a87fc3770805097e2fb825ea1fb0f8c20250fb8ac21ae43b250f985ae0c2287bc25b0b1d43d62c4860884bf017c12f50f387ce1022878c5c10b3a18d42f350ef8dde3d0a876c39f03510c9e1938150a13700f484d50eb8a82126a874c5c30bd5439e1e683fca1cb0f9c0dd50e380c20222870c2d901c5427e2e1909e9b7b36f410f8dc28ee3155c0de4497892e1dc286fc5a108312a265438a890a613e261f48f88a1bb0eb41a150db80c23fea86cc03b051616d40f850b78e1a07ba853c5a70831414e79f85eca06f18ec2f64f9b80f2003a7bbcf97200d3d967cc90ca9e7f1aac2054e858aae3d5a6e4cf970bc936fe2e08fcc8f1b150c0d2478b9b92086c6df47898b9a082a3c3c5d1206d1de60c590528ee7062c7b2476d8d523cfa2f7c5ef1f351dae01890b68ebb00d4853475b8d1a3a120ccc187033106be0c481ae836b06240da419b830e066a0cec187033906560c38194832f061c0cb41b7831206da0d9c189036506c60c481b08e8b0fb47bb47318e8a1cc237ac7450de91b763a286dc8eb31db43b547518eda1d423a4c7790e911c563bc87148db71de436d46b98f161ae23a3c78b0e8d1cd63c687348e5b1e3439646d18f121b42000c787000116063b985808a271d7428947358eb2144a35cc75b0a250e6639a839880031ae400050a58316429286bc5cb0845419e27e9066a0f300fc83c502d8d4e40b281ec59720793ffe2a98ffea1ab0f947c84fdb80923f6a7ebc0491fad3d1e0c58f4681c7063c07146618d4e19820d1c18b034506960c581a48357062c0d545fd8d5217f20dec18d0379070e0c681c2837706340dd4fc9808e3f227f7c0471fdd3ede0258fb6a1a70eb41d3833a8ebf119426842878256003a140c281073e0a1a39bc51307321cdc3af50d18b9e109a867c5cb084d3db62d390948e730fa47b647378eda1cda389c7390e25426e111909aa19b145c2685071864a0ee22e4c5c920e23e52865c5c90d01432603280b09f930cdc7e450c7866243162e88208a0c3173c830474f8f161d3a861c2e501e543060248fb8a00b401429890bf81be11c285ec04b1f71413606d8530892b125482650bb852207c284dc5b5213542e602383370f0142de2da90a6a16b0114215508b8ba2422a859c5d10d0142c62fa8530a15f174c7eb50ad8be61822849d01b00b113362669092a12f012484b4483890614c283ec5c50096109a36ac7870da91dd638682d08e671684247907c8dcb1e3439983988d9b1b943ba86cca157171482f50a98b8617ac2c38682a14f087483a44a38caa1a0a24fc49f0a2e128a852c5450349428e293852109a1) (ReplayFast.packedGroup 6 0x10dc50c925305120a64555821d0b7e07c438784311fbe2bc481e802b151d039e01b80c104ce004402d843708622bc40158029151e28bc114903d0e021c1438480010da60d0403b80e700b101b600890cf0182099c5858631046e01b4365870f0e3e0b4414489e9005228a49298a1121b2455c550815902ca17341078a39065e2b4a036c52f031e149428e852b03223f7c81e8a891fca27a200dc0c104ce10a4925801107420ecc141818b075e1c8c0e285970452006c380870906821db453f879d006e01642188ae9165a00a41888a2b05d6211403680e700011e76114859700361c241a087010b820304133801107420ecc14189e500b21e7406686c513fa18ec58d479d8022062c3ce924f00da00a400080e71455279601889e494ff10a47ec863d0b8227f4218843514fe417c5764a7f8c7a170482f8aff146b15d422c49fda0be27a62238ae48edb00443b680290452165c00d870906823fc424689b314562c7c0b39157086a279650986c5160526ce2e0914e8edb167c2e0876c8e4710a42e0818f03221c8c7f285a30edb447c92747238b82111c541914f1a4d10a61d083b3050614bc29283a90a3a14ac3b68429053a1c8c10889b3045208dc11989e5075e14ac4f189f713d2168c2e3908b1469279628e852f24961494295876d07660ea4214829d0e4608444d98229046e08cc4f283a1050627f42238af093fb27f42238ace93fb171c1d7852b211627f42d18a358b1e490433049fd888e2a0a4f2c3af0a5600ac5478a3514fd26ce391821107660ea4214829d0a3a1494297852b0eda492c1d789fd081e27941158227138e26cc51ac5c70b42422c2c7906d0cc127f64ca8447136d1c8e1d983a908520a84144924b0322063439189fd139a28d44ca4a419fbe1c7a51ac62d04ce0b4438f8fdf088e40f44f2c9b70056269a391c3b3075210a414e82a10512492c008872313f627942cb81cb0e0a1c8451a82d10c5218c43168b470b8e1b84587843120be2bda51ac3b30752491c150472387660ea4214829d0542492c0c8818d0e4627f605c80ae8e47009c0c8818f1fca0a24008818d146a27f43168a4104ce0b443918341088e0164513815702b2059451b8acf150f0cbc8354a4193d610c452049fd93fa111c57b4a358322063c7f28037146a290650089ee946b111c5728a018ba60c4a4f2c0110a5e149428e852b13f6278c54980c10c5a279416887230682111c5418029144a28d402c8037140128d60c7818d02ae05940ac8a7f146a0cbc0a54429a48a10a45204a0186262a224f2c5d30b8e2a1c21b8a8e885349142148211249a08a4115820b0b8e271a214c429248a29944fd862d207a1c1439092550322063405b8a0688530e841d982832496491453289fb0a3a1494297852b0eda00444f189950b2e08a40e587010c462a4421489e5006a1362214c5f10c5a278c2cb80110452072c38483410e021b8c1d083af24ae27dc2e3824113d210a435d86510b1e167c2f189ff06160ba448344298b6e16e450089ef08521b844f989db02d6455a92bc43d086e10fc4f589ef13e600a48578fb91f6e27744ef84a5062a4266019815921312a461d083b3050606440c68a911155495614780bd05a149169228a64a493171c10552458322063c7f2924b004e00441d083b30506495492b89eb132a277492489e50416171c9225249843a492292bc44704ce26dc92b8a9d0416174c2e38ae5086e2bc292bc28d043a22aa92ac62d0322063c7f2821124aa099c22389b70182495c54e828d0b7600d4168870d03e1495e0c8818f1fca08f411f8af107520ebc21b843f15ca2bb47db8fb90ba63f5c260833ca4ab08440138191031e3f9400889eb132a277492489e5047e491692289f6a49306440c6828d0b7600d40f88711068210ec4f980b713b6113c8ab89ef02b23f6c4ef4a91851e02dc4ed49fb952249244fd4a9184c6099c5484a1b94360a3c1458aac943714bc292851d0a56282c1468a1aa4a706440c680b6a4a30f6c1fb524f93e2111c574524da49a084c11489aaa49b29ec10e89a6a497063c0c8800ea49309944f1524781723ea2922c191031e3f944f5843d1329490e09081b0a4830c0c0f1523f80ea066a91ec1f706f2093291dc10906fe060291cc53700ea066c3a4922aa46f169c2d284988bab07ec2ea52358d5217e429852338a8a019402e8531074606a2918c539232d48be09f8145001d48b612c82a0a45714dc2265229857a0144063522787d615640a381be8ce7162c2c18672a44b14e4907522387d604cc0dd52218ab204d40de521f8ab204d40df521d87d6050c0dd521b8a72483c90cc74d0ac1485e2a592158a72483c909c74d0ac51b762b280c50dba1dba908c5270a4213521c9c1b504e31bdc2b0426d84e20e4c13651ff89fe47fa907c3c700de066a906c54d11393e9631c8fa4a41707dc14f52098bea110a271c46309c611e28dfc39f073607e48df52078b5a07a2902c1f904890a8e1bc81fd04890a7e15183a7053d480e08190a4a3d70f448f5520183ee0cfa8ffc1030935434e0fb90d3053947f62d181e8a3f7150c7b351f98d5e15e28fbc5550a0215da8fac3e5053947ce23680e2a3e30f947c651ef8af2145c26a51ed8086081a395c72b0d490bce1e181c706c60bca8f5c101034547a61f28f8aa3cf07e41008388a3cb))) (q (q (ReplayFast.packedGroup 6 0x1b4c562843d1fc22ada369c01b075201141d9804b0536277436786d314362732369c3a9003601141d9804b053629842f985cb140a1882367ca6104221b4c4d18a091416275c00d804b04221b4c4d18a0b13ae006c5048043141a08dc50c8b0b089e2d1c3678b22941b1b4c4d18a090422282c4eb801b00862ae4506844f15922af4367c5cd0d9d282e5058ac5046229f2505c23704522a3a369c6d30422167487446d394a6084436989d71346006c0238049008243c451d8a0b089e2ae410e8aa09417283410e8a0a94a7084452986410bd9294e4d18a7b0b8e294a53dc6d30422275c00d8003222216740f389a307520ebc53d833d152a179c3208a52952b0ecc1d48043041243c41504a7b8b3a0ebc29583030cc2475c2f349d780462b5a369c2111356171c36988b313ad1b4e4d582110da6171c54a88b38b3a22ca369c5c70b3a084411486d29357493454b8a7d042e26ba4d3c9ab134e271a4d5c9ab1556085c54749ab844a08c453d49a7935608644d34aed961610c45784ad78b5209ec0f240f38b320bac0794acd8126032a559c24322492ab610e828b02be0c5c8ab901b03dd2a962d58b1a952718940e54a9187660e840c5819101120234011827e9517063c0c8804b001d1b56010808e824b062c046409d808e0cbc10340018daa188c0f7809d024a0002544c501084502de00180b694ff27ec1348a7c94cb010c05b4a53959a08745594a3b959208745564a399ffe28a67a983f6944b2b1421b8ab8942f10f421f8aec9427012c8904a119492297410f8a449413282454b82371555282610e82251589281631b8a74940706343d283b307520a843d9809b142527fe4fe89f194820b423bac28d0eea13624f1c705138d1b96372876293bb29244f080c11345276e4ee89db085e10e458349dd95ca2bc42198aec93b72c2c2168b36937f27dc1318a8e80ef01dc4f548b38c82179a41bca45051a2992408ca1905162aaa0e4c79b00ea1ec203bc2631505006e1d983a90322063441b89dd1606006c5948077053a02dc2278a1280ef20dc4df89dd160600dc4088a49152627c403b8b230766063c1d0819113fe280c13e8d2704c622cc12081c9001e00a44f141c995ae28ac4ed80e781ce0722459cd2704c62c0c4ff85c70a4a14ac5028fef2116136c51d8b31096622ca502cd2704c60e841d78ad720da2cb418582e91159280e41b80771646171c00d83b3075208fc1058a11054127fe0c781910452349c7f289e388622ba2408c18f032220447f2899c8c6b0dfc122401b803601dc41b8b230b3a18d24efc5c70bcd18d631a900693bb01dc7ec8a5c830304ec0c049db9456059456b49d1806a424c26c49cd81961eca41bc077106e29724ddc18f0316009c180817b022120de00d83b30742190c41b827d2496074c2f6499d802600644f54999949e10c4529499587420ea42014907848617b23e3c2a9056e1f1a47cc59d2326183241bc01b0c86183a408c0170026278a367c6391f9901de00d83b3031e0e840c880770d9e1c847f2827d1f491c868678705087a10dc8484705937610bc4db46cf803601dc2f983b3031e0e840c886d10b4e3f9413e861080ef063c0c880770d9e3f94368c9bf087a2ba2367c077149226fc0c78191087e08dc21e843715262ba458f89f10d9e2ca46938b030c5e098c89f87050e121c841a082d1051a2a94857800f147600a40368a2a80ef292400d83b30742204413e8907087e10f421b807713e6278c4f589ef002e169c8b684151f9e27742468a9113b627fc018914d02ae05644ef4077925e29947e782370c5e20dc03b8a8b0da2285a41bc62f15061b4450740778c5e3f3c11b83a1075e169c8538029082a12341888077144a280c368c263227e290492a407787660ea47e782a1046e175c0c5807704c6282414780750d7b3f2c41b40778c5e03040098237132a1b447ef89fd1412016c018828f00ee23e407486bc932b030400986cb0e3e01b492a82d1140a42bc50d492f8182004c11b852f0a4a14742958a8915ca2c3c5838263227e169c8538029082a18bc382870914521234390834116260b44036868d05120a3451c8b1721722a82483c3a10766204413e8a4900360ebc4ca89cd134e18bc131822b227e1c14390925513323f3c4dd8433085e270c4db85a7214e00a420a899d091a274418882eb13ae191448348119492006c1d9818f075206447f28aff139a26dc317842f087226ec4e18fcf13320a8414788110422087c89089aa902306440c7800f004e26740c58a7f118621340eb892f01e203ac49d881109fe109257fc191031e3f94524801b046e10f421b89eb15ee2b94317800f1f9e447c3228afe9f9f0ecc1d48191031a02dc7e78312a23f009c51380c100262bdc1d9818b07520a84507805b00620a3c461884d03ae24bc07480eb0d7a1b2c02c5091a19e2b927d2c5a71f493f2e7e582489637123420a4ad389fe10aa567c845146d277e42289de952703044f84a91817e03044ed4a7f8c8a275a508c0d31f5127f6115913e93d317cc80e49e586621a0a422c18f031a130c0a6479d83b609f23b6c59d0c861792391c319118d1c0e0c783a9075e06340a6815502f20cea369c5e90c822b32214c5a12121039e38180588037292400d8a6080db00cc0ac80588037268c4f084292496006c036803701ce) (ReplayFast.packedGroup 6 0x49c62e88682974b0f9c7c54b9b974a2e6c1178baaa4a7494c5c28d37044a358a937c46d09a549b61668d5a9efb3df41fb411b8aa2046a935c13723b549a620d9139004a09f2933c3cf03b648fa932d1470c3d49362e1924d0d05065e0388196a4c7148403e8068a4c30ae46ad4ba1981a08ac5d04c659716353405f8c64975f2ebc5e2821f1819341616b833899bb33740ac8d04a4bf06fc0208f56a4bb13b45c6525b879e042c04281a2a4b334d462f82911aa9495e2f0858ea4ab1ac46d1476d8b861db268ec5c30d05088692a822d0442347292acb81042a2dfa929d253044608845c752539a7e08e45c0524f9b3636743158d98a49b161c2f34d178e5a1bb23cfce8b1a2e057c60141dd83ba1e7a923c00702a149161f28f4ca48731045dc80bb190d49061f68f6a9627181c589523f810a09f291cc11f063d3dbe2a28f6ea46743147db8207008e135a914c3d706a20fda8ffc6b11ab547963588a7883030dcc0c051d7a10a1e4a8e5c1d7061146c60eb830ea34702346125197820a0c228c9c3c10f25463e020817ea31b05e40df5173a0de135a8b2c505030945561b483faa29f080c7d1514d8a663d9a8a3c6a904ae0ee2143c131050d44fe09591c0a24b107c229506389fe1194831512387c206d27bac18f05b23daa63bc0ab1ee91c6604a83e118ed1bce38c86f2a243076c818511f9eae0174803511181f6042c007510387b60dac51489bea1b33d4c0da50afa45e06fa413c12302dd1ffe41381270ffd3dd6054800e92d303dc0074891837e3dd40a8481d903a25a4090889083cb0c2c186802703c9424e3bb873ea1230a7482282a0a0870ff482181a8a11743dc1dc507580464442827c02320954116021820ca0870084045502f83520ff40108688a04b07441245003a006353280fc2db0771406e2c385830d0d2c7e58f83109f4b0f3c7d25007837e3d5c02080b087e73d4c1f94fe5804a106a7e6c00d02a120464088f6a9f97025c2a981b49f73076c1404fa584fe0bd617a83b89edf043c0d54a258a8a2892743c073018931f63a183f698ef15440da4b61823e06ba5afc3eb07712cc60e8881106112a5e1e88a96965b049c2a881b283b307641274b2984a63d22591c36707f52c7e1d68284963718643244b1787a20ff2589c3cf03ba2c3e129827e961701cc91446198c32186c2c74b07803a4532556c03515592c0e0c5923295ff0f1c91c4af7847e448a574c5ab082926662a4899895cb168483d47c7856a1f1a306c60d16452b5e23291fe959f029406847058aa2490a036c01500d91b46368870495930f148cb4abd879e46c2193c0dd064d2ae601d9074956f0f1c51f4aab807e4552422c04910892a860ba91e4953b0f4c8b94a978a8a463254ac21f21b12a3e1f38e849517409434686950d263a1a3a2c18d0e890c8e1e681a685f716a419140d985f60362541c02b220529f6015904e94f70f9c90f4a538a6e158a51fc53f247d28ee2ab85030af128de29f83f71efa48fa517c539078a13e42b0874d2461289e7f08f6d04f928961fe81a900ba3efa50dc10d035528660fb9042941f0efc16083f2941b14f490747938a7e1e4a505c5cf098e10aa504c3d323952816502858f0d4e0b6c7b54a07810647aa502c1fb0c363e8a501c11f1e8127be2a485390ac127864fa89f30a61046e08d81b293af0e9c4e8c39b04fd27361e881a6937f154409081b293770adc807499d89ce15924ccc4df1edd24be1f4916490230eb41ce81d104fd1eee14e82a100ba468a3cfc3cf231e0c2a3c9c07103350c8e011827b03d10c86191839506411e3e82281be81b303648a3476b8ed61e3c11b822518ed1e3e644821d18f91dae5b08b63043e2daa3aecb6104262d7a390c18f03221b4a388c4c10d091b8e4f080bb140d1b4621b843d15c91b3e2d38b1a80ef01dc4d146bd823e28c2306cb03085e2ba2074c01f0b36072a03bca6101d201dc853899880ef295c530812900ed03a60748a6100ee000c00d80250b3a1b3c321876d0b12183404086bc8d9f2ba42188b028d7b190c22e45958b2a1e4c076879e8b2b03c4077878e825317143b640e980063f6403bc6cf14c20ecc0c583a900ee3db43b58a5d086e10f43688a1715ca1c4400180110042008c3908a2715062bdc7e782a10b2a283c01880bf051e1af43ae805913a21b2c3648a9d1fbe1b8c2e98fb91f6e07347eb84a5062a03a40948a368ebb055c0ac8ace8e231b3c530818b03222a2c817808f153a0324130827b0b6a283c541875d002e18947f646d38046003a310d02f00063ea203bc0770da61884585843d1fc22b92310c01b0006188453046d380ee298480f801b000628943108b0b13de10f421f8b0315ca3e944974621886e10c48538af080ef277400d86cf14c20ecc1d4804b008a0a6c369901f049201dc0668abd14061ecc50287b1055a1eea03bc01b00961b4c12483a9008a0ecc14d80030d9e298431090a700ee2aac21e8a9c80ef01dc5a3843d15ed01de80f89d7052222ac3b58077087a26fa369c01b008a012c024802f13ba1b4c1268fe10e221dae55b843d158918862f985cb0c721882388c6cf1fc226744eb8811087a285c54e8a3713761dac5138711068201b2408c9d7133a27dc51f8aab10222bc402d843b1399275e50c843d141d27360008b370d9226ec0368a2e8da7)) (q (ReplayFast.packedGroup 6 0x4d7e1e3819aa6bb0f1c48b535b8012000c0474f7d9efa066a816c0f720594d665db82171bd93f962d08fe4a24715342a488a4937f0f6c4df477f87b61dfa04ac09522454d461f783b8810f002400180868def1bdc2b153038ba6163a6f9c54d2425305e9818df316ba030460b5243a486307e9a88b690182307a7e4cfc909a1097612e85fca6af389c2188e36963f2c7c20b53558f862f5443f8bfaa6a72eec5d9842f17694d4605e80bf16b14d3e293851909394d3645c82c10f794d2e1d2839b06154d262b284b507f54d1e006800701154d162238c28a687084c1148ba8a2430f3c13f912105053dbe1e88f6e9a6b11a40aa4489970635441128d3485b70b6c2445341887a3ab25afc18d16bd28de1e38a369d7744441fe4ea380d62f861e0819a8f871f0c75d84311db921fe2178be08f8710dc21e8ea28cd721fc3e182c70cd51f0e3e187a4a05b11b4816533f8276341262ac26504c63152187cfe1082a1afc2d5830e83cb07942c5866ca67b167c2d1830aa6634cc420b533b86f61ac299cc53512e9218e43180710fd54cde3e587d505521faa99ac3e307ca3eda58fc02b163d4cce27284f113014cc61e8810b004a068a993d3271a994cbe6de9250a65b42e4268532b9716363421b8d7c905f01c441741b18a9a1b1c0d8511383ae00b2816c2d9222519ae3d382bb10fd1226335902c8903122424053298a7214d44324969804225a298dc6ef156d46461e79190a1b30e941cd831090e74c6c1b4835310e537ce05f80bd169d3746548801a9b7b0f041df884685fb13e417e46f78dee06ca5e5c54d04e206ca411c3db21b10bf627284f110450bd617e82f4973705fc18081828f17201c1a9880884731e2c11c8dbd043208c45cd42398f1608e41118b9a8f171e2c5e58215045a2e6a5e5cdf3042e2f2a3c5c78b1ba12c7e1e7802500522c7a993cc2901822e2a992c42b2633162c23853178b4643a2437c041008634123e1c2c110dd1f063e087c29a830a3c1458d408f874c5c3e19319115d4c5e47d88bd057a1f3a705c28f0516382a3e0d3170f814c8e1488e54a643162c2c1866c8f5b13c444f463583a218d23d4c7a926420ad416388708f531ea43d682af0f494c8644182b110e9371e62082691b8d4c7e2a683db263b158c37b81b490ff21d443f82bd0f594c6e43a8357111d4c6615382ab0f714c4628b80e2872715341ed83928f6f0d9c1a887b699b32ec45dc816519b11f0698887c105761eca98bc2c1056a0b1c4554cd789f21a8a5d8ce171762059c66b5315877e1f22989c3590fbd3f360048fcca6230aa415787b08f870ac415387c2a61f151454e530d8016000c08c41b78aa2049c0db426f80ea180c13751b58506009c8da530b89da048493f89bea613415c8b381a2903b0ee4192829a8fff1ffc40e472f87be1cba983c35902e1260e2d6866e92b7260c4ad4ad78a8a2b5a982c5450351228e1ba837b05c51ffe45187fea47f074c91f52ff810a03fc0d14335866a4bfa981cc25170602ec62f5285800a4a12980c005000602ba97fc0dd25f54bf61bf81d704894bee32e82e2a58b04b496252f98272060a857c559215d0c7608f831ca5ef08946f84a1b8a8a0f4c0428a1aa5eb1c94176526d81da334a4c6c98d24da263a979c2911be14bc60128688a5df2ee45dd8433176948e623680e3076214c2809c5cf20251cbe37d872f24714bb61e690f2a4730b541a59238a4c300140068116931b25ec4c691af131e49844a052eb9f2e42b24c6c60f1b62248e49186031319475e8eb8fcaa5d30d7c1fd52578bc6495a973c27d0be616a430446a18cf6138435052e5801a002c058431f86960c7a4c1c6691305209e27688268cb3196433747278e4e2b22971c65f08da0b8a970c1f725bf0fa47d152dd88de198296dcc73017e2e6296cc6a705c20ee296bc00d000e022296ac00d011147561f191d4a5a70d747be8ac8947f28fc4a04f8d87ce3e32968c3e7259f0f2c20452cd873e4a82333c3e523a9199633286670b010bbe078866905dd4b2e2e2858e947f185c4c7414787d6051a137c26f0de628fa93ed27d125d0c761ef872d1ea20c740d781eb01260a6a964c29d06f249f61d68a188de349f437852c786be0fda962c2dd14314b0e234846705c54b061ba840aa57f008482552bd84020a6a95dc2531f0e4ae613f8023256f168c0f352b58b460a02959c3c50a7a03c40cc52b187ae0fda596c3df16594abe2c1866ea55b40c413e52ab8dde0662884c02b22114aa62cf866e880b0f94202511d850609fc011911ca54f008c0108308a54b12fc6a75085a10a2ada923d29f248e022a951c00302254a86150829d00863fca94fc0090006022a8cbc1d7232d4a762cf866d0b16179a94dcfc507f94a661e490269147048c08f88a28f0b16342c486868e631cc43c25297808e0a7a94ac1fb053d420e3549082a52749c414f4143828604f40075291a512011c14d528f87be3f2a946c46502a1407e353901ea5170084011830ea5130a8414d85cd04194a1e5c78b8104322dfa942c00301614a0e32a8f9d0cd9461633d9184a50311b429851cb87a2042c8e543f9877e0fe293fc6fb24fb1bac0b744e38cc603942714b5f85ae2d7a8d8c105236149ee020814aa4f300948255277815a000c825527587ce3d5a0a3c559028e070a939c5cf0d05) (ReplayFast.packedGroup 6 0x72a9c9c26501d14e461f6921ea71f14541fe4c5984c63162752ce25086238d23e1c7c3086a10fc21d8ea4a70f10b42198bd697c710e45f153539ae235fc2188b8c8def15341ef86f6a67f0fb47ab533b8ad615c429853039ada35cc21b8b86a59710c42178b8ea293360421e8b88a0e30dcc99f48cb87da06fa319c2b30c6520f61e4840886570cac83845f38be617dc150483981de03ac41e40ed919620e4076880480b302ec02c512f879a462a809c5570af1319e6a78b8d017e319a5a1d14926a52ce62d2904895372a6c6c54b1d963a33c42558d86963b12a42538cfc956b126c8e3849c953736342198d7c953315042bb44938b4a105424984850c8a42c42b6845891df177c2ec88ee84472a6c54c822315692a6e10f823515352c562ad86ac960b00d410e8ae295fb01047f94afb8d1a2c52313d06f0c4d2b4610f8a4693cb1a9c2e889e48633009c897430386060c647f0938715a22bcc4cd939095e727042188aea95a33f841818319270e2c1458e899b8aea266a4e4c6470d5d266e32386ac91772c142dac9c1086a2c8218cc31914bd164e4e0843716090c6618c8437085e16d218cc303137a10f418c8ae6860722ec2c989c906063f8457943038b2610fc18c86a715de0c0c9c78afc86071a543468ad106062bea45dc5930b6b0c644dc45af8d1a274a18cc3190b5e2a0a2c9cb39087a164c4fc8439135a1a9c354858f0b96148c28d852d076e404c4ea89c506320eac1d88fdb13420d0c18d89cf135a0ed41d5829d1362087c45d4593967210e421e85ad0b52160c2c98313222e00bc024804b134226b44e289cb13a6266c2da8627139e17c414881f5155e27520fac6530636160438981f49673297c4e4c5a315b922ee14688ba8e171a9c2e7870a86330c6483789c914a927e635486a72605272618c823f13f2272411e83a3076210bc21989b9138a2d0c89c49f9883a0c6411e823f07460ec421b843513f244e459c8b43891a123c1868b42a4e70e8c1d5913b8aea100c35850b38d4e42ca580c02722752abe353938e95471a3455749d98d4e49ca18cc31916022a8c96589b90606274c34c89c513b227042ba933b16854b2e5808aa32596274c34c89c50d4e1a344ea842f137a4e3e2e784c10d014b2e181831896032a8c21b8aa306322c047f08303087a2bec34c8aee96033f8458051358d1a36ba580caa3160210f45754b0186320c0c551843d15ce2bec3468b0115fa15d438883750d61285655f8a9509b228525a1c5af14f928565958b050d8a28522d7c02b076a0e8c2d743038d4e0c0a588d11f264d0c0e18189828c4f1aa41da83ab0b961b1414d862695c718b43ba4aa38632090c52f45afa26a429c1414319849a0c642d7938f0bc2170c2e083b107560cec2d18add272644e45718aa316312b8e21a938b00560ed41d183b116861ccc24690a722660c341418a7c86332c442d789c90b464e344d689b1076a0eac1d885c30b820cec4ea829d0632273a56ec6a90d4e4b2a56ac5c5049916be56a8ad10b5e2c4456e85e127162b8a56ac9b5272e10c456a53978d521a9c5888add0b464b2a588c5d704992aee246866c95470ed41d5829d15762a8c588831986324e561468932a7274e2c58e9391960210c44ec538f8b464e3635486a70b1d4e2e1d183ab2713100c3575387a70e2714584843115dd4e1e9c389b9086a2b9a9c3c42d087626f268ec6a71a394e162698684892312443364ae196661a5456c4a4195c2290262dcc5b14a94e0e528842f14a929065208ada98b710cc52d4c538b9e0c4a61dc6a70d012c362c186808b5f1aa435385af0b1d2b8634f869315c1290634a8b4093f32c345798431139127ae4f58457011a18fc5ad49f781d2290416741cb84ca072a4fac009088527ce1328c3a93d7115c046863d0c7e316c22b808d0c7a18fc62985cb219e108c00480030aaa3fec4f589f913ee27b462b843b2706312a4f6c56f097927ae21e843f13e615bc27e841713da27ac25e49f38aaa31244fa89f32707105c20c8495270316ac7aa4c5b886e316a3c7c32f0f1d1fd630187f4a6ff0f340d1537d8b82173412442f985f244029bdc3db0a9a3ff293fc353256149962ab83e7037d3dae08f9001069649fa772c3cf1ed64992760cec11dca2faa83cc31520f133a66748c0302d22dda674c16b02ca33a2772ceab08763b92760d37b180610c4760537b885a10d45ee470d807e0a3426c870d059d4de607888408b7316e435d53779a4234dc10b8b84a6eb007c0e7537387360e747fa90bd06714dc65d9842d17694dbe1e69304a6db15548d6422d846608b46e54e839a4e3c4c1748e82a547002c951536b8c0622e29b4c4f90ac94d9e1f390aea46f047c1ef8bca8357150c0d54f558a8213f47aa50b1a46e182435490b0a6cb0f2c87f536387ee12d42b243f5868e0fd29aec5c508454b1e1de92c6a6af15242728560a493010c9245149a6ae10f421b8e208413082410385832291065e29f81969f9f1b147e7532387824d720dbc3df036d4b161bc92c4a3630dfc8d8513f81f244fa51dc541147548c61e29230a5bb0b8496e52d9876601dc2ff83a1050500e600b8d26800300e40004f7d87823df2705c18f25b107762cf81dc9bdf0f641eb8932990f0c2c24b830898f737bc63d8caf051a321a6f7ce0b264637ba9b0c00d0225)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc248821507460eac89d906f0b25085610a84910b5e088c35385230a521e1c5204223a0de085624885d70b5e29e418183b5076e0e8c1d882230496270418b8627042a22b44d489c513a610e44dc85ab092e124c84a8309133e272c4cb82850e4522b618183b50a5a0edc1d185230a360ec4294843f087a2a3459f8aef0b56125c2499095061228b459d828513c21c8e17382691159189e56d843f13690c5e4d6843f1551085618183b10746198c18585d70496088c1d582151352271417484330c4e26f47fa833913420c5c463421586060ec41d186630616088c21f8437151a2c2400b8723225608543808ff50c46426c51e48bb8e860d1c95848b38a4614a44ec93848e472b6c1748b3e842b0ec41d5833b15b62aa410a8b408e1b2424301895c8c4f275418189a9136a0eac1d889ad0676085610a87228923297c2d78a7906061aa435384912552189c4cd938b0c82495c55f870d1166349c56c82e9165d22ce18183b5074609fc51988ac8e1b0c0c38689b5044e26a2386c303045208cc540462794f216bc1d183ab0c4e1c342f193888e1b189c2d085ed0c8e2baa313c3030d521a9c313449186061aa435383a307620c2c99e84910c4f2b742c785c70c4e09142f646278c8e22ea305c6a90b3a18222dac59d0c82182a2d7c5af0b6a297a2d7c8b30b6a29e41818a4b13ca16bc1248437087a189c51a863f0c8a29541da83ab053a2b44557870d14a22ac2386c70d051a29a2386c303076a0e8c13f88ab148609945314627887e296a2d7c5af14f216d44598a4b13ca189c1da83ab053a2b4418183a3135a09244e7862f051a230c322827f13f222aa2d7ca79116616bc52589e515a229542198a5918b628d42ba86290c8a1ac41f889ad139e27e43864a598d4e148c294863f146a2d047ca90352195294654f8a51154527964f289a48b5f16bc4de49e5a0de279421f843727062c2458c8a5115f516be9c18433138a16bc528c6a70b562aea4e0c9c1087e2c82459ca4b0b6a22cc2c98b2493f30c0c4d48265139522ce2da88b314a227e4519d359164d27e620e8303164a349c4e0822b002e27e47f64a15a0de09224fcc7010c46285455389f90b5628ca50ac0351429294652386a90b4e1842523c303076a0e8c13e8f6d15d928ce597868d148d22ce52888b31465291e59989e5154d28ce2da8b24916710f44e045b594f21aa435385b50b8e09042c785ed116641b42d0863b0c8e2afc5198af320de2b9a519c6a70d52163c2c889e5164e2cbc599865316560c0c69385f10b6e1aec3809393045227022daca7906061aa41da83a3075616d42e28a471466191c4cd86e120be17b42f282a50422167413f8a4b20122a1421d8b3d151a2aa459d8c67006a2962542c303153e2a1457c8d1d15e9402618189ad1352273c4e58d1d851a18b413288fe948f1714362863b201128ce5198a47211a2bae5758b2108762702523c3030d520ed41d183ab27b60a7413f8abf16560c0c6938aa7164e0994146862d1a3a23fa519c3b507562abc14e8a4b07620eac84b8343148e28cc8148a709467425c519502994d20c6c9ca4d1d8bc62b7252cc26515c516d653c85b5133629622daca790d5240a453c8d1d14aa148c1da93df07560a7429484d10b6a107c9ee53df939e10d459e53dd927e185c4c445b58c8e16d29edc59d0c821822814c63b2051347629185291a3a4f6c19984d314aa266c2e186a90d4e2bcc2d0858ea7b71a9c2e1868093ff02f44ff449186061a9c1d183b10b3e12449544df3878214e46f9819a9ea70d747a952bd88ca13f424c46ff850609fc02e86fe90df0fa412982d70e723dd40c892d9254e003c43792bc9f370eb41cf830893ff08ac13189fe84db071c1364cc380fe3e6a41cccef170a05646614805907220241af880490730d941b588c881db20e407647218e42006a834c00720d1122624493db171e087469f53db846e087c5c053d986b60aec1fd51d38202474a88dc37322354f5e16383faa7ab12cc6bf53d385820fe29e8c3c124fd44a61f5813306e644a29e7c0a724454f361669348a1df43bc3b253cb877a0d741fb4d41812635029e4c4f926ed4bce64692f31cd54f1e1f28fa2a4b3020c0654d419a8249629e2c08304f94f0e08f86f6979b1bbc3b29368973b0f948a8422d845a372c6e98233173908b61168bcd0452386a116c22d044e2ef29e0c6ad25d94efe27c8560a77b0f3487f53bb84d2098c72353598606349c1328abe95db0ed457653439a4e4d0c9ac4bab8452084c1158baaa7730ddc86a449189220c225fcceb91db610c45fc53b7879243f29bbd37724614ece5ee93b317d54ed61e58f8ca67f029c99f53b3885e30329d8c38122a1278e03b93b114911b4636889e2a76318c452e53459ade4d146c74aed860609fa4f1caed13c509be1e3826ea75f0c0c1da83a304fd2bfe3018afea75b13946d14f53937e3d4c92853ab9ade35f42178d8ca75314e41e0937a84e3139c13889bea74f12d41fb4f71a6361d9237ac53d0cd23dc223cd2b30dea11e29d2c05702e54e8e1bd840aa1fb0dbc87e498d8d6a26329bbc74d0ac9088611093768a4b14942bc46e39f521b8c4d153a18aaa13429cfcb1d19e94e762aa84d2a2970f9c8a54dc59c7237141348c3ca7370e9c13e501787ca405a9ccc557272f150c2bc41cb8b2e) (ReplayFast.packedGroup 6 0x341a507c00f0222045c03e930494030f4c0d449ff9a0e342c2538d0893fb0a2c01d81ee93e3068c0d2839b0eeb14540df475d8eba08741148c748dbf115c06846cf8ab647fa2e6c54323ed136633d8000893f155c51d85030c8e2a62214c36b141d0a3e23284fd09a907560ea8b0e8427058c0af8b8c82532a0c073c027093d016e3c9886c802b3ec47e44001800236ac00a8d79087a2e5a015d38f037d0066837824c80032e5c0158d43002a35e400c8d690862361c6ac80011a62168c5594019802a35e400c802b1a8610c421d8d871b42425c3708cfd1ab22ab4638402b802a35e42e3802b042208fc1208b971a6235646b48019086210ec6c38da11b2a425c3708cfd18e2057c8ab86cb1fbe44ac02d8f5b1b6d00ae0158d9480b700546bc86431ab236bc1149392805717b43238dba802b00540158dab006f00a486f402b802a44dc00a84971b6e1a646d040159ab2016c0158c71002a2e5c0008d431b5610dc5008d86805700ac6d78b97017e00546d58fe11a6208ac668801d03961c241a080011a8601b421b843f19fa354c6c3402b9fc234c40008d43002a36ac668801d00560a3c6d985cd051208ac2d38f6d186602f44fe870906821064001820b041e2e5c127806d065e33f2015cb97017e00dc6d78f6d186627fc015862f086e000c6d990cf1b0d00de1158631006b072c13289f0805727fc31890a71b5d0056668803518e2356401b8d87172e005405f907d1a86000410e8d3100563f6489c804908e633f40ac80d5155a01b46b486cb04861b7c86192b6806f356466891331866039c6a18fe1006e34c2073c00100b500d601a805b9fc234c201accd1006a350c6ac91330dc230cc6c3803784c600745cb8229018200dc21482411ad2039c0b581651b421ccc66840359ab200065cb86cf1b0e005c01a8d79025236ac2e2843b1b423f5c3708cfd18e2016c05f8001186504a601a843d1af100d601a86cf1b0e084c0948dab0eea136454a8db30d8a31c23bac0170e1e3f7c4fe81cb18663db46d741298eea365202dc6cf1b0e084c02d81cb1b5e10f46d58d950d9e04a46c3405b851600d45378a710e02188c26c8a9503e236cc6d585b3087636846ca863d21b6108c4f684588003007c145821322b2016c00087008eeb1b3c6c386e118e2084c8998c171866032c1318775136636ca3bac03b0eea18a422e46cf842600fc6b18b97086210d46ca8d791b4244cc6198263018226cc6d984d915c61c3c6d78fdf0d9e44c46db4d639b5610dc5cb4d53a182130c6d04d458006109269fc3770d0925760de81bb0a2a2572696c0070006054268ec18f23a24b624dac8d1108623c4476880d24621d344da4cdb87d2094c14d8fbb0d4e1aa49d7901d0c0e3e5a66ac35f161132ee1e0873b0e7a3d443778f4102ba066263fd3bb187d09d618182748deb0ef47a9431786060c5a078c0f10de931b60c6924098bb10d49c34af786062bda62dc3032215267e01a899e94ab01ac52a475f89fa1d7a202c3cb080930862a092bc960305d45804b418b364dd259fc59f20912cf60228fce9123497c4484a059626281240ec3e910392cce7e69246963f3f8c58f4b2f87a23aea595c3592309209e1ac8826964f153c8924b25952e4cc20eec59d03b90bd618182f496430dfc8cb4b1987b64f4a584d3a70ac114f629e8762954f2a9c65d828b1c292bee1e993c495e735045794af99a8a34cc1098d5a95e73174636828d18bd2bbe1e2879295db11c48ba4aeb88fe1fb2351c5d90d452b9e31c829e95c315d46ad4adb8a82106495e4ad9811e034a292c51d0a492b46231847894b70dc452d4abf8aae06fa542c4e5179529a653f8c2f14d22a146114abb8aaa1352558c7410eb2158a0cac291051e37b2037c06f03291e1e2798786955f3354610826919b51a8e1fb91bd0d452aa615381c71b9902562a68094954f1854979828f051a31fa551c22326a52a7e9438d3f042e34aa549cb7319c610c46704a8d878a4b4a542c2651849208e41183fa9503058c5c64a7f94d234b41318d5294d309a41338d1e863f0b5418f4a6380fa02140074a5f8b8a42d252dc1f71fcd2966039807110911fd63fa87c894ab01dc2ff8a7e94a30a844f4829a94874e1c5e84a4198ee0a8251ec303076a2bb413e86370f7528ce0048003011128a6093834d0cf60f7c7b141b3945206ca516c2d723b527060048003138127e620f918893cb35a46b086931ac527861f68e8493b314dc9bd49d58242139c5e549d387da029c0dd49d187da26824e7c4f5082211f629d847c938b0aa480749c18aae0a1c05181bc935b0f342a1915f135a0ff24decf5724be28924dcc5490f0d26d627389ee935b49944cd8a8e93533d447a0460b8606292c5768a430c1608ac52f49a18aae3a147ac81be8a7b3d447ff44798a7a03c423c4279802e085c01a8a9303e509d613a82790771267e10e84d8933701740108f58932f3d5c4aec39b035122b61c68d4680b3094c4e88fa28063011421240138062004c02c47878a6a15823afc5550ebd1c8e32385ec8e17032434446278bea16be03084428b27090c98b4493884e12462c48442876f3f6400190de862f009c885422384460a165c4842d170d088e21d84351ad9085653c85af0922085411192730b263f6c2c983ab07620ce43858ae08497123c65b422394f2)) (q (ReplayFast.packedGroup 6 0x18dc9d753fb80823f1a9fcc07713ba31fe2ff8a9093ef18a4129828904c2084411e8b0f0c8a289c6a68d2713ee35ba16fc2df040631fa178c8011116227c1b280ef0cd20bc29f7cfbd03094f4e17a827c86530ca49e952b58b3a4ad2588c55b08b64a1c9f780b307ce2c429fbc06524114fd61f38a7b244e0e242014f9d8b0e3e729f9d03914c54fc630985eea7df156c22d8c64a7db11ac3414aef95de25829f5c5cf0945200e27c8802a7d342e42694ad5a0de2b54981c24d26060912631c0bf18c5405680a8d8ca7b731bc6ab80bf17292c462ac8b10a59702cc6324fad9f5a4b2c13f52e3812e026444341c3801a001c97281c2a5734ae41414e8b87724b8c97d84d499d314ac9ed4cdf99d22f3c66f8e8aa7cf44b426853e582be2dba66cc04304992ec612983cb236e3eb20a9c15316de2e140b48b8c96e333645d8816b02d22dc287ac58321e93c1e29592e29c8b39149f28eff0c5e3c1a9f2c62d0c623c027eac18f1fa945c68b88280a7c73edc3c084d699bf059c66f53e1976e2ea410f8beea7bf0a0c2d4827ca5ab119496a52e38a524b8c1dc4069801e298c03453db88d64b8c9e9d1470b1d3fde07784f31fee157a9e2c43f08722f4a88ac53d1e89220e04b8099110542fe12983cf222a09fc89086491466076c85f4b419af63f7c5a053bb8b86128a598c3cf16614ece23284d100921d82939c55b24e54ea616682b5058e230a9d3c3d7112d4e5616682b51289213615a884c8e5714e43955393874e401a9c7c6b11b71419689c82809ab304d42ac8d5920c94c0e2d185e492770ad449d52cb804640c2940c387029235aa8a4c3c110d91f6698192cb22911e860c792808f2b00a40bf45958b2a1e843ca80eb0fb14b1e1ed92c684733f842d08238a6270dac989538b80823f129c3c3d307f94c762a6931ca70b17e4559c065088505260a48ab3270905265599386828305240a0800ea71307447a4538786d60d7c40b538590360d944a45055a0aa254a9c1c35911a5418e8318ad6a233145c88c5063a38e418a9bdc2d706852c7e5748b1ea62f01f498b53759d1634340b08bcea6b30d441ae894ea6a713bc2b24c7198e24eca998c64505014c5e042922ea6231464034523f84a648fa97fd06f0d8a3e8a8bac00d08da45d291fc3d3247d499e03e9246a40b094c7bd920524ce4bfa902c37f03a24812982c76f0e864b1a923c139248d209627884f910494a3e9478964a5ff01f400752d587a6145c2368a0107fa021408b52d3888616342c48682a57b0e9c92f902aa55315641f68f57037e04fc63b52878ab61ac4939c45b1b2d498e29b8f44a36704e48d95255a3b24eba923c12f001d474e022800e8d830f4c8e945818d821602920c6270a6148761958fe90c320a728ffc00b0006045a8edc15919bd3fde7fb8cfc9047025c41150bf98b60a7a429c3c1077a214a32dc65b217d1a9617586a4a357185c22a48bb8ede0ef445d519787023cfa8c4c3e923b936de1f286c78d5a3ed222fc6c708bd00ae1f6825307a644ac0158db718ee0a1c9318f56805704ac07a802aa30b0f140cd517794663fca8acd16b22392a662818a98a27f069c901913b8736447a898c411089544be1a989baa2570f4c97f46c784a618fc322909104fe160c0f340958a9a1b1c04a512581fe02149bf406f81d60f14037511787ae25b27f4c6a71fd1442e1ed88a493a3150c4e850ed87a6426a870c16119fd434e8a086bf0f19430e6bd90c18aea35c26f9c3d1213529061ec893e8157094c1e983ed031a2c4c80f92670c320a8452080ab01523dd428d8b2e940b0f3c50281d10c0a2c3a395cdf3275202f498f42fd85fa141c6a74207a3da081c02390e485e7176c17983630e55426e2a1915f07fa0084537c3eb14de01747424c7fa3b231fa37ec3e306ea45422a9c5530c2e026c37e8ffe8e5f1cbc800507d84c634ca814c36b161104a60f091770251407630c92a0a01f1aac89745678bb2159a804c4b524fd3fb61b792989ee703ac1b28f728387156491781c29fcf0ef493f4fd7834e0e6c90f4dcd834e480c1ce839b00fe01e46e64fcf820240b48f58cc31f9304e40bf49f193e2488407f80f51b753d8e1e991aa93e304d490f922113e20e941cd80a307fa4c446614f5389fe4952776c46d027e03ec87044538a96114a75dc17d1c2b04b409b8cc29b9b44fc6dd8287037525764ae8dbb8146027c0074db787da31dc0dd4db39b560fac2a281bb1eae04f42908cc3155a36826d5c0a3243936867df90a49b2b0f341f389bc8eeb0f9c3ba90e6864307b4190447d8cd211f2147c555051d361e10a85309af3108c2128583000610626b6c049084d35a635f91410355358e2748d8a9ab3314c26949d187a63d1c03e83fd010a27426a9c417082a000c88b4d458b0a110a6a1c005083134c66a284169a2f150c1e98f4713360ff223cc66908f1342634284d89a0f1aac9674cfd80a20d840b94cdd863609e2668ccdd178931fe129839d05ba09fc3698f8698e331c47638c7588623bb2638c43d086e3aaa62ac5451f7e1282619c74d15dd0c7e5648d17063d2e5e1f490d295c70f4c0418f8695670d4c1ac834d10312ab666190ed00d12a5662a8c7e950703d46614a7180424b540894a6f8aae050c0df4a3b87d20dd486944ab8266488c0be809f01463ef2253c4ab094e) (ReplayFast.packedGroup 6 0x18fc14f490981061b72480c7630eca3d44377900127e520ae5e693d2902721b445480950a9a14dc40787650dde2b243b18f51200225c47f68960901f14dc9df47fb8ec61d947a886ef20022b244a747c980d63e9236ec253143e4b649ef8303243913ce27b855c84df2adc494421f8f92242440788b91fee246a0e1c3cd01062bec8da937e812b070c04a826f043e01cc40989430c064da43b287472455087e04a821f0fa509be04a821f005e240204ac5372242087c0e187f9012a2214155807304de1b7440185591b2a49d404980c50db21d1c2268603105613cc4c246dd80e60aac04c86dc84df087c0e187f9110a26f427c882b04de1fea4dec5370aca1d94377920f10d9221601789288387070c4a3482f80e620ba0e1c21f224230a40e18885137a15646ca8824937b152c52987631ea23ffc4014885879a00bc9fe83e70ab249d40df9227205e221428b8cdc83871374614821f27fa15648909275250a0f9c0e183cd031600bc4de911f200e40bc9bf80630a36045c17b91509853087c3a648859b16368c69e8d4f0c7e4ffa3a6c02f011a156c22d853d94b230a220ec54b051b1d34529421f89ee087c890855b280e0a3420e853d083a0f248798537247114f69d18c78883b10740d68537281d0a3610f91210a7a0a341e490f311510a3629e85650eca22a414692d12791087e27b821f128d10762b287670dd622141f3855924be06fc09f811d083a45446618815068a3da49bf441d9952213a10fd1212812504410f828d879a15943b1874b0ab622a41f385591b2a49d492f81bf027e14340498cc308a618140d4841d0c2a500428b93e8843f4484146940928224fd445483e722963d348f688f728264fe431d821ea827191c24453f58aca1d944169233079620041f385592296497c0df813f27ea36ec8e881d326634cc406954118a6e06b429e940fa1de2052a06c82d246e25c2a05c85b246e1ff2a04c4f7280f489c4a393fd915214f629e8564a79320b4919c6ef10da2adc9e4890a995348cc4094c799b46102c2868a9707110a3658a93fc832b32a40ca8c85051a31e29fccd4d1b220a3469d4801a7f22002a02d35b0195500e3018910a803353c69e93ff851a36729fec55b08b2365a9fcc83326ee22329f9c85b156e244a9f4d3e909a14fb67a58930a7a7220455b8832a47348e440a4a5994b21e8c03a87caa74f0aac15c8926a47343bc42893b724674ddc49850ef926648dc4434ca99c92381c1458ca89e37056c8774cbba5c63c6a034d02b00d123ee0c7923883eb14e465d403d807a07d23e3c8fb01721f1a509ca1324654d8e1e993f29ee70f147b946c186fe1b024dcc4df13714cb61ed93a6a63f00bc4c5531184a624ba52dc3e914b54bee05c93f89f4b435412983e525b20f2c9e94a3d875628f20d9c3db036507d62de81f481e74ebc7d2401d803a03ca076c15701d921be1e7886e84e3154413846e381721b8a979c3bf20514a1e1e0902989f240a2939c53907822c22890d121128d2c8e1648b22a41b0f047a1815b24a1448629b920d224249cc454520d8a6e4a1c890920d0a7a158a943d121113949ce04d931e84af095412b844281cf02041408fe101cd48a61eb8a36a3b70efc914512192fe448494392271bde110441685370a96158c3b787432796258280ec7650dde4072890c947105a0f64436911d878242de27c836b26c5407e1578b22a02b0f6480a501d956e240a80ac2a907f13bb61df927e922f218455b8916938b0efc4e244418ab23bb4220807f00f236ec91781bc88831564776901512ba48bc6dd844085074744141501587a2042c0d148fba02a24dc16288faa02b0ae4155891488833d5c1d39311132d0976220825c8f8f0b343e382c111fd3ede991819a859f094c16741e784a6079c8484c7f80ee31fc96c4f1b8faa026c3d74e118b8a1342017c02f0ff137965458f1a9b9f024c08e81b09427284c863832f09ad2c1e1188dce843f363469d821f1a9900ce0198159160d33767db932c98872bcc3ea4b139fc2289c13f4b118b7a337211bc237043a3842553c237045237924fbd1db1a191d1655392f2805f00bc93943298cfa19fc194461da7da135a302c54b08a91696815827c88bf1694188432587c63fa217acc89177602ec62142df87020932167c20105be1c841dc402f96220b3c94393b9005d0b3e9438b1127f200bc8f48a7b07ca094c1e5855b23e20b3c980901917624a8430e82e30b0e3e640f3c1e70c6e09fa167c3cb23e247a412983e52512000c22f8c64805f4a1c58883e504a60f2c2ad93f9005e43549138f4b06ea2c541679301203228f45d89047243a4a8400086070c7e18ec88e9014859f15fc80b83250c3900be9438b1127f20f9412983cb0ab6435430286ad005e0bd480f8b13203a287a017c62921aa0f94129828907960fc4130838904221d149809019147a0ee49fd92fb000227dc11e93c70c6e18fc37f8d4d19e634ec01782cf063642da4fbc253143e2c3c31b92a08e8b094c1e5857f202e18dc11e827e8c0b2c4494390d527f20f9412983cb22964aa458a874501560bd4890901f1626287c31b86050c82163c01293c70ba61f623a2c55907ca06fc09f914b0e8a435412983cb07e20e2437f863713ee4f1a7d6c25307963eb230ec61d0c361ab230ec3e504a60f2c84183b90c3a))) (q (q (ReplayFast.packedGroup 6 0x1da438a87650dde1d8c39683cb0ab61ab411d93a321fa114447b886b01de216a0a3c5370ff24c7c27385490abe1d9c37587650dde1d8c39680950476065c342845110b6048c33d882706b2039422a814711ed11569d1837b1d02191459844518f260e3c1c88b2b12e1065e3fc931f0a6e139c2a4855f0eca1bbc11d83cb012a156c1b78fed05ae251c22888f703a20c24072819710d911461b682b10a16385a11dcaef10d905ce0b9817101ca04743ba41f5847607d44bf84510ab64f02228c0950ab636dc29b845110e622949e1896c88a3156c228426d857e09b217ec0a705f911461f186c68643503445441f5847607d4319897f012a11541908d0910b50c8622a80950642029c4e985451a5a3f3404780ca864314dc2a484e70ac21d8c39687650dde0c840c380b508a2342449944518a6e15242b087630e961142190c3e712de21ac0918ac9156e257c49383c91e9a151420188f5128a0d1419044558a6e152427385610eca1bbc4d4886d0a6e152427385610eca1bbc0c38ac908aa0a244ec44558a6e15242b087630e964fb405a84518c2e299c22a845121f6024c25690e5000242e46a0463383ea08ec29b8095131225e443483e70a96294c57f87650ed22484377877707962b24201895906de3d342a288ed127e4f743194545814e0f9c1e5825321aa15fc80b85451f323e5c4f4823d161d07d604a888512fe448c40081f51a12225a0fac53709ce15843b286ef13aa07d4a0589010ff60e3c87787c90335200689184e714363d2c4004a1b8a6e139c2b087650dde07d443689d98a6e2b244b08fed128d26a64358ac91e96257a442d1230a6e25e443488a514a61d8c3b28f510dde4004564896d1e96256217ec3eb05fa06ea2a2c0a72522274a190c67b06410bf66d5813d1986032a11dc23b012a0bf42a2897e8e0b1a1426cc4d912c915161f28fb50a8a029c99f89d30a2a439c7d780d71986011c4a180d08a8b0f948a883451f6a0f3429b855b2246262c27385610ec61d9c7a886eb1152048491b870502de024c07283fd01a2151431f850712e20a7c1978cf485fb25fc11d8095110a26a44c589470ab2156c37e8dab11ee287c49482a705f926a61f3915125da020c54e930f26fe14540df8b01266122164c588738a6e22a40fa8946904b048c09088968477025411d874d9316156634284f980020f8633d8970847721b44bf8f4b0a9628bc4b041f587c227520b4c3c10a7215341ed81690ac22c2478d8bca828f01441aa817081df0d6427c82cb0bb6014466b823b063605c204ac82d01de02544d4802f03ea051c2ac83bf117515664d48884828f14dc0a380931e8a1da436d892905823a1a077c095135200bc4ec87cb0fc60efc43940958e9a26a40fa8095005e1564494897f07da36548a881bf104a0d1408e85650ed21d9c36d86eb0ff205bc4c38b0b01de23dc92289608e9b26a43a6482ba70a20ac22149d9a44e07d24d4c1f50ab24cfc04a48bb8a96294c4b8876f07ae0d4463e487387ae42da401c8bb14a51e9e15f81c71b9510a616083bf13b107d60fa882c85a3186c94a41f5900607d4454421f87d240820fac55b03ea087c214802f0a6e1ac427c8da305a22a5c28642d18ede1d0c168897e843f1e9c21487631ea2153480081f5005e25c443987690db614dc37e8f4b043e2c2c47b48738a8a13e43b386eb0dfa3d2c873896101ca33f447b47a783ea1fe23ccc79900ea1e9a214c4291007203c2a68802885307d401787650dde4f4c3b787430eca1bbc3b18f5103ea00bc43983db1e8248343d18429109121ce0fa88730eca1bbc017891690e707d42a68765005e24047a59232840b081414f480390061592178cfd5141d0b4e1f4818b07a6094c0418f8727be3fa48ec8619229d07d60fa88a884eb0fa40c583d304a6020c57d8f870d6a071418182750142029439c82d305ba003c50d82f09057096c14e481381420294007471f83ee437449742cf86060b3a168c3db27961534979890a83eb07d42a682d1012a2d041ed854d0a6e294c3b18f51036a024c35a90290ddb0efc49446b587d2062c1e9825301062b8c7f493df14a107d6409897e82d30f040b481f524a21bb40b189a882d33d0c1e081f502d24942168c2d1195220aa168c2d118f222a2168c09510260b44454855b0d6a29e2168c8a905a22c5438f42d1944e2c5404a855b102602e465486b11ad64a04168887299532c5463cc54d16832d043b18f51200225c25a0c54d14a5289e04a8b1510260e2c1c383450ab602e4168871f112e20cc440922911391c7e2a6890114a50b463588d5b05ca0844314828904c2094c0e883cf05a24e246998a2716821c7a58ac8a9012a204c58a8c790ab61ac46b584f90a9a14dc2b087630eca3d44377886d2646066455b815b1e82246263cc09510262c541a284f90a6e15342b0876f0e861d94377886d26462adc9288918962b156c3588a7994ea29e439c8b15100b0e346b58675900a0d8433a4b158a9a4b849888a530c2a024c3b1874b0c09242622c80d09027242404a83e510262c547da41c384a6070a484c9091151287e1e6936f2072330a484c813012a153452987630ece3d44375900112e20f948a88345079a1bf47a58909261223dc4b0892909f2071c50f89870c2630a63348d2e943f151487380e5274926f60418fa49287) (ReplayFast.packedGroup 6 0x21ce0408fb8904f095c298413783060c140bf412d826e04b48e848178b063e5c848480f808e060a403d221205a36ea402c2870a2e14540df81bd074a028c6dd896901c5200627f84650ff50e3e1c784268ea70aec15488c08e5f415c06546f98bb60d8c37c471f8c2e250237cce1922c6370a177d0010e5e3dac37c868f0e4a3dca078c0f10ea60bba351c4e90d451c761f4871e86871c741a142a386e64e240e88b3104ab0a8c12a84788ff7356491047d7813e1f2623c817c8f270de42554787810636ec4ae813100d11dde07f81a48eeb01ec923818285df0f14177474993a6029c39dc12b0262474406541b78df206da396c35f137511e607b8105001d0a0e23184e108f107068e880d2828b3a140e08771074e051409f82828e2b1d3c07846f18a7644c236ec35f13890c9663f825307ca0f2c36e832522ee4a8440e861b24a91b1e35592d08d6b0dd479f435b86b60d3c7ee435b900e0d6c40b46338a82127213dc27b049118161cf82592085114622884228aff3f8c7f8864e8abf171c14f455987a22c5c07d8cc30351151e2bf92a126022ec2226c53f0c0601d455b8749089915161c3824e8a0f0b5c18844e780023e046cf86931b51138e26984d708d63e54949445f9d5e3bdc21d8bee88ab0c4c068445180620e3a1fbd3550f86290a1c8cd2717e608c4780438f8b9641bc14f4359a2e20eb422f432194c63d1a13ac27515910bf69a3929f0299046e1ef867b02350b4e12c800e84eb03ac378427182460484447426f9b5636cc04f8a251b423efc1ce807f1986050c8e0423b86e234120fac38f0f2507ae09181210f55065e2c49090827b0d943eb40ab84b2087a028c05106d6014409e8095131626743b7874301560fec0b4c2c1125102ae028813d012a262c273853704e205a40cb81eb03ea08ec1b580ab279a264a11dc98b09ce156c0a7889702462a5c2838cf483eb26743b7874312c23f9c4b841eb931626743b787430ec61cb429b836b1bde139c2a483fb16120ad41c88b2b1265065e028813d012a262c4ce876f0e86065c3b1874b03d623dc98892e10126185430241eb80a20dac0288095027a262c4ce876f0e860fec15a8946827b05a40288537012a04f40f5826f03ea152427385610ec61d9c3b78f510dd61d0c4df823b04ea0b4c3e591db0fc50b4e1f684e7014e06ec7ab811d0a2a2c5c072836b02dd09d644091db112d08ee2a484e70ac21dbc3a18def04ea0d4411d427592264054499423b8a92139c3768b0883eb1fc44b6892106a20efc11d854b03e909be82e88ba8477445c4b683f70e761d047a887591406229499f854714a507ae29b81eb047609bc4c587e30a92139c1a8856116121d8c1c8872d165509be1e980831316139c190925b034603ec6dd80ca83d708ec9ac81ea84770f5c6f7932d0fc6029c92c41eb8a6e262c2a484e716120ef44b0413d82d2014429b809503d608ec13782750a92139c2b087631ea226fc3fc813d115109d63f889210a9609d409ec0a7267e36ac4e985150a4204f45568b2e84eb0efc29b910b205109be0f5853704de152427385610ede1d0c4a39015125109be29b89211482152c979423b812a01440b481eb0a6e262c2a484e70ac21d8c3b78f510e8626fc3fc823b05fa22a211dc94707b240549e5890a83eb0efc29b8a41205107ae29b83d303d6152427385610ec61d943b78f510e4a1d3c3a189bf03ea08ec3d78a970fde09bc3df901f16461f5405587f684df0b5c1b881d10612138c55e423b84760b4c13a826e85a7020c1e9925b1402068c6d5851b01f640ac5af426f910e407c43e41f583d614dc2a484e70ac21d8c7a889bf03ea1fe435a80a7115107d60f585370a92139c2b0876f0e8625849e583d9128d07ae3f880830a9607d40f589591ede26043c3876f0e8608ec476901f164624fc16989888477020c1b881d11ef63e6c12a911103fa473a0faca412216029c35a41eba7961d043ac8a5282d3014404a8169131626743b286ef232621b20b4c86d00a202540b481eb0a6e152427385610eca1bbc13741eb90d224842a58ab70dde1d9440741698a6e05a44c5854909ce15843b1876f1ea21cb43a189bf03ea08ec3d1883310a2216c12983ed014e0d441eb812305364ac40f591e084770f0411d83d712e108ee2b0876f0e860fdc1a8897083eb152427385610ec61cb41ec81f507220f04595885a83eb0f64814416983ea08ec0b4430da5b21ce211dc5370a92139c2b087631ea226fc11d82d707e2156c454894723ca31b211dc2d70ac21dbc3a1901f07b221b42b087650dde0f3c1e08f43161203941a2830903a223da0b4c2d70fe221a40b488a5047624fc63680a719b508ee1ec911c83eb07d429b823b0a92139c2b087650dde0d643b18f51137e0fc42ad87f90d6222a40539311061a26d21acc93124622142186c211100908ee29b895910d2107456441f58a6e0f640fa854909ce15843b7874327964a1c42a41f592b22a34434419786ce4f5a077c3ad073e0c32028c09500a2262c273855b0d6203ba0b9cfd5022d03be2858da280a307d404a80ef13161fe404a853700a105c633d88d880a3156427385490ac21d9c37580510dfa23da028c05106da05cc0b881211151051e4c58d090fc503be077886d179a09ba077c1470a6e1fe498f84e70a92157c3b386c30dd6)) (q (ReplayFast.packedGroup 6 0x4ca426f80cb00d615743b287470de10fe61a686a081e30b541a680f0846708c49ad8fc1011d046e87b85fc81571ab48be40a985ca2604430899d0152273443680ab020313dc29c854d137d02ae1fc8a51133a02a405589cd0202046c119410187f2040448f43f994a22674054894f125214441ed83f926361cf21fcc3f905764f4446b4511933a13fc91d811d210a3d02282c977138a258a119c84704664d5c48f42338ede1d0c99783691171046e1bf82d703ee4b1493592fd001e028412c892e815714cc4c5919b02361414299898b133a02a4084823301561d8c3b78f510e862cb44888b190fc1046e2828533131626740548109046602ac19187e9102a14444b188d9023520569ab898a8fd31414299898b133a02a4084823301560c8c3f44533815226a4282c5370a0a15342b145058eca1bbc4604101938a2442055c3d106fe02ac18190f8815302a408088a881570dfc1e882d7258a02ac93591cb001d04064ce88590a0a24c47b385330a9a156c0808a5107b620544ea896b26ae1dbc3a1891107f20aec46b49d587b626747b385330a9a275440a899d1ece14cc2b1876f0e863bb448f4815933a3d9c29991eb00d63f3c40a84dd068a15845848765077e1d1c378891a8fd31d8c7a88a28820304041bf881522c9141611992450fd2156c46c86b10a0a368a3f4c53709ee08cc49487e9077e15342b08757058226744f483bf20121f8a3f4c233248a1fa44ce89e910b2453492284f70a9a15843b18f51251d28a6596896292630dcc49849e987d228a242cc92910b2218605488a890b313dc9948a530a9a15843b787430ec63d444ce91e910c20efc3ab83931e820aec049811d108227a493f885894a74ca427b8a510a9a15841e387631ea21d5c1c98f410576024c08e900912e227a447b4a51933a47a44bf4a2f851a2ada514c1f720e1211e29c884686170c2c1818a2e87f70b1c1608834846713dc4ce823306fa0d142ad8a7314523d9c29983fb11c21ac45cc80550fd10fee2a685610ede1d0c528934d07f528a6514899d04660df42ad8f5314e615344ce823306e60df41a293290ac21dbc3a1932f14a62382539c99d04660df41a280a90cd64d2444d4a29933a08cc1be8373015228a447b4a67812e4c72529c5370a9a15843b18f5114a24a3c3f44a518a9a15843b7874307b62c249eb9314824f049c0d94a299316139429b854914a215843b1876f1ea21d0c596896314524552528c66b0a6e15843b7874322aa226a521c025238d28be16b926b015611e2484c041252d201699e85ea84674a6411940ab832202aa3e4c4311b1108ce2ad86b11732156c3588d6b1ab608cc47b44ad814e2422054c99d01524f3c1f6921f0d0a00044e9854b014e2014517855b0d62032c03585370ac61d943778fb710d24eb45398a7709ba3f6c6c484ad21f51e1e6b586911b7102a651783ed133a02a41e881a7243e262c2ad86b1275a487c2ad8504815326743c382d702660dcc935922301521f223c3c3ed133a487c3c3898a945f0fb47c5899c8f0f1a14000867b10b61e1c3f14a298fc2244415e88d694030fa4100937a905328044144a2783f201323e1d2ab0ec90fde9aa83f70f8631745f14a1b9fa242d2501c2c1116d20364068aa7174120367318b07178908de5d7823725ee398a103c80d040d056e0ad93e494031294342903b00010b4e169928893ef096c15042058c3608120ccc3c70a7206624f4c37124f9276685e89d9053d187630e84d293b30a6c7cc8f970b9643da3cec253079e1e724eac127150927165968f510ec6466a4ddc947137622a24dfd219156d2056080881523d526ee29b9114930314dc4c089b5a22a251a4d4c9cd012926060f688a8929f042427f8180906314e4418493fa39e074412781dd211124c60808ebb23d520560be807900fe491a08dc12702351bde09386f6869f32ec62f41ed869e07b440a8931174a24e240ac1ed102921462c592ae83db07b44b048218cf6253a32fc65f05c5207e8279326901b27dc0b2815f1981081e5be8bcf02b62dda0f6c1ed069e081a3ebc67b0fc51e1e2a484e524362482103cba512fd07b61a7805110420f9c7a6855b101a3d2c40f820703da0254414868509ca19ec2858e0c869f0d3c4b046cf9ec62a7489580f50a321e1a1a7c6cf069e1f5c40a880510a11f5e40a87d71bde26a4403c685000224cc33d893e869f1b3c4ce87d7100a0fc42ad89b510b614dc1a9834f10d21a1433d86b11d3e39bc1bf82af10850d3e4028807243e25744c0854b074a0e6c26e884916420d3a4dac9b50e990f861f0898a9243248433d8912936b0f644d4c807026a257408284dd02fa0d142a592728faf488c1b981331b561f5a1a7c34f10852676028882c93030f3c403921f0102076c9cd49698c2e264a1a7c34f138a1d043ac855c900b3d9c8f5807f00f220124aec807020a249e09a817e9203484c8c946cf8d9e251a40ac05110292366272898a8d9f1fe415a83f10d9d23064368929244a1fe245dc4ff27dd1cc651487310d411bce90181031d7509b61e69308844b477c8b18648833709b4379819a843308645cf8de3044a3702452c89717d908c6003800302a90866452821904622eb2452ce0f042e302244bd3c508bd223e6cd8b9102ce3332443ccc9197e05845b748858052106205bc005016d) (ReplayFast.packedGroup 6 0x26d445443c781220efc1ea8a7b078d0f562ad86b1077e0f5427b85650ede1d0c4bf93d112e10f569139223006236245cc8431086e10d46bd8dad1b463f843998ff1091a41621e3c3d5012614e41e343d58e7643921e3cf450ec61d2c229841f13150efe048886d140e25841df854d012221b404183d3034603947e18987081a1d943a784ef082211f21dfc09110da020c1e981a301ca3f0c50386cf11161eb444f85650cd21d943a789ce87270dcc43743538c5a393a1a6c07b04a60a9c9238b9b1e910d1e1de83d6865b0294513432989ba225a173c3bd0e59070e4de81c2854f02043ce41e381c2197a028c15700a1066619683288257063c8ba411d8746182a080c3a3147903163a481ec812324a4062854d03c6485404887f881572a546934091818a02440f180ab07020662055c1e301560404054812b018a0f1c29c854d0152258427b811d0ac21d943b386ef0d864d7c53f82e70c820a9c2ef88f685cf41f46ad41e381220404191886c833314e42a685630eca1bbc0cc935f01ca01ac0be8dcf019504ae82b916714fa07840f181290256000c2c18ad2815702442ad80ab11ee156c2f686ad0577177c6d642a79a560b9c3524101820224a2136cd9b04ca353a0cec19d04d3371c13389f2833b377462c8e5282630b8c84541018122040409880c50a9a06249de83cd0152184c0ce8381276247c41ea83c312e2261c4a3834d05aa19a4206825115be1b920cec091020204c4054861304da23dc4c381c7185104762a687c30ac10406098886d0a22261a063c987023a25c2062c0c511510246063891909ee0404134819d00e615943b28747054e2b5c2078090854f0674153898b0aca1d8c3a58097164d0a9e06280c7113506760ce80c70fd509a627b8268833b13dc08082690206429403f906301520314063810104d2040c852889b12a61414379837911c2415c2ef81c71a6606746934269818e0314054855b2672226c2a685610eca1d1c4ba895308e6104433486130896112413486b11d9e29f46f3411d8cd20d3439840c7823a031c29b854d15624b1c153411d868e031e063854d0a6e047405484ab08521f72063c11d0a6e0314054888d0f5e0b0403992e90e7a1cfc3a087470db61d6406385650876112a154c13b1ec104762728101015212d408e8537077e15341af8ab124a1047629b83db0a9a0efc15d88cf023a15744ab84f107261d5c584809305520d141a9894724fa253208ec11d027606cc1a9894c857715341df82bb06d21d5c0d984f1023a15744ab45359026034225ac10109ca0314054888b077e0d7c29a86dd0aba227c30986691ace0de444a927f096a4d4a36ec12f0272330c901889f0c261eb43348d6702f2367a2aec10309fe05fa29ac87b27b21d043ac9262883b040c56b90a5004a418a1fac54908390f5e1eb83f489cb262c06288a9224602a429b83db077e258420ec4e519a9049e4b0812712e10fe61cd92cc833b1c8c69541018202107448b410187f214d408084f7033904060548101121514d61fc85370eaa1534255c4ab0ac50fe6062883107f2152c2b18765263622020cec3db0a9a06721a3c0c51101049e1a3812689570f6c98243f9818a20ca135c119031e4132095c02d22c61f62062c26b018a262c0958fd709560fe42a5853510910fe690b886c818b24a41fc812b0956480c0d3806b07760c8c2a4853712fe0b042b18ffd0ed20f5c36d80c50126488c4b844ab84d61fe21fcc54904d60fe425585358a7202a43e5890b09bf30cc2b144ab90920fe62a48a2f10d90a9e054890a84d704ac40083f904d612ac4b682a712f112ae0958dcd100209ac29b83f90152214c26f9223279e36ac099854b013e29047de84ab02fe0d1426e8b0889bf02a44a5890d10ae445c1af8a3684d70fe4095826b12e20a9e1bb84aa84d7137c09583f90a6a1b740f683c50a7215244b2891912721e4c272807504a2238c15381c70aba1c5c13546dda79e25c229ac4df0a920fe4095853524464f3c6d58133013e3ef4255817f068a137493989ef07b2407229ac53912263dc49ab43f987f204ac400898a89bf04ac6e6886c87f30c542528d08833b0d7c939412b930e06740958a7b12fd04ae095898b0a92137c1fc45338a9225c4146878308190fe629a855d0eca1fe4494874700e61bc20cec3f10152156c09886130d6219a46dc413181522582095c9870152184c1fc819d026204ac0f680a9125225fc33483cd1f1a4c2455488f687f3261c49483f9033a04ac0f689f10a964ccc29a853287f30674098c94702574cfc4e980a70a2a1484098812b19862ab43bb800e851b19a41fc419d8dba0a340ce921712390676146819d0fdd1b76433828d90da0674054828d25661f74506890a8d430de4900419d930e06740f6886d0a234acc146c6ef0eca4d4a0cec5350a9614440ce86dd0e2a484c959419d8a224e442a580a70a6a067435087e1051a4aca3f0c0a9145e2412350c53513721d943778ea30195144629a86a12722152c9e780a701522154288885d1006215a3aac0a910a91c5653d80a912b11b7636e84df0a961c543b2855c8dbb137c2a581ed13a64f3c08e855d0ec61d544cc80a910410676054891912aa06742a592128d43152c53d89d3279e047443484df0aba1d8c3aa89990cf6216a299c55d0ede1d0c36e45118a96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36a421f8d9e80bf017c09385430056262c8fb85010aaa27242bc405f824e00ac4c585010aaa150c2bc91f70346107430982730c7e017c09d85ef068a05d43c683fd07f202541468c6727b60bcc34c84f5081a222202fc1270a8600ac4c591f70a0215542bc82730c7e10740d1805f22be0e6c1cf82a1182e0256309877d266e355a02fc1270056262c280817f01fe060c2a191f70aaa15e4139863f042a068c0c5929f033e3fe4045853100be11ac17c8385012a0b4421384e285f300ac4c58127083a184c2a182150346062c1bc832b22b6066c3e08d5720160f62139c273024d0b8e1718de515163a4434b8f3085c7198c3ad8a8b1e3a1a7474942738a8600ac4c5845d23ed049e015898b083a00bc09341e7914a0ca49a0845e834705a4892802b131629ec1e9818b04e6094c1f291f1277a46bc5d8807d248e0b8c22583bf03ce18dc7ca93af04fe068c17c83b8877f0f947838f990d5a3e5455d42e382d209cc8d793bd07a647c41f28253224a00ac4c58a7b0316140410a86ad0772079c1df82e283cf161c2c581e684e705a4015898b04e614042aa854323ee15e41f7c6ab08b90f664738669119d09ce0b4802b131629ec0598272859f190495c427388b607fe63280a8834744ac1e983fd0346499c88c416987a600ac4c5818b02d214042aa8a09034e04e40ff825304e6011497c84d709a614a4823861d0b06170c93483f684e707fc0b4802b131615542a185010af2282409c91f70d5e18fc10282cf053e012c30e41ff8056262c0b48a0907a6069c2a185550a0215e41ec91f70c8e35a40ff804507ed07fe1e98169034e00ac4c585550a8614042bc83d9141247dc3238d6908c6085432286130272002c7a3818b24420fbc2f783851d1609cc12b85b1049214c40ff8ce888c7184c280919d08c64fc41bc80b318ce12ac34c840d0f523542206c40d18d112ae0598cbb18dd118e05986130efa17bc1bc8a131b5212ac23185df0f4912ae3b587be88c7026c2ef87b287b305a42a1802b1316155428091f885e70ef4334893d113e4cb451c428d8c2641544418c6e82d300bc1e981a7024f184c4ad938e805700ac063d1fb026500ae015896080b7094c302402b80560c8c02d8133135a049c06388a8824f461c07283cd23e20c8c80793b9132623dc4c382f3125100ae23184a50d0a0f64093813300b612943fc802b0a06069c4b888a907360e7c33d89e1143627e2015c9711152261c01581690519049e1ec8463024d0f6623183d7094a0f62231c97f02664674454835f0aa2118c7e187f912520b04411446386be184c3fc89870cd2359c1bc88f7080f01545ca42cf83160f4c7a3807d059d0fce32e861b0d010f663428000824f0ef42a88126851b0a348de8346878b00bc47843bf8016406494442f38cd21384179439783ee4b2202dc05b026647ec4b0430d8ee206fc0f6c39b205d06de2a185570f1a44ec1fe405b928e016c09981b703da0f641de919d094a1a142ab892912e219ec12882d50a9e44fc1728613130e118c334853b16922d2c39b41ed8a8646741e98fc307fa0b9430984a50d0a25c44c3835f0cf613843348f2502f63a6a0dbc13300b646742528685135a13620c4c2b912f904ce017899080b7016c4a340c5805e250202dc05b0ff20ef41af88a9056a0f641f98718815300bc3f94095a2024d4202dc02f0a9e02cc4bf83cd0646016c4c888a9130e32ec35581890a76118c51084070d7206dc4b8405b864602cc2a788a9128e264c4c38cbb016a06244b4805a812300bc4bd405b88c614ec8d58a1d0a2501461cd81be805f01444ce80c50a6e07b42a4802f2292016a017c3bf0152267404a91e9018a094c017809107da04cc38281ec82670f3c5af813306e644a48598d048123024429c83bf133a07b42a480c5012a47a418687af12022272186c3bf133a03140548c7f012214e41df80a9133a02548f4855b018a07b412983cf05ca479418687390e560e5a1dfc3bf12c1016e02887f92426016a1dfc4f7077e12ac04881ed13de1d9437783c500a2016c3fc44ab81224ddc41641b1883e39f2048c86d00a3014441681b1012a024401588a8836312ac29b81b088a7094c1f48fe90c320b3a1cbc6f712c90b3e12983e91fd23e8c10182cf23b209fa0d8c18903da299c04b8f45072e06c43b1874b0a921cd4257845289570efc3fc430d812a1f743d7821f138a1f8a0f6c091018a4c7a04ac94700a226ec0f68095061a14dc1df87fd0f2e152c26f430d8a6e0efc4dd81ed01224c7c2a485630eca1bbc3fc886d078a016a04ac095095620b204ac9bb03da0efc04a853713160c341df8095131626ec0f6897f130e20b49de8532881b025c20644ab9f86024223ec0db022d025604a802f0121112e129854688930e2420544298b8e0cfa206c09b0fa50fd615c82c5059622aa0cdd05722ce069203ac3c500ea180c0cd43d78cf625920ddc42522ba01140dd43d5884a0f1e02280ca877f03144ce430d877a0f641fa41b5870a0612062c091077e14e406287490a960c349b291e909e61d8c3b28f510dde22a44b08971230a0f7c0358acd03690c3606283bf0a7202442a584f3078e1dbc3a187650dde08544bf853917c24f440358971061a25821e3c76f0e8602443a4897f258e22a2062c3c7012203141ea83be878f0efc1e383d58a72) (ReplayFast.packedGroup 6 0x107c1df85751de90a4e314813f064e144c15b8617230602d472a89c1052610948c180b51c7610d45df43dd87ba4dc45dc43dd9d4a10ec21a8e2087af4bbc1eb8e35087e38da1ebc435086e3942193c13f0c520a4c4e0919d027e144c8c186290c2e02d42ec8425064e140c34283c31e5a3bcc7f88ecb0862304a1e1c3d712f10a4e2808292864f04fc8ce89c1084a1a144bc83d713f10a4e91391831382488409a895d0ff6027c9f1846d001e249c0c18027070a0924370814309ad09464e085570a862a0c07f8dbb132d061e3188e6a827f0f9c2a68f4d12c214dc4b8813f0786144c12882ad230618a405a8a8f012614141ee82d510da25a40c38acb052504fe494853707ce153454780a324ca155c0c683cb276a100c09f832709de150410a83b904ae2242277c3e70a9a3d34968813f276a06341e59265151e028c2018327228e027c22186130a6e1a148c18629016a144c2ab82150a1222442b984ef0a9e3c2c3478efa89df18a44b48f0c827f4ed41f38f4d151e027c051850524ca04fc9b3851d03a60454277451d842a147229bc51307ce15342ab8f5d06ea102c2a792270376460c31480b50a6e262a2a7c62912d115368c185130c2e18a405a85ed0bb2369a224c83d0891152e26592d30a61152601280d28a8f3f8c8324539819200b48b18243081615d40a94537883e0efc2ba882d09d63b8228ec541151e027c0518557031a489c23285310886124c2c685890d061d7a289d183128d0c2e16b830b2399136609780f923e5118e407820c81772e4461780bb18d5059641c8b7902ca32fa225c92906df180c4c940ed80ee021c07689dd25b20dbc3fa86ab01510dbe1d0918a82470484091889281db1884043c0870a26063c1d0818d1026029400d91d5004249ec20e882c810f144c1d9818f0742062c0c683e5010e204c052918b0036100c0108025019220b420e814d145649ec1b7832f0a2203b414e851d0a56126c27e84d8883b288c4d181591461021e1d083e5080631fc03b85ff0a26063c0c5841d1f52000c021808703c204444d589dd0f361ec43c887b501d627ec557441d832206341b780af031a063c289927b0742062c02180871346107429989dd0fea01da20ec41d14920874522441d831a118c22586bd083914464d5851100061c82289c51307020ddc1d983e50a6e0a7484880431f62492c2e3801b004a1b4229bc3e50742102429b85130702136626c863f14ad13662f684d914b914de289838106ee0e8429985ed13c614dc38d8a1111e914de1d983e5053a144c1c083a10a6617b41bb818f03220f940218fb1001e006c204802513b615d430645338d56462a092c01b0e420ecc1d080770bfe09fc092451387ca0e84201451193564adc508430987620c0c1844505935a04ca27bcd651722059466644f38b42169c327406d80da1b3484c44f19b122e642188d7a89df474400782811fc600b2272cc09043a383a271c9ad07b500be0178a3e89c300bc38f44df805e1d4a26cc02f11dd12d601787fe896300bc49144af805e23f2255c02f12a1118e017880a88bf00bc4664453805e22d2225c02f10ed107601788d485b300bc46e423b805e263a103d2030206140c70a817e82873e747d04141a6423d6a044c08925c205040a1814125c24bac04482811fc24b8498886c50fb1050e2e092b50bc9050697081410c6e18e46cb4141a6224b84044828102821b147f087d8828318f47f0934481134c4402e808903160f4c0a0844b03aa114a0a0c089247e020c988805d0282050c57e414183ee0fa411d80890dfa020c0a0898b05b220b410389d112c225fc37a88a8840f00bc20e414187d207dc044923f262201740a0823b07a6020c16c92e125aa199c91386af040e117c9758b0e88bf00bc044923f262201740a083d304a6062c04183031fe6011466c904709b6155420e4207805e02241e9866707d207dc91f931100ba050411d808305b220b4129818b25c236fc9d7827f0772090c16e8207022e45ec20ec98d015109de5cc90e11b450226970808904ee07dc124937d1b92022413b81f70492178c970808904ee4c440fb841d20620094124863b0c7a1b145fc441da5c2022413b931103ee032404082490c761b1420c8bf881134c4402e92e104a60fa420e844b04fe075401186190112382c409444b8bfe181c03b8452883b4b8498881f704a60fa420e80a51a3a474416e83b91f2e42b49d7441d94664b5c81886ff03a642b42ce8248881b094c9738f8687b7150c7b3805e877f107c76a435f8c3243dc15043298aae3a1458189a085f31edc1aa87de85670acc15787e680e701c4039883484ab4c0c2f641d183a20f3c7bd825521f10bce1cd9104815b02b463242d983461b0416c920485cf150c58b4273a2ba1094986817e8367204c06540f1931600bc4c882730c5225840d9919d0aae21b4357918101e106ce139896106be0ef40d9886c851b2c749ea80008367061c31488a90d5e0f6c2a8877f14ee14fc35181b30e7a12c435c4273931600bc4c8896104e621b2078c97101e2261a139c99308ae0a0c4c385031ac507b62b3909305cd049e01581ed1315017e0d1802b1316049c2a1805f03db48840f6921e80bf00ac4c58127083a14042aa85430af2017c8fb81a304e6191c31f902f21a602cc1cd839f053a41bc1fb4095972a)) (q (ReplayFast.packedGroup 6 0x204c01285ed275508ce6d78f0d0c5a39320e3c233038e029406541c784660f940e186ab00ea071c40b80d30aea0dbc2f6888507ed071e11983e500ea08dc8c18fc503861aac30781c7004e034c2ba856d06de46b4342800104ef29a449041c7a48a150411980cb0142006c0e1881301b6034c2ba856d042a14c4221858d0b0a19bc0e3423781f2041c0d9423383861aac1f2918300ea00841178a1f011e0034050922d2512491408883810a06060c7cb8f99046619bc327422f87ca02949ad829b152e0f348a881a723cd070e03a83e51f6a46bc2058409073e070c1c0822f046e03e40838813280a4a2211bc3e5081610240e1822f02f646ec1c085ed107a0e7c7da86bf261a0dbc638422f88160f9420481c3073e0e0403a822f252205e405291bb06de17b463891bb230608dc8bd8231102e1062117c40b07ca10240e1839f070201d411784570bda05fc280850308a231c411bc817082908be20583e5038615f428180d322820344280838108a246bc7da8075045e41142e38c70845f11441f2883d152608dc4749379119d070e1f28409073e01d422491bf04ee0dbc8d7822f07460e842058fb52306070c0a7906b0296003404780cb18e2090441586051d81070e8d783e504ee115c307882d00ea11240e18409073e0e74205815d0ade15a415f824106c60a7414d8813270a470447d8508857f070c15f436f9fa2109a15fc15d234e147415f855c86c708bc03a83e50892070c204839f107a102c8d782410a720a6a15fc63119a109de11783e5081201d422491bf235e3ed413b8fd909e109de06980d10142023c011824920de4eaa117c22f00ea0f940e18409073e0e748c18419082e45ec0a791c110260a8436f8f96845f01d41f28449038610241d183a1081646bc8c1800520d6009406980cb08ae469c416860f02ba15bc2b4827722f611fc2288531270a20ac120822e84ef01d41f28449004a034c0e1918320d620b48d784570c1e469c065883d14fa3fc4124871b20de08be2b1860d086e08b667881591989071e4428498838701d41f284491f6a20f408a917b0a8210241d183a1073e102c0e181990af2114489b81c7014220ac12087d8838f0a8486d80ca838701d41f28fb5107a04548bd9183029e070c13b882c838715a46cb4199822a120c8bf41218b0e2c3203ac13302423cfc0e1813302423cfc86a8075234e08bc7a58667124a23cc0e383631a4105be3348984824304cc09083e5066205bc1e58d071f46405c7b28f97010e06620b7c929045e3d2c099837500ea469c33388f7038e264c3558d3280eb05bc03a90d510da1134494407582de048419883750c5208bc1f2886d11ee14fc03a89290796405c04386b883870f940fb8375258247541cf91dd1f2e41ec126416f82de1bf40e18133079a3d2c984900f045e183c49488f706de1e9a0b7c3e5057e3ed2090c1330d66264c090900f10d904868c188a91e9608b41ba83770d6623dc35e86c112c2264c8d383e51a0e14cc3558667077646a426e834501d6048448f81c700ae2dfa090c121261605bc49483950dd2071c97a46c1845a0ddc41646bd8326469c8338613022a20b435e895f12ae1aac93646bd81d6333c3348cd30d56261235cc6b91f463e4c24446b984a6047419546b3845a0ddc416822d06ea176431485ed0d66157411683750c5217b46c646b389f6366211bc23722c62be2352c08701a1199e82b80d28cbb2144836422d881608b415fc1330d56264a116cf4b045a28ec86a822f125223dc0e382bf0df108be7a58960845b102c7a583e9204e0e7419d8299079607dc397865d045a1aac33386a51f2608ba352d027079608b4355844a8d474dac479466787d20cec0fb88f6845b0fa4813839d067607dc11683c4845f1a8c1178dcb046a377a117c22f044e396a116cf4b07d2409c1ce833b05320f2c0fb86670cba1cbc258822c8ccf409c1e58f4b07d20e7419d829903ee1cbc31d86668d47386c746822b1ba5199e82d83c48cbb18dc307434387d20d0a327c61d15b518862dd90ba8c3b30840148f548c1b30443158c148c170ae416689348c0f150c68b90428c0b15bc25f4567a19a15e22b2ce711cea10c45e3435989fa1d7c19a91ac83b70f3c43981db06b209f22b1cd19181a0564675456192d2251a2aec5751b59156e6ce8b9302c233ea2a8c517221d153e1b593828a0f0f3c283454d86b60d2440c44a7894e39ea28eccf90a3a2e4229bc845083914760ac8ccc89df33dc0ac8cca89db0004270c17111d9135e25e9324895b05ac67a415d910e05740ac816719e905765c6815d16f10efe6dd8770864f0ecc413426fa23247da0f2c58303c907b6232814b20d63f14095849b0b0a10620d8c23b03621fdc43591b9114e1bb488141b18fee0fc4357836b09da08ec0ab84a507e206c40f6896f0cf63ca474f838710d62a5c28441ed894a21ac0f693988363129434283eb157e3fd419981b083db09bc28441bb88ca11b408b40c581220adc06240a783da18a405381bb095a02d20ddc62903da06ec25684e0837707b431486b31b69029e0f6862907ce29ec0dd845901a6034405384e1016a3b545f98431086e3acc8998f0085273bbc3188ee883db0a4c280919d0c520c9c28989c1230602d421286170a020efc4b6856703da1dec4ac874323f621a41e0912e877f) (ReplayFast.packedGroup 6 0x16543098cce80df21b403789288acf150c01591a5131515360298b4e844308848bc905a8a8f0bcc7dd45398af218fc2bb4519a23246920facda31af610e46d6403d8be200f2038c071012e030c36b86d91ea21bbc0fa8fca8a27150455a42778a3209da288ce271c6e10b4728450f9c4a10cc71042b38a1e14443dc82b30f9d144629c82b91179143e46f85390fed113649a87e50562236a1dac65d20190ca67e8844c864f0ed4193426f8a0209ba086c10d065107461bf81d086b315541ac44e3a282151a1f8c2110a210c2e0ab867484a30dcc18540f581ea0942078c3f101e10ace15882b2807700ec31044df8172138a265c0b907b512be265865a86130e8c184413f827e04ca229c51302650c9603a832486cf02043ba435d86ce0d461ae8351118d0d6e1ad854d10110d969ae81e6863f0f747f883d6855f137c25782af08a50bbe89c93aa85931d8423293e684eb0b2416182b71155029607583df023e029428782ee814b0d9405282750d1e0c7a146c28d273d158e12983cb07ca0ee22aec84d10bd14fe29f87f68133025c04c887086d715542b3413d86d604f229cc2c70a71153e33a838d0ac914fe30b87d48a730b2c15889368a6b204c14f4523830a054c41644f789a23e841fb44aba63212aa06dc0db01be0592255c5e508460fda0b2c17f02c91286313844300ca032a24ed1d10b49033e03280ce891f058421d8d0e88bf0de42f6444da17a42d414d44498fae1fc2206c3c3058224821b6c61b0bc21752133cdc504ce30dc1328c5084cf098c1338dda86d310341b6836906ae206a206c54f0f150eee31e87d8875b460c099439980ca474a1cbc4a118aa1b5211ec4fd0aaa3e5411e439587be475a1c4cc5f0c0e33b21b1c46521610d866ad86311b590d5684d838317090cd61f888011b9a03c2196c3351e660cb479e4335866a1a3434c8f28866b3cd43478f1e865b1a4c79342f99c4a111c72942d9905e1e6215fc4250012002c576416582ba20b20adc83902b60592153c2f90f710a561aa894884ef14842bc426d84da0d9c1b084aa84db0b641ae845e84b744e4643423d8ebe4ecc8674169a37247ec0b44237888617e44fb422f88324e0420b41ff81a207fa0f6c3e9072d078e168835e838f0f2c95d90f10b3a07b20b7c16f12bd065e7ec84d281e714040bf40e185e60a6a06ec067077102963938f7281430194241408783861aac1f283cb04a64354050808704fa08f4206829c810f08541f2807503861aac1e580a1248a43541c091b9034e045404381970b0e17fc03b882d04a60ee40f188a301ba17fc03b81c302ba15ac2b89240810f43540508381105a02048dc81a7248a045412983cb0386460c03a83e504fe4ebc11e829d05364e1404380a510260ee47e380e101e5065e41691830bfe182403b86a90be617d484193fb03c603ce99d815c8143070c10a80f323d20f9403a82530d56205c86a83cb034e460c0e38087014a4bfc1dc81e30142065c0bf80dd066a4e840aa41979faa0c648a9827c81430284129856b0ae214c49c281970885071e8dc825325124a44068930d0aea05fa079c3e500ea094c0e186ab102e43548dc81a707123dd41538fa50226204c3dd9291105a42b420e80f2834f070c03a83e5034e435410a81c70a0615d411783891eea0a9c29a422f838e13f40e1856b0aea08540d390d504a60f2c2a0807507ca491456780d11a3a028450d83b925862c4c29893ab048220aa0e3c1a721aa094c1e5854103861aac8c18075038e15542328b130936126418288510946456414793b307023f120e3c541038608540d3825307961aac1f2918300ea071c12d814f046e49141968d1d07724b0c1178b131f3e126211bc1c3034e094c1e586ab046d096e0d382530796070c35583e51f1e08de2f6822f96260fda0f6c9df278d071e50d89d88367209481d41a783da069c8338075230606cc0a781c704b60eb40e180d101a60a54228822f2756123c01291c1102508be833814f0d5616d44148cf3046e36446a6862d1b1d07b60d981a720ce0f940e3839f0806096c0e186ab00ea114454d85ed20ce114454d82430b6a20a46938685000213ec13689208367069c83381c7073e070c355850323e211442f68a9a834f071c12c825b076a0ecc1cf85410386460c03a85750ada110c298846908ca07b40d381b30462041c0bf41b3811e06ca0f6c541038e0ecc0e1856d076a096c12c84430a62119422880750d5615d48c1882d029e07b42f683b50766057424a83f683db15040e383b3038615b41da825b04b2110c298846500ea460c0a7882d08a21a1423486ab0c1e15d4922832d143e003c000815d0732008413b41c78a82070c1f2918300ea071c11785750ada085415f882d06c649140ae8541029e3d540f6885109464eca1b1c82d02ba053c94880a503d90afe0e182150ada15d48c1807507ca47a415f817f030a4a442008087014a0ee41b780dd06b2055215fc381030908be0e3854103860f94352822f23d2140c54c8551093a126c29185ab0cb20ee42008184845f071c8c3822f001a001c56c422fa0ce01d40e386a507ca070c3558541045e491415f840101a2286c40980d3004a08549d58f9f0772197c25042bfa306053c416860f09ee20e41b2870c846f048c4c4422f81a6419c03a83e503861aac11792891436))) (q (q (ReplayFast.packedGroup 6 0x15d479f85011316414c1288001046a18940b890d505960af433d890e846b02e401590ff07c60e741e5833b217a08d2128c09104363cfc28080b90056262c34290ff1e960f2c9b985de846b02e49938c6524f24eaa10dc50101220ddc4c58d3f09f100ae015898a84174b3c1e583a7257107b61c0820b05bd02b675b8ed908622fda048c0ad043604cc26585010a06024405c81ed046a15d4321863d25f60fd41e290bf0c260ad402cc24100b108d605c8c6509964c9c09a917680b3090c02c41ed815a04cc280898b0a060244077817903da11441fa41fd9b1a10f46b741ed8fb207b4060914109e907b63ec8b8916f212cc000901b082902b609985010a0602441bc80ad01df093412790bd22721f62056c1330122086c056813501de02e40f6857501664b6a0f6c0b9259503be2f1837903ee0914077808903d103be05c802304b502b62f08379017214042658135015a07f40f68a5b03ee05dc83f824501de4624497863d103d07f605c808d0166305a0e8c0b9264e49dc63240ad8bc617849c680b90c6a0e4c0e882a303fa190c056421b812208d41bf821b04a224fc3e34235812204cc28184cb0a02262c11a860d04a30de40fb923d04aa170c2e08b96846b0944166823484a3257c2ae8283127625ca11ac2b90c1624ac14182c4843704cc280860c8417093c85e82ee83bb009481840918172082c048850105ae086c1288b95046a2e1416087c10d221a6c0008b8f03ba43a2160c9a5134616fc39c88e3058222e211ac5010469094616b80910a0208d416b80b901221404265820b026a0c242ba932718ca4a2c82583cf0b7e09440594309817e030409a80b918e630d457e805d02fa11e40598a2d0b7d086e048850105ae015410d8b85046b0dcc2df421b846a086c1138b8f1702449c5bf42d78122132c280850304161374206840711a210344c588e915a22102105c091017214044c5850304161f042df861305ae0dcc935932120da41fc2158001083e357434a8d8084b74c0460b420b8a06184c26585010a0604d418493210b7e0dcc83f83cf05ae096c83680b9084602cc9d58c1725f615bc2b48a3325ae4a9c105800f067e0cec03083ab20090c262808503264211340bc817706120e4c2df444d8a0216fc1c98c3b223510361ec82c720a90fce20f8d7c856b1a143c3800083db07b435083f31431062605c844d056a0b1c45f41358266155c26f840d031a02e4328865d0cb20dfc0c4921f026a48841d5817f250a4b9415881188313197432c81330312465c32d465d8ca204cc8ce8557081a14048c683e707e9196632881890266467426f840d0172196435587c1070a0fd41e7921f026a48841d38b9b250a4ab232cc1330312467426f840d0172404c28b87fb13160fd4363808d0cb1194609981891e7e194432dd19d081a0fd232cc4e9073119462808faa87eb1a144038001056a0f0a1cccb8d018230aa158c54108ca46b41cc853083131034158939503110b1642f82b9109506260c48938856702e49d482b28563103432893a7128a0b1448142ab87ea0aac47f82bd11850aae15582b1116d194620693b50ca2231416589448ca30ac415c88f48c4b201c00082b102e118860b782cd20a918364c5868500020f0c16686078cf625ba302c605058e0b2c15e89148c0b181416282cd115d181650188de8bbf17b42ef8605058a257c41f8283083e13a447285031afd18162f688b70bb218122efc5df0c0b107c6c045bf93161a1400083c3058e05c2206c13307da487c8ce874c878b1a1420680008123024416383c48b73107c5c444f5984e10dc6164291859621d20f9c1f3059a0b1c47241f392e60b2c46d403f976e10ec71140139a3e004c148821104821814303803f086a10ec71f84f51bd638842cf85bd226626cc7208c3d1c76191c7ad85890c1238e41338597207a17c413c87010cf21aea01fc60517462ed45e1842d0d1e2ecc5e28bc10b4244cc4d986471eb62d445df8589007e18245de403f8b7e00fc2cb903d0be21c0431185b90cf207ca303c6051a3e170c3b6860717462ed45de803f0b7e10b42cb8bb3226626cc5a88bbf207a17c438086230b7207cc32883150d05181e2e184350876388482f86471c8118165db84351c650a4614884351c661c8c72044f59c7a1a3c71f401380264234148843b1c461c8c7184291976e1c8c5e240138b8a347c108824100262e8c1488bb3003e166c5db86e116c613d42f285850b3a167c5de8bc10c0a408c5df46058b7600ec2f8870f0e26199438344f58c8e2f12148cbb7215644cc37089b30c862d445b18bbf177a40f4312803a80270904108843b0c0a004c6f48ded0c8e42aa009c2110482181421d84fb0026388c2e286471eb638b43478e2f0bca167471485870dc2090427a84fb0c0e20b4640821106fe0de47ca8e2b053e16ec01d82910be21c4c332892c8c0f171432385e50b0e3d6c416838106f21a1c61086b68027171485585a115ca191c32090951a3e30fc00983131909181621d84fb1a3e38c47278df1215644cc37089b30c863114646801380261b2c3648fdf0c4640f401d8e648bf33fbc29145f380ba3fcc95480b08bab02cc058804124c912a601880d082af1a140ab898b03660002253c9ff094e39dc2598e88894f12a425345b5a766109a2d2cb851ac2058467745958efa) (ReplayFast.packedGroup 6 0x71e287842f087238d20c4c39b214105c647b82c712fd03862799094817b02f41c580e0826b1b8431e829e81c302f44168053170a02f41b440c186b60304469834b119103061a48294817b05c49938135012204cc04a84cb02e2094411e81c701c218f43218647018207cc05e818904362f542238bfc84372e1c2168bea83133ec4370829f03122d920f9c0c105223ec4370829f04362d32060c0c1017e07cc21d82350dc2306a0f9c0c1183e312437081f281c3094407080c104b60acc155425b887610fc62540e184a202e4142839901c202cc10d825a81c33ec405c80e10d8a01140578063051a0a74322848905e60a0a146cc0d08722f72070c0e105190ac65ed8439180d0a1615882ab10fe2f520e3c135012204cc04a84cb02e2094411e8285038d0ac6158823505690ac6219842d05610ad65f18bd0850b181404892b50bd217141cc8285046b030421d8435188d07ce2188c4e838f02e411a8251038e406498081f307310ace060843d18910aae62b80c117f507ce30282b304a607cc15582b1087611dc23a8b75181204641838f7885632f5c0608c4a855710fc151c439170d071e92181c704b72d9421c8b6a84a302e412d866b04a20a0a12dcfe101720a0412d90a6851b02e43e086050cd60a7c128807313d508f61518171012208f414680bf24860a3421a80c118390386573825301c10a369218291017a2d9c2168b64847b0a8c09980950996024409a8fb1047a086c155846526ba1dac14642ab8266025404882a3047a04d410d8fb10a82132c24d8499060e1d74146423d9f620e3c228829f0aaa30849d9865504790a8e099854102e2277409a80b905463ec43628045016610940578fd30aaa1194031853107560a72151c171026602542658091026a02e414682c700aa218c148cb5316aa10b45ac428d91c2210c99683c123ae21f2141c0b90cd60a0c41d88d326460e52141d32d07f636f48eb4251857a01540388848848f17b43ec4171826602542658135017245dc0b841d1980630342198bea831310440c4417183a204cc04a84cb012204d405c8a3302e108d612382cd058e08d2123c097052222620b8c21b071e02fc0b84235812e21e20b8c0b9011a05c41428b8c84370264163888283a304cc04a84cb012202e45ae8a3303a2086c21d8435087e32647ec8c9e8437327421e8431195a3f6465041d1a26642542c1842703a232b421b8ca083a310d421f8ca2838f10ec21f85ed193d05c61298b1314660e6c944414382861a5c3478c94828732f434e8c96812b04cc04a8171012207441c08143038e00020a1d19702860e0434291b30f0209320e8c13302e20e0404881d100021a147ce92830caa128c824854108ca49c42e1810909363f8412341d1826605c48cb8095012202e433b821b03a20e048d98555232e08d4990824f0b5a19b4235842709a108d622e90668437262c40382b90c0d07468cb91b302823f643af4171812a02440b8800103a2086c11a8129253a071a11ac13501720df43098282843702540e882ab02663f0c2a083cb02e2024405c82510aaa0a3c232812f046a100c1d383a90756086c2984235812a02e4099817103a2094409a80b308ca0a3c2a0809102ea305c1468a4309350746099817100020254048813501723cfc355837d0166319c0e8917b0c4a262a0e8c6130d1e4f6a0b8c095026604d405c90c502e23cfc355837d01661a147ce917b21d2412424483d927b505c604a90c50266024405c82ab1f3a41cc926823502e23ecc15185ef06fa0ffc0e88db8854704d405c8f8b0507074405993da82e31a142aa854108ca05c485893ae846b20dc50889e3118505c6342846522f63f0c2a085550a6205c41d283a707fe136410dc3cb2162441c13f806114661b4a0b8c6851f3a3e2c824864e812b04cc04a8f3f012205c42f781c7028600020e3cf851ace1a5c6cf41718266025479f83e51f16024442884a31f3e04a600089e50d2e1a546cc40f99eaa34d431940ef9f2e106a076d01902310256077813307ca3e2c048838102520f2c1298d07038e09442aa8f0701f2184c076817f002a12241ec809481db0f2c12983e51e0e0e040ba930d09aa4a248f188b301da158a07cc1290796094c09983e51f160e0468382511e0e03bc04880b902e205d414180f882e3094c0bf90eb252244240ee827c82530e0409983e51f16024405c823502fe086c094828d10a2450c0b8917b07de419a0b8cf8b10a2128c000838113160ed40b8428d8a823d5431982510a3e1aac2bc421b846a0f947c586130436024409a80b9172a4f6c060918f1fe630c211ac0ef07ca3e2c05c8175050603e43098b9527b6030495f8c3081f305d41c0813307ca3e2c04880f9020e08d41288555051e3e74459904914d60ac49ed4283870204cc1f280910cc6086c11a82510aaa0a3c61091ad1f3a173c84a8313182d09464c586850002181c1658170846b0f94355853322f60e7c4c5868506520a3210dc38102663e2c1ec82cb02de1aac02a8b9881df04cc1f28f8b01720c8c1e6918722c2403c07f81a30c2647c407781d187b20b2c0b740ef81721a249ed409182660244281850104363cfc11a81d102423e8407741d1846a024410d840b0aea02e4280802b026a000412891d507c64d941ce833b03ee0742128c50107c108d6048821b0816)) (q (ReplayFast.packedGroup 6 0x31920cac15d009e10ec7018ef903961c04311899f1df61b1465289fd15720c542de8f951df905760278ead1d622f4c6fb81cb0e021c243118341133e3acc3628c9b1572455c2de8eb71fea123a027c04f1d5a2f4c21a8ea0809f013c21d84311da1013e5ef842d17d900be0bd802f0b46349c10880130b4200e42ce811503961c04311804f105904561608eb0809f004c12085a10bc6084408a85e30b42004c1208211009e06244cf8157207e0a240f881ef0b7a0c540ae80ac831337dc2188e0082bb161c4cf8f9502af0ea4759411597a62f7c5d480c5155600f6144903e805f00bc10a8a570b0a160c0ab402f82f6122c28685711b2d004e6a6802f0b46004c6a7402f8bc628d42f1811502ba40fc370803d005e39aa0aec6e104823ddc14f41158b4204542ba8250822b16842f186ad04a100f65709097048216742cf85e30b22391c7258d0320c239347bb8ded032a00f472440e98d5e396205fc01305f2310201fc0a50482168c2ce85e30422117469380bf04c24ebc63f80e90e02188c08a803f02ba3ddc062415d8b0a160c9ae84270aaa002422184bd0aed00fe2d085850b0600fc7218bb7086238cc0abd35d084e27d425e41158bc6029405f92b508ba160c2a185411466109c0a285e3014a11742cf85a10b064ad45198427069608442d18d2704c203a4380862304821674062903f03aa0f3c0c4877d1f5a1882062c0c517be2ea48868bf2818b10c41d4899f1c0102fe2d1845d1a4e10442d0859d0b3e160c05f844708ba10443fa80c50466023408a8265028b2edc2188e32822b1fd422e891b1842262c015841f105a014c5ef40c58626109c94f9002817f391c5f882c126ba0c4c2138c21194e4a7c05f80ab0f89029620885a10b3a167c2c183fb014a0dc4062811502ae05740a282c682bb16742f18583079e075481f8f0f06a60b1a0abc0a506f60f820a2c6030b06161c48d940318420ca434384230cf602b208ac0c5014a0dec2f18115088a111c35785e30b3a168c1bd837104820d147cb844b13ae4ad41e7808303aa03243a28e85080e213a08ac0c5014a178c1bd82150d5e167453085a10b0a160c1848c1126ba109c21d80091e42110c4f640c58bc602941bd82150b3a0fec2d186b708b23c2459a8e4f096203144eb8810814b04cc2d180a51a4e055c1fd84110b4216742cf855518420514160834b088e180c119895702ba008448d8083022a0464280817524dd05761da82eb08622dca0a2c0a50b061152052c1570b3a178c2c2858302ba1b840528a61028a1164213912d0012110c22684750aea0eda23ac2150aaa29844f691ee889b155483084c7081a4e5ca02440d8ae6361a0a2c59d0bc64ebc95a808308b2167453085a10b3e16142c18c21084e44b42d7930d13da14740bf882c814b0574370815707f610442d0859d0b3e160c30183951842255c48d8427225a46e40a2930d10ca228405280f3105905761fd815702ba180c223844508220d142d185a10b3a167c1ca8c2112ae246c4eb91b9256a020403d8865215e2284052882d07020de4203c97f265a3df2052c0a50aa6259c044893c872b178c22c415d8b4216742f1815d08b10b1e22a82c082af0fec12085a30b4216742cf85e30b06161c2c8821102ae1abc34082c70c0618041ca8d1f1cda39bc6f880e90ca616f42c0439592fe178c357862d056e251c1ca898b0c0619ec494808912e10e562eb8f7707290b1e9ae830882bb05742ba830885833b4c2188bf084672d5c2188c4c834f2e2c2188d7c82bb0b045f2842d17f9055e1fd85e3027e0e041ba882d029e055c28584fb096a1164689415787020fec09f8375029e20b412085a30b4216742cf85e304224d740ab8087034e1424163815c82af161c2c186870b0a164430f815704660d2a0abc5610ab615d40ab8d1a8467349c11986531b1e180c30080e90e021aec2de85b71c0d0fee2f1899287eb168c12243e18bc61aba1e6d3ab0aea0fda1e2c885092a0f062c18d450012109a1dbcd9b172210fc21d84351b4a35d41db8d82876b338c1758ed6875310c476a439d8a8615621cacf2f1e7604847d0439387ee429c187434b9dae2fd42188eb4869310f45f8433b9d7e3aa421a8bda8653180c48f430f861e0ca4219843717f90ca65f2843f1dbd00562aa8fb1002a4e72187cc051e2e10d4773430998223bc42188ec8858f183c22582c6860f500c4b742ef85ae2ff45ec843918090b5e16b8ebd087e3b0a16bc43d08763c5a163c6bf0589037606e8530858b0b145f28bfd085a2f62162c2c11d7a10d475342c1887610c476f42bd8a461afc0f342b984b63b0a15ac5970b363ac201ccd270072007c5e942b38d0a000480684e08557181c4c441fd83fa2e2a151cb8d08662e2212acb8f05462e320cbc1330a82065c20a9141061e160c065831304cd065e099828d02660a4441685410506145428b82ab02a6095406b92a3032d0aae099837104ce17b42e2845708a909560998291105a150414185150a2e054c951811300423f64069939d09a2115c33f833704a90a568a080d2852304cc280813b06e6060a146c1f50ae6079a133c5150a2e099a142c431179d0a0e2a1813284cf40d426841d98bc6076212dc439085a3b9a128ce311c8210c45e2423d866e0b8a0b9c25307d21ce40b94235833a10d413341f38a22) (ReplayFast.packedGroup 6 0x30c36b8f511ffe251a0cdc1a3033606e41f18171012e341c52c419b807a20b4035805307be047c0d786fb0dd6066a0dcc097007a20b4035805300e301c442d4097834600f4416806b00a606b40b8900f0166025c5ae409b81361f32035c1710ff100f60d1803d02e21aac2b38a59007a01ac0d18f3f232e0ddc1be81710d5606b468383cb235e072c1d38b13016609f410481b90ed61efc04a82f516c610f464041b98346465c79f83770d5646bc1be803d00d60f2c68383a704fa08241798639035a05c405981cb03620aec3a287b2807b068c79f919706fa05c4355803d0372072c15d87be8397190c10541b983461aac0b88567011a2d6c0d18f3f232e05c43558567011a0df44f58225184a00f410d8c22807b068c79f837702e21aac2b38095007a468c0d8c6ab035a46bc971403d83463cfc1bb809502e21aac2b381ad0362341c1e591af074e2c4c0598c81007a2d8c60c843d14663f6464441b183463cfc1bb809502e21aac2b3808d1889068e0b8845a8337047c27d9306832b16b4824417188ae04ca093d06f024d00760e88c031fe200720b4ce951ce610bc73e415780ae2dfc5c7822b17050516720842f1c61049e7f083f6821b39f41428e7281eb47ec0d140c184262f2204fce251af238d2041d037002641ea03fc1450aea055a03ccec718ea3032028c505010604cc0b485570a86049c07a878d07fa01fc03c828700a1020e0998083105a0b9c07d810b013e0e742208dbb077e262c06884eb075a115c05a804708a631ec2ba8744813f020c17380fb1be60f448af882d0a0a030404f89d114c601f40868771012647b40b88d471706057c1c44171817a05c45c28d37032708743df410d93a214144cd8047021a02f40b88c611a6e0a2c3d9821d170905c63db82a6821b14141b48d46813f030404182e7021637cc1e8915f0a8620b4282818b013e07bc0458b331a8e292c5c1806102d64a92060c0831be60652054c2bf0b16108a041c82d02e2020a051c35d0181020e041882d0a0a0e340f88d46813f1f0434489e08107020c12380a88107027c2828083075a01fc82b810d14de0e0c11081930146238a0c9c07f14de0eb411080790476150c2ab839b215e2244221878509d9028e1d6809f010609d403f810d14de415c2828383044201e42a1882d07fa064c3b880a301922894819916906160f646b341938a860ff44d08193037248bc068898b08ae06c2086c3ad033502a604f882d0152020c1d6810d03370abc0e5410d8106415c03f83ad0a0a29bc1c18b8504420d4406040a9905a1414054810d07a643b41aa87b7018104360548543013e141482b929f268e1f040f78b7f13c20fb402d8c7725e20044144836f0fb2088c3148b8b02ba190c14e8b911fde00d41138b84813f027c0e68f470a86066c119810d048e2d3c5bf82630f95091e41680570f7d04360e68f47013e07bc5c1878d22be0e6c06b810d1a9210ec2188d4f1fb6352a119c82d02e314140b8805317050736282882d04da027c05481711159027e099882d2372155c2a1915f0f1a265c0cd839b0146027c4d08fbf0052034c22b860f14d208cc5c18d4900ae0732119d1b90a86034c22b819b105a141412392270465091e3c685430aae265c04f915f07362684069845700520f54123423387060c2c119423b8a860eac1d189a107f908ce30786af1baa3a5c5e782290d45088e30787f508ba045210dc2290f7d07c6282830a83df150c2ab830c839b1044458410d996e121c08641cb8a0a25fa0cac5050715062621a8b8282bb18f422e41598bda004c2f241579d623bfc2178ed2828b051412d82b908663a9a0a2cebd1e2e10bc76f40339d9a3bd42188c14805f32cc3488cb0803f18b401d40138026168c2d0859d0b3e178c0198d27003e00bc837803b069604542b282e91eee0294316895f26963d3435740d5834e35ba052c15717e502460c48ba8803f00cc2d0801f20de2fe201dc1451c45007e01980130bc608442d18d270b42167c2c88eb91c123a0c00f81cd0e02188c2cf8f130b3a3c242c185911eee3c3c2dd85f100761aec655865306263c5476d90791f3900fe3168db480670e540198575005e41bc2d0803f0f922e6201fc4dd218500ce017906f0b4200ca01ecb63190210c4641403384462e3486184311afd00be00983f4803b086c21a843b1d55005e1f284031eee3e0a009c03f002e1b8400985a1003a318c00e8017002609042d185a10b3a178c2c28d751a4634e41328b05204635da00ec5a1170d005e01985a1007e2f442f1859d0b46004c00e802f1d4e08446eb801703961c04311899f1eee3aa2019c5a1007e2e1c21a80330b42007401f90c10bc61ab4019c03f0b422f74755859d0b4200fc764803f0b4616846ec85e30b3a1684009801d007e00bc108801703961c043118aab133e0a2481f8ecc805f09046fd8dff048237d45d384351bf215d411d862d1eee37f200ec2110bc6168412080130b46349c00e80390b3a04540e587010c4600fc5e98df71d42267c555803d1d650076052802f0b46349c00982410b4216742cf85910422425c01f8eb117a637dc75a8ce11a1e099406a8b110066056400e8eb7012211cc2608508807f00fc09940a58b46168401c8d27002609042ce85e30b0e0844027815d032a2fc4052803f047602a43168bf30d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x28c526408594c6021206fc133237203d40b6811d011201f410080a30706012c00580bd13a220b40af824b03d6153a05ec13307a6150c1fe813300fa46e407a80bd0006012c02391ff037613f49ce40bd82660c84099808900fa46e407a83d30316001c005846d01fa035c05e81330aaa17442e984da817b083410a8172811304cc03e91b901ea150c91f81f703f202242aa80bd24e2163435380df01c613f4095811681c704cc03e81f903ee27448dc80f5011202f493880df1f8a11ac837939c81bf04cc353858d0aaa0f4c2a181ab0256298a05ec133011201f40fc81f7247e46e407a83d313a2150c05e83fd026615547e28212817b04cc04480bd00fa07e491f91b901ea0f4c27e81010c264b745318117035502260998f47026601f405e80df13a207dc8dc80f5029e20b40fc811d07a6298c07183870111038e071810183f64764587823f03aa04cc30c8b1b0aea192a071c46f05c219848b480e281bf07dc34240bd826601f40fd81f903ee48fc08e91b901ea0f4c12989d1031605241c38101035a047c293852907720a5c034846d01be11bc34580bc823f04cc4e8811d035a46e407a807d03ee0e1c0fd81f9247e047c3428f9d02461c4427e841b02b24eac2ba8168824704cc03e83d303ee274408e81f9035a047c3428555237203d42a181232536134a091c13300fa07dc342811d035a46e407a83870292133c2d2411f826646e407a838702920f4c2a1929b026602f42aa8ad509b5040609991b901ea01f40fc923f07a6094c1d283b105e205b205ec123131501f609991b901ea20b409991b901ea01f408e83870416274405e8cdf02c63f140a7917b23fd02f6099821d237203d403e811d070e052410583d304a6274411082cf24a61694835811f02022dc405e87be820304cc4e8807d237203d40a7906b27163f1406b919f0376040410d4221823a1aba10ec133023a082c03e91b901ea05241c3816d049a004c122923f13a216940a7938b233e15547f081bb09ee0a7c31d810c82c71e7c9ba816b02c62df210dc133237203d44e885430316013414f814f21b61554298421383761352105c133041646e407a882d00fa04744e88149070e084c0f5c1b10266053c4c58387029215d40f58d0c842704cc8dc80f500fa04741c38149041620b42ba84fd0c2606c43be8e9c841704cc8dc80f500fa04741c381491abd06b609991b901ea20b20b4c14902d1028e051835a82db04cc1e991c2824704dc342814f02da342c70f8271059a048a0b6c14f07860aac0d982cd1a01057e4c5814f0d0a129a09bc7d703d6342a03ec13307a6150c03e83fc818304dc0604089826e06b2042cf47026501f6044813300fa02147a3411f84a646dc7c3407d826646e407a811d071a04cc1e98543035201f40c5825307d23fa48dc80f5053a0a6c7ac833f06720ec416e8173141e01141ac90ca823b04cc1e98253230e403c86a811f0dfa047496f8f97215a0c6413f411d8266403c1e98253023e1bf48ac916100fa43548c3818b04020cac7df8a6d023a0f6208fc13313a222a4099820b02be43548dc80f5068a0f948c380e5105a094c4b08971023e0b540b6831d0dcd082e09991b90ff107fe2e581f1878e109a0e8c5c702b107361f18f4f21fd00fe01f8db08397171422a41b98a9241da0cdc19b170506c60298b84818303045bd41ad96f22a042d2419b82be04ca0cbc245049a009c8fe415f8172150c029882d0ace00ac1f791f6826f16940af84ac81d33fe425f40c386ee1aba04bc0e909c6398c21c8e3081272e0c6a8843f1a9d017e02f80c30126116c0b886ac80d70f642ee816e80bf04dc06180930ae6140410a806b0276060c154817f06e60ddc391805f012e4c340cb84270cfe139a0cbc50102fe15549ce83f70a4e1e5413540978a0204ec0c18377026e0dcc02f81a302fe0aa42aa806b051e4db430e8c210cfe109c00482151466025c4ee83f10f7d04de09d80930a02030c0c18377026d030e049813b035a05c406181b10aaa14048bd9397234a146407986bf032e19fc986819a818717b41bc8013018506c604981ad02e211620d6c1ad035f45ec09941ad827604cc2808567234a1464079818304ce0a4433f930d084d068e19891728127024c8e481328127024c0c0c5010265030e03784290bc9024e09d809303060ddc13391f70d61024e09d906f01260cfc1bb826f0d61025e35f84191a8a1252049c67f084e024c18981fe812704ec2e6906702fe0a44986406f8bda004c7d0406b80d6024c03780c28127060403585010aaa025c10a813b07b6030c2a08465051e024c8d68a990cfa19fc59c8c5320922cfc357906f084e18fc4c1858505520024519829f08860a0429887c1134e27744f38a550f61066e21383f6830301ac2aa809701862a64037813782e21aba061c61300d6140409d813680d7025c0358613227a1ac2035c13b09fe01ac3584097826645ec04b83730c25025e280908e81271404084818080e30a043e5406f89fa04ec035c377030500f60b8809700de0234035803d0126305a037c1a300d606c401ec097034600f4416806b00a61aac0d681af0336030c36b8f51037201c40378325080901be0d186ab00d600f44168053012e066c06186d71ea206e403893b70db21bbc037896083730f7c5b041af807a20b403580530336) (ReplayFast.packedGroup 6 0x84c6bc836482ff10c45ff41559dc20cec21d8be681371fdc05980b50a7e1efc2ed8e8f196a0d5c04d87aa82870a4c317862d1dcd04ce0c0813184160a340b1411b8b1e186408d412fa46a0972017c143005e323a07bc1810c1e31fc10580f6825b082c0ac806f1c21041623282cc8207482429840f7835a0d8a072c4cf05c5025e04b82131fc5025e0c0817303ce013632091948097000c0c0820b0272060c0bf8035078e1084005804b20de05c402f930d2102062c110828b042a0394026853521b60bc423582491f2e025c09840e5830200d41e3800300be078417d8018809b0604105800b027205fc01a83c721020854986828b0442062c0018417030641bc02f8249012e3a2c12f804c812f0ffc1c2404d80960bbc0b8844a808f0bbc0ba804702e200d45cd837d1efe0bfc08280f7042a02a414089d71e92127406483b308420d3477286af012e0aec3a2804d118502a680686a280f7039401a801902fe060c023807b05de05c48cc80a906fa0c14357832c8153108c2c183190b121094001800b0232062c1418221042a02a408e820681cb00d400c817f0306011c03d8fb1018e108c22890d70b060c640b881330445031e13a93eb04b501ee35f88851af23e7413a4047806a034406981e7008a01747de829480330064023817e803300d400c817500f60abc0f38549059e0a5203dc035003205d47fa804906fe0854837842722ba09242c1820b025e13247f08721059a19cc03d81e9000a124c146853080f71c840e991d1001e032c03282f10659011e01a818306fe0e04023858b0b06173c2e988850492009c0f482210cde031c12d807a818f09cc08c820b01b61352023c035008e109a025c213052a079a023c18307020dfc1a280e5006a002400580030096011412480d1038a0c0c7f0817105de108c10580470232062c141822103d21c344bf83070b0a0ef416a844305da14c4394872508c21d4439e834702060b0c48d8669018d040e0b78985018f104429d847a809b0bbc07e862d1b4d011e105825b032a30e201ac3f71fc20134127837f070200d435f817502060b8403d403595360fdc7f0804d0492093c1bc8381042a031c1bf817102fe011c01a83ad014e083c4be8583066a105201ac3f71fc20924023821101e208bc00280250196299414481fb006903c61188155082e036c1674035808e0c3c1fb8fe1017208bc008802501961c6c078831f01f200d46928d29086a2dfa07cc30f249e18c43168ee9086a301a078c0f9094609aa063c1710bfe429c87a8fe322da040403b800700061e5410783ad01f2055404ec20b1fd5013606383f71fc22a6c0b8804d0a46060c35f8885092e45b47af8583061e02743518239047a118a04ec28113ae0d9c7c8807b81e225fa026c0c707ee3f8454d8171036a138c0d6804d023a027403d807707260c3c3ca81070826009485890ad21ea450c30480cb22e2076c23285f7073603c414e80b7014e25f203dc4e3035a291c7f085ff0502425403d85ab1a8a04b40bf8487092a0c9c1d08b12825b17fc1408175025a46441c2409d9536013408e83f7036a138c0d68a471fc205c41bb8223010e100405380b516260ecc12b8327092a11940bf8231013a429c099d24f016a13a42ec88eb27ba39745d58de0809b06d402683f709c609b428f81ad153605c41c9830f020e00948b781db22d501361fb81b509c609b428f8fe1153605c42ff828113ae032484a802500f616ac7cb82cf02663eec0ba804d218e0cb2103c171101a1a8a0daca9b02e2183c225830e818f0fdc063829102060c8c10381b485d70bac0b941339f7a0b3a07ac0f502650bc62068132802b005409941ef83de04ca03fc07f026503ce079813285d70f34099428d851a04ca174c53902650b9e2b3813285c34db409942dd8a3204ca167c51302650b36875813281f303e409942c78baa04ca160d0ed026509de13b8132857f149409942b986d604ca043c087026508be1178132856317340994199833204ca0e1c1c3026509be1378132855f154409942a9a34a04ca153ca9902650a6e1738132840f081c09941b7836e04ca14bc6b502650a468698132851f4304099428ba72e04ca143ca6f02650a16807813284fb345c0994275851e04ca138c49f026509b68c0813284d71d7c099426793c204ca131d3990265096e61081328497461c0994247a4ca04ca122c9ed026508fe547813284772a240994233a2be04ca115d1610265089e7428132844b41440994223a34e04ca110d1b9026508763b8813284371e340994213a0ce04ca105c555026508062b5813283d715a409941d589fa04ca0ddc503026506b62a081328357155c09941a98d5604ca0b9c57d026505b62bd813282d315e409941638aee04ca0afc5750265053e2b98132824715c4099411f8ade04ca08ec56d0265045e08b8e25087a2ee208bc43f08722eca080c5f5094103f62eb924f05de10fc31582b081c717148378313053d037e75b8bf7087a3c1205ec43717ed028e04a87be811314c4241847c810b3f64851407d8266150c1e983fd026602f4044807d023a46e407a89d1071a03f40428fb10146057a042c3d304a6038c1f48fd501be021207ec0bd01be04cc8dc80f507a6150c0d493630a11038e0998089237203d408e838d13a202f406f904100fa0ec41d590b3067a)) (q (ReplayFast.packedGroup 6 0x10541fb8145028601ec20a822302be061c025c04b180a3b0c2188ee6830f057c0a18e62828b050c0268dac828701ec20a822302e205ac02690f502fe036c0a2862f028505fe0b890ac82d705ac0bf82ef02be0584638417f844618c40bf8161028905fe0af8161038d05ae111816b01f218ac318815f1c5610e4927416b8446059c0af82ee82cf3cdc3178e6680ff03e4795407b80fe01ec6d6822302e23e5c03f807b01f2160c0b3862f1cce3f8c06d814482cf088c0b88f9700fe01ec07c85831e6e3f8c06d81439d9a10bc77a40f981f218ac0c340f99e5e18b4731407b8b0601ea03fc1711f2e160c111815f009a036c07c8159249e01fc0f9862d0c62050c2168ec481f33fc407c831e82c300640ff415582d610d40b38161087e39e46728aa11a2103f60d58249049e1e3c10740db803207c2064c01903aa0f54061c15f18e1012610581ad08ca361a00cc01903d60704105804926ba04747604049803204740f58048810309540ed843d087e35c200cc019023e053c0e0817101023b04043c5c502b1020608f814f009307040fa401982e200642d785890092057c0ac81c11b5a081c5cc407b82e20562024c5af0b1207040b8804902b20fda024c2770b5e16242c28061038205c42498423009248447d081e880f3055419d842d02fd006600c81c102e205642e28aa3008f057c2784019810e02042958529038203240b88019105a011c0af87d91fb612f48378423084a435c228858b00162bcc23884830a3a0d844a2404b8c6201e2023c1c103d205a200cc087010207040b880fd02d2036c1fb8213009600648ae807b0186060a00cc1c107ee41bc23284c900be05940c18019008e0e12025c1c107ee41bc06d82df0442119426481650306011c0259152844307041fb80db08e210948ae832300f64d949ad42138b0e119c23584aa81fb07040af80fd0b1608ec63840fd830206ec0af81c108e2002c2128c70810f021c0b89194810f05c487a81c1010e108c3ec4087809a05a4040852b0a52070412287d88103361c03b85ff1b0e084c0b4818b032205c4040808f0d5e0e841d9827f038205c40438995044602d407e890700ee045c3168b46810301dc0b880810895084e6c3815f14e9081e21e8d7a838342548a08fe1004a3db42c281ad0b5e07040f5847f1b0e069e0c583a10766069c92541c18382074c89981c1212a05c40648b8f040e32b476e844f1f2e3c62103c4351b01070684a85850b5e160c7b68fe12282109c6bc820b035e1194178818b07420ecc0d3c27f26b5027e0d6809f158e2b145dd8e51086a069c71b409f835a103c04f89b1177226bc2198bb5034f109c6bc8049041613343b0409f835a10fc21b8ac11586027c71a820b099a16d20bcc615249e03e43158e37086a2eea01ac1bb006904c62798418822b14dc416401f814a007c08a410388d21422067c00703810136067804d1fb6040c0268097214e057c8ca93aa818b024405280c5133e2f4a081c0cf009a3f6c026815f019e025c6be81031716069c21b8d6f1b1a3f847f1848d11f205642e38d2703aa364c13085b31a761664696831504f1040e0dd8fe303fa35bc84b81a6812f01340af86410262025c0ea8fe32755025e3208131009a057c9d5804d012e14242ff80770402048c10a8103214d04c60678fdb0099025e32080cf009a057c04b81bb02f23f8c9d590bd049a494c01880d118ca1efa075ca330849033e1038131009a057c091864101d6084c9d585ff00ee085406784bc84270134098815f0c8203ac10982068143086c0508da0842712a49d5420781d604c431b8641009a048c0af93ab040e084c85e8af3053e31943e94213842a17fc03b93ab097a41bc3138af3053e400c3e94207842a01340af8123040204c432085ff00ee03ac10393ab008a084c7e984bc842704c432080eb009a057c01893aa840f04049d541e1825600143b940eb8bfe01dc02682010246057c10a91371fc23f8c2d38f6d036a086c0dd81d5091a11fc993882d0a6217d43088cc7028e141c3d180eb0fb504c6098804d0402048c0af8215232a07849d5882d03763f8a0f0d3ab226e3f8c853841d020711fc0028102819f189c0679208826301340af81311af206569ae81fc826301340af81d51fc604c4210815903f904c687a84268203063410e81bf008a00c41f690c909790136103804d035243d40ac81e7020201340d4845c820304c402681a921ea0564307845503c20402098c04d035243d40ac820707ed0136026820703ce065422e82070d5e19040b882eb026212a2103c5ff1fc23f8c8b690a70b4e3db41098165000e000c0ca823d044208e4080804d21ea092403b8427065e081c01a928c847b10048b8860e8473065422e82208463300478e84371dc5088611281958c8a19040ca4213a2da148a0edc1db04a9081e0a7815f023a42c47f141e1862641bc13d80ca8203057c08e85ff0bda078422e90f5006a01dc080842708460bc402484650096060c1be86ae822f045c7138e5108762eea0f0c82d0bda057c0f08b8f1b32059c0ed916d1995078641681e108b907ee834816483c3057c0e985ed21ea0c4c0658f6d09f6078412a41959536079c0ca8fe283d309540ed843f03c310f414741db9b3210ec6b941d3854610fc21b8d7e838b369c6ce843f172506d62a490a6832b) (ReplayFast.packedGroup 6 0x82c0d692fb01520b8413580bf9f3a350c2a540a7804217ca03fc07f0302020203fc181014e191c76081810036029c32382e70c7a190c03f8fd9225a038c51982dd01e6060c2c9930d06fa0dfc14087c1017d029e03f81810266013c7ec912d0562017c0c0826f1f92060c986837f215101fe0c081ad08ca126402f820b00fe4eec164407f83020fdc0c08105021206b4232849910a2017c105842701e2002409c93b3116641246a284cc80e701cc0e44079a60203b2023c1bb0302011c11d80a7084a4d7403f81450b12002407e81eb023e01e2023c04702be050a023c047028629d40614047808e035201cc181014e00e20a1c143028b06040538194828706041f9898a81174e1c045821a822b06440c5818f022a4a8c007413f845a10dc27740fd94ba293c21e89a281f30094014821a81e303c450b8b3708762bc2078c9c7138610e44db40ef836633fa073ca690f95037e7818d85086e2e52025c04b1e09031606280cf80220a52062cfdb275502e6270868501bd02467ed8c7080734d748cc80de802300440dd80391716023e0af8b98807300e44164083835a062c85293870a6200947fc403b837600440ea898b105a00e46bc85b88073015c02987bc804706ac0b640118032075425480110bda006407393aa80230064069801901ce4eac06780191b2e06a4073804d042a06ec416803f03aa020c84f80ef05ca00e400180110042008c036803b014a02b469382650b6e17c415a81cf0e021aec329834b20da12042e38703083900e60dd882d0032365c02680e7035203bc04180390b4641d42f582610b8e006405c806d007602940488b05171500e654b82e50032365c04180e7009a349c15a80d100da00ec01c805d04ca073c04787011652188c9249343018903be00c854e819f00646cb81a901ce06ec416854f035a006407780610a4e039c01f80f10006033c1cb849120d903c654b80191b2e0184293804d035a023c07883271e9103c603085a3092217aa077c0191b2e013486d864a81cf00646cb804d0a92039c7f08215035a00fc23f84190b0a069c2d7853081cf0064069403f803200fa06dc1bb00320a5406881810bda4eac022842b21ea173c00f82ab01bd007e00c801f1c8a034436293ab0032007c72286290a9203ba00fc62900323ddc0ac85c50372007a036c06d1b1d032e2a490de8187047c0f581810376105420b85870b0a0014003844308e2361a036cb9100da030c6c184351b35032611a87ca8187057c6d840bb823e07ac298807b15d6161c20a409d823e07ac20b8415000a161c2c28aeb00f3110c6c3406d80f2103c03682ef013a057c608843d02be3caa04ec06d00f20d2477f406d9b1e01b42e2864702b101b603680b926ba082c2e283131fb2298405d81af013a05a415484b7017b027400180091b0e110c2fd8ff9146616149c385eb271247fa04ec283146501b603c806d00324d740d785c5062641bc0ac863d026a10443a287d080db4d740d7820b094a44b47ec906f0b8a05cc0b6906104760a0c6d792a31822381468a8ce7063601b410882170bd6168c693407980f202745308d750153030c6bc409d968a2bd42d08adc80f3298403c8bd9139602a460785ab15d2106400280031af2124c04e40a981521a645fe40a9817a130c89b851d015102f6698848d017a303a03cc079019635e406484c3226e1472065c079087e03246bc820b1676298444783c50d7d03266bc843f01522cec53080c38416354c0d684650a620f0420c80050006124a05ed061226902a641680a783760604698407f884a108c005931880f3175c16b8eb102be3b22025c0bd1db100fe1008d96806700cc5f48433181500ce21a843f1dd5006e01980190a92034c01a801b21be2a6a01ac1ad228100ce019801903cd00ce00c81cb009d006e00c8163041612a200cc2230032032c025801b007e01e40af803504a218b401940358446012c00d8019019600fc03c803502e2056487a815f061101e61ee8ec1009a01e201ac019019600fc00d803507ed00fe01f801901b60f5459e85891566012201ac01b019200fa00dc04b0446006c2c185a10b4e036c054815f00fd006e0258019019600fc1118171110a1064002800300362acc24992090b1200d40af815900ff01fc07c8166806b4d3c7ad80a88037006420c80030036001c442803f044605c40248d7900f6148c0b280350186029c22f80f08187221401f80190832000c00d807b000e01240b2804b035a088c0a681ab027e114c6c38169090a013407386171aaa0adc1568918806b0594025803f035a088c01a814d035605a402680a9838a05e4187407b835a07ac23f8d8680970064065803f02e205849c2804b0bda1e2401a882d00f63f84061888502fe106414080030036012405a83ad20d202a428e40c382e23e5a03dc17102c2012c2f680c307ed012e0b88f7702c20064065807b053209247f0804b0b5205fa03dc1610032032c0b8903f02fe012c7f0841926fa000c07e80b68097088c1fb8b4302d6057c025403f82e2050c7bb803f02e243d40ac8142807f050c0a2803f02be01ec20a8223030e01e6162862d00f1061e0af8d4b0312353a01fcd5b007e088a0a2c0190dc2032a0a1c223028605140c381c102be058403f41c180f6105408b8187028a050c11181611b4e18b46d2418780f6))) (q (q (ReplayFast.packedGroup 6 0x6408f805b005a3fcc010802b03d6022428487a11b0e11ac0cf821f000e002c01d83a500d201140f288050fb101160af8007008e0764061864318e100ee17b82a105a6076430c402d800600ac28480470032047c02d818b03d60854004800704660e6c1e892610c2602bc0168d87011211ac013803b0c720a8201dc2a10c7a16c430c402d8032000c004802b04660f4493080af073608dc023400b8316047c0f582150056109c1228589092616bc0f04003823e057c10a8009008e00ac0058003005a41bc0228ae7009e14248ff81130ee6045412284b70842436c01d404f835e114201dc18b0006002c08f81eb02be00ac00c810f0ee602f4324402d82be001c278400d81de0002004c007008e00ac416803b02be07ac08f800d00be10746c3802d00123fec278906f008a0a7a016c03b03d6003408f802b105a017c20e8d8702b6011c00c8fd3005a41bc83090cf084e3e24168838a805b006401d81eb001a047c015882d00be10746c38fd302b6013c0168007008e1f640ae8643053e316c007405f801a006402f803b023e07ac0168007008e3f6c3ec815d0c8624246e88d871fa60a7c57b90e3001f305c2a380e6801b00ac01d8007008e01b4284846b0fda011c293803b042a14ac015800700da142412284b908d61f64321806300b200b4416815b07160e34500800d001d018e1b6806280db149c08f82150022119c03687d90c861784031c013023501662368102801b00ec0038047001a0964293811f042a00ac00c805900c60e1c03687d902ba190c2f082410486004c08d829d0cae4362036c52b0a4e12f4228406387d246241b783ba80b314ac293811f02be085400884d709e1013e00c805f0076057c0168007008e40c4046838f0fb205743218059009d017e01d811f03d608540168047005620b400c818b270e022c0d2805b0536002400680610e1614c402f815b071a24bc1c3405f8976053201dc047000e059401d802b0032242402f80af203249ec03183e9053a0cbc291405f82ca011c003803b12120a7c1c785f907ed00ee31e861b1ada0fda016c02d02ca00ac01680192602000c0038047105a054c543838f053e18f41fb402d80324c040018005008e00ac0f5811f00be00b483584bb07d208dc0928d86805b017c0f58215007600649808007008e00ac416815b00da0fa4015882d083a000c1c7871d0686136c1c68203228a11ac14d808d06be077c016406d80324c040018007008e00ac1c583870536075c889838f011a1f643218b2880bf00ec00c9301000e011c015882d0a1241a4008815b05a21c741c38a9703ae0b6c889808d23b22ca201dc01926020014023802b105a00ec0f5811f00be142483481210d0a004420e83e903c608dc808405f823e07ac015882d097213140ad841d1b0e110c7fd858d0b1217ec34183e906620a9201dc0192602001c023802b105a00ec02f867120d60cdc7fa83f702ba0a7a02fc0192602000c00380470056017c199906a80bf006403f8527141611ac1fb815d0c8603ac14f81a31f3900ee01581fa800f001c0c580470056006407c8291164a106403e8585006e00ec243805f041601240388ff90465017e0038291003200ac0238b2500fa00dc01d848701f210642c2898b00be08cc036807187460e6c00c828300b6062c174853115660a82036c0070032262c02f802b105a13ac01b80f921be429c20c806d0b06011c592807d05223f84290809f04d20e643e5405f805620b42758d790032011c592807d006e00ec07c90df0506016c0c5870b033e4a7c10a90410182319c40e8030807703e4117821b05fa059201bc291003208540f5913708fe020a003c0370bfe429c7f18077000a001c904807a806f00640158fe1008e20b402f80370076105c20c81ad00221614038820b045e08540ab812b02222ca4046807314d215343d84071931635e427581d31b3100ee015801900be00dc7f0882d000600a4012800702be004455284150b06109c01d809d027e2e6201dc3af07421b8c53583110ef9001e00c93010052000c0038047005620b40b2815320d2052c54383331286082c15f82b902d2146c05440378056191c7f8803721be00ec0d781fa80bf00647f0805f2266437c1408a692602305c3e5405f808e00640158fe1105a093c1248a1503ee07e46e8807102be2a9489b83870c92436414c805e80e3074c6cc8155171d017e023801900560e1c502808d182e1fe2023c01900e200ac416805f00a602cc27d804680e34b8c02fc0190ff1011e5b4815f16d900ce00c8d968057011c02f898b005600cc321801900e23f8489980e309d202aa071c02b006601c486f800500323fc41388003015e44cc274924281570a04071407180be00ac019935d0c8e3b02027ca91011a094c85f83f9257100ce02f80331af20202018c6850fae00c2019c05f131613a420f81d31db900c601982308057011c01581730062013c54d8641264e3f84038403180be42f4023801b005600c4212842321ae08148018c4280e3006c055807081bf0d2c83b80de8057011c01540c385a2046a015c02b018503ae30c855f0235030e0279133153500ae02f801b0056006c075407f8416134c86884d480bf017c03f80c3082a3e7403f80c315d23fc40c084e681c706743e540c38302030c00d87f88187085403f805f0302) (ReplayFast.packedGroup 6 0xf2c0129207049d00960c08183027222ec09d818500260fdc26782e3042a082c0d681910992007400d802b01ee04bc2988ab31922019c084885114f6083494892530132026a00ec1810306004c1fb801b099e04ec99a8e5724a6093405140138302061424b85ee800f4a6400d8ba501663d2c01580070a7e02541a740078036004c33b8006802700ac1be801b174a02cc7a580b50012004c9418cbb192632e434e8cae80270df401580b500123c8c74c869f0d3a3cb40a08f38801f1a1472a8e1d0d2e39a2006c68500160002003c37d0252001c53d80b319760df4004802b028200ba003c00700563d2c0054007805602d47a58ba50166001c22480951976322a003c37d081600ac05a800f029e082c00683c91f160e9499e83ab174a02cc4ca8009030604e4042853108d619b4003400f9cfe1a5c77d400d801a00ac05a837d1d1e1a5c78c400d86fa175c094400ba7ba19ec15586171265002601581bb0036117401581bb044a0df47af4007997600ba001c003000b006422e4003802600340af800b18e2002c0048003000e0fac002800d031a00ac7f08aa5226e027486c85450021002e00180070012003401583eb0026057c2788ff121be075469640098006001c1f68013001a057c00c821d250a002486f84f08013000c00383ed07d600340af80090d0a17240ea800f0c91002600c800307da087494283eb00260034015882d0016014c0d580010892075426d84170a4e0022009c00d023e085400181ab00323f6c080400f8c86000c006815f03563f8c00493f7012206f2004c00d0056142408f82150006063425e87d8800f000c113800f27ee0034001815f000e06ac0df8fdb042a0634004400f800e003400181ab037e3f6c113815f042a063432493850011001e0068003035606fc7ed925f044e00140af8025005620b40058053003205740038ab300ca16142c485fb016217ac14e918904824c4c0078ff10219003e00c800d005620b4005805303aa051a002c00d02be085400180190816091c11f83e7000a10249c28ab300ca0e7c2fa82c70c923fbc8fa400d8032000c005800f042a00ac4168053001a009c322802d07ee3f8400e801322822c7c064401d805a0064001800b042a003c012800d004e1914015882d131613ac00e402d8032000c0058215001e0034013818d015207a2013c1ab02d207d40d6802b105a014c0c68fe1015200d458f8fe30191003600181ab0c8e00340b481ad1fe23b02007c00303560854012802b105a002c029818d0032003c0b48277033206b42ca400f800600ac416800b00a6015c00c81a90c8e009c00787bc804f00b41c64025800600ac0288505004a009c1318647001e00b601e8386804f009400182150a0a0a0c015882d0016014c00c815f006e04f4013803b005a0e7c81740278a0a08741138fdb07d6009a016c02500061414015882d0016014c00c813d006e057c10a8051007607bc7ed802d021a31c4942838702ba4622016c0190006002c015882d00a60854012815f006e141409e803b03de06ac0c6870b005a086a01dc505050606ac015827d05820404013c387021900960018283035600ac00c8a97053603ec0858773004a14249548027223e08740f783a7014e010c01d402587a2000c14d810b01f6014414181ab0032098c0128645205e4af49c4403d801e06ac1f59227037e457419783f71fc2092201dc00300a24e243219024805b0a0c020899b01421de2013c2150506063400c931701d10096001822707d6006413381b70056141402882630c8e003c1c38b25060228541fb400f849e049c126400b8056002c4c5808f001d007600181ab005600641fb83d71fc200740ee92d7146600941438151037900761cc80aa801f4974416400b801e000c0c682150152002c0478080801f000c913800b011e0fdc00780138006489c0d5818d035a012413591ad0a5a02fa007cae9082a161c2c1868309cd002e04780030c8e00340d5800a801b000c89686e10439002e0b481ad0039002605d8c70800f00ac08f8003035606346c3800700b20854416801902ba190c00480110a121fb491388cb07164a14089815a801300ac00381ab0bc2004c00492570bfa09749c9400788d6001a004c1ab031a00ac465811b097e001e2338508800b000c1f3824703560634015811f097e142444882970021000e0238003007a0a140d4802b105a00648d7808d05b21ebc0298b5a8007000c003800507ee191c00380031d8200160018007008e020483781348007002400c821503d6000c002800b09063ea4006400b800a0064015800b023e07ac10a8009000e011c2848a710f42044c9808027005a1f640ae8643001d00b6015850902be085453a8244800b0064015800b0006002400380470a5e3f4c0068a71005a1f64249800526c100b600c815d0c860a7c18b800e801b0064015800302be00240038047035e0044027898b20821f640ae920b0d0a0032005c003023e07ac0af82150012011c015882d0032062c02d800b035e00440878fbf0906262c8208065125e1a141c38149036204da005c003023e00240238019005a00840058ff900c22cbc03e400b808e001c001802b0a12002c004802d0042062c10a811f03d602240cf801900b6087c6c3846b0972057c01d838b18e2190c031403b808e002410a80030316)) (q (ReplayFast.packedGroup 5 0x1df46c94013800e057c01580d5010e07f2006c00d0056002c22e400d80560e042f6837706fa003c0048013002a005c2708209238a00341c8401780560e042f683770016002400a844909c201549f04015800e00ac1c085ed0072012a005c0070056002c1c0837701b5002e0038019001e06ec004802b081600540f680d10196297c0ac806f210e029405685c7039a002a00ac015000e006401585ed018a05f200ac019001e001c0dd8009005605dc06980d1048e017400a85ed14ca0064929909d09c202e43428d310095005600c800701a6008406881bb001200ac0f680cb14be01bc0a080df0aca1a44056400f800e003c125817b1739003e00381bb001200ac007801900ea070c8f4804d0c261a1400f82ab02de3c42007c0070012003c9dc91af028e02540af8d4c801f023429e802b08b9001e007801705be002400e8015000e44241594017803a005a003c37d000d0076007800906ee060c205801d023a2a6c7fa90bd0399007600a8377030a4ef47a580290306035c08c801b005611741534017801e002400d90bd13160f5c04a8030802b003c1fb8009217a00541bb909d1fea073200ac00f07ee002422880090d0a003c1fb90bd05be079c00c802b016a005408b80950a7e304c0c98e12802b00ac05a84e10556112400582cb1f4d004e0048d3e801f00ac00a800f06ee07440e6400f8026007400483810036005401581591eee171c00b800d001e02542248ef3182610d4791401d805617b200ac0090d0a170c004802b06ee43fc0c2818307960cdc00a81210bcd00567a58196802717140158158801300240158181025a0abc00d845c801300ac00e802500321fdc004837d0702004c884837703021efc2ed802708ca005454f40278c261df46f18e5f04523022012c01d00120df41c0801322120ddc0c0820b054e0abc3098015004a1df401340258302006a00ec18100120ddc04a80928027009400e800903020fdc1bb838106fa031c0158012804f08643df40258302079c00c801d00120ddc04a819b004a03cc1fb837d018e468453d807927b50096004818107ee0ddc1c0837d003a031c1ec800906ee0e040c083f71f62122200ec00906ee0e040c083f706fa00ac0ba84cf020a004c04a8613005600740358d56803b397c730868f1ca1004e30981e700320fdc7d887f70efa1efc2ed84e51cbd002601581810036004c004801c8027004c0c08183030a035c00d82150416184c012822b01ea03fc7fc81a1095e0b8a012c61301ae046401480e507ed007622e82bc802706040c1813b030a004c1fb84cf05c603642648139042a082c0d68109020e22ec0c8801d01ba) (ReplayFast.packedGroup 3 0xa000c5c580530ff2001c00c800101a9001e00c81cb003207f4000c01b0032033c003800b003644dc00c8549045e000420c4007800e002400c8549036a10647cb8e4480173f84004824f000e006c89b80190a9208bc01986af06ea0aaa003cfe10012002c00d8019000e048c04b82150a920a5406980d10c9611fc9c281a70a61001e7f0801b001200642bf80e1026219340d68011019a092414c8007016d002e01f801a8013006406540078032008a002c82d000e00ac357802b000a365a000c1210001001e006840b0016003c00381bb001200ac0af80131a624cac2f6907702823f948d892852006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28604 : (runProg 6 (evenMask 217) (s28604,get4 s28604 0) p28604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h63 h64 h68 h80 h88 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have u36 := (R (R (R (R (R Z5788 u62 62) u63 63) u100 100) u126 126) u127 127)
  have u38 := (R (R (R (R (R Z5816 u62 62) u63 63) u102 102) u126 126) u127 127)
  have u39 := (R (R (R (R (R Z5837 u62 62) u63 63) u103 103) u126 126) u127 127)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u40 := (R u39 (R u38 (R u36 Z2031 36) 38) 39)
  have good : Claims4 f s28604 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4935 u62 62) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z979,Z6094,Z979,Z979⟩,⟨Z1645,(R Z6867 u68 68),Z1645,Z1645⟩,⟨(R u38 Z2737 38),(R Z7597 u40 40),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨Z285,(R (R Z5221 u63 63) u127 127),Z285,Z285⟩,⟨(R Z1144 u88 88),Z6360,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2165,(R Z7108 u88 88),Z2165,Z2165⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7710 u40 40),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z497,(R (R Z5429 u62 62) u126 126),Z497,Z497⟩,⟨Z1347,(R Z6568 u64 64),Z1347,Z1347⟩,⟨Z2275,(R Z7332 u88 88),Z2275,Z2275⟩,⟨Z3488,(R Z7804 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z5842 u63 63) u127 127),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1456,(R (R (R Z6780 u16 16) u68 68) u80 80),Z1456,Z1456⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7455 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5011 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R Z6167 u64 64),Z997,Z997⟩,⟨Z1811,(R Z6905 u88 88),Z1811,Z1811⟩,⟨(R Z2836 u103 103),(R Z7643 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z329,(R (R Z5297 u63 63) u127 127),Z329,Z329⟩,⟨(R Z1198 u88 88),Z6414,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2187,Z7138,Z2187,Z2187⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7733 u40 40),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z519,(R (R Z5498 u63 63) u127 127),Z519,Z519⟩,⟨Z1384,(R Z6604 u40 40),Z1384,Z1384⟩,⟨(R u109 Z2319 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3547,(R Z7826 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z715,(R Z5968 u68 68),Z715,Z715⟩,⟨(R u93 Z1487 93),(R (R Z6805 u64 64) u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2551 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4761⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5086 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1024,(R (R Z6294 u16 16) u80 80),Z1024,Z1024⟩,⟨(R u109 Z1917 109),(R Z6975 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2877,(R (R Z7659 u64 64) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z365,Z5335,Z365,Z365⟩,⟨Z1215,(R Z6466 u88 88),Z1215,Z1215⟩,⟨Z2223,(R Z7187 u64 64),Z2223,Z2223⟩,⟨Z3328,(R Z7753 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z554,(R (R Z5580 u63 63) u127 127),Z554,Z554⟩,⟨Z1411,Z6648,Z1411,Z1411⟩,⟨(R u109 Z2356 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3618⟩,⟨⟨(R Z774 u80 80),(R (R Z6000 u40 40) u68 68),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z6826 u68 68) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2602 113),Z7498,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5146 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R (R Z6330 u16 16) u80 80),Z1095,Z1095⟩,⟨Z2083,(R (R Z7071 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2942,(R Z7676 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5371 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1299 93),Z6528,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2245 60),(R Z7249 u40 40),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3417,Z7778,Z3417,Z3417⟩⟩,⟨⟨Z574,(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),Z574,Z574⟩,⟨Z1427,(R Z6735 u68 68),Z1427,Z1427⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7437 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3756⟩,⟨⟨(R Z930 u81 81),(R (R Z6042 u16 16) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1567 29),(R Z6849 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2661,Z7553,Z2661,Z2661⟩,(R (R Z4847 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4941,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z984 u81 81),Z6114,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6871 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7611 u40 40) u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R Z295 u102 102),Z5240,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1148,Z6368,Z1148,Z1148⟩,⟨Z2174,(R Z7112 u88 88),Z2174,Z2174⟩,⟨(R (R Z3050 u124 124) u127 127),Z7716,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z501,(R (R Z5441 u62 62) u126 126),Z501,Z501⟩,⟨Z1354,Z6576,Z1354,Z1354⟩,⟨(R (R Z2292 u100 100) u124 124),Z7346,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3495,(R (R Z7811 u40 40) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5859 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1463 u124 124),(R (R (R Z6784 u16 16) u68 68) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2511 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5046 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,Z6198,Z1001,Z1001⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R (R Z6938 u16 16) u40 40) u80 80),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2840,(R Z7647 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z340,(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),Z340,Z340⟩,⟨Z1203,Z6424,Z1203,Z1203⟩,⟨Z2198,(R Z7148 u40 40),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7737,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z536,(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),Z536,Z536⟩,⟨Z1390,(R Z6614 u40 40),Z1390,Z1390⟩,⟨(R u109 Z2323 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3569,(R Z7832 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R Z721 u80 80),(R Z5976 u68 68),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z6810 u40 40) u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2555 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4770⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5101 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u40 40),Z6994,(R (R u38 (R Z1945 u37 37) 38) u40 40),(R (R u38 (R Z1945 u37 37) 38) u40 40)⟩,⟨(R Z2888 u88 88),(R (R Z7663 u40 40) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z383,Z5341,Z383,Z383⟩,⟨Z1219,(R Z6478 u88 88),Z1219,Z1219⟩,⟨Z2230,(R (R Z7195 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3351,(R Z7762 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z558,Z5587,Z558,Z558⟩,⟨Z1415,Z6701,Z1415,Z1415⟩,⟨(R u45 Z2383 45),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3675⟩,⟨⟨(R Z904 u17 17),(R Z6008 u68 68),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1527 93),(R Z6832 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2612 113),(R Z7506 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨Z244,(R (R Z5182 u63 63) u127 127),Z244,Z244⟩,⟨Z1114,(R (R Z6336 u16 16) u80 80),Z1114,Z1114⟩,⟨(R u109 Z2116 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2962 60),(R Z7683 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z465,(R (R Z5402 u63 63) u127 127),Z465,Z465⟩,⟨Z1322,(R Z6538 u40 40),Z1322,Z1322⟩,⟨(R u60 (R u36 Z2250 36) 60),(R Z7277 u64 64),(R u60 (R u36 Z2250 36) 60),(R u60 (R u36 Z2250 36) 60)⟩,⟨Z3433,Z7783,Z3433,Z3433⟩⟩,⟨⟨Z581,Z5693,Z581,Z581⟩,⟨(R u60 Z1431 60),(R Z6741 u68 68),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2466,(R (R Z7442 u16 16) u80 80),Z2466,Z2466⟩,Z3761⟩,⟨⟨(R Z934 u81 81),Z6058,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1590 93),(R Z6854 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2677 u100 100),(R Z7568 u88 88),(R Z2677 u100 100),(R Z2677 u100 100)⟩,(R (R Z4857 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4975,Z35,Z35⟩,⟨Z989,Z6134,Z989,Z989⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R Z6877 u64 64) u68 68),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7622 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z299 u102 102),Z5253,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1167,Z6382,Z1167,Z1167⟩,⟨Z2178,Z7122,Z2178,Z2178⟩,⟨(R u60 Z3056 60),Z7720,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z506,(R (R Z5452 u62 62) u126 126),Z506,Z506⟩,⟨Z1358,Z6588,Z1358,Z1358⟩,⟨(R u45 Z2298 45),Z7364,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3505,(R Z7815 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R (R (R Z6788 u16 16) u68 68) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2522,(R (R (R Z7464 u16 16) u40 40) u80 80),Z2522,Z2522⟩,Z4735⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5071 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,(R (R Z6234 u16 16) u80 80),Z1005,Z1005⟩,⟨(R u36 Z1822 36),(R (R Z6943 u16 16) u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2853,(R (R Z7651 u64 64) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R Z349 u103 103),Z5320,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1207,Z6444,Z1207,Z1207⟩,⟨Z2205,Z7155,Z2205,Z2205⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7743 u40 40),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z543,(R (R Z5520 u63 63) u127 127),Z543,Z543⟩,⟨Z1395,(R Z6622 u40 40),Z1395,Z1395⟩,⟨(R u109 Z2328 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3579,Z7840,Z3579,Z3579⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5984 u68 68) u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z6818 u68 68) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2574,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2574,Z2574⟩,Z4784⟩⟩,⟨⟨⟨Z158,(R (R Z5114 u63 63) u127 127),Z158,Z158⟩,⟨(R u29 Z1044 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u40 40),Z7004,(R (R u39 (R Z1998 u37 37) 39) u40 40),(R (R u39 (R Z1998 u37 37) 39) u40 40)⟩,⟨Z2893,(R Z7667 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R Z5351 u63 63) u127 127),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1224,Z6496,Z1224,Z1224⟩,⟨Z2236,(R (R Z7200 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3373,(R Z7769 u40 40),Z3373,Z3373⟩⟩,⟨⟨Z562,Z5603,Z562,Z562⟩,⟨Z1419,(R (R Z6719 u68 68) u88 88),Z1419,Z1419⟩,⟨(R u45 Z2395 45),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3713⟩,⟨⟨Z920,(R Z6018 u68 68),Z920,Z920⟩,⟨(R u93 Z1532 93),(R Z6839 u68 68),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2616 113),Z7516,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4819⟩⟩,⟨⟨⟨(R u38 Z262 38),Z5194,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1121,(R (R Z6344 u16 16) u80 80),Z1121,Z1121⟩,⟨(R Z2133 u97 97),(R (R Z7080 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7689 u40 40),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z478,(R (R Z5411 u63 63) u127 127),Z478,Z478⟩,⟨Z1331,Z6546,Z1331,Z1331⟩,⟨(R u60 Z2254 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3454,(R Z7790 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1441,(R (R Z6752 u68 68) u88 88),Z1441,Z1441⟩,⟨Z2473,(R (R Z7446 u16 16) u80 80),Z2473,Z2473⟩,Z3765⟩,⟨⟨(R Z959 u17 17),(R Z6070 u40 40),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1606,(R (R Z6858 u40 40) u68 68),Z1606,Z1606⟩,⟨(R u49 Z2682 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4893 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4980,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,Z6146,Z993,Z993⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6889 u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2817,(R Z7637 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u39 Z310 39),Z5264,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1193,(R Z6404 u88 88),Z1193,Z1193⟩,⟨Z2183,Z7128,Z2183,Z2183⟩,⟨(R u60 Z3066 60),Z7728,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z510,(R (R Z5463 u63 63) u127 127),Z510,Z510⟩,⟨Z1369,Z6596,Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R Z7387 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3531,Z7819,Z3531,Z3531⟩⟩,⟨⟨(R Z694 u16 16),(R Z5958 u68 68),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1483 29),(R (R (R (R Z6792 u16 16) u64 64) u68 68) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2531 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4751⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5075,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1009,Z6258,Z1009,Z1009⟩,⟨(R u36 Z1832 36),(R Z6951 u40 40),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2869,(R Z7655 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z353,(R (R Z5325 u62 62) u126 126),Z353,Z353⟩,⟨Z1211,(R Z6458 u88 88),Z1211,Z1211⟩,⟨Z2218,Z7167,Z2218,Z2218⟩,⟨Z3317,(R (R Z7747 u40 40) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z547,(R (R Z5541 u63 63) u127 127),Z547,Z547⟩,⟨Z1407,Z6632,Z1407,Z1407⟩,⟨(R u45 Z2333 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3613,Z7849,Z3613,Z3613⟩⟩,⟨⟨Z767,(R Z5992 u68 68),Z767,Z767⟩,⟨(R u93 Z1499 93),(R (R Z6822 u68 68) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4788⟩⟩,⟨⟨⟨Z162,(R (R Z5136 u62 62) u126 126),Z162,Z162⟩,⟨(R u93 Z1082 93),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z7017,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u113 Z2928 113),(R (R Z7672 u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5362 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R Z6504 u40 40),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R Z7231 u88 88),Z2240,Z2240⟩,⟨Z3393,(R Z7774 u40 40),Z3393,Z3393⟩⟩,⟨⟨Z567,(R (R Z5642 u63 63) u127 127),Z567,Z567⟩,⟨(R u60 Z1423 60),(R Z6724 u68 68),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2421 109),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3733⟩,⟨⟨Z924,(R (R Z6028 u64 64) u68 68),Z924,Z924⟩,⟨(R u29 Z1555 29),(R Z6843 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 (R u36 Z2645 36) 60),(R Z7530 u64 64),(R u60 (R u36 Z2645 36) 60),(R u60 (R u36 Z2645 36) 60)⟩,Z4831⟩⟩,⟨⟨⟨Z275,Z5204,Z275,Z275⟩,⟨Z1139,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1139,Z1139⟩,⟨Z2159,(R Z7099 u40 40),Z2159,Z2159⟩,⟨(R u60 Z3003 60),Z7699,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z489,Z5418,Z489,Z489⟩,⟨Z1341,Z6556,Z1341,Z1341⟩,⟨(R u60 Z2261 60),(R (R Z7302 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3462,(R Z7798 u40 40),Z3462,Z3462⟩⟩,⟨⟨Z601,(R (R Z5742 u63 63) u127 127),Z601,Z601⟩,⟨Z1447,(R (R (R Z6764 u16 16) u68 68) u80 80),Z1447,Z1447⟩,⟨(R Z2484 u80 80),(R (R Z7451 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3830⟩,⟨⟨Z968,Z6080,Z968,Z968⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z6862 u40 40) u64 64) u68 68),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2719 113),Z7590,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4936 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z6102,Z980,Z980⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6868 u64 64) u68 68),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u38 Z2750 38),(R Z7605 u40 40),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z287,Z5224,Z287,Z287⟩,⟨(R Z1145 u88 88),Z6362,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2166,(R Z7109 u88 88),Z2166,Z2166⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7711 u40 40) u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z498,(R (R Z5430 u63 63) u127 127),Z498,Z498⟩,⟨Z1348,(R Z6570 u40 40),Z1348,Z1348⟩,⟨Z2281,(R (R Z7335 u40 40) u88 88),Z2281,Z2281⟩,⟨Z3489,(R Z7805 u40 40),Z3489,Z3489⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z5845 u62 62) u126 126),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1460,(R (R (R (R Z6781 u16 16) u68 68) u80 80) u88 88),Z1460,Z1460⟩,⟨(R u113 Z2506 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5036,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R (R Z6174 u16 16) u80 80),Z998,Z998⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z6932 u16 16) u80 80),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7644 u40 40) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z331,Z5298,Z331,Z331⟩,⟨(R Z1199 u88 88),Z6416,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2188,Z7139,Z2188,Z2188⟩,⟨(R (R u60 Z3077 60) u64 64),Z7734,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z522,(R (R Z5501 u62 62) u126 126),Z522,Z522⟩,⟨Z1385,(R Z6606 u40 40),Z1385,Z1385⟩,⟨(R u109 Z2320 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3550,Z7828,Z3550,Z3550⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5970 u16 16) u68 68) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z6806 u68 68) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5087 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,(R (R Z6296 u16 16) u80 80),Z1030,Z1030⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R Z6976 u88 88),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨Z2878,(R (R Z7660 u40 40) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5336,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1216,(R Z6468 u88 88),Z1216,Z1216⟩,⟨Z2224,(R (R Z7191 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3333,Z7754,Z3333,Z3333⟩⟩,⟨⟨Z555,(R (R Z5582 u62 62) u126 126),Z555,Z555⟩,⟨Z1412,(R Z6652 u64 64),Z1412,Z1412⟩,⟨(R u109 Z2359 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3619⟩,⟨⟨Z776,(R Z6002 u68 68),Z776,Z776⟩,⟨(R u29 Z1505 29),(R (R Z6827 u68 68) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2603 113),(R Z7501 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5147 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R (R Z6332 u16 16) u80 80),Z1107,Z1107⟩,⟨(R u45 Z2084 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R (R Z7677 u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z455,(R (R Z5372 u63 63) u127 127),Z455,Z455⟩,⟨(R Z1304 u81 81),(R Z6532 u64 64),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2246,(R Z7257 u40 40),Z2246,Z2246⟩,⟨Z3422,Z7780,Z3422,Z3422⟩⟩,⟨⟨Z575,(R (R Z5661 u62 62) u126 126),Z575,Z575⟩,⟨(R u60 Z1428 60),(R (R Z6736 u68 68) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7438 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3758⟩,⟨⟨(R Z931 u81 81),Z6046,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1580 93),(R Z6850 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2667,Z7554,Z2667,Z2667⟩,(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4947,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z985 u81 81),Z6118,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6872 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2782 u126 126),Z7614,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5245 u62 62) u126 126),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1154,Z6374,Z1154,Z1154⟩,⟨Z2175,(R Z7114 u88 88),Z2175,Z2175⟩,⟨(R Z3051 u127 127),(R Z7717 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z502,(R (R Z5442 u63 63) u127 127),Z502,Z502⟩,⟨Z1355,Z6578,Z1355,Z1355⟩,⟨(R (R Z2293 u100 100) u124 124),Z7351,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3496,(R Z7812 u40 40),Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1464 u124 124),(R (R (R (R Z6785 u16 16) u40 40) u68 68) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2512 113),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5052 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z6202 u40 40),Z1002,Z1002⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6939 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2841,(R Z7648 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z343,Z5313,Z343,Z343⟩,⟨Z1204,Z6426,Z1204,Z1204⟩,⟨Z2199,(R (R Z7151 u40 40) u64 64),Z2199,Z2199⟩,⟨Z3310,(R Z7740 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z539,Z5510,Z539,Z539⟩,⟨Z1391,(R Z6616 u40 40),Z1391,Z1391⟩,⟨(R u109 Z2324 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3570,(R Z7836 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z722,(R Z5978 u68 68),Z722,Z722⟩,⟨(R u93 Z1492 93),(R Z6812 u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2556 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1039 u68 68),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u40 40),Z6995,(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40)⟩,⟨(R Z2889 u88 88),(R (R Z7664 u40 40) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z5345,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1220,(R Z6479 u88 88),Z1220,Z1220⟩,⟨Z2231,(R (R Z7196 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3352,Z7764,Z3352,Z3352⟩⟩,⟨⟨Z559,Z5592,Z559,Z559⟩,⟨Z1416,Z6703,Z1416,Z1416⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3680⟩,⟨⟨(R Z906 u17 17),(R Z6012 u68 68),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1528 93),(R Z6833 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2613 113),(R Z7507 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5189 u63 63) u127 127),Z247,Z247⟩,⟨Z1116,(R (R Z6338 u16 16) u80 80),Z1116,Z1116⟩,⟨(R u109 Z2121 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2982,(R (R Z7684 u64 64) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z471,(R (R Z5406 u62 62) u126 126),Z471,Z471⟩,⟨Z1327,(R Z6540 u40 40),Z1327,Z1327⟩,⟨(R u36 Z2251 36),(R Z7282 u64 64),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3434,Z7785,Z3434,Z3434⟩⟩,⟨⟨Z585,(R (R Z5696 u62 62) u126 126),Z585,Z585⟩,⟨(R u60 Z1432 60),(R Z6742 u68 68),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2467,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2467,Z2467⟩,Z3762⟩,⟨⟨Z936,Z6062,Z936,Z936⟩,⟨(R u93 Z1591 93),(R (R Z6855 u64 64) u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7569 u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(R (R Z4858 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4977 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R Z6138 u40 40),Z990,Z990⟩,⟨Z1758,(R Z6879 u68 68),Z1758,Z1758⟩,⟨(R (R Z2786 u102 102) u126 126),Z7628,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z300,Z5254,Z300,Z300⟩,⟨Z1172,Z6386,Z1172,Z1172⟩,⟨Z2179,Z7124,Z2179,Z2179⟩,⟨(R u60 Z3060 60),Z7721,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z507,(R (R Z5453 u63 63) u127 127),Z507,Z507⟩,⟨Z1359,Z6590,Z1359,Z1359⟩,⟨(R u45 (R Z2312 u37 37) 45),(R Z7370 u40 40),(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,⟨Z3506,(R (R Z7816 u40 40) u64 64),Z3506,Z3506⟩⟩,⟨⟨Z671,(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),Z671,Z671⟩,⟨(R u29 Z1470 29),(R (R (R Z6789 u16 16) u68 68) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4738⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5072 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1006,(R (R Z6236 u16 16) u80 80),Z1006,Z1006⟩,⟨(R u36 Z1826 36),(R (R Z6944 u16 16) u80 80),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7652 u40 40) u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z350 u103 103),Z5321,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1208,(R Z6446 u64 64),Z1208,Z1208⟩,⟨Z2209,Z7156,Z2209,Z2209⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7744 u40 40),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z544,(R (R Z5531 u63 63) u127 127),Z544,Z544⟩,⟨Z1396,(R Z6624 u40 40),Z1396,Z1396⟩,⟨Z2329,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2329,Z2329⟩,⟨Z3589,(R Z7841 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z747 u16 16),(R Z5986 u68 68),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z6819 u68 68) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2575,(R (R Z7484 u16 16) u80 80),Z2575,Z2575⟩,Z4785⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5121,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u93 Z1070 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u40 40),(R Z7008 u64 64),(R (R u39 (R Z1999 u37 37) 39) u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40)⟩,⟨(R u49 Z2895 49),(R Z7668 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z5352,(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1254,Z6498,Z1254,Z1254⟩,⟨Z2237,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2237,Z2237⟩,⟨Z3375,(R Z7771 u40 40),Z3375,Z3375⟩⟩,⟨⟨Z563,(R (R Z5606 u62 62) u126 126),Z563,Z563⟩,⟨(R u60 Z1420 60),(R Z6721 u68 68),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3715⟩,⟨⟨Z921,(R Z6020 u68 68),Z921,Z921⟩,⟨(R u93 Z1534 93),(R (R Z6840 u40 40) u68 68),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2617 113),Z7517,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4824 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u38 Z263 38),Z5196,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1127,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1127,Z1127⟩,⟨Z2136,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2136,Z2136⟩,⟨(R Z2996 u124 124),(R Z7696 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z483,(R (R Z5413 u62 62) u126 126),Z483,Z483⟩,⟨Z1333,Z6548,Z1333,Z1333⟩,⟨Z2255,(R (R (R Z7299 u16 16) u40 40) u80 80),Z2255,Z2255⟩,⟨Z3455,Z7792,Z3455,Z3455⟩⟩,⟨⟨(R Z591 u16 16),Z5734,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1442,(R (R Z6756 u40 40) u68 68),Z1442,Z1442⟩,⟨Z2475,(R (R Z7447 u16 16) u80 80),Z2475,Z2475⟩,Z3774⟩,⟨⟨(R Z960 u17 17),Z6074,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1627 u16 16),(R (R Z6859 u40 40) u68 68),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2708 113),Z7582,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4897 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4991,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z994,Z6154,Z994,Z994⟩,⟨(R (R Z1762 u97 97) u100 100),Z6891,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2820,(R Z7638 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z5266 u62 62) u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1195 u88 88),Z6408,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2184,(R Z7129 u40 40),Z2184,Z2184⟩,⟨(R u60 Z3067 60),Z7730,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z511,(R (R Z5492 u62 62) u126 126),Z511,Z511⟩,⟨Z1380,(R Z6598 u64 64),Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z7394 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3540,Z7820,Z3540,Z3540⟩⟩,⟨⟨(R Z695 u16 16),(R Z5960 u68 68),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1484 93),(R Z6793 u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2532 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4752⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5077,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1014,(R Z6262 u40 40),Z1014,Z1014⟩,⟨(R u36 Z1833 36),Z6952,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2871,(R Z7656 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z354,Z5328,Z354,Z354⟩,⟨Z1212,(R Z6460 u88 88),Z1212,Z1212⟩,⟨Z2219,(R Z7169 u64 64),Z2219,Z2219⟩,⟨Z3318,Z7748,Z3318,Z3318⟩⟩,⟨⟨Z548,Z5568,Z548,Z548⟩,⟨Z1408,Z6636,Z1408,Z1408⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3614,(R Z7851 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R Z771 u80 80),(R Z5994 u68 68),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,(R (R Z6823 u68 68) u88 88),Z1500,Z1500⟩,⟨(R u49 Z2588 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4795⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5137 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z7026 u64 64),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u113 Z2933 113),(R Z7673 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z5366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z6508,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,(R Z7233 u88 88),Z2241,Z2241⟩,⟨Z3395,(R (R Z7775 u40 40) u64 64),Z3395,Z3395⟩⟩,⟨⟨Z568,(R (R Z5645 u62 62) u126 126),Z568,Z568⟩,⟨Z1424,(R (R Z6730 u64 64) u68 68),Z1424,Z1424⟩,⟨Z2435,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2435,Z2435⟩,Z3735⟩,⟨⟨Z926,Z6030,Z926,Z926⟩,⟨(R u29 Z1556 29),(R Z6844 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 Z2646 60),Z7534,(R u60 Z2646 60),(R u60 Z2646 60)⟩,(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨Z276,(R (R Z5206 u62 62) u126 126),Z276,Z276⟩,⟨Z1140,Z6350,Z1140,Z1140⟩,⟨Z2161,Z7100,Z2161,Z2161⟩,⟨(R u60 Z3009 60),Z7703,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z491,Z5420,Z491,Z491⟩,⟨Z1343,Z6560,Z1343,Z1343⟩,⟨(R u60 (R u36 Z2262 36) 60),(R (R Z7303 u16 16) u80 80),(R u60 (R u36 Z2262 36) 60),(R u60 (R u36 Z2262 36) 60)⟩,⟨Z3463,(R Z7799 u40 40),Z3463,Z3463⟩⟩,⟨⟨Z607,(R (R Z5746 u63 63) u127 127),Z607,Z607⟩,⟨Z1450,(R Z6772 u68 68),Z1450,Z1450⟩,⟨(R Z2485 u80 80),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3832⟩,⟨⟨Z969,Z6082,Z969,Z969⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6863 u68 68),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2726 113),Z7592,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4919 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4939,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,Z6106,Z981,Z981⟩,⟨(R Z1654 u88 88),(R Z6869 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2764,(R Z7607 u40 40),Z2764,Z2764⟩⟩,⟨⟨Z290,(R (R Z5233 u62 62) u126 126),Z290,Z290⟩,⟨Z1146,Z6364,Z1146,Z1146⟩,⟨Z2170,(R (R Z7110 u40 40) u88 88),Z2170,Z2170⟩,⟨(R (R Z3048 u124 124) u127 127),Z7712,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z499,Z5437,Z499,Z499⟩,⟨Z1349,(R Z6572 u40 40),Z1349,Z1349⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7342 u64 64) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3491,(R Z7806 u40 40),Z3491,Z3491⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z5848 u62 62) u126 126),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R Z1461 u124 124),(R (R (R Z6782 u16 16) u68 68) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2507 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5041 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z6178,Z999,Z999⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7645 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z332,(R (R Z5302 u63 63) u127 127),Z332,Z332⟩,⟨Z1200,(R Z6418 u40 40),Z1200,Z1200⟩,⟨Z2189,(R Z7145 u40 40),Z2189,Z2189⟩,⟨(R (R u60 Z3078 60) u64 64),Z7735,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z524,(R (R Z5504 u62 62) u126 126),Z524,Z524⟩,⟨Z1388,(R Z6608 u40 40),Z1388,Z1388⟩,⟨(R u109 Z2321 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3564,Z7830,Z3564,Z3564⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z5972 u16 16) u68 68) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),(R Z6807 u68 68),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2553 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5089,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R (R Z6298 u16 16) u80 80),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u38 Z1941 38),(R (R Z6981 u64 64) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2880,(R (R Z7661 u40 40) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5339 u63 63) u127 127),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1217,(R Z6470 u88 88),Z1217,Z1217⟩,⟨Z2225,(R (R Z7193 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3335,Z7755,Z3335,Z3335⟩⟩,⟨⟨Z556,(R (R Z5583 u63 63) u127 127),Z556,Z556⟩,⟨Z1413,Z6656,Z1413,Z1413⟩,⟨(R u109 Z2362 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3620⟩,⟨⟨Z883,(R Z6004 u68 68),Z883,Z883⟩,⟨(R u29 Z1506 29),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2604 113),(R Z7503 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4806⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5176 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R (R Z6334 u16 16) u80 80),Z1108,Z1108⟩,⟨(R u109 Z2110 109),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2950 60),(R Z7678 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z459,Z5399,Z459,Z459⟩,⟨Z1307,Z6534,Z1307,Z1307⟩,⟨(R u60 Z2248 60),Z7259,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3427,(R Z7781 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z579,(R (R Z5662 u63 63) u127 127),Z579,Z579⟩,⟨(R u60 Z1429 60),(R Z6738 u68 68),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7439 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3759⟩,⟨⟨(R Z932 u81 81),Z6050,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1581 93),(R Z6851 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7556 u64 64),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4951 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z986 u81 81),(R Z6122 u88 88),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6873 u64 64) u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2783 u102 102),Z7616,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z5246 u63 63) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1155,Z6376,Z1155,Z1155⟩,⟨Z2176,(R (R Z7117 u64 64) u88 88),Z2176,Z2176⟩,⟨(R u60 Z3054 60),Z7718,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z503,Z5448,Z503,Z503⟩,⟨Z1356,Z6580,Z1356,Z1356⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7352 u64 64),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3498,(R Z7813 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5864 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1465 u124 124),(R (R (R Z6786 u16 16) u68 68) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2515 113),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3881⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1003,Z6208,Z1003,Z1003⟩,⟨(R u36 Z1820 36),(R (R Z6940 u16 16) u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2844,(R Z7649 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z347,Z5314,Z347,Z347⟩,⟨Z1205,Z6434,Z1205,Z1205⟩,⟨Z2203,Z7152,Z2203,Z2203⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7741 u40 40),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z541,Z5514,Z541,Z541⟩,⟨Z1393,(R Z6618 u40 40),Z1393,Z1393⟩,⟨(R u109 Z2325 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3572,Z7838,Z3572,Z3572⟩⟩,⟨⟨Z724,(R Z5980 u68 68),Z724,Z724⟩,⟨(R u93 Z1493 93),(R Z6815 u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4773⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5111,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1040 u68 68) u88 88),(R (R Z6308 u16 16) u80 80),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u40 40),(R Z7001 u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40)⟩,⟨(R Z2891 u88 88),(R (R Z7665 u40 40) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z5347,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1221,(R (R Z6490 u64 64) u88 88),Z1221,Z1221⟩,⟨Z2232,(R (R Z7197 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3355,(R Z7765 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z560,(R (R Z5596 u62 62) u126 126),Z560,Z560⟩,⟨(R u60 Z1417 60),(R Z6713 u68 68),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3684⟩,⟨⟨(R Z907 u17 17),(R Z6014 u68 68),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1529 93),(R Z6834 u68 68),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2614 113),(R Z7509 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4814⟩⟩,⟨⟨⟨(R u38 Z256 38),(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1118,(R (R Z6340 u16 16) u80 80),Z1118,Z1118⟩,⟨(R u109 Z2122 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7686 u64 64) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z472,(R (R Z5407 u63 63) u127 127),Z472,Z472⟩,⟨Z1328,Z6542,Z1328,Z1328⟩,⟨(R u60 Z2252 60),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3451,(R Z7786 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5697 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z6747 u64 64) u68 68),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2469,(R (R Z7444 u16 16) u80 80),Z2469,Z2469⟩,Z3763⟩,⟨⟨Z941,Z6064,Z941,Z941⟩,⟨(R u93 Z1593 93),(R (R Z6856 u40 40) u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2679 u100 100) u124 124),(R (R Z7570 u40 40) u88 88),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,(R (R Z4887 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4978 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z991,(R Z6140 u40 40),Z991,Z991⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R Z6880 u64 64) u68 68),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2787,(R Z7629 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z308,(R (R Z5256 u62 62) u126 126),Z308,Z308⟩,⟨Z1190,(R Z6398 u64 64),Z1190,Z1190⟩,⟨Z2180,Z7125,Z2180,Z2180⟩,⟨(R u60 Z3061 60),(R Z7722 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z508,Z5460,Z508,Z508⟩,⟨Z1360,Z6592,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z7372 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3512,(R (R Z7817 u40 40) u64 64),Z3512,Z3512⟩⟩,⟨⟨(R Z692 u16 16),(R Z5954 u68 68),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1473 29),(R (R (R Z6790 u16 16) u68 68) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4744⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5073,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1007,Z6238,Z1007,Z1007⟩,⟨(R u36 Z1827 36),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2867,(R Z7653 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z351 u103 103),Z5322,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1209,(R Z6452 u88 88),Z1209,Z1209⟩,⟨Z2212,Z7159,Z2212,Z2212⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7745 u40 40),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z545,Z5535,Z545,Z545⟩,⟨Z1402,(R (R Z6626 u40 40) u64 64),Z1402,Z1402⟩,⟨(R u45 Z2330 45),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3594,(R Z7842 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z748 u16 16),(R Z5988 u68 68),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z6820 u68 68) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4786⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5126 u63 63) u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u93 Z1076 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u40 40),(R Z7011 u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40)⟩,⟨(R u113 Z2921 113),(R Z7669 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z5358,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z6500,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,(R Z7203 u88 88),Z2238,Z2238⟩,⟨Z3382,(R Z7772 u40 40),Z3382,Z3382⟩⟩,⟨⟨Z564,(R (R Z5607 u63 63) u127 127),Z564,Z564⟩,⟨Z1421,(R Z6722 u68 68),Z1421,Z1421⟩,⟨(R u109 Z2409 109),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3716⟩,⟨⟨Z922,(R Z6024 u68 68),Z922,Z922⟩,⟨Z1553,(R Z6841 u68 68),Z1553,Z1553⟩,⟨Z2626,(R Z7521 u64 64),Z2626,Z2626⟩,(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5197,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1128,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1128,Z1128⟩,⟨Z2150,Z7082,Z2150,Z2150⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7697 u40 40),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z486,(R (R Z5414 u63 63) u127 127),Z486,Z486⟩,⟨Z1335,Z6552,Z1335,Z1335⟩,⟨(R u60 (R u36 Z2256 36) 60),(R (R Z7300 u16 16) u80 80),(R u60 (R u36 Z2256 36) 60),(R u60 (R u36 Z2256 36) 60)⟩,⟨Z3458,(R Z7793 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z594,(R (R Z5736 u62 62) u126 126),Z594,Z594⟩,⟨Z1444,(R Z6758 u68 68),Z1444,Z1444⟩,⟨Z2478,(R (R Z7448 u16 16) u80 80),Z2478,Z2478⟩,Z3823⟩,⟨⟨(R Z962 u17 17),Z6076,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1628 u64 64),(R (R Z6860 u40 40) u68 68),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2713 113),Z7588,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4899 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4997,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z995,Z6155,Z995,Z995⟩,⟨Z1765,Z6892,Z1765,Z1765⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7639 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z321,(R (R Z5267 u63 63) u127 127),Z321,Z321⟩,⟨(R Z1196 u88 88),Z6410,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2185,Z7130,Z2185,Z2185⟩,⟨(R u60 Z3068 60),(R Z7731 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z512,(R (R Z5493 u63 63) u127 127),Z512,Z512⟩,⟨Z1381,(R Z6600 u64 64),Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3545,Z7821,Z3545,Z3545⟩⟩,⟨⟨Z696,(R Z5962 u68 68),Z696,Z696⟩,⟨(R u93 Z1485 93),(R Z6801 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4753⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5081,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1017,Z6268,Z1017,Z1017⟩,⟨(R u36 Z1834 36),(R Z6973 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2872,(R Z7657 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z356,Z5329,Z356,Z356⟩,⟨Z1213,(R (R Z6462 u40 40) u88 88),Z1213,Z1213⟩,⟨Z2220,Z7170,Z2220,Z2220⟩,⟨Z3319,Z7749,Z3319,Z3319⟩⟩,⟨⟨Z550,(R (R Z5570 u62 62) u126 126),Z550,Z550⟩,⟨Z1409,Z6640,Z1409,Z1409⟩,⟨(R u45 Z2336 45),(R (R Z7416 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3615,(R Z7852 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R Z772 u80 80),(R Z5996 u68 68),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z6824 u68 68) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2590 49),Z7490,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4797 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1088 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R Z7069 u16 16) u80 80),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u113 Z2934 113),(R Z7674 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),Z5368,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z6512,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,(R (R Z7237 u64 64) u88 88),Z2242,Z2242⟩,⟨Z3399,Z7776,Z3399,Z3399⟩⟩,⟨⟨Z569,(R (R Z5648 u62 62) u126 126),Z569,Z569⟩,⟨Z1425,(R (R (R Z6733 u16 16) u68 68) u80 80),Z1425,Z1425⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7435 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3738⟩,⟨⟨Z927,Z6034,Z927,Z927⟩,⟨(R u29 Z1564 29),(R (R Z6847 u64 64) u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u36 Z2647 36),Z7547,(R u36 Z2647 36),(R u36 Z2647 36)⟩,(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨Z281,(R (R Z5207 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1142 u88 88),(R Z6354 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2162,Z7101,Z2162,Z2162⟩,⟨Z3041,(R Z7704 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z492,Z5426,Z492,Z492⟩,⟨Z1344,Z6564,Z1344,Z1344⟩,⟨Z2269,(R (R Z7305 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3464,(R Z7801 u40 40),Z3464,Z3464⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z5749 u63 63) u127 127),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1451,(R (R Z6778 u64 64) u68 68),Z1451,Z1451⟩,⟨(R Z2486 u80 80),(R (R (R Z7453 u16 16) u40 40) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3854⟩,⟨⟨Z970,Z6086,Z970,Z970⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6864 u68 68),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2731,Z7593,Z2731,Z2731⟩,(R (R Z4920 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4940,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z983 u81 81),(R (R Z6110 u16 16) u80 80),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1655 u80 80),(R Z6870 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2773,(R Z7608 u40 40),Z2773,Z2773⟩⟩,⟨⟨Z294,(R (R Z5234 u63 63) u127 127),Z294,Z294⟩,⟨(R Z1147 u88 88),Z6366,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2171,(R Z7111 u88 88),Z2171,Z2171⟩,⟨(R Z3049 u124 124),Z7715,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z500,Z5439,Z500,Z500⟩,⟨Z1353,Z6574,Z1353,Z1353⟩,⟨(R Z2291 u124 124),Z7344,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3493,(R Z7808 u40 40),Z3493,Z3493⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z5852 u62 62) u63 63) u126 126) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1462 u124 124),(R (R (R Z6783 u16 16) u68 68) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2508 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5042,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,Z6194,Z1000,Z1000⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z6937 u16 16) u80 80),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7646 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z334,(R (R Z5309 u63 63) u127 127),Z334,Z334⟩,⟨Z1202,(R Z6420 u40 40),Z1202,Z1202⟩,⟨Z2197,(R Z7147 u40 40),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7736,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z531,(R (R Z5505 u63 63) u127 127),Z531,Z531⟩,⟨Z1389,(R Z6612 u40 40),Z1389,Z1389⟩,⟨(R u109 Z2322 109),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3566,(R Z7831 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z720 u80 80),(R Z5974 u68 68),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),(R Z6808 u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2554 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5100 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1037 u88 88),(R (R Z6300 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u38 Z1943 38),Z6992,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2883,(R (R Z7662 u40 40) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5340,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1218,(R Z6472 u88 88),Z1218,Z1218⟩,⟨Z2229,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2229,Z2229⟩,⟨Z3339,(R Z7758 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z557,(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),Z557,Z557⟩,⟨Z1414,Z6658,Z1414,Z1414⟩,⟨Z2382,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2382,Z2382⟩,Z3672⟩,⟨⟨Z894,(R Z6006 u68 68),Z894,Z894⟩,⟨(R u29 Z1508 29),(R (R Z6831 u40 40) u68 68),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2605 113),(R Z7505 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4809⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5177 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,(R (R Z6335 u16 16) u80 80),Z1111,Z1111⟩,⟨(R u109 Z2115 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2961 60),(R (R Z7681 u64 64) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z460,(R (R Z5401 u62 62) u126 126),Z460,Z460⟩,⟨Z1321,Z6536,Z1321,Z1321⟩,⟨Z2249,(R Z7267 u40 40),Z2249,Z2249⟩,⟨Z3432,Z7782,Z3432,Z3432⟩⟩,⟨⟨Z580,(R (R Z5691 u62 62) u126 126),Z580,Z580⟩,⟨Z1430,(R Z6739 u68 68),Z1430,Z1430⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7441 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3760⟩,⟨⟨(R Z933 u81 81),(R Z6054 u88 88),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1582 93),(R Z6852 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2676 u124 124),(R Z7565 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z4855⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4964 u62 62) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z988 u81 81),Z6130,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1712,(R Z6875 u68 68),Z1712,Z1712⟩,⟨(R (R Z2784 u102 102) u126 126),Z7620,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R Z298 u102 102),Z5247,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1158,Z6378,Z1158,Z1158⟩,⟨Z2177,Z7121,Z2177,Z2177⟩,⟨(R u60 Z3055 60),Z7719,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z504,Z5450,Z504,Z504⟩,⟨Z1357,Z6586,Z1357,Z1357⟩,⟨(R u45 Z2297 45),(R Z7354 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3500,(R (R Z7814 u40 40) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5865 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R (R (R Z6787 u16 16) u68 68) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z4733⟩⟩,⟨⟨⟨Z88,Z5058,Z88,Z88⟩,⟨Z1004,Z6210,Z1004,Z1004⟩,⟨(R u36 Z1821 36),(R (R Z6941 u16 16) u80 80),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2847,(R Z7650 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z348 u103 103),Z5316,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1206,Z6440,Z1206,Z1206⟩,⟨Z2204,Z7154,Z2204,Z2204⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7742 u40 40),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z542,Z5517,Z542,Z542⟩,⟨Z1394,(R Z6620 u40 40),Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3575,(R Z7839 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5982 u68 68) u88 88),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z6817 u64 64) u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2558 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z5113 u62 62) u126 126),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z6310 u16 16) u80 80),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u39 Z1996 39),Z7002,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2892 u88 88),(R (R (R Z7666 u40 40) u64 64) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5350 u62 62) u126 126),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1223,Z6494,Z1223,Z1223⟩,⟨Z2235,(R (R Z7199 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3357,(R Z7767 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z561,(R (R Z5597 u63 63) u127 127),Z561,Z561⟩,⟨Z1418,(R (R (R Z6716 u16 16) u68 68) u80 80),Z1418,Z1418⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3708⟩,⟨⟨(R Z908 u17 17),(R Z6016 u68 68),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1531 93),(R (R Z6838 u64 64) u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2615 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4815⟩⟩,⟨⟨⟨Z261,Z5193,Z261,Z261⟩,⟨Z1119,(R (R Z6342 u16 16) u80 80),Z1119,Z1119⟩,⟨(R u109 Z2128 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7687 u64 64) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z475,Z5408,Z475,Z475⟩,⟨Z1330,Z6544,Z1330,Z1330⟩,⟨(R u36 Z2253 36),(R (R Z7296 u16 16) u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3452,Z7787,Z3452,Z3452⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5704 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1440,(R (R (R Z6749 u16 16) u68 68) u80 80),Z1440,Z1440⟩,⟨Z2472,(R (R (R Z7445 u16 16) u40 40) u80 80),Z2472,Z2472⟩,Z3764⟩,⟨⟨(R Z957 u17 17),Z6066,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1604 u127 127),(R (R Z6857 u40 40) u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z7571 u88 88),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,(R (R Z4888 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4979,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z6142,Z992,Z992⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R Z6886 u16 16) u80 80),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u39 Z2797 39),(R Z7636 u88 88),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z5257 u63 63) u127 127),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1191,(R Z6402 u88 88),Z1191,Z1191⟩,⟨Z2182,Z7126,Z2182,Z2182⟩,⟨(R u60 Z3062 60),(R Z7726 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z509,(R (R Z5462 u62 62) u126 126),Z509,Z509⟩,⟨Z1368,Z6594,Z1368,Z1368⟩,⟨(R u109 Z2314 109),(R Z7382 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3528,Z7818,Z3528,Z3528⟩⟩,⟨⟨(R Z693 u16 16),(R Z5956 u68 68),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1476 29),(R (R (R Z6791 u16 16) u68 68) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2529 49),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5074,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1008,Z6254,Z1008,Z1008⟩,⟨(R u36 Z1828 36),Z6950,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2868,(R Z7654 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z352 u103 103),Z5323,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1210,(R Z6454 u88 88),Z1210,Z1210⟩,⟨Z2217,Z7161,Z2217,Z2217⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7746 u40 40),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z546,Z5538,Z546,Z546⟩,⟨Z1406,Z6630,Z1406,Z1406⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7412 u16 16) u80 80),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3595,(R Z7845 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z750,(R Z5990 u68 68),Z750,Z750⟩,⟨(R u93 Z1498 93),(R (R (R Z6821 u40 40) u68 68) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2586 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4787⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5132,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u93 Z1077 93),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2076,Z7016,Z2076,Z2076⟩,⟨(R u113 Z2927 113),(R Z7671 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5361 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R Z6502 u40 40),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,(R Z7227 u88 88),Z2239,Z2239⟩,⟨Z3392,(R Z7773 u40 40),Z3392,Z3392⟩⟩,⟨⟨Z565,(R (R Z5636 u62 62) u126 126),Z565,Z565⟩,⟨(R u60 Z1422 60),(R (R Z6723 u40 40) u68 68),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2412 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3719⟩,⟨⟨Z923,(R (R Z6026 u64 64) u68 68),Z923,Z923⟩,⟨(R u29 Z1554 29),(R Z6842 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2628,Z7522,Z2628,Z2628⟩,Z4827⟩⟩,⟨⟨⟨Z268,Z5203,Z268,Z268⟩,⟨Z1138,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1138,Z1138⟩,⟨Z2151,(R Z7095 u88 88),Z2151,Z2151⟩,⟨Z2999,Z7698,Z2999,Z2999⟩⟩,⟨⟨Z488,(R (R (R (R Z5417 u62 62) u63 63) u126 126) u127 127),Z488,Z488⟩,⟨Z1336,Z6554,Z1336,Z1336⟩,⟨(R u60 (R u36 Z2259 36) 60),(R (R Z7301 u16 16) u80 80),(R u60 (R u36 Z2259 36) 60),(R u60 (R u36 Z2259 36) 60)⟩,⟨Z3460,(R Z7797 u40 40),Z3460,Z3460⟩⟩,⟨⟨Z595,(R (R Z5741 u62 62) u126 126),Z595,Z595⟩,⟨Z1445,(R (R Z6763 u64 64) u68 68),Z1445,Z1445⟩,⟨(R Z2483 u80 80),(R (R Z7449 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3829⟩,⟨⟨Z967,Z6078,Z967,Z967⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6861 u40 40) u68 68),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2714 113),(R Z7589 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4900 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5001 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,Z6156,Z996,Z996⟩,⟨(R u39 (R u36 Z1770 36) 39),Z6894,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R Z2835 u127 127),(R Z7641 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z328,(R (R Z5296 u62 62) u126 126),Z328,Z328⟩,⟨(R Z1197 u88 88),Z6412,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2186,Z7131,Z2186,Z2186⟩,⟨(R u60 Z3072 60),(R Z7732 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z518,(R (R Z5497 u62 62) u126 126),Z518,Z518⟩,⟨Z1383,(R Z6602 u40 40),Z1383,Z1383⟩,⟨(R u109 Z2318 109),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3546,(R Z7822 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z714,(R Z5964 u68 68),Z714,Z714⟩,⟨(R u93 Z1486 93),(R Z6803 u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4755⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5084,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1019,Z6270,Z1019,Z1019⟩,⟨(R u36 Z1838 36),(R (R Z6974 u40 40) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2874,(R Z7658 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z359,Z5333,Z359,Z359⟩,⟨Z1214,(R (R Z6464 u40 40) u88 88),Z1214,Z1214⟩,⟨Z2222,(R (R Z7173 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3320,Z7750,Z3320,Z3320⟩⟩,⟨⟨Z551,(R (R Z5576 u63 63) u127 127),Z551,Z551⟩,⟨Z1410,Z6644,Z1410,Z1410⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7417 u16 16) u80 80),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3617⟩,⟨⟨(R Z773 u80 80),(R (R Z5998 u40 40) u68 68),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z6825 u68 68) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2591 49),Z7495,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1091 u81 81),(R (R Z6328 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u113 Z2939 113),(R Z7675 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),Z5369,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z6523,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2243,(R Z7247 u64 64),Z2243,Z2243⟩,⟨Z3413,Z7777,Z3413,Z3413⟩⟩,⟨⟨Z573,(R (R Z5649 u63 63) u127 127),Z573,Z573⟩,⟨(R u60 Z1426 60),(R Z6734 u68 68),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3739⟩,⟨⟨Z929,Z6038,Z929,Z929⟩,⟨(R u29 Z1565 29),(R (R Z6848 u40 40) u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 (R u36 Z2648 36) 60),Z7552,(R u60 (R u36 Z2648 36) 60),(R u60 (R u36 Z2648 36) 60)⟩,Z4838⟩⟩,⟨⟨⟨Z284,Z5211,Z284,Z284⟩,⟨(R Z1143 u88 88),Z6358,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2164,(R Z7106 u64 64),Z2164,Z2164⟩,⟨Z3045,(R Z7708 u40 40),Z3045,Z3045⟩⟩,⟨⟨Z496,Z5427,Z496,Z496⟩,⟨Z1345,(R Z6566 u64 64),Z1345,Z1345⟩,⟨Z2272,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2272,Z2272⟩,⟨Z3467,(R Z7803 u40 40),Z3467,Z3467⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1453,(R (R (R Z6779 u16 16) u68 68) u80 80),Z1453,Z1453⟩,⟨(R Z2487 u80 80),(R (R Z7454 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3860⟩,⟨⟨Z972,Z6090,Z972,Z972⟩,⟨Z1639,(R Z6865 u68 68),Z1639,Z1639⟩,⟨Z2734,(R Z7596 u64 64),Z2734,Z2734⟩,Z4932⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28604 ok28604)
