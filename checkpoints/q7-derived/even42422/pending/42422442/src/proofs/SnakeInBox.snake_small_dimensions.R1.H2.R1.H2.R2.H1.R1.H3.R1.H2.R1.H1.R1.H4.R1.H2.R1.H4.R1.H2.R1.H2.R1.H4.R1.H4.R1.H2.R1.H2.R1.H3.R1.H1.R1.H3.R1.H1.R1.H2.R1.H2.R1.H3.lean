import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s40026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 8560027918612425900046) (lf 57349)) (node (lf 57727649128457) (lf 107214597963816) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575601) (lf 16107110512) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348688) (lf 1071941933398343700) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 4899282953) (lf 3309873) (lf 91269531746326) (lf 4899282953)) (node (lf 8781442908838841073806) (lf 1080969471201927232) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035271) (lf 1135023662652096552) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 1044931880975925296) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946329107) (lf 3473755) (lf 7305739406784581795878) (lf 1946329107)) (node (lf 9002857885867424645268) (lf 94568469331996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353741) (lf 900819989085880374) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438291535) (lf 1108013062084804712) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1288081174635397134) (lf 11543273516) (lf 127556503011396) (lf 1288081174635397134)) (node (lf 417835) (lf 123157382692916) (lf 417835) (lf 417835)) (node (lf 15101239497) (lf 1130534357481406472) (lf 15101239497) (lf 15101239497)) (node (lf 1135041812513980596) (lf 7305739390291907379208) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1335443) (lf 3227913) (lf 7305739393590442262542) (lf 1335443)) (node (lf 11068316686594672508964) (lf 783720896249823267) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 46734412128261) (lf 7527136358968959959068) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 1071941933532561430) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 9076734915458884042774) (lf 7453250302387237781643)) (node (lf 11216124826914795126824) (lf 1080973874818842696) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15772262603) (lf 7527091331768779194412) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 1071957876786708536) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 954848892909928580) (lf 3228009) (lf 7674674293757002055728) (lf 954848892909928580)) (node (lf 105015777091751) (lf 11677319208) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 963880277192065096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 76974940848136) (lf 1974385) (lf 1974385))) (node (node (lf 1351717) (lf 13691543628) (lf 134156391448686) (lf 1351717)) (node (lf 2056347) (lf 109964048269376) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 1130504670935449612) (lf 1810587) (lf 1810587)) (node (lf 140204310323415) (lf 114358336749576) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 134149948997646) (lf 11074084997)) (node (lf 11611185293) (lf 900815593925050414) (lf 11611185293) (lf 11611185293)) (node (lf 47834058006599) (lf 819750793317302312) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 1098968479434702884) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 3342663) (lf 7231916400593078714404) (lf 112710479093893)) (node (lf 16308936883) (lf 116561319460942) (lf 16308936883) (lf 16308936883)) (node (lf 14027432077) (lf 9371765740242601426990) (lf 14027432077) (lf 14027432077)) (node (lf 15772246187) (lf 1107993270875504708) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782145159) (lf 3309943) (lf 127555160834096) (lf 118209782145159)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803989) (lf 9372026969911710318676) (lf 14832803989) (lf 14832803989)) (node (lf 16175145169) (lf 7674521149379438624776) (lf 16175145169) (lf 16175145169))) (node (node (lf 30239724216359) (lf 16107724912) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 138551887888456) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 698140415144149006) (lf 8389369941) (lf 8389369941)) (node (lf 1693419988130267192) (lf 82472767504396) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 7674737328758622568468) (lf 2617434119)) (node (lf 97318524510375) (lf 963869282075697204) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259987013) (lf 1144014369366392872) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1071947981182058534) (lf 7986815079) (lf 7986815079))) (node (node (lf 95667109314694) (lf 3162451) (lf 8560181053094384680996) (lf 95667109314694)) (node (lf 101716973740197) (lf 1144030866671910996) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 1135002771931463726) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980222125) (lf 13288562758) (lf 16980222125) (lf 16980222125))) (node (node (lf 1286173) (lf 3506557) (lf 9002947957855609290808) (lf 1286173)) (node (lf 66524816023593) (lf 112161863598126) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511432038389123694614) (lf 1130493675550572552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329415253) (lf 7674593206973476683784) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 22542605918217) (lf 900827138327379996) (lf 22542605918217) (lf 22542605918217)) (node (lf 1040447) (lf 17046683726) (lf 1040447) (lf 1040447)) (node (lf 6510338135) (lf 10403037198) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054572732) (lf 8560181039900245147660) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 6789149494732342476814) (lf 1106053)) (node (lf 3154485291) (lf 112163272884264) (lf 3154485291) (lf 3154485291)) (node (lf 1597507) (lf 17046683768) (lf 1597507) (lf 1597507)) (node (lf 193520556802128) (lf 16845537300) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 109960357789828) (lf 3522869) (lf 7231952421693516349462) (lf 109960357789828)) (node (lf 1450033) (lf 1135012670153392192) (lf 1450033) (lf 1450033)) (node (lf 128106595147913) (lf 131949449314344) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1130537658700693552) (lf 1908841) (lf 1908841))) (node (node (lf 3557007381) (lf 3375457) (lf 9002839861568947552294) (lf 3557007381)) (node (lf 65424767508519) (lf 105563585773596) (lf 65424767508519) (lf 65424767508519)) (node (lf 131956429430988) (lf 918834387595395126) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192090799) (lf 1099009161364930670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15033958556) (lf 13087653934) (lf 8781695123058330501190) (lf 15033958556)) (node (lf 1548459) (lf 139650057355316) (lf 1548459) (lf 1548459)) (node (lf 15034138824) (lf 16845438984) (lf 15034138824) (lf 15034138824)) (node (lf 2023543) (lf 9002839845076273135624) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3195149) (lf 9076626824669780443150) (lf 872488965)) (node (lf 11068316686594672459788) (lf 900814494413422636) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 97926681115941660810297348) (lf 8855355975473992138780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 10067337238) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888517) (lf 3522881) (lf 9076870023447705403414) (lf 24740957888517)) (node (lf 106114751783085) (lf 1144024264971190339) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388921925) (lf 7896107278036934131756) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110461640) (lf 1130538758749208632) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1237015) (lf 3244399) (lf 9076626843361478115376) (lf 1237015)) (node (lf 135802102669479) (lf 13422362664) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045637) (lf 8855401035659521736776) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129454063665) (lf 6789041405042750504968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88253503491431971867082756) (lf 639043) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575901) (lf 117660629778496) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 936833944040112140) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365782) (lf 127552476479496) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 6789140490831622602772) (lf 13221601413)) (node (lf 26941189349391) (lf 95668451000366) (lf 26941189349391) (lf 26941189349391)) (node (lf 98531217821735768159698950) (lf 963865983540641832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 792724804284579878) (lf 1908965) (lf 1908965))) (node (node (lf 918820095354028164) (lf 3375437) (lf 96768029491236) (lf 918820095354028164)) (node (lf 1482805) (lf 13087211598) (lf 1482805) (lf 1482805)) (node (lf 44535523139655) (lf 7822320302841473335342) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980467917) (lf 16845930564) (lf 16980467917) (lf 16980467917))) (node (node (lf 963870385950048390) (lf 3424633) (lf 135251742343216) (lf 963870385950048390)) (node (lf 4362543159) (lf 11543363628) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 85221681618958) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367650955440) (lf 6125057697579801018376) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88859811120685952352403462) (lf 1597560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 792718756098211854) (lf 8389369885) (lf 8389369885)) (node (lf 1007731) (lf 7305649320498383061004) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 127553281785876) (lf 10134560903)) (node (lf 97318524477583) (lf 107214464286772) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259986953) (lf 918844280247222312) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1107976778201088038) (lf 7449927751) (lf 7449927751))) (node (node (lf 11678113926) (lf 3424597) (lf 9076843009546522525732) (lf 11678113926)) (node (lf 103916265447589) (lf 1135024766928781398) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192783) (lf 819754096281436212) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063197843628) (lf 1071971070926241872) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 10537312397) (lf 3408255) (lf 127555697705016) (lf 10537312397)) (node (lf 105565532897460) (lf 123156980039726) (lf 105565532897460) (lf 105565532897460)) (node (lf 14967038151) (lf 1130500272620437512) (lf 14967038151) (lf 14967038151)) (node (lf 66528305913909) (lf 9076545756577952743432) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 57727649128487) (lf 954870333855924252) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819292335) (lf 14228062292) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 747682760227078164) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902529086) (lf 8559955861018387841038) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 8781397854696597929998) (lf 1597573)) (node (lf 15772000427) (lf 123158389325864) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 918820090991149084) (lf 680003) (lf 680003)) (node (lf 843877) (lf 792718756635082774) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3506487) (lf 9002839852772854530070) (lf 1006739467)) (node (lf 35737416622121) (lf 918844280247222307) (lf 35737416622121) (lf 35737416622121)) (node (lf 13490495625) (lf 6641611587432091074604) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642313) (lf 16845766704) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801187861) (lf 3490145) (lf 108862791794726) (lf 46732801187861)) (node (lf 65424633159703) (lf 116558702215196) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933395) (lf 1135007169977974838) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485231) (lf 15973179502) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 303139) (lf 12215148598) (lf 9076843033735778336848) (lf 303139)) (node (lf 1564843) (lf 12214452278) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1130484879725854732) (lf 761931) (lf 761931)) (node (lf 69827109511223) (lf 8560172030501967134728) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1409392645) (lf 3293455) (lf 107761669537806) (lf 1409392645)) (node (lf 11611234469) (lf 963864884029186092) (lf 11611234469) (lf 11611234469)) (node (lf 125907571875973) (lf 864785690750451752) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 1130500274499485732) (lf 1925315) (lf 1925315))) (node (node (lf 9887652997285959254020) (lf 3227973) (lf 6494001601647080685604) (lf 9887652997285959254020)) (node (lf 105564995961004) (lf 954875284275494988) (lf 105564995961004) (lf 105564995961004)) (node (lf 12249052440094493458500) (lf 9298077842039919706156) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131957033582792) (lf 1130512371275055172) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 450583) (lf 3441009) (lf 8560172052492199690288) (lf 450583)) (node (lf 135801968320663) (lf 14362001448) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509879316) (lf 1080976068271784012) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13577312605488242360368) (lf 78074452492296) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99517413499013) (lf 14362001443) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 139650862661696) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1130534357749841932) (lf 1663131) (lf 1663131)) (node (lf 1144050110474928310) (lf 6789041407241773760524) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1105927) (lf 3522847) (lf 90169885884436) (lf 1105927)) (node (lf 61026184060943) (lf 95665565229102) (lf 61026184060943) (lf 61026184060943)) (node (lf 127008023044231) (lf 918833285130780712) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007269) (lf 882796796832153638) (lf 2007269) (lf 2007269))) (node (node (lf 918828892453707908) (lf 3359055) (lf 8781478931584518651940) (lf 918828892453707908)) (node (lf 31339638464533) (lf 963886881576763476) (lf 31339638464533) (lf 31339638464533)) (node (lf 43435743043599) (lf 9298059828740921819182) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175112397) (lf 1130531063107223622) (lf 16175112397) (lf 16175112397))) (node (node (lf 3825393673) (lf 3539321) (lf 9002893914660080746552) (lf 3825393673)) (node (lf 8120639543) (lf 131952938975276) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 1269883) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 8560027915313891016712) (lf 16443662547) (lf 16443662547))) (node (node (lf 127005875298439) (lf 17046683683) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592303) (lf 138552156323916) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 1130512367651176462) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 90169349013516) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 7231862349700968775702) (lf 11208351879)) (node (lf 131403519221903) (lf 963870381587324982) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874249) (lf 1080973869248479272) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 828759098861748272) (lf 6912794663) (lf 6912794663))) (node (node (lf 5570224147) (lf 3408215) (lf 7231916401692590342182) (lf 5570224147)) (node (lf 134702591025301) (lf 131954482544752) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 900818889574252596) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 1107999867945271376) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14832345229) (lf 3539327) (lf 135252279214136) (lf 14832345229)) (node (lf 12886417588) (lf 139649654702126) (lf 12886417588) (lf 12886417588)) (node (lf 14430036119) (lf 1130511267736879112) (lf 14430036119) (lf 14430036119)) (node (lf 139104664576213) (lf 7305703361494888349704) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31339370061861) (lf 85769960579100) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738222010417) (lf 131955757547606) (lf 35738222010417) (lf 35738222010417)) (node (lf 778319) (lf 828747553519894548) (lf 778319) (lf 778319)) (node (lf 140204310388959) (lf 7674521152677973508110) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 8560081961807954444302) (lf 1597575)) (node (lf 1417261) (lf 138549404860456) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 783712102304301084) (lf 1728707) (lf 1728707)) (node (lf 843811) (lf 891797948437413910) (lf 843811) (lf 843811))) (node (node (lf 13624254603) (lf 3506491) (lf 107762206408726) (lf 13624254603)) (node (lf 62125695672361) (lf 109964249645128) (lf 62125695672361) (lf 62125695672361)) (node (lf 128107132035209) (lf 783720901215895596) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820872) (lf 1130512370469748792) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 99516339626117) (lf 3309923) (lf 127554489745446) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 10469965852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916691) (lf 1080969471739166784) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 16375832692) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1351843) (lf 13087801408) (lf 135253889826896) (lf 1351843)) (node (lf 1466523) (lf 131953610063926) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 1130494775330652172) (lf 680011) (lf 680011)) (node (lf 113038991888536552793096246) (lf 8560181037701221892104) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 9076734911060837531662) (lf 4630683653)) (node (lf 11879686309) (lf 1144021519279570988) (lf 11879686309) (lf 11879686309)) (node (lf 8412634141899923931268) (lf 954857684640038952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 891802896575283236) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3162439) (lf 9002758795676143108132) (lf 95118293049483)) (node (lf 1466419) (lf 112163273244748) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 7822239238048180518958) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925323) (lf 1071964473856475204) (lf 1925323) (lf 1925323))) (node (node (lf 5838659603) (lf 3195253) (lf 108863462883376) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 16912449576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443416787) (lf 1135019264605880396) (lf 16443416787) (lf 16443416787)) (node (lf 16175194289) (lf 6124994647185017716744) (lf 16175194289) (lf 16175194289))) (node (node (lf 1026915284114751620) (lf 15033983072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559221) (lf 117661166649416) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1130538755796418572) (lf 6510321741) (lf 6510321741)) (node (lf 66528440295481) (lf 81373255860236) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 7674674278363839266836) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 900827139937992756) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8486466154191170060422) (lf 900819985864507432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 936839992360697894) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863536651) (lf 3211601) (lf 8560172045895129923620) (lf 43433863536651)) (node (lf 93089501971846011145191444) (lf 116561319755860) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100948774286038799349235726) (lf 1080959575597367342) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16174915757) (lf 1130537660177088582) (lf 16174915757) (lf 16174915757))) (node (node (lf 153935386148872) (lf 3391869) (lf 8781541992974418231352) (lf 153935386148872)) (node (lf 3825639465) (lf 98967723868206) (lf 3825639465) (lf 3825639465)) (node (lf 12617996332616565440534) (lf 1130481580922486792) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9224480056519836713138) (lf 90169080578056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1035927981061849222) (lf 774704902311346204) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 516151) (lf 15033172046) (lf 516151) (lf 516151)) (node (lf 16980353229) (lf 1071941932995690510) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756220) (lf 7674674273965792755724) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 9076536757075279380502) (lf 13356032135)) (node (lf 131403384938639) (lf 900827140743299136) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490512069) (lf 116553870327848) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 891809493645049904) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3539287) (lf 8781442903887011250214) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1144052854756982908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078771784) (lf 918833288083767348) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826572574767) (lf 1071984265065775208) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 157234323701774) (lf 327715) (lf 8560226106682844512324) (lf 157234323701774)) (node (lf 1007677) (lf 112162266251316) (lf 1007677) (lf 1007677)) (node (lf 9076798001593970114710) (lf 1130517864806744072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 9002803816279254106120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57728185999397) (lf 95660598951971) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702576) (lf 131956428636256) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17114587351) (lf 1130512368053829652) (lf 17114587351) (lf 17114587351)) (node (lf 1148555359906676926) (lf 6125057700878335901710) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 8781388847497343172622) (lf 90117)) (node (lf 57728185999369) (lf 105564055535656) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953559217) (lf 138554572243056) (lf 12953559217) (lf 12953559217)) (node (lf 193520556818524) (lf 1098963531162615828) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9740205152082650513412) (lf 3391797) (lf 8560081966206000955414) (lf 9740205152082650513412)) (node (lf 8781505959783715651726) (lf 105564055994432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614601) (lf 117655797940264) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1130531061630828592) (lf 16577781927) (lf 16577781927))) (node (node (lf 3556941843) (lf 3490139) (lf 7674674288259443916838) (lf 3556941843)) (node (lf 1499191) (lf 95667980976156) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 918834384776822838) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438094895) (lf 1130538761970434152) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15101075613) (lf 13087637548) (lf 130855037943876) (lf 15101075613)) (node (lf 11585104751533025017898) (lf 131953475846196) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123159665344712) (lf 1130537656016338952) (lf 123159665344712) (lf 123159665344712)) (node (lf 1135041812513849524) (lf 7674674271766769500168) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1597587) (lf 3293449) (lf 7674674275065304383502) (lf 1597587)) (node (lf 11068262641749675245580) (lf 783720904101576748) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 97926681115943860034904130) (lf 7527172387765978988572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 1130534358420930582) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3440961) (lf 114359276273686) (lf 1155085)) (node (lf 11216124835161333678124) (lf 109964249989192) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 13758980235) (lf 819749698234925100) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 1130534360702631992) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 954862087519248530) (lf 3309929) (lf 8560118009296671146032) (lf 954862087519248530)) (node (lf 105015777091735) (lf 12080021544) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1080973869248528456) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 6051171642093026263048) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29140078370853) (lf 13690830915) (lf 135255903092846) (lf 29140078370853)) (node (lf 9224227824150015983770) (lf 112163071557696) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 882790748511567884) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 8781695088973470040072) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 6051207677487115059220) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 900815587818102830) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98530627489893313900199942) (lf 900815587817930792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 1107975678689460260) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3375433) (lf 8560081973902582349860) (lf 112711552835717)) (node (lf 12282388627) (lf 117653516173379) (lf 12282388627) (lf 12282388627)) (node (lf 14832738501) (lf 864786794020339758) (lf 14832738501) (lf 14832738501)) (node (lf 16980517099) (lf 1130538759554515012) (lf 16980517099) (lf 16980517099))) (node (node (lf 100065692762246) (lf 3342711) (lf 9076870037741356564528) (lf 100065692762246)) (node (lf 3825655861) (lf 105564659515436) (lf 3825655861) (lf 3825655861)) (node (lf 16443416773) (lf 1144030862041350228) (lf 16443416773) (lf 16443416773)) (node (lf 16175145137) (lf 8559964864919107715080) (lf 16175145137) (lf 16175145137))) (node (node (lf 88858040197222780681601030) (lf 983075) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058205) (lf 139651399532616) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1130485979371716622) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 6493992581253686394892) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 108861583835156) (lf 4764917767)) (node (lf 97318524510351) (lf 963877534721294388) (lf 97318524510351) (lf 97318524510351)) (node (lf 40136939708425) (lf 954868679756480552) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1130534359494672422) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597698182) (lf 3277139) (lf 8781541981979301953572) (lf 9597698182)) (node (lf 101716973740181) (lf 117655797940291) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434573) (lf 1144009971320422446) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063198040268) (lf 16845946950) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 1279072873654419468) (lf 3539325) (lf 114361557975096) (lf 1279072873654419468)) (node (lf 8120705081) (lf 11677581358) (lf 8120705081) (lf 8120705081)) (node (lf 14430134471) (lf 747682759421771784) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867093) (lf 8560036922513145774088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 57727112241189) (lf 918841536836894748) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575607) (lf 117661971955796) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 16845488142) (lf 6510338127) (lf 6510338127)) (node (lf 2089087) (lf 8560226075896518934540) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7305658328797149446158) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 13086867496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 565315) (lf 139654889193596) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 738675561106538518) (lf 1843423) (lf 1843423))) (node (node (lf 109960357789828) (lf 3359031) (lf 7305739397988488773654) (lf 109960357789828)) (node (lf 26941189365801) (lf 1135012667535679552) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027399365) (lf 138546787581992) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 1107982275759226928) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5704491029) (lf 3408225) (lf 101166210285606) (lf 5704491029)) (node (lf 65424767508503) (lf 109961632350236) (lf 65424767508503) (lf 65424767508503)) (node (lf 131956429430984) (lf 9298077847537477845046) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203907735783) (lf 1130537662861443182) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15033958556) (lf 12080930868) (lf 127556637229126) (lf 15033958556)) (node (lf 1548443) (lf 105565330604086) (lf 1548443) (lf 1548443)) (node (lf 15034122440) (lf 698136016963354636) (lf 15034122440) (lf 15034122440)) (node (lf 69827109511283) (lf 101164197019656) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 101164599672846) (lf 1409359877)) (node (lf 97318390292645) (lf 900827139401121836) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747322053) (lf 918820093944234012) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 16845553686) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932933) (lf 3547567) (lf 130851950936086) (lf 42333143932933)) (node (lf 132503030849709) (lf 1144024269602144328) (lf 132503030849709) (lf 132503030849709)) (node (lf 42336231399437) (lf 918828887218683948) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033582820) (lf 12349300792) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 188435) (lf 3285391) (lf 101166881374256) (lf 188435)) (node (lf 135802102669463) (lf 13690830888) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 9298122893429356281928) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662138960) (lf 7674485120582419595272) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88255274378863047984037892) (lf 1597518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140541) (lf 131954281152576) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 1044920335097200652) (lf 2056403) (lf 2056403)) (node (lf 1144050111280365750) (lf 130851011411976) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 7231862348601457147924) (lf 11074183301)) (node (lf 26941189316623) (lf 107214061289518) (lf 26941189316623) (lf 26941189316623)) (node (lf 127008023060679) (lf 1144009971319816232) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1130500274633703462) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 3391821) (lf 7231952429390097743908) (lf 918828891447050372)) (node (lf 31339638579237) (lf 138551552344142) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806791) (lf 7896107279136445759534) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980467885) (lf 936857584546742342) (lf 16980467885) (lf 16980467885))) (node (node (lf 117659959222406) (lf 3449251) (lf 7305793459875714990136) (lf 117659959222406)) (node (lf 66524816023607) (lf 116559775957036) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470204565) (lf 90170356359204) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 6493992579054663139336) (lf 1990771) (lf 1990771))) (node (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091037) (lf 123158993305676) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 828747553117241358) (lf 15101305045) (lf 15101305045)) (node (lf 1007723) (lf 7674584201973245181964) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 134150351650836) (lf 11208302727)) (node (lf 131403519221927) (lf 1135006070465912884) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874309) (lf 109956397858856) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1130538757541249062) (lf 7449927719) (lf 7449927719))) (node (node (lf 95667109314694) (lf 3490133) (lf 127554355527716) (lf 95667109314694)) (node (lf 103916265447573) (lf 1144031961552699459) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 864790092555223092) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135035764260307116) (lf 1130534362313244752) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 12684861589) (lf 3441023) (lf 9076870042139403075640) (lf 12684861589)) (node (lf 105565532897460) (lf 131953073193006) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577716439) (lf 828747552714588168) (lf 16577716439) (lf 16577716439)) (node (lf 68727329169461) (lf 91268592222216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31338833174537) (lf 963856087936163868) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114325175) (lf 138552693194836) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1130494775867523092) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 6124994650483552600078) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 9076545759876487626766) (lf 1138823)) (node (lf 11745452171) (lf 131954482479144) (lf 11745452171) (lf 11745452171)) (node (lf 1614019) (lf 6641602571436743295004) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 828747553654112278) (lf 876645) (lf 876645))) (node (node (lf 2885804043) (lf 3359035) (lf 9076626829067826954262) (lf 2885804043)) (node (lf 62125695688745) (lf 918844288233209928) (lf 62125695688745) (lf 62125695688745)) (node (lf 128106595131529) (lf 6715398563727063498796) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 882806692436803640) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516339626131) (lf 3514795) (lf 8560226090190170095654) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 117658213859356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102158438002440724053245970) (lf 7896125303430559924288) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773452463) (lf 16846274670) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 319523) (lf 13087719478) (lf 127557308317776) (lf 319523)) (node (lf 1564827) (lf 116560447045686) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 698140415009931276) (lf 1007709) (lf 1007709)) (node (lf 66528440148023) (lf 9076680864566774104072) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 7674737325460087685134) (lf 2483134469)) (node (lf 11611234445) (lf 963877534184423468) (lf 11611234445) (lf 11611234445)) (node (lf 125908377247941) (lf 900814488306286632) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 828752501791981604) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474035109892) (lf 3260741) (lf 6789149506826970382372) (lf 9887797112474035109892)) (node (lf 131953275027628) (lf 1008918479804039244) (lf 131953275027628) (lf 131953275027628)) (node (lf 12249052440094493458444) (lf 9298113870836938735660) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131957033566408) (lf 936856485035114564) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 712727) (lf 3457393) (lf 9076680886557006659632) (lf 712727)) (node (lf 7010591510958326464662) (lf 15033172008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308434414017740820) (lf 1144026463994495052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1657386792259289136) (lf 7674512142180183867400) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 125906229502117) (lf 14362001475) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094009373) (lf 112163608428616) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 1098963530625744908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 6051198665889813790732) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 8560081965106489327636) (lf 1006706695)) (node (lf 25841409253391) (lf 1144009973803499566) (lf 25841409253391) (lf 25841409253391)) (node (lf 1035945575462789314) (lf 954862082686615592) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876165) (lf 1130511269750145062) (lf 1876165) (lf 1876165))) (node (node (lf 1171471) (lf 3457359) (lf 9002839860469435924516) (lf 1171471)) (node (lf 64325255864357) (lf 1008922877850550356) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232104501263) (lf 9371846805035894243374) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175112365) (lf 1071965573368102982) (lf 16175112365) (lf 16175112365))) (node (node (lf 3825377289) (lf 3187075) (lf 107764488110136) (lf 3825377289)) (node (lf 35737953542185) (lf 11543707692) (lf 35737953542185) (lf 35737953542185)) (node (lf 65427317907527) (lf 698134917183275016) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443662515) (lf 8781388844198808289288) (lf 16443662515) (lf 16443662515))) (node (node (lf 819750800901554310) (lf 17046986878) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 532543) (lf 139651667968076) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 936833944174329870) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 7674593209172499939340) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 7305649325995941199894) (lf 13355835527)) (node (lf 96218744414351) (lf 1135007169977540662) (lf 96218744414351) (lf 96218744414351)) (node (lf 12101532530700077023300) (lf 109959216431144) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040927463) (lf 1130504673351368752) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 3424599) (lf 7305703377987562766374) (lf 10134659219)) (node (lf 134702859460757) (lf 1135039060579942512) (lf 134702859460757) (lf 134702859460757)) (node (lf 101553901350691461298487368) (lf 9298059832039456702516) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856929871) (lf 1130538760359821392) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 8117414155484147122316) (lf 10940022812) (lf 7674737355146901635140) (lf 8117414155484147122316)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 16577650839) (lf 891797947497889800) (lf 16577650839) (lf 16577650839)) (node (lf 139104664576181) (lf 7674638242969750470664) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 26940786647049) (lf 1134992876326379548) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 14362280022) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040479) (lf 1130504671472320532) (lf 1040479) (lf 1040479)) (node (lf 1148555360443678942) (lf 8559964868217642598414) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 8781442890692871716878) (lf 1204363)) (node (lf 24741897609229) (lf 138551552344104) (lf 24741897609229) (lf 24741897609229)) (node (lf 1613893) (lf 7379508363183486566428) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1130512368188047382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3522875) (lf 9076689879462610255894) (lf 11476787339)) (node (lf 62126769446957) (lf 954873077803057219) (lf 62126769446957) (lf 62126769446957)) (node (lf 15638012041) (lf 9371729710346070769708) (lf 15638012041) (lf 15638012041)) (node (lf 108807751488355205487820840) (lf 936849887965347896) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 117108525670533) (lf 3342691) (lf 130853024677926) (lf 117108525670533)) (node (lf 101717107957927) (lf 138548935098396) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 1144019866925072448) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374702) (lf 16846323828) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1368227) (lf 13422362659) (lf 9076870068527682142312) (lf 1368227)) (node (lf 2056371) (lf 12214796342) (lf 2056371) (lf 2056371)) (node (lf 12765696389844770111562) (lf 792718755963994124) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 108860778528776) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 114358739402766) (lf 4630814725)) (node (lf 12685025453) (lf 819750800632234030) (lf 12685025453) (lf 12685025453)) (node (lf 8412670170696942895236) (lf 1080958476085461032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3211591) (lf 9076545771971115532324) (lf 112710479093899)) (node (lf 3691421747) (lf 1135019269370642508) (lf 3691421747) (lf 3691421747)) (node (lf 13758980237) (lf 7896026214343152943150) (lf 13758980237) (lf 13758980237)) (node (lf 1925291) (lf 1130534361507938372) (lf 1925291) (lf 1925291))) (node (node (lf 5838659591) (lf 3277173) (lf 8560226095687728234544) (lf 5838659591)) (node (lf 9076653869361651826838) (lf 17046683688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916693) (lf 1080980466318344270) (lf 14295916693) (lf 14295916693)) (node (lf 132507192074449) (lf 6789077433839769534472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1026919682161262724) (lf 16107044899) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 10403020812) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077753) (lf 6051207673089068548108) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 9002839851673342902292) (lf 1543626759)) (node (lf 91277957880799342247591950) (lf 918833290969448500) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1035945575395639430) (lf 100060793061416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1130517866820010022) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301723143) (lf 3244369) (lf 8781532974780047196196) (lf 5301723143)) (node (lf 93091568025198314593337380) (lf 1135023662652096579) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 954858786567913518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980418765) (lf 1107994370387132486) (lf 16980418765) (lf 16980418765))) (node (node (lf 1286299) (lf 3416479) (lf 108863999754296) (lf 1286299)) (node (lf 66524279119913) (lf 100067235512366) (lf 66524279119913) (lf 66524279119913)) (node (lf 12618104422856248672278) (lf 1130484879457419272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 6494001586253917896712) (lf 2007157) (lf 2007157))) (node (node (lf 8486322024707295297670) (lf 878296495806578716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341879) (lf 16107044942) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1130534357884059662) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675216444) (lf 8560117989505461846028) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7305658333200028598407) (lf 3178801) (lf 90170020102166) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 105558351306816) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595147973) (lf 8053702696) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130512369932877872) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 3359067) (lf 9002803832771928522790) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1144052852273938499) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 9298077846437966217268) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856700463) (lf 1130534363923857512) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 157236471185422) (lf 1335336) (lf 9076734940747651481668) (lf 157236471185422)) (node (lf 516147) (lf 12080234548) (lf 516147) (lf 516147)) (node (lf 15101255893) (lf 1044920334828765192) (lf 15101255893) (lf 15101255893)) (node (lf 139104664330421) (lf 9076590792574226530312) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 57727112224777) (lf 95668450738216) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047669808) (lf 15033368672) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 139653010940118) (lf 936833944576983060) (lf 139653010940118) (lf 139653010940118)) (node (lf 9408965512754617893054) (lf 6493992582353198022670) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90119) (lf 3227907) (lf 90169483231246) (lf 90119)) (node (lf 89464347826477860678582308) (lf 109962102112296) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12953526449) (lf 139654083887216) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 1107970730417373204) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9195012228) (lf 3424565) (lf 9076590800270807924758) (lf 9195012228)) (node (lf 8781505959783715618958) (lf 105561169879104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15638012103) (lf 1144031961552699432) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 1071953478740197424) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465171) (lf 3539291) (lf 8560118003799113007142) (lf 29139004465171)) (node (lf 31339772796967) (lf 98966515908636) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 7822338321638029361206) (lf 123159329734856) (lf 123159329734856)) (node (lf 110620845065368920025317422) (lf 15570526312) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1573020) (lf 11677319203) (lf 8560226107782356140102) (lf 1573020)) (node (lf 1564861) (lf 12080578612) (lf 1564861) (lf 1564861)) (node (lf 15034138836) (lf 1130538755527983112) (lf 15034138836) (lf 15034138836)) (node (lf 1103514964915290292) (lf 8560117987306438590472) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 8560117990604973473806) (lf 7158066364012550996100)) (node (lf 11068316686594672508940) (lf 783720897659125804) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 97926090784102505085681668) (lf 7822320292945868685340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 1107970730551590934) (lf 1876131) (lf 1876131))) (node (node (lf 24740957888523) (lf 3473729) (lf 9076843001849941131286) (lf 24740957888523)) (node (lf 11216124835161333678120) (lf 1135017065582231619) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1053954476615417994) (lf 7527172396562072010796) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404873) (lf 1130537659237564472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954862087049461892) (lf 3342697) (lf 8781478938181588418608) (lf 954862087049461892)) (node (lf 135802505339063) (lf 12214255656) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135158341) (lf 1144024264971239496) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856913457) (lf 6124958618387998687240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29140078338053) (lf 13691805772) (lf 135256305746036) (lf 29140078338053)) (node (lf 4362575925) (lf 12885540928) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 891797947766325260) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 9003056017858387312648) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 7674521155976508391444) (lf 10000375941)) (node (lf 1433647) (lf 918829992434565166) (lf 1433647) (lf 1433647)) (node (lf 98531217785703672605851654) (lf 918829986595848232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 11007123492) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 3457353) (lf 8781442902787499622436) (lf 112711552966797)) (node (lf 16308953267) (lf 117660831105102) (lf 16308953267) (lf 16308953267)) (node (lf 13758931085) (lf 7527172397661583638574) (lf 13758931085) (lf 13758931085)) (node (lf 16175161549) (lf 13154607172) (lf 16175161549) (lf 16175161549))) (node (node (lf 117657878806662) (lf 3375481) (lf 130853695766576) (lf 117657878806662)) (node (lf 66524279136309) (lf 109962706092076) (lf 66524279136309) (lf 66524279136309)) (node (lf 14295802005) (lf 9372081013107238862932) (lf 14295802005) (lf 14295802005)) (node (lf 16174948529) (lf 9076473698983914684424) (lf 16174948529) (lf 16174948529))) (node (node (lf 88859811084653856798556166) (lf 1335416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091061) (lf 13690847308) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 738675560569667598) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 6789140486433576091660) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 8560226080294565445652) (lf 4765048839)) (node (lf 131403519221931) (lf 98966986227764) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874311) (lf 105561169854504) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1098969578946330662) (lf 7047274535) (lf 7047274535))) (node (node (lf 95667109314694) (lf 3375445) (lf 108862657576996) (lf 95667109314694)) (node (lf 134702591025331) (lf 117660831383638) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412361) (lf 7084369478396991160372) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063198040236) (lf 1044949473161969744) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1279072875734867988) (lf 3359103) (lf 8781695115361749106744) (lf 1279072875734867988)) (node (lf 8120639529) (lf 116559910174766) (lf 8120639529) (lf 8120639529)) (node (lf 16577650899) (lf 1130494775062216712) (lf 16577650899) (lf 16577650899)) (node (lf 68727597867061) (lf 8781397851398063046664) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31339370061863) (lf 107212853329948) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575599) (lf 123159530176596) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 698140415546802196) (lf 8523620447) (lf 8523620447)) (node (lf 69826975227999) (lf 114358605185036) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 7674593210272011567118) (lf 1204357)) (node (lf 11745468587) (lf 116553870237736) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 783712100156768284) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 747682760361295894) (lf 1843421) (lf 1843421))) (node (node (lf 13422895238) (lf 3408183) (lf 7674674279463350894614) (lf 13422895238)) (node (lf 35737416622125) (lf 1135014321366990912) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107132035269) (lf 139646433427496) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 1130538758212337712) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3556941829) (lf 3440993) (lf 8560181054193896308774) (lf 3556941829)) (node (lf 30239992635415) (lf 112160655638556) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080987069898653896) (lf 963870381587415094) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192058031) (lf 1108016360619688046) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1835200) (lf 13087703092) (lf 134153707094086) (lf 1835200)) (node (lf 2056381) (lf 109963377180726) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 1130481581190922252) (lf 778333) (lf 778333)) (node (lf 69827109511271) (lf 7305793433487435923464) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 7674728318260832927758) (lf 2483101701)) (node (lf 11879686315) (lf 107213927071788) (lf 11879686315) (lf 11879686315)) (node (lf 125907840344261) (lf 783720896249823272) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515))) (node (node (lf 42334217674757) (lf 3178821) (lf 134150485868566) (lf 42334217674757)) (node (lf 132504104607919) (lf 112163272900684) (lf 132504104607919) (lf 132504104607919)) (node (lf 51132727140421) (lf 7896125292435443646508) (lf 51132727140421) (lf 51132727140421)) (node (lf 1080992019110461640) (lf 16845832248) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5838659603) (lf 3375473) (lf 7305793455477668479024) (lf 5838659603)) (node (lf 100617327796375) (lf 639016) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509879364) (lf 1080973869785677896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1657386792662138928) (lf 8559928836122088685576) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 88255274414891845003001860) (lf 14227767363) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 12885884992) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667)) (node (lf 1144050111280234678) (lf 134149546344456) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 7305649324896429572116) (lf 13221666949)) (node (lf 61026184060967) (lf 963865983540813870) (lf 61026184060967) (lf 61026184060967)) (node (lf 118210990497927) (lf 864790088797028392) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 828753601303609382) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707914) (lf 3457357) (lf 7305739405685070168100) (lf 918828892453707914)) (node (lf 29140480991253) (lf 139651063988302) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523106831) (lf 8265042160611307880494) (lf 44535523106831) (lf 44535523106831)) (node (lf 15772262573) (lf 1130517868967493702) (lf 15772262573) (lf 15772262573))) (node (node (lf 1543675913) (lf 3473785) (lf 7674728341350577111096) (lf 1543675913)) (node (lf 3825655849) (lf 117659287601196) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 96767426125872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 6789140484234552836104) (lf 7986913395) (lf 7986913395))) (node (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 882790748645785614) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 8560027917512914272268) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 6125057705276382412822) (lf 13355786375)) (node (lf 105015240155279) (lf 1144013269854871604) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120437257) (lf 963880277192015912) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 11141341222) (lf 7986798663) (lf 7986798663))) (node (node (lf 1204243) (lf 3539285) (lf 134151425392676) (lf 1204243)) (node (lf 101716973625493) (lf 123158389522528) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 7527172400960118521908) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135039062795190444) (lf 1098992668690514000) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 14832345237) (lf 3473791) (lf 130854232637496) (lf 14832345237)) (node (lf 12416630964) (lf 11677925422) (lf 12416630964) (lf 12416630964)) (node (lf 14967038103) (lf 1130504670667014152) (lf 14967038103) (lf 14967038103)) (node (lf 112434676557187077582389300) (lf 6789194527430081380360) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 57728185999399) (lf 963877533110681628) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114325167) (lf 139652204838996) (lf 17114325167) (lf 17114325167)) (node (lf 778327) (lf 792718756500865044) (lf 778327) (lf 778327)) (node (lf 14093884496544365527102) (lf 6789077437138304417806) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 91268994875406) (lf 1204359)) (node (lf 15772016811) (lf 10939727912) (lf 15772016811) (lf 15772016811)) (node (lf 1630403) (lf 7379481341585722294300) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 1130504671606538262) (lf 827427) (lf 827427))) (node (node (lf 9597722763) (lf 3391803) (lf 101165136543766) (lf 9597722763)) (node (lf 62126769446959) (lf 109962102161480) (lf 62126769446959) (lf 62126769446959)) (node (lf 15638077641) (lf 783720898397323308) (lf 15638077641) (lf 15638077641)) (node (lf 62129453998121) (lf 1130511270958104632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525670547) (lf 3162467) (lf 8781587019075087368230) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 918839885153534016) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 1108019659154571380) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 352291) (lf 12886237248) (lf 130855843250256) (lf 352291)) (node (lf 2056383) (lf 117659958689846) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 738675560435449868) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 107761266884616) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 8560226076996030562318) (lf 4630618117)) (node (lf 103915728511141) (lf 94568939716652) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172896167502018) (lf 918828887084204072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 882795697320525860) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270128132100) (lf 3293509) (lf 7305658340891777351716) (lf 9887797121270128132100)) (node (lf 131954281685166) (lf 1080976068271767587) (lf 131954281685166) (lf 131954281685166)) (node (lf 14027432139) (lf 7527082325669036064814) (lf 14027432139) (lf 14027432139)) (node (lf 13355992209000575352874) (lf 1044942876092203076) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5838921751) (lf 3482023) (lf 7674737344151785357360) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 16107044904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509764628) (lf 954875279242330188) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16175194345) (lf 8559955857719852957704) (lf 16175194345) (lf 16175194345))) (node (node (lf 810742502000967812) (lf 15033720928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8389107757) (lf 13422411848) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 6493920523659648335884) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 9002803822876323872788) (lf 1543577607)) (node (lf 34637770711055) (lf 864790095440904244) (lf 34637770711055) (lf 34637770711055)) (node (lf 963880284776317062) (lf 98964099989544) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876133) (lf 891803996086911014) (lf 1876133) (lf 1876133))) (node (node (lf 3154239499) (lf 3539279) (lf 101166076067876) (lf 3154239499)) (node (lf 64325255864341) (lf 1080980466318344259) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028197523471) (lf 954858784151945262) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980517069) (lf 1130534361642156102) (lf 16980517069) (lf 16980517069))) (node (node (lf 153935386165268) (lf 3219847) (lf 7674737348549831868472) (lf 153935386165268)) (node (lf 4362543157) (lf 138550008840236) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 9002749773083725561864) (lf 16577880275) (lf 16577880275))) (node (node (lf 1035927981531652258) (lf 17046683715) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523358271) (lf 14227767374) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 1130517865209397262) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 96766418878476) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 8560027923010472411158) (lf 11208417415)) (node (lf 131403384971431) (lf 1144014369366499382) (lf 131403384971431) (lf 131403384971431)) (node (lf 12101532526851584983048) (lf 1135017065582231592) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577798375) (lf 882802294390292528) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 3473751) (lf 7674638259462424887334) (lf 12013707411)) (node (lf 134702322458773) (lf 138551552344184) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632502292552) (lf 918833285265195060) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129856897103) (lf 13959913552) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 4228046863) (lf 10469531676) (lf 8560181070686570725444) (lf 4228046863)) (node (lf 499763) (lf 105565196386356) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 1130512367248523272) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 8560081958509419560968) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 57727649128485) (lf 1135014318951071772) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 138552827412566) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 882790749048438804) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678910) (lf 9076473702282449567758) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335435) (lf 3178761) (lf 96766553096206) (lf 1335435)) (node (lf 26941055082509) (lf 139648916504616) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412161093) (lf 7527082315773431414812) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 936833944711200790) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3350935) (lf 108861718052886) (lf 13624270987)) (node (lf 62126769446953) (lf 954873085252239432) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560226109437932765320) (lf 7379508371979579588652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 1044936279022436408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117110136348821) (lf 3178857) (lf 7231952435987167510576) (lf 117110136348821)) (node (lf 101717107957911) (lf 139648446742556) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 918844280381472840) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788341934) (lf 16510050422) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1400995) (lf 13422362691) (lf 134155988795496) (lf 1400995)) (node (lf 1400987) (lf 138550679928886) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 1130500272888872972) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 8560226073697495678984) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 8781695092272004923406) (lf 9463472261)) (node (lf 11879686285) (lf 864786790463569966) (lf 11879686285) (lf 11879686285)) (node (lf 8412670172895966150788) (lf 94566053412904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1044925283906158628) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3227975) (lf 91270471270436) (lf 112711552835723)) (node (lf 12282405043) (lf 1144026466477916236) (lf 12282405043) (lf 12282405043)) (node (lf 14027432133) (lf 819750797746552878) (lf 14027432133) (lf 14027432133)) (node (lf 16040943819) (lf 1098986071620747332) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 3309941) (lf 114361021104176) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 1135023662652096590) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 7231799291609604079624) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8412526040113556504708) (lf 16107462768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 131954818023496) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 16845471756) (lf 6510321693) (lf 6510321693)) (node (lf 1693419988264583224) (lf 6789077436038792790028) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 101165002326036) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 954862082686738484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1646665) (lf 963870381587218472) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 3293521) (lf 9002893903664964468772) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 1135023667417153620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 9298113871936450363438) (lf 1712209) (lf 1712209)) (node (lf 16980418733) (lf 1130538759688732742) (lf 16980418733) (lf 16980418733))) (node (node (lf 1269907) (lf 3441021) (lf 8560226100085774745656) (lf 1269907)) (node (lf 8120639541) (lf 105564793733166) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419007622332438) (lf 1130485978969063432) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727597867123) (lf 6789149491433807593480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26940786663461) (lf 783715955829489692) (lf 26940786663461) (lf 26940786663461)) (node (lf 516143) (lf 983118) (lf 516143) (lf 516143)) (node (lf 16980353181) (lf 1098963530759962638) (lf 16980353181) (lf 16980353181)) (node (lf 1711436586065559612) (lf 9076626823570268815372) (lf 1711436586065559612) (lf 1711436586065559612)))) (node (node (node (lf 1122313) (lf 3211569) (lf 6494001593950499291158) (lf 1122313)) (node (lf 7010555477762724118670) (lf 954868679756505152) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514274869385) (lf 1080980466318344232) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 936845489918836784) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 9076590809066900946982) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1144052856904466556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 7527136373262611120182) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324303) (lf 1099005862830047336) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 157236471513110) (lf 1597480) (lf 114362363281476) (lf 157236471513110)) (node (lf 516139) (lf 116560312827956) (lf 516139) (lf 516139)) (node (lf 14430150857) (lf 1130531058946473992) (lf 14430150857) (lf 14430150857)) (node (lf 134705544077493) (lf 96766150443016) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31339370061833) (lf 100059182333987) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187618913452080) (lf 138553498501216) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 6789140487533087719438) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 6494001589552452780046) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 109964249595944) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 16912449656) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556818512) (lf 10403086356) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 109960357789828) (lf 3506485) (lf 96767089967126) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 107215269593152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13490512009) (lf 123153356161064) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266164902) (lf 1130534360165761072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190509587) (lf 3318163) (lf 8781478932684030279718) (lf 46731190509587)) (node (lf 31339772698647) (lf 100066027552796) (lf 31339772698647) (lf 31339772698647)) (node (lf 131955422757064) (lf 7896125297933001785398) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203907735787) (lf 16846225512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1835164) (lf 11678277678) (lf 114362497499206) (lf 1835164)) (node (lf 1548467) (lf 138550545711156) (lf 1548467) (lf 1548467)) (node (lf 14363033800) (lf 10402988040) (lf 14363033800) (lf 14363033800)) (node (lf 1135041811574325428) (lf 8781478916191355863048) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1089541) (lf 3178765) (lf 8781478919489890746382) (lf 1089541)) (node (lf 11068316684945203691532) (lf 810742501865848876) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 97926681079912863791333380) (lf 7896125283639350624284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 10403102742) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932939) (lf 3506497) (lf 127553416003606) (lf 42333143932939)) (node (lf 11216124835161333661736) (lf 1135017070347386952) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1679437) (lf 900814488709169196) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1107986673805738040) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954862087519248516) (lf 3457387) (lf 9002839867066505691184) (lf 954862087519248516)) (node (lf 101717107859607) (lf 12885426216) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 9298113886230101524552) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856716849) (lf 6493893499862860808200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 55528894341157) (lf 1335374) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575917) (lf 116561118134336) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 1130512367516958732) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 9076842994153359736840) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 82473304375316) (lf 11074117765)) (node (lf 26941189349415) (lf 918841538044854318) (lf 26941189349415) (lf 26941189349415)) (node (lf 98531217821732469624815622) (lf 95662746484776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 16845668388) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3539273) (lf 9002803831672416895012) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 8053702723) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 900815588220796974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175161517) (lf 13154345028) (lf 16175161517) (lf 16175161517))) (node (node (lf 117659959222418) (lf 3408249) (lf 134152230699056) (lf 117659959222418)) (node (lf 35737953558569) (lf 112161729380396) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443416725) (lf 85221547401228) (lf 16443416725) (lf 16443416725)) (node (lf 132506789224625) (lf 82472499068936) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88859811120682653817520134) (lf 983107) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12684992669) (lf 116561923440716) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 747682759824424974) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 7231862344203410636812) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 114359142055956) (lf 9597689991)) (node (lf 105015240155303) (lf 98964100112436) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535120453641) (lf 1144019866924613672) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 1130537658029604902) (lf 7986864231) (lf 7986864231))) (node (node (lf 11678113930) (lf 3391829) (lf 114360215797796) (lf 11678113930)) (node (lf 134702322573461) (lf 1135024762163740739) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434569) (lf 7527091336166825705524) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080992568731861164) (lf 1130531063778312272) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1279072875734867980) (lf 3383707) (lf 9003056044246666379320) (lf 1279072875734867980)) (node (lf 106115288719541) (lf 117659421818926) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134423) (lf 792718755695558664) (lf 14430134423) (lf 14430134423)) (node (lf 66528306044981) (lf 9002758780282980319240) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 26940786663433) (lf 954848888547205148) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114341567) (lf 131955623329876) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 738675560972320788) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 9076842996352382992396) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 8560036925811680657422) (lf 1335429)) (node (lf 11611234443) (lf 117653516083240) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 900805692213231644) (lf 614467) (lf 614467)) (node (lf 1843409) (lf 1130494776001740822) (lf 1843409) (lf 1843409))) (node (node (lf 13422895236) (lf 3424567) (lf 8560117995003019984918) (lf 13422895236)) (node (lf 62125695688749) (lf 1144019866924638272) (lf 62125695688749) (lf 62125695688749)) (node (lf 15638012101) (lf 1144052852273938472) (lf 15638012101) (lf 15638012101)) (node (lf 57731139051561) (lf 11812429872) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5704687637) (lf 3473761) (lf 8781541983078813581350) (lf 5704687637)) (node (lf 65424633258007) (lf 10469621788) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 1130538762373087342) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15033958556) (lf 12214255651) (lf 135253218738246) (lf 15033958556)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939)) (node (lf 69827109511255) (lf 7674728314962298044424) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 8781532962685419290638) (lf 4630585349)) (node (lf 95119232770189) (lf 954857684640227372) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713432342661) (lf 810742494416699432) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 792723704772952100) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3195205) (lf 135249997512726) (lf 42334217805837)) (node (lf 132504104607917) (lf 954875276826345507) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388872717) (lf 918828890037256236) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 891820488761327684) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 188423) (lf 3408241) (lf 7674728336952530599984) (lf 188423)) (node (lf 135801968418967) (lf 14227767336) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544200348022960848916) (lf 9372026963314640552008) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1657386792661942320) (lf 8781289765007005958152) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 88255274414894044026257412) (lf 14228676692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 138551351017536) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 1071941932861472780) (lf 2056395) (lf 2056395)) (node (lf 1112522164304265398) (lf 135249057988616) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 8560027921910960783380) (lf 13221798021)) (node (lf 61027123601455) (lf 95668451344430) (lf 61027123601455) (lf 61027123601455)) (node (lf 127007083520135) (lf 900818886352863272) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980775231620) (lf 3490125) (lf 8560118002699601379364) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 963886874261880899) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028331806735) (lf 8855337970971087274030) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980517093) (lf 1044943975603830854) (lf 16980517093) (lf 16980517093))) (node (node (lf 3825393685) (lf 3506553) (lf 8560172056890246201400) (lf 3825393685)) (node (lf 66524279136297) (lf 123156845821996) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761367) (lf 130852286586990) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 7305649318299359805448) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005338427527) (lf 16913031292) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592311) (lf 13691191372) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 891797947900542990) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 8781388846397831544844) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 6493992586751244533782) (lf 10134610055)) (node (lf 131404458762415) (lf 1144021519816441908) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259970569) (lf 1008916274136809512) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 16845684774) (lf 7986798631) (lf 7986798631))) (node (node (lf 1543675923) (lf 3359063) (lf 6789194543922755797030) (lf 1543675923)) (node (lf 134702591025317) (lf 1135030264486920288) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 7822320306140008218676) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1130537660848177232) (lf 1957999) (lf 1957999))) (node (node (lf 12684861581) (lf 3506559) (lf 134152767569976) (lf 12684861581)) (node (lf 12886417590) (lf 138550143057966) (lf 12886417590) (lf 12886417590)) (node (lf 16577650887) (lf 882790748243132424) (lf 16577650887) (lf 16577650887)) (node (lf 112434528969722038816768052) (lf 7231916385199915925512) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 57727112241161) (lf 1080949679992627228) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (node (lf 8523604047) (lf 1130500273425743892) (lf 8523604047) (lf 8523604047)) (node (lf 115457101795695841518534718) (lf 7305586271203111387150) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 6789194530728616263694) (lf 1335431)) (node (lf 8633859947400709554314) (lf 13087211560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 7527055294175667142684) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 882790749182656534) (lf 843843) (lf 843843))) (node (node (lf 11476770955) (lf 3473723) (lf 8560172038198548529174) (lf 11476770955)) (node (lf 35737416605737) (lf 109956397858883) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027399305) (lf 7822203208151649861676) (lf 14027399305) (lf 14027399305)) (node (lf 66527500509225) (lf 891813891691561016) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283283) (lf 3195235) (lf 114360350015526) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 131951865233436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309199059) (lf 105561169969216) (lf 16309199059) (lf 16309199059)) (node (lf 9372026984762366017710) (lf 1130538762775740532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 417827) (lf 12885450816) (lf 134154378182736) (lf 417827)) (node (lf 1466539) (lf 123157516910646) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 747682759690207244) (lf 1007711) (lf 1007711)) (node (lf 69826975031351) (lf 7674737322161552801800) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 8781587005880947834894) (lf 2483200005)) (node (lf 97318390243469) (lf 1135014320024813612) (lf 97318390243469) (lf 97318390243469)) (node (lf 7822338331541218279556) (lf 94563234840616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1130511269615927332) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121271134789636) (lf 3342661) (lf 8560036937906308562980) (lf 9887797121271134789636)) (node (lf 131954281685164) (lf 112161125761100) (lf 131954281685164) (lf 131954281685164)) (node (lf 13758980293) (lf 819750794927980590) (lf 13758980293) (lf 13758980293)) (node (lf 1958123) (lf 1130531062973005892) (lf 1958123) (lf 1958123))) (node (node (lf 3691175955) (lf 3178869) (lf 8560181059691454447664) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 983080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 9298113888429124780108) (lf 14295916741) (lf 14295916741)) (node (lf 16175194321) (lf 81372987424776) (lf 16175194321) (lf 16175194321))) (node (node (lf 1026919682631049378) (lf 15033172035) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8389107741) (lf 116561655005256) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 1107970729880502284) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393785) (lf 6789068428839538032652) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 96766955749396) (lf 2617319431)) (node (lf 61026049777679) (lf 900818886352986164) (lf 61026049777679) (lf 61026049777679)) (node (lf 1035937878814244998) (lf 1135006070465789992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1130512369261789222) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723147) (lf 3178833) (lf 7305793448880598712356) (lf 5301723147)) (node (lf 64324987297813) (lf 116556286296131) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465414) (lf 963865983540903982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517037) (lf 1098987171132375110) (lf 16980517037) (lf 16980517037))) (node (node (lf 153935386165256) (lf 3375485) (lf 8560181064089500958776) (lf 153935386165256)) (node (lf 66524816023605) (lf 139649520484396) (lf 66524816023605) (lf 66524816023605)) (node (lf 12618104422856248672326) (lf 698136016694919176) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880243) (lf 9076536749378697986056) (lf 16577880243) (lf 16577880243))) (node (node (lf 1035923583015338118) (lf 17047249022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228309039) (lf 14362001486) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1044920335231418382) (lf 14832803997) (lf 14832803997)) (node (lf 1711436586065756252) (lf 7305739392490930634764) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 9002749780780306956310) (lf 13355901063)) (node (lf 131404458746023) (lf 900825483422752832) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455614661) (lf 1144024264971190312) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1130511270421233712) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 3490135) (lf 8560081975002093977638) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 139651063988344) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716465226540220488) (lf 7896125296833490157620) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826572574799) (lf 16846028880) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6375530511) (lf 13087506460) (lf 108864805060676) (lf 6375530511)) (node (lf 499755) (lf 109963242962996) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 936833943771676680) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 8781442887394336833544) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31338833158153) (lf 1144000075715338268) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 139652339056726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 891797948303196180) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443547838) (lf 82472901722126) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597579) (lf 3211529) (lf 7231952417295469838350) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 139651063988264) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 55531042086981) (lf 7527091322972686172188) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 1044920335768289302) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3375425) (lf 8560226081394077073430) (lf 13624500363)) (node (lf 11215908654132681343016) (lf 963880277192015939) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5302231115) (lf 7527082324569524437036) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 1130531062167699512) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 810733704834072708) (lf 3211625) (lf 7305739412282139934768) (lf 810733704834072708)) (node (lf 135802102669491) (lf 11543085096) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 7822338331533634011208) (lf 16309182611) (lf 16309182611)) (node (lf 1144045712696983726) (lf 16846340214) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1466531) (lf 13423370312) (lf 135255500439656) (lf 1466531)) (node (lf 2056363) (lf 139650191573046) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 828747552983023628) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 9076734907762302648328) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 130851414065166) (lf 10000343173)) (node (lf 12684992677) (lf 900815587817930787) (lf 12684992677) (lf 12684992677)) (node (lf 1630279) (lf 1144008871808172072) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1071946881670430756) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 3293511) (lf 6789194542823244169252) (lf 95118293049477)) (node (lf 12148170899) (lf 1144026468625399884) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 9297978763947629002798) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 1130537660042870852) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145171) (lf 3252619) (lf 8781695110963702595632) (lf 118209782145171)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 9298239993616737894484) (lf 16443482325) (lf 16443482325)) (node (lf 132507191877809) (lf 7305586267904576503816) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1368103) (lf 16107044931) (lf 1368103) (lf 1368103)) (node (lf 16980123837) (lf 13422755912) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 698139315632504846) (lf 6241820749) (lf 6241820749)) (node (lf 1693419988264484920) (lf 8559964867118130970636) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 7674728321559367811092) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 954870335466537012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120453701) (lf 100063611633704) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593105863866925062) (lf 3342673) (lf 107763145932836) (lf 9961593105863866925062)) (node (lf 93091568025198314593222676) (lf 1144030862041055299) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523156041) (lf 9371900848231422787630) (lf 44535523156041) (lf 44535523156041)) (node (lf 15369609389) (lf 13288824902) (lf 15369609389) (lf 15369609389))) (node (node (lf 1269899) (lf 3473789) (lf 8781587028970692018232) (lf 1269899)) (node (lf 4362543145) (lf 109962840309806) (lf 4362543145) (lf 4362543145)) (node (lf 12618104422856248573974) (lf 738675560167014408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306159669) (lf 7305658325498614562824) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 31338833174565) (lf 864776894858919964) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341871) (lf 16912449614) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1107970730014720014) (lf 1826911) (lf 1826911)) (node (lf 16980549821) (lf 101164465455116) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 2751537159) (lf 3244337) (lf 9076545764274534137878) (lf 2751537159)) (node (lf 8781505959783715651750) (lf 963875879145463872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027399367) (lf 116556286296104) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 1130517867491098672) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3440987) (lf 96768163708966) (lf 1220629)) (node (lf 9002857884217955877012) (lf 10469310492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178579145) (lf 864791192066850870) (lf 132505178579145) (lf 132505178579145)) (node (lf 61030076637231) (lf 1130537662458789992) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 157236471513102) (lf 11544059948) (lf 9076843027138708570180) (lf 157236471513102)) (node (lf 1007679) (lf 117659824472116) (lf 1007679) (lf 1007679)) (node (lf 15101255881) (lf 1071941932593037320) (lf 15101255881) (lf 15101255881)) (node (lf 1135041812513980628) (lf 7231952413996934955016) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 57728186064937) (lf 100066497314856) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953575609) (lf 139653010145376) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 1130531059751780372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 7305649321597894688782) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p40026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6632586aea537064494d530f83264c3a98bc24501d14c560c9830903da071c96486a0905f24fc4175313801a00240a1531180120512987c66500c2071a229c41508a54c3624d808c860301cc22b42fd86020e1c17e530ba35a05f2907c079241d4c262b78452a60f167c2ce83eb0fed052e01e80850026032a0a3c14b002a051a3c3c199008e06d23c1c36506be33aa376c7870c421e0a374c6ed0c3e1ba2437c93510dd4c16331869ea607082412e453d8a7a16ca980c74f0f010c9632b8780863f0c9418f83a2a5ff0fa419952fd81e60512492c89d12494bee0798124a5f3047417d52f7812a03823d8c74f0f091eb63d686290f614bd60cd81db8d06076a940c3e525014bce4b8889b870622ac44d488f9296223a978c09501914bbe0af815b0191145e28b87589273255449c52ed812a038a975c19d041e0092962c05925894ba618481c6a5cf005c31c52e58ce211162068444a5c710340328446927724ac49d52e1857a0e8a96fc38b073a090a96ec19b0cfe18e296dc05700b2443296cc71d10394ace23392b2a5af19fc03581d6a5ab092c5b152d3a5a62e1c3b18b7ca5a71d943b48bea90ab020c42a92d192aa207a967c92110ff24fc43f52cd8d3a4b2e0e292c98e3a247246ec90711b94b0e4a9887aa5674acc9618082a58f4abc46b52c5881a111445cc08311724b0e4a9881ca58311c42328d74a57f083413e52bd89d22cb295dc52d25732574474c94b11d14ade2098491008610ea95ac6390fa21d542d952b3881a064c42e88b9038e1e4c22352b18ce61aaa4acc3d107e920464ac88111216180a4a4c95d0f7a204e4098948884f102c21352af92a622e2956c5a10b62131a62cc30918b106ae0c881aa8fb31f143ec52ab80d2021a954c27d0e314a9e3e283b10fb14a763e8929ca54b0b941d152a3881618fc2358426a54308341d1529f845a0e8a94ec7510b654a6e1688641006e06b294cc77b0fc103460798120819b033400580d0a5134a2430152978ba610ac26352958f9e17e43d287f6a5271fd41948284a5230f64098817ca51f0f7406e817ea4a70f4492947778eee1dc431c528d876a1f72945c60525130fe4943c9111226229a942c7cf07ce17dc3fb867b077e173c35b9276a50717dc93e5281841a0aa4141527f8b6e17fa497c5c5125d49f63e783e70ff149ee2ad9279a412212a93bc7cd0fc21d3c32886388247048c0068126811f0664020865905de06ea046c08f0012023293ac04d086d200e00d801501c520060038803100149ce35e84a4a4db01dc93652718c0a1fb4937d1ab121120de4a58836a4db10542bb868108b549ae1f687faa4d3193421a52678e4a197c35052658c8206aa931c19b24c5490620a9240a4c70c9c0ec526187d61fd292fc5470b0909ce0cd867903ad026e04d827301c1497632586aaa4b706342e88184a4b30b141d15257857a0cd292ac04d0249494e1d583f88ff71f3c3fd4455882a115249ec4130332013c012480b901624f2928cddb1bb216ca927d249123d493632d804f0871492e48388b4a493255442a52478e9e1eba922c2c906d511562b8847f08a9490e33b9236a48315c423f8458a47f03d41d1485b80960bd4092480f901e216a050c15f014148f61338261074548ee04e80e2a473105422a5237882a115a917c68504fd489e20a922e908f489c42352358dde0a0a26cc4d92467205442647d78f8a1f5a8ddc0e30036050a469d1bb11a548c635b8714a45f1a1422b522d8336076a915c0f9028548a60798142a44f259c484522582360454012522382c2061a910c20d0505487e340921d882a116a90dd20b0c09486620a868508b5485e2e684fd098d485628a854c905724fc41548d192ce2342909c74f0efd22262e684c690332064444521192aa22ba907c68503b123be4b388eea41b20f44854815902a234a436c95b10d9482e8dc890a91ef244c47b5209902623ca448c8f712262242903c8b5120e2162902c885129620fa3fac7cf0fe9480e4578955123d48060af80e2a3ff0a545af51fd8eca0ec43ed51fb8d26068c86151f9a3e247de35b86e4925b24b439751f59026223c18a51f3841a09fa359c61d0f551ac6358861d0d6547c630e861f0e29259640b8960925b25944b3892ca3df473c4af872f1267205449951cf8766473a8f6d1ab12ad47761d791dca3d70cf48f4c397050d479e0ce819f074546a63e386f72351471e8e38bbca3cb128c2d951e38d261cc28dfc7c5237d478600580e2a3bf01bc071481b9036222c18a51dd8f8a17243b287daa3b747141fb51d9914220f64ad883c9107256c44151d7882e10642d951d58a1e14c28e9c50f0ab5474617091caa39f17243ee51cd857a472e10683c1074547262e48164a38f0a6c5a251c5a37222828e1c0dd1769470640d88ef0ab546fe2e487daa37b195c21d491590a61c764a9885c8e37210c1fd40e98e36189c38e40e781ce004c07448a9903222a243cc81910f11ffe3ff89150c3546ee49a896c90eb24d443a487392ce21ca497c72f0fba24bc8dcc95b12b146de03380e2a36b0fe48d9c17f2363227c8d7c967108d46b64b7884f9226213a8d5c96712c946a61ea85ef0fda0fe4421c96512ce227a40bc81710850ff627485e30c090fee1fe837307f518262de83a902c9181e304858d0c0d469e1a483cf07f5) (ReplayFast.packedGroup 6 0x24d603380849257014c9dd492780ae4cfa48dc64926c92466032936c9227103498d491180ca4e52483c19124c924163e2928c92071f3494c4901a50a4a0a0d7c191035d06a60c881a8835b06440d644238816108a212c40b084907260c981c88387064c0e14447881a111a0e2c19303891fa63e387e88fdf1f1c3f747eb8f8e1faa3f3c7c70fcd23fe3e291ce91571f148fe47db8f8a1f6a221c40d0885112620684488fbb1f143ee47ed8f8e1fb2428c8ab10a1211645588449133244c44c48eb92262442467c91311d5227648988ce9073244c41c480d913a2032416c89d1059209644e88249013241c40448bf920e22fa418c90710611ad649a86b4919b24d446648c5926a2312433c93510cd22164a58884912f256c44b480792b6201a465c95b119523864b388e09117259c44548959256225246dc93f11b520a64aa88288a27254c28947fd92a61ff235ac9270d69186e48d861a91fb246430d459b920a166a47dc8ff0b35238e480859a91c323ec2cd48999206166a44bc8fd0b35144e4708512912b238c289438391320e0a434c8970705201e44a8382841721a41054007900e001a402c805000d1ff63fe800690132024003480d901a001a9f8c62f0dc94fbe3388065099a11129f6c67d08a54e6602f9398a7d701a49c0534580ca4d12180c41506014b5e0cd92d68a2f1f4428b52e580ca4b92939c41724e54a3e2f8928ea53707e494d5275882649d222ac07708a949a62099268a4c701d4931524180ee490204dc071013503f60ae80fc8eb31f443ac4217833a085a3f9c7cf0fe51fde3e787f68ff31f3c3fc41d78336075a0eac19b03a9129620b84a482e7056c0b941bd833206f20ddc199037506de0cc81b6837306640dc41d38336074a21bc413086d10f6209843c8fc31f343f04459882a1162163c19f058d148620c8520836b06640da51bf876e46fa21cc413087110d620984348aef1a042bb534380ea4d0a94ac3eb25294936209924ca7d3017c0328ff8897f12fc21c53e7872e0e4419a53e5804a18ac0eb53e385ce0e8a9f0c47d246d4f7e04880dea59b07a496653dd8cfa48da9edd33508894f660358084a6d3194c9b453d7856a472c15b53d580d202128e6c2b5056e09de1f491cc83b301ac0cd92d70cfe09d413b81d8a7a701ac9aa4865913a21929bdc1ed26f54f4601f92aa83b307649e7c31b07454b2e0f4819324ce093496553cd810a002c07252cd8326093439292cca797010c24892aaa79319ec35b863891e7166c479855aa78f07b43dc92e925921a7a8f0d1e101094c9e993869ca78b0ca41b753c383360ca434181d482d7066c0ec81d7063648f2093c2eb02d6049a9aac19b26a94c263409308a783242c473c95b11cd15263418329248d03ee94e85b301f6148229ec5490a7910a62058428838f064c0e3537b832619949bd533b83264e6412b933a83b701d40cd833103b5483e0cd920e88b7105422d532583264c929dfc5450b0d116e03c845aa77b155c2cd88f391e6252c47f520f864e483a9ddc665267d4ee631f865f0e4a1a729aec74f0cae4d729aac68326a94ede11983a2a43301e490c4925904a249434e53b5924a2092411c8230542241c44053b390ca186c44e891a8a7714ec2d94457882a115a2bbc41500ee15dc22c445788ba115a938c5e524e14ec60b093af87de06129d6c6430a561dba494c93f12514eae42e82a0a75303ac12282a0a587064c96153a78a86161a9a0c64d0a8a4d02449c96711260e0a9d2c405056d4d5e33b9356a747189c355533f8326079c99f53a1810619c420688251046227448388c110c6111c09a9344a73f1d3c3d4539d89aa4e149cc539b8c921adc39a86e6a73319a426a8444a72f18bc38c5395860e4d129c9c03f010d4e4620a86770912115a9c7c19b241d250e3cc894310c94e362a3858aa7170eec121443b882610ea9c4c03f01094e1e222938581be20bc45e461f8c3e1c629c1c6750d554e0601e8084a5870714152885da58621729bfc03d010d4df6249935ea6f70c1c0e35369882601249b453798ae60cac0a3537785e2151c3c25375880a4dc29b9c2eb05c60e8a974c19325d14dc60b48184a6df18ac3168024a6db1034188931b268a4cbe99788bea6d71054324804908f64da62628438a6af19349ab536782d2011406453658e861aaa9b1c73526a1250e44e8942922f255448b861a8fbf1b8c37387df253d22d60cd81d89017202c45a53618cee11ec9afc64d0d5d4d762a582f10f094d6e0b48120a5d319bc97453598d6e1b9a9abc47b0d514d5619481d8a6a7102c0178428a6a31adc38c534f8e6a19cc38c534188264d029a6c7350e314d2e41e8848a5a308541d148afa5a222ba9a4c1930cde0c440e353478cee10542428456a68301349a05345832619c40e353438cf2498a9a0c48f08754cfe12581c4a67b0914075533b917e4cbc0e240d1808a034299cc0090032195c2a1843aa66f15140905335a42222ea999c54705e20492998c7ad0f5e19ec941532f920e218a996c23d098a032a995c62f0e3d15b62b685670b654ca634f8445264f4abc48e5325849a0712991c62f0efd4c865ee8c010dee302298fc079244d46f620991bca5e301140b492f0a61f0c44987531d880a06127e5c02d00523f2a98dc66d0aaa111a19dc90710450ce619c838f0675)) (q (ReplayFast.packedGroup 6 0x4e0421f937509223eec7e184f90bfa410ca1281270b0a148c0ec92d7048a41c406f800308510766266805f0cc6111445d921103b23f1c7e7842900064e120ecc4cd00be198c22288bb24220244966938521b5049e331806b2702133430986150c7a18fc99490dd1c6e38d446f90db03b200fc2a38126a087023422e90e72092133402f8663088a22f446d80d5218222ec414882f09223f0c27c85fd080a06327e1c06b27021c8c7e1928d20e6410c86d4fc38e5243147e192d70122091406f423384661aec82753f987c6101a9f9c035095e432a9edc603112e242a865c4f711b2235c90892af27f54306873808d08ba0354035904927b61244875805f099a198c22288bd255e236c48e90cb21824fe4a1484f703fe4e049f950c18e521a4c86050cb8cc61114957891d27f21ca434c86a10c7e07fc86553f9a70250929c2c05f273209449c253f781e64952862c7290e4643129edd04900be439c26680d500d6023422e938909224e049ed8b2d069a0d7c1ac8b91174a2dec20193eb857a0bda9efc68303ad41c68388fc700b64f7a9bdc2150c714dd61938146a183430c8608663088a50b4957942ea6b74b1c222532984a21c1286fc25116c54366331863f2651435e31386e2a0e701ac94693811f9d41b635f904f812e085a06ad00501aa42f2826c13120f50356046849b01a93ece095880081ab023422e904921ce4fbc46088650ce2017c21f80d5209a092c0e48fb3026241b2826c0d52191412ea0092cca09350ac0464fd18bfa06227e6d1f125613ece93281c889e719cc32487350d55036632486aa81ab4014046849b01aa42f487384cd011a11749f788bb117a484441488db01b2124486c90431f9a00f49c08013047a052c06384a702d2413c01c84250a4616142fe818309e61c8415b40d988ba439c9f788c110ca19c402f80d9080a0dbc18181c9048a0ac4248823d1f653f262fe85849f674fbc45e88db117620a42668fd121bd237e908805f081a412c7e380ef0122510440040d988ba4fe49f788c110ca22ec908805f099a41ec9bd849127b6432c01e93810c7e0054a1f92a3084600e4291935b2091035685e90e7011a035446f80d9090e438206cd0d708ba4134243907327d6433420294451f661994205805d032603bc01c93f71f9250fc95188ad0e3a1ff406c81c8a09b435c22e848720e64fac8668405288a509c7d9d04d26ea3ecc7e454278cca0174077803927ee3f24a1f92a3115a22c438e88db038e1a4c27b53eb80ba509c9bd48dfa7d6237aa1ed2a3280213da46fc8df090e42d246fd0d700d2064c02e848721c2237c7e450d7890e435a06ac08d09360352a1ac73d25613f468218fd0a827192c9c1412d825a20029fcc06927f1035606a9004a1cb0fac1d140d5a86202348738491217a03548755043812200d425780b309ea0584076c5fd030d035622e90e501aa4fbc460886511764844a09943521aa1014a1e9443030a41c407681690072410aa1ec45d28863eea06ad3ef1182219445d94130326017c206806927d60354a1e544586060dbaa21c13317e53ece09593f681db41c4a1f92a281ab484402e8193028a051c97e80ed0606072406a880128823f1c01c8fb2a8834b34018904aa86b0174a1a937b20e150fe253823d02954fde205805d03264fdaa1ac63f03da1a7c48f891d242250d4966806927023f42686c1311a1950f603493811f9a02440a292fd01da413c018880ca87717f40c654398ca61b8aa1bc06925f950d602e871d255e4dec9f79072a86719f490e5431890e023246fc40b01224b3401a9431115920b6059882d11bd50c63fe80ed02894fe69fc8084a567017495950d78922435aa17c91d26c950b639490c8a857121c8725429a6ca437aa13c863117e4fbc87253f7812200d49fb53dba19e3f149ed90caa84b430c86093db1f85045e08b80fca84718f43dd869ea59b00d496654218c8610a2a0fc12b0ff950762a2843aa0db41cc266906ca837092c0e25419870a0cf2402c80501bd505e02194158c9a10e2a09c6650ce24382a08c6750d5d503e45f813308914b2e021906f80da021a836d06d00ba41cc83a906f03d24b2aa06c06b0111502e33a939ea8130b0c07e5293a526433c85981e9217d4fde9fb92cca80f18442134805905e2012a02d335088d4f6e01a92cd0cc64f6aa01c06b25193eee7dd907520e641c433184cd00be00d49ed92cca803236c45846a3853646a2350c6a30c221a828dec0ef00620244400454b8a9646f28e7c7b9239d4ffe25180a09c7738e471d85b2a3d70fa48f553fd895e109a9fdc4270c2211129fcc00d02894fde3fe88aca7eb480c9b253f3a19612bc7e253c7a6ca18fc01c891f242210a29ddd1af02f94e563318444a6db017412586650389237646e8922a6cb18fc34e533f8cfa116299dc6630e52111498dd2c709f14c569979344a59b12bc95152cb8ce2092c94cd29925c9438e32984389fff400c7ff84cf21c54ace9f7867104964a62801c4cd0996400a94cc8c110ca0712949d2932186079485b529383da07fc858528d84d64a1633f81d6a4cb0c0c0a351fd8d0a11623efc6510fbd47be33792b281f7475c07d51cf8cca4c52497c7c5125d46ee1f5929292cf1f148f7495b8cca4b324aac6652595254e33293c6929719a499d493f80de46ea25fc413097d) (q (ReplayFast.packedGroup 6 0x1f4c35e85b2ab3716f4a73558185ea5602accc2130505565e2dc953eab2b1b3c36186388ef31dcc3bc8638ab271794a67926f0c055646314861d0f09533e1ed94ceab1f211c303454b8cae152c21d958d818205ca1bbc17f0453211c301422384520ddc1115179a2f23e742319184a6b31cdc9ac558b88be11b47c0558988da11ac7d45587a2fa3e542389180a57317043b587db25724752ac2c6b90949560e1e587e0a8f351e42d9557f874e0a34abf55818cb206f2142c5f90fed0a061428391050124162dc921b120955fe1048224aafb143c470557b8e1e55caa7cd3e704fd537e3f594df29f154ee14d84e32a7553e61ab94f8aaf322a42cd55778f1e474aabac5f72ae70fb43fc425d81ba1c0c12e4d278eca1da469355718d060752ab7c5bb115555b628e80fcaad701c40e95569815e0892a9cd53912b9559e37c956587c217cc3f655638d260a648a0481990321f02ab0c5f924f9557e1d681a306b60b7aaaec6550371531e1ee86fb0be2127c06e94c690f3097443c84daa9ef03fca7b555b8fc2523e328948f0dcd55662e287dca3f70a648fd555783960db2aaac7550a41554e087906aaaa31e3caa7c949237d55363de94df0fd5552e3f791ad030148d60699234aa9321dc12e55478caa06da446c807111a0c4a43bc84f10ed55161c082daa99f1794a6755438b8a1f6aaa0c5c5120954fe24f84b2aa7b19449ac553b87aa1bdc2f7892c92a31654298481990322542a9cc8e90a6154de0e592feaa6b202447e55338da61b1e3638638aa630f54a81c5eb2a0554be1ea87eaaa0f17bca8354e192c65382a96c3b10ed61f6aa88c5cf079217dc1f587f70ff21b2ca8854cd8bda0f843c794cd29c154ae2f883e12a0d54a637c87ecaa4f0af417d55258ca610eaa91c5f329a153162e087bd298a1f6aa90d1c50fb9547e2e787e0a97b52f4258551d893e12c2a8dc6930f7d5466447884aaa2f19fc0ea55158e1e0fb413f951380e20a0aa88c67b24ed543e8d587ecaa1b078487b550b908a23b2a84c8a912a1541e37b87ecaa0b46e43ed55038f1e1faaa80c5f101ba0602a7fc24329fb19540dd54fb876e17243ee54f98ed21ef2a7bc75b05f553d624f84daa9e701c401254f18ec61d94677492d925a1fb2a77d23309b553b633d87a8a9d71a0422948d391a6135aa74c7030fd9531ea6384daa9cf04240b254e5a37222aaa71c5c10ec61f6aa70c763237d4e5e998867b272d537e409896aa9bb22644b754db91d214b2a6cc3e50505535e29c85b2a9ab1e5c3f554d3826a0c52a68c3db299f1e443f554cda3da1faaa65c6730d5953260df827ea98f48cc0c048d58cf2075243cc87911a95316409895ca98712cca60c8cd108152fe47b896ea97b22744b054bb92ba204c3e054b9920a02bca5bc95f119a12caa5ac83d106952ce2a386ec836b012c0da54b182521e2419b54af8c9e06daa56c077247152ae1f493cf050d52a63239328a94f01040dc54a58ce20712a51c855265151bea3783a2a94301bc0a2549f826a4d12a4ec02d10aa51f2a4dc27901d521a6332805711be071c15d83d704ba21d443454998cca1904394869ca92f17dc3fb549580e64f72a49c2ed024550862959420a9232054471454180e21502a47c62f0f09523604881c3026e200212ac641005a1994029881f103a492438e8907035a24ac46f81c705760eb41298255112621ac112548b8c524e5aa44c0470371521e32792b0a8cb196ca3254538096514aa42c753058d430632d804f2181520e0eb827711695206025865905ea06eaa3fc049086d507623c941ca8fb1904994547b8cb6013c21e5479813249caa3bc21d163d51d643f82a0a8e7198c234802d28e31904492546f8d7e085a874c6410cbe1c948749328a8db00a40298082a8d703cc1768124a8d315c423c91fca8cf0bbc0dd5465809e10ea492c925010515a62b485630b65518e2538426897f11dc25f546185da047aa2fc63f28ad51762a29274a64f197c39184cb264d516e3078582a8b30ef40b9454b809a152a25fc049097d515e21484270b7e143c25988cd11c5515610e82a0a64b19ac99254538c9e514617681baa8930b4ca24544f80ee490aa26c4a72897191c213542b8cee50aaa20c66b00525102a24c64503594ff632393fca88f19a401484cb2589511633b86aca8870af419b544184ae50fe041942fa5b20712a16c4950d6150ae2408300a85319dc24286aea84f1a140eb542582622e429fdc72908ca1a72413c7fd104e02d29fac45f25654e462a7860f0b114c9e9938444a6eb109c901869ca65300cc10e81aaa5ef00e416881aca5e7018418381c6a087410c48f52cf857a0fa419b52c385424b3c35052858082022a923c64f037143a6924891f0d394376266933aa1b7017412586652585431632381ab240e10a2860c8b503ae06ec13b81b8a0eb196c0dd47e9a5e61fa2839c497011941c632d81b8a09f08dc0dc504980da4e42821d24903593f3e02080849f8f006c0924fc384e203927ddc27125ed38de2578b2a91bf19940f781c4905f19c4032824d09964a622a0c279250914ee9fa92cc83b3150429d41278d060cc492340d5a00a4c3406a90e72092133486093d3024e43a49ba90750aaa2f5a093d0e72092133402f808d08ba198c22288bd1252236c41788bb1052484486080d500d6) (ReplayFast.packedGroup 6 0x37ea082c4ab08ba3a3c1ce838b1422090c6c3846f08d204146d18da5097a5174b19410584020e2c1cc81db020a38fc75c821d0ca612f4a2e84351c02150c78482ff05ae30ba082c8b9040204143928e3514423732082c725117208041c583990ca6581c25e804d086a150c17f81051bce36fc510c21d28fa577cae34105873a0e4c45c82830402056c082821d1b8a094460680af021232d2082c7250052080460a88292492588c6e2809100a609440588a21144a32440828800982b21f40a695c705423704a3495c083b708042d885a70b4216b471d8eaf1da60874320947d0ca6581c25e804d086a1c9432f8857249237dc2a1887f123e3b5c150814d0d361ed4122824d1c323b6c0ed8e54942312ac6c3815f02ba24f42378ec491730e741c9815f01d648bc18044ab9d1e05740af8d87040258b4874893d117200a42558c151422198c02c8083103e207419d9211255e248cb0c854f2402333475c863f0852148c3078584999b4ee49cc8dcc982b12acb168eed082a1374747839d02b6169c1c9815f08fe4c2491b87fb0d0a09fc07595c10c1e331c6698ccd199e30543e386f707c216f49384d4980a601549208dc0942300a40af815d127a08047698eaf277218fc48f892324220cec21480830a46015c02a96171caa38646fb814302a657aa255d62d095657dc76f44dbabee3aba255d0e902be057449e8ec51b0e3a3cb1690e9117208040148663258a0164041881d255e58642f4871d103e4844377865509ba3bb431f8429084e16fc28784a70956480426d892b0d6e1b8c736867f0e2a1bbc26e838b0b4e0e4c2d087e11aa21fdc470860f1e2224242ff8a1089b7136c6a494909173057c0ae893d1d1e08046d1802f2c6a36bcafb96291b4a198c02c88b92c3158d674787252c6958a601784dd2bee58a46d250e9ac5a13747478d8704020e741c582432c7a1c948748d951b5e00b4afb8da50cc60164041881d255e5864b1496419b46587e329961eac5301643318d4704024b1404185e9103e48049088d8b09a2517a874ce8f2c5a361c100962921d20164a4e8e44ac7b58b47768e8f1b0e0804b1e80292c8243a423f8c70ac83198c02c947301060cec491869d26ca18ec31e8e351c82122c25e963f8a8610d2b1ece8f040258acb14d6291d1d58b66c38e8f1dda080459a87291de9587612295be9ddb3a3c6c382010e4257c4b0e80291dda58b4874866328e64b1487384cd2c7748046e250e9840216c42d385a10b5a38eca4e90e900ae014c7698e550a82373ab1cceaf28e638d2b16c02904021a242d8815d0b42057c49e84c7093a58b47578eb30cc64b14b10c4cd2c4158b601496391d96198c02c962cac7312bc6344eed9d1e361caf8961d0d123bb43a456379bea5834b18c14d1c2d58be31786ea9ddb1c84b178415005208040ae815f0d6e19f4b18881f067648444918e450332195449e96370c723b14966936528421984776874f1de158de0ae815f033224f4012804b1bf64b346fa5631805251b4041805700aa583470695e51b8158be100821d28fa527442b805300aa21fc15082452c1a56fc6e0561d8e4208046d4962f082a58d46ca8641005a58c440f833b2422492449181ad2932365c0cd96370d3a368c32f866108f236bcb0e856f267d58de39082010d420b246ca802d0c820e2c2d0842927724d9429187691b5e19743308db30d6e587493b86ecac63020c02a9630ac6b0804b17841502ba057c0cc8025009658ce6c7814d2c6358346c9562f82ba057c6d2962b0cc6016449e8da3005e58b6ae69364ac5736546d2947380b251cab14c20108fe2ca2b13c06512b55896048938589aa4e12b11c1f528f915262b78548ac4348046e6561f897a4d62b0ec2011b6e390ca4e90e900ae014c7868e692bca377ab0dd61b0cfe19ec734561b9e1a1a0c730561980b2111ab0bc15d02b6012c09056159e323c74788c6510e9e3c4473696138d6e4b72b08c4070309583e0f18e2eac0b194cb02560d82ba15c40a2560b8c7e190473a804f1c5d582610181fb1ce2514471756078ca6122cb02c4bd0871580e37295efabde1f829b7c15d02be4dbab00c2572739347e32485a10b5a347c676854d0ef64c64affc6270dd557f63248741092a1aa2afdc48f0d5d57e62578b46abef11fc9ee55f5812202d2af9c45f1ae557c60ad860f030d57be32586a8abdb48046eb55eb864e3a5aaf4c45d08e25254767549b9b9e526c72a55e7884e22be4578082abcb057ca4d55e3873216b49aa95a50eb157860718282abbf492443e55ddabba013c0218d5eabbb35bc0208e34abb7480414155d99c2e3a4caebc327262557566fb81531d2d574e0ae8153029a38cc7058327028557462f38376ab9f01346f355cda76a020aae5cd5f2b6608040eb86791c7957266c7814d1b25571e12882a0ab8b03ac92855c3849a079c61655c1ab8209441258e60ab8316c42d385a10b5a371c1269250ab7f057c07555bd9ca2092c6e655b782ba057cadb55bb899a56aaadcd2d9010556de0dc81990c460092adac3d307ed56cead981dd03e6358aad9ce2d03ce357aad8d5b103ea07a471655b19c7a077472e55afa40209f2ad6c21d130556ae9008d8aab5304cc0bd49038baa0f1448155a78d0a01e486055a585de06daad1c0af02cd56863869236ab3f1b143688638ab3b)))) (q (q (ReplayFast.packedGroup 6 0x24f4adb804b18461c9c27b84cb1d2e3abc6fb95a528423b5a611ceb9156a3a84a1095a51e11305e2d885a70b4216b471d8e3300b233b49a193551c16244c721461591ae2074957881f1d1e087410c8029014e00cc0828a910c9207f460b8615288e308c71f87352736347e9568c2919db38b49f7963a9853104c339815d02be066c012842f0d51308ea239211043200a42d8815d0b4e16842d6815f127a131c9cd8eb9084e184496284cd184348049284615a422087410c85b102ba056c2d0815f1c7224f42638eaf0816109c30a86431dae30bc6fb8c11014a4ea260bc10500b238e4adb804b182d235e747821d0432029c01981051522235c02c805700aa395471c8e192b6e4d0c02595d4982f054c6fb48d79d1e087401480a700660414548808303ce07f446b8e551c722abe74b934328a638640a68df691af3a3c14c8297051607f410e80a700660414548815d02be103460b84f711ae4abc2228669155e24f42798e3e982f10347478299052e0a2c0fe81e7043a05740af84cb099a2abc49e8e2d1c7e572c13c8dc4955f3a3c10e82190066029c0828a910b621684263939b1d722abc55ace3f1d42514c7004aaf843200a41ce838b02b60e4c0a68c23155e305c6108c290e6a101c13f93431c412abe0ae80a50216040421288ad0ffa2abc55a857d0e6a05147104c2381fe056c611810b0212347a548c5b102ba056c2d0815f1b5635ec7728ecf0052119c2068059241e33b410e8e3d033224f4263849d1d6a308c5488a93014a00940258dfd2752207c04181e703fa053472e93291d394ea69088801020e1092676cdab1af63b94767920f08ce16c40ae815b0b42057c9d48e3d033224f4263849d184632945498025009606c46fe810919d94ea6907805908ce00a40f98083103e20a4afa95eca41f0164233802902ba057c2578eb5127a38f40f9821d0106528c410861110fe4b1426684e32752375a082c033020a4d1c6bd920f02be057420a819b004a01346fe814d28d2387a907ce8f0066029c9a38ee51af636ac0af815d082a04140cd8025004e3ad44938e3d009637f4508815f02ba10540cd8025004e36ac77289271c7a012c6fe920f02a63a72508c14d1c3d249e2368927142152a60ad8188a5b3020c96c9324a8ef053471054559d6638d43939454a7fb39642368e50a44f3ba42368eb8820b4d1c0824927a40e4ff222bce591ca238b4257821d1949041605380331d1e0e740ae838b02be36ac6bd8ee51cba079c0828eb5127a090ca3b8e3c820b015c0f38029095e11b4041881f103a484438e84270c22249c0e2961d1bad029e0198e8f020a507c6d58ef91af600a40539227295239740f38057264a217c43192490676020c22e88b91bae115c9b7804d00963ad45088e3ca95310540ae815f03361a14012804d00963ad471e81f32952216419d95ed08af115ca365227814e00cca0f8d7b1d1e36ac0828ef9073a05741c5839302be11fc45c82831bae0944adf9227127a090c71e821d1859489e7478033283e35ec053839d020a0e4c23f88b9050656fc6d58dd71df237f475a95c3244e3972ae1c40b0122014c0148193264a217c400845501de387aadfc1e7284e3972053c033283e04141ce83931d9e576c053549183fa3a72994d5d71c3d029e019941f1af6041477c8dab1d1e057ca48819b014e3ad42319328814f3a3c6d5839d02ba0e2c0af84130ca624f425e80250486013460980a6a65358940758dd69827122cb1f40a79bfa38f410e81f30322016420680290716056c1cc8efd05fe191416b9329193e304c0808853014e1ff2a48c1050066507c77c86691af601647478dab00520e740ae838b02be39740f3824d038a218c19d808308c63ad449e82431c7a0874ae1547d9b2e398472a96251b8d507e3a0942ca67f09fcadf5241805200bc6d1522f82b6061a874ce3f1c723f2e33492c49e2307cc0fe8e329ddb19249d186e69aa30e2c0ad83932c2132d633c86aa820b1cdc0828c918c924ac2606c38b0b4257ba512c02d00523652508c1f329510416508961f00663a3c6d58d7b1d6a00a451281051c7a52a4323885906763034a51946d00ae375caf28e5c981b117423193dd1d9d04166bd8a25020a303432e867d0cfe4b6c72e8083103a480460a4c0d8d6e1cdc32a8c0d0dc930be0259580982b1c744938dd6981b06641c585a12b6e06dc00887790fc1289635b81e703e607f472e8e3d1d3a066c33f86552b6e578c0088638942300cc78286730e6e0e2c1ce824309571954355410582be057449e845d27ba361c76284631dbd00ce1ce815d0716057c25581050066284449e82432c3d284622e93dd142211bc23484da942335cc2308d6e8067041435b84ab08ba3a3c1ce815d07160e642d6815f1442104c329893d048628446a98d5f1aee087401981f528fa119442b8d73105619f4a4a933f1aae15bcafa897f094e18e421a86eb0ee21d62508c38b073a057c0ae84ab144224f4121810508ba3a3c100847108d236a47e590e71d96064410e947d292a4cfc4298dd30ae226040488053283e3872082c4ab02ba057c0828a11127a2886510846f08e23aca510cd7708d635ba508c10509563a3c6c3815d02be0804237847108d23acc6d48ee921ce3b2c2098725043a51f442b887f0542093472c819b28d2009470e804d029a) (q (ReplayFast.packedGroup 6 0x3a3c1bb8393073a09f405b838b0162090c002815b08ae18b451189dd043a02bc71c8a4527c24ab222bc0a71d1e0ddc1c9839d04fa02dc1c580b104860014244845708ba20a459e821d1c6a11ac71e48298b62169c2d085ad1642490c414448982ba057c20980430049115e7478377073a02dc1c580b1048600142d8815b0b4e16842d684c70c2a56c422b8489105320a472a4457ab6216c42d385a10b5a490c22b882983ba38ea1bbc393073a09f40588e8f1b2e362c6ca81dd04962c8205bc0a71d1e0e741c9920104fa02dc6cb8d8b099a4b5205bc393073a480413e85b1016e0e2c0588243014e001474785a106ee21f4263882911020874afc48819c5a4fa46e28671099a0244125938690fb0e4c1ce827d06ee05740af8043004a12445148a95043a13346e2437782ba057c22f882900864dbc012863306ee4d34ae08a231492087480148299c6a3734728821d099a092c64a482397662c2c0578b448c2b2bfc59580af163d0dde1c5839908ba1194a928e3d0a86151410e8efd1bfa0bfc16b8a2683530e741c9933e816f480405b4105843a38d205bc63107160e7405882430c4616c42d08413098e1b9c39080a71d1e0e4c13e80b7020a57049cd95b103523974728866308ca14ea058c0a7000a3a3c2d8839d02ba0e4c2d0815f033224f402084c726de0094058920104fa02dc08295c126a21c8439a81a91cba371c7288465099a017c9f941a98ce2092c6e6845f1bae07a429d4105948e292c25784cd1b9902de6cb8d8b099a092c52540b1882a369475784af1349029e9008e591b520014747839d02ba0e2c1c9815f04fa374c1258989130e0094020824321ce087459e4005814e001477a403383ce19c496240059b0e236405b810506ee001401984af2b763692019d6211d5d001605b8d8711b20ddc27184df1d1e029c2538033020a2a442d8839d02ba0e2c2d383930b4216b40af8413127a090c9cd88d7104638ec76981f3043a1854267887d1102373c4149249067603ac0d4808304fe00140cd80b1004a04240268df6904716c42d385a10b5a057c02c84cb099a38fc92881f3043a03ac04182451045235e46b8da491b305740af8a25127a49021bbcd87020a0ddc6d284671d1e029c05b84a700662a44324838b0b42236432e86690ce219b46d78d971b6e1adc39a819b0dc626ac93b48d9a58a079c0f981fd1b2e36546cf9453268657221bbc0b7095e3b146c38e8f014e00cc0828a91073a05741c5815f127a090c0af815d127a16c42d385a10b5a0ddc71d81f3043a30da1bbc15f02ba24f42338377043a39121bbc48f194d02d622f803509ee4fcc46c8005105202d205bcd871d1e00cc0538105152219242d8839d02ba0e2c2d385a10b5a057c1bb845d08ce11b46d28eaf268224f46fb82431c7607cc10e80b70c2a3b4c35b87350ce63034372461582be1c9cae382a1267a373a05bc02910fa20a492480b7021206a21bbce8f014e00cc0828a910c9205740af83771b4a016430a81e703e6365c6ca893d196a49046d187210e6a432c46bc4cb1b5d185602c815d02be18546ca893d2482368c041881f2422109c30895bb2589185602c86491d1e0e741c581a1005a090c041881f103a208490892af11b6512c6d18ced1b5e1cd49cd8c291b2e4fbcad543779d1e00cc0538105152216c41ce838b0b4200a41bb81a103e6249c1218615098e3abc9cd94471d71185630a837707160e740d08243168e104c1c5839d0342090c0ae815f11ae25fc01248d787160e740d08243085e2d121bbc6151d1e029c0198105152216c41ce815d0716169c2d085ad02be0ddc1218e3b11ae56cc788819b26864d5470585791c8615545198cad2ba60094ae792ac91af01640148649288e020c71f881d0e6a4e6c9578d1e86ef185474780a70066041454885b102ba16840af893d098e0ddc0af815d0332056c46b8c3518222824012804b036237dc0848c5091af079c0fe8aaf1ca90dde2d880a70b42057c0ae893d098e18540148e8f00660414548805911ae22ec45e88c1242220a446d88252bea02dc04181e703fa0ddc2658c17084a148c08596171845305e75c8c171b99308e55a8de90a8236fa1bbc15f02ba066427a85bd19562ab42f380250c0606c41bb890b19ea0dcc41e94e691af16c405385a102be057449e84c70c2a3a3c01981051522235c0fe85b1014e16842638b2a982f150472848d780b2057c0ae893d0052235c60b8c231dae4b9422294071ca13b5e26584cd09e637c62d8839d0b4e0e4c2d085ad02be09fcae24c23a8a601640af815d127a19249a18cb50e421cd46f893f30996308a6f8d6311be9305ea298059116e209404181e7182e05746f4814d1c1a4de40a28e690a9e19b4b0c4c1780b219249a19355182e132c65a8735184751dc55a4c17888a19b478e48d780b2057c0ae893d00523a4c46b81e71c9a305c46c8c23116220acafa8dcb0a823a84676c727099613da611c15f02ba24f47498427084a184429196192c2e153c6f88145029a384a60bd2111052109cafa86111b9611142a084cb1d41235e0af815d127a3a4c0cc815b010630d46088a09103e0094908804b036210946f8811118a118560148e8f014e00cc0828a910c9216c40ae85a102be086410e88d7103e20744109211255e236c30a8c17127a131c9cd815f02ba) (ReplayFast.packedGroup 6 0x10140024cd78716168437486e70ca21f8260bc15d02be18c43198024814f029c525c15b2639029e053808500d64c345254a918b4e04a42d6857907260e7413e8e7d1b9239e47248e851d16305c12b855519ad292ead88e812c1e3922053d073073a169c1c986550376470c0dc8241000a019c035827d014e292c54886b725721b6496ac0e9241e1fda95cc49124992a46002806700d62a4495c806d07260e7413e8c1725aa57045b152d5800a01446cd8e811cf23924742809108ca5802548ca911b914ae673e8e5903d23b92907c67b0e31292e24994170db21ac2053c241000a019c0368393073a01ac13e82ed011e056c2d085ad0a9a480c52584f32b822c0c5b28b631832029a525d203000a019c0368393073a01ac13e805102b62a445258186a40716c42d084c7000a019c0368e7d1b92366c73a8e79099a070a525c5fd1495470e11c955ca1bb1964a3350db80b200bc04192c5103e207426984d124224abca2b9618826f04dc40e4c138cae304a865c9150355412e2318444a00705740af819b00f2009242ac6470076185e42a81aa81d709a407541c3895e2f1209bc1930e3a07140e18617026e1ff278ec1e108e21994a384f118be605fa76bc4672bd103ae0af807101d538de34c92032599347e033920099eb39f477493251cb1335665681e71cb2132c72a4cad9cfa132c73c4cab9d1e079c7364c95827a1e5c7124c519d0a079c7304c3ba51e30d68d883f698533a042348e789847375c2328dce98332a5460bc4cf099a3b4a608c079284d2abe5878b49015e2f1254ac5b10b4e16842d68dd324a2132c6e74a4b949639540f48ece9523375c0f48dc694972a4477284cd14952a460f48a491cb1292e0ad887d1bfa30640858cd49493119486e4a4782ba056c99b4a4582b60612519ca331c92080472e4a3383ce07bc7404a23a45e00142d8839d07261684511806b04fa02345908b2d092203742638dcd1b1638dc6e94a298b620e742d383930b4216b41418b2d164203746e48dd324a2570426580791b9d288e6c380050e6a056c9d787210bfa056c57f8051001205745938a231646047c0848ded1bf636fc6fe847121b643746f480791bed288e1c58393080e0d9c5928b370262288c59d8a278be6548c8d6929094470e742d383932a2a1fdc5908b2d26f203746e04a09ac5636aa4eec467288d235e12693ab2649220606e8c3690b313345b148298c921ab2244c15d02b600ac51294611b1d115e39d94ca8547470c5af4005abe20012053c5230216585c6fd40059dea0014053819b091220a442c82a306ef11942358eae8547216441480a706ee19fc0eb824508ae1bbc002819b091206fc1518eaf182e198c02f8091099a4e1a151c15f02ba029c0cd8881004a188c42c8e8f10521ca41bb867f03ae091445a854108ae16c42d080050912131c1c5815b0b4e0e4c2d684af259a282445881f510fe236c27d85fd03120fbc20382a326aa498c1b382190af206f406a488190b23a3c4148729014e16c42d0800503361224263837709e6150422b839d071601041218881095e4b3445888b711b6203c27b96231b8a133471c48599d1e20a439480a70b621684002819b0912131c1bb867f09e6075c22b839d02ba0e2c0ad815f082a0094020824310b2220425792cd1162236c07684fa910301040ad89dd0c292166394845d08d6568408289dd187520a605385b10b4200140cd8489098e0ddc27985411d1e115c1ce815d0716057c75a84af105210540128041048638f410e8b469053375c76784cd1789115e1bb845709e636aa22bce8f014e0ddc2a08d8b0cfe075c12288b5000a066c2448da302ba056c0af846b08ae195402081bb004a10546d284cd00be4cec50585fd03fe06241b38d9e88af066c2448da308d61ca46c5815d02be36540fa8457004a10546d284cd1415115e6ca81f5033612246d1803b0c7e115c9aa8db70cc24d9448f8921249221fc0d682a505920fbc1b84457807e363c6ca838b0732367c17b82d116450dde4148005014e066c747815d02be0ddc22b8da91dd23b943928859082a509c01282450082439c0fa8857ac4651d442b48599052115c7728ee9000a029c0cd84891d6636a4747815f1d961184b1280e31ba5115e00280a7073a0e4c0af885900824dbc22b48599d1e0014053882906ee16c42d0819b0912131c1ce838b04862164013803f11ae509c12288812bf23ad471a8eb913ba5154aef9622910336ac6d1846b1101235e2d885a1098e235c6558c3713ba12bc6ca81f51b55277675a81f51c69235e46b95f9124f3abc2658eb890b305740af80250c4618c43a486e686ef0864493885906ed249e02095b690b3066c244810510b211ac46ccdab043a38f242cc19b10b202c43428487246d22060ad8d951b5636bc6c7864703ea1ca432f93c72772247c9248487035a044460748598912041442c8d951b5636bc32381f5264e017cad54859843a12bc71e8e3f209633b2414c0a7073a0e4c0af867908af57840eb43779b5208748734105820a368a05ac4af016902de08792b8814f480405340b18b62169c2d085ad1b4a087471d40a787160e740588243014e0014747839304fa0ddc05b95c108ae20a410e887d2c4621649258881259a56f2440c97f091121f66eb824b1cb920a6716824b1b89115e35b934e816f))) (q (ReplayFast.packedGroup 6 0x289475581bb05de04e43ac96131e1904e600b80190716168471986b70271289605394232c29134e3318469014e351c6c58a25103e207490892af088a111c26884d3099a36a4b03924128be368a512cd931aa205446cf49fd88d2001400480a713fa49040148d9b1b16365c95996071b5127f603e800500f6198c2348051014e020c40e871d255e111c2a789fd144a371a4fec4690cc6001402880a70106207495784470a9e1c741c9839d04fa01f403d89fd1c922896932934493fb198c0538469258a13342d3839326da51f472c86b70e6e4b52440c63f084d04e693b86e2825b04140028051014e0e741c98a2503b6020c40f881d24924abc614840d110209f40e5828300ea04b47408e3d1b56375c70f81912946024440086110272111a096c40d000a01440538a250106207495792df0cc6111c0968dc51b2a382c0488139027a27f43fe412d800a01440538083103a4abc3318447081a207c0c88c371b92366c7088091025930de32080a728e6198ca4e87291a8e362c86d96411b5130a67678e790162241c71c41dba5be00140048c2903b630b62348a33a1d2119c77241db88ba3b3c6d2847108de3b2c757961f03b5220651292df020a001400480a7146639349c38c3721d202c46e78881185943a623484632c0e3ad261bc0a7020a289472693870b62169c96f800500a216842d68083103a4abc61b8b2121d2311c71d50e9800a01445128083103e49249c390e90df60a3c4838ef8a1d34b7c00280511412527410e88811bad311e6e293991c7d30de5128c37188e43a410e828f14114e1e6148e791b923a04742865f26b313549624e4d820a28cc51292df000a014405386b70e6e587c7268c291d0239d4041863f103e48442138719094e18749ac4e4d94661cdc0538b2125be2362519c005014e2cb45148b211446037459a8dc91bae1ca46e94105800a029c1ce839300f201cc13e8a3325be04147478a291642288c46ccb1f051e2cd2082c00500f228cc1c98073073a09f40288009014e39c423b81051cba38b47248d9711b2394223bc4772c0904160028051020a3a1477c8e3f1b5e3ae446cc46f2939041651292df000a01449aa88630676020c7268257185a4e1c082846f11b14e1e740846f1ce94d563359325038a4a3612b8dc8a437397473093b91ca13a4e23b8aae9ce31adc33e87370e3139366eb846f1b9904de6e98e1d1b5239646a880290122092c09b4ddd8c7a1d3c6ee4d51810651b42444a33800a01cc0538d511d0239345198a289c9b366c00280731b9201e47248051014e3934a208a331d09393622e846f155e39d26a8c005072601cc1ce807904fa029c5198cd5ab822c82628d21b0fb92abe25e924c94670e4c0028073073a01e413e80a70d6e19f438c87371445284672c824b1ba5029e07580a7155e335432a81c3000a002436381bb05da28cc03a8c51040228446fe4c51814e2abc5198cd50386001403a8c5099ab335474081fb1c5d335610081f31c7931460538e111d0207ec7178655038600140049609029a37b2363c6c70406080473846c7a9223a02053cd510d8e19d43248e4d0386001400481bb00a2029c6c385a7072613cc9c194111c6631443908741148a11743fc83670f5a113466a95fb1d26079c6cd8e791cfa4fcc73a4e939b2e396472a93f31ca11b1e36380a71c9a070c6c3800500ea01dc03784f30102314400280511956079c6cd8dc904ae02449ce8e78995751f472446c7814e361c363867919551b1e72681c3000a00249238649037600640538d8707260e64363833719560e741c9807103aa13cc14146c7833219241cc85ad05de1d6436386aa8387011c0e14e4d814e361c72281f31d1d38ce1ce83932786544c9aa4dcb8096470a6abc04f23852abe0538d8694971ce474940eb814e16c42d095f1149638cc32a91c30472011c02784c71aae354c0758aae9aaf1d0c9d193369aa739346bd8d6303da35aa557d5f11c66470c02780470012012c11c81a11496029c94693871aa6355c5578e9b04063b926abcea104063be2557cd57099e2aba6abcdd70406372a557caaf1d3a054c6fe4aaf8b621684263815b04062abc6cf4d53804e35dcaee8d571aa635fc25784cf1af61c8c510943ca70f19543a18cb49c67029c6c38a4b1d5607dc7224d5f9c66357c6b181df1ad5347e0ad815f1a3d4d3e0268a46a67b4e1c99e8d7a9017202c9d64e938cfe09ac9a84e4d9d264d3a719ce3303ee07ac7164e339c9a07847195387a70e39740f08e3ca70f07bc0fd8e2ca69f3a740f78e4ca67b358c0f18d5e9d27080c0f58e5c9a3f08f406341c38caa09040dc40a7814e01a40ae815b028a02342bf8186814f029c0e1803f261a4cf20e1d30d014e4d3c02081c31a3e3a7471e81df1cb9347e68f81f903da38b268fce3303c639320e1c009007a001402185b10b42500c9c3939b1d26367c75095f11a3e131c74d8dcb099e070a9cdc04103f2382c0a78de6a70f387c6fe814f1d394d3e053933da69e3a7499e933b1c7a077c9ec8e5ca67b029c74e933d1d02079472e534f814e4d3c99e93871c9207b4738538783fe07a4726533d80d64cf29a7c0a726764d3c0fc81e327b239329a7ce3303da4f64716533f89824bba99ed38100094cee02091c2a66f1d0c32486e6a5731d0c3249444814f029c01e8009148a) (q (ReplayFast.packedGroup 6 0x185625388810005041e28880a7020e207c04180510c29041e39480a3014e16c40ad85a70b4216b40af92112492249c3f792a3094e033c10c8241120e041c71d4927814e16c40ad85a70b4216b40af8653098a10f40678543043209044838e3b1c820164331863d01064ed49fd47ef814e056c0af87c9ac721c1612080c68a23029c0048049008e1f2428884a70e0a48444408eaf000638d439494728f93011c02480090146029c2d885a70b4216b410c8705242249244838e3b020e38d2382c615103e020a30ac15f00b2015c029949a8a23056c06641db821e06b2083c63f0816029c02c866301064b1440e833b255e248c22387050f921f2c6a581910ffd0416053815b02be39e402c8663020a020c40f833b2422492449181070302033cb05869d0e42335a0c0c4a70982131473e92a31ce9041e05382190482241c717410582b6057c0ed40d1901e241a000c0a5014e05740ad81050336041c00085111da6197c3928181277218fc48f892324220cec21480830a46014402a8e1902860c9c74b815301a237da0c0c0a702ba057c7578413009200940c0805128e1144605180a702b6057c02c8663258a020c40f881d0676484492492af1246111c30a8d4f0fde1c1475c8511098a241c10c80ce8e0b17a4331863f27f61c1421347ef9a9e17a433180a3014e01240238eb91c7e18fca2593fb0e0b127ca2b4615814e1c9426593b90c26012402396388c274bbc001c4c1098a3aca000c19b014e05740ad815f0002009c001802f005a00ac288872503024e142448071004a104cb1c8df5048256040678ebd098218f49938eb2830316c40ad85a70b4216b40af8e3b03023aba288c15b02be3ae40c08e3e8913056c0af8dcd03023712083c105014a029c0ad815f020e4e1c0edc02703b5041e0389200820b029c1ce839304fe041402b81071cf23a144a580e71b91076e017802d1cea38bc0c0c4c502730904067412d80124802083c10500ae0e741c9827f014a028c05381071a9e04b40048027008e020c71f82551be104b699f81071da6029c2d885a70b4216b477492b301ce4942083c66500ae029c0ad815f049a1c94992895b11ae218443186130c7e0864494833b0e0a020c01380cf098213144938eb2820b02940538e491caa39843929473038638b2052c0a7000a00240288105025a01c40528107027239246cb8e551cc200a4a2380831cb20cec4919607243504e60538005025a01c40528105020e04e40378181248200a40158d9b1b4a364c4fe8daf1b1e589c0a8863d1b3e4d746d941818cca00140288009014e020c40e833b0e3a248c46f8181049a39e49628cad0df6581c9b28e748303001402880a70cca020c40e871d038e0c0c957839300de169c7698e211232111c786854f0ff21eb209cc00500a23a046d58e5d1df200a496c4107800a00240ed810714663b3a083c46902710296af880a50d6e0014096806f00e204140538107030212247678e5d1c3e24649078f00891304140968107000a014400480a70912218c19d8083248200a40158a471b1d12260538105025a029408381810d6e0014037807126a2483c2448e551c324c3c76d4489800a04b4037807100a2002405389fd144a00a4041881d255e12243948e591c3a246477844899c22244c7454181800a01c4028824503023b3c72a8ecb0912237a0c0c00500a206046d58e5d005219c4a1f4181800a01440c0848911be39243948b3489130014028815b10c2218c43f833b010600a46cd81850e520fbc15241819b52396401495b911bd041e76b8ee508d23b2a052c6b70dde0014096806f00e2041402880090e6e2abc5048edf091209143878c2d014e00140288105025a01c403787211dbe18840528dab1b2e27f433188df0e9e1c746d9891d0c7a1a72052c721000a04b403880d3020a014403e80a70b62056c2d080290106207c40e88210e3a4abc43f80a5020e131c24e8bb3161602bc1508e8111be3922083c0a71652001400481b90db251ec2c0922e814b10340028051014e056c96f8b1f0c2a2cb4594897915fe2cec05285f1255a1b5421583e11002106c59c8b2f020e1724288852f11ca46bc8d5818112261fba504c721000a041400b801900fa029c0ad959f0c72194c32a86d3093a076c5048c0f186602bc6344aaf8e6e1c84053867b144a3b3c6d28e551c323b2c76d802908e256e49874a25814e27f40148a251466397470f89191e01289632e846928e6020c40e833b255e248c350869d26ca18f45128e0d1c3a47bc7124a259226390c7608f1502a2150c75382ef2b2127f66d58d931b2e36dc234891889130014096806f001227f40148d9302a212246cf49fd814e00140288105025a01c40378edf001227f45198e5d2742387a4fec6290e421adc0028051014e169c1c984690cc6020c19d89230e3e1a743fb863d0e9e3c62096c105025a3b7a269d2770b4e0e4c3fb413988e23b2c22e846f155e3aba096c12d020a00140288009014e3c14234866313fa01d4269802901064b1440f881d067648449578923144a372409c8a951bb2581c666413980a201d46e089131bbe372433186550032029c37786b702724b746ee93fa944b001403a84cd09aa389c09cc051122604e477a80092c0e3b1209cc1bf2c36198c32a80090032029c1cc85ad0c7e4d942138721094e) (ReplayFast.packedGroup 6 0x5704a52461580664b143348e608a23192426d448d814e056c0af80c9018e129c10c82411c5e191c0d5c427240e06aa061c48d2c090296747800900020e741c980a50cf2030c288828303ad184e40f881d24924abc22286110cd206ac71f451180124bb4002448989963f2a061c001014a19e400480050c921adc39a80c2814b12240528009000a000432480a70a22002400280491ca2395423180271cc206a433493591b8d136e39a94ca891302940048005000219240538489025a136c288c6b70e6a19cc061c5110185152633892988a231adc007801107161684269871489b706fc0138009035212fc6e78dd3105e376225fc057037e020c40e871d255e4c9467a93ef1da504b60048005092a04b2244c009000a012422e812d03b7076c231846d1d95076e75784671d6504b63a084c10a0d030e37180c30dc902960528000820f191c97b40d1821e042c58240a580124d1a000c07d014a000422e936901a211a42378a211d5e4cfc00480452c6d041648a890681a30004052845d26d23ad42368ee5267e118c7678009008a37f40a6960d1c3d000605280a700023a040688eb5005e041c72e81db1d9e04143388057010604b460a881c820b00040838e5d00ae029408281c31c79076e00081071cba015c0528e8101a23ad401780a702b6057c0ed800900e604146eb80831c7a207c40e824124221c74067941b054b129ca0341db882a0004052815d02be076c71e8199008e00920edc0a5020e000472e80a700ae034475a802f0106207c92492110c8e041421481ad008a043c6fe4107800202940838415200601146fe815303b63a7402a932883b7000405280d11d6a041c20a9003008e38f432380451bfa01e401780a70106207c908924903b610a2083c15b02be3b3c0838e3d0482011c0634181899a4b12083c05901a23ad408280451bfa191c02c802f014e020c0a9881f103a3a749089249255e10a4a1081ad0a463bf416486510f0a1d3c7808913265104160688eb50c8e00bc053815b02be020c42a881f04324844a3180ce81a30124001c4c525dd0006052815b02be00040828107004e00bc016800301a2033c25f824121cd041e0828001014a041c0c082a50912060420a843f2006012426d8eb2854b02940008107082a029c1529003009201140238e751d721c9428842a5814a000408281070302029c0ae815f054a24f425f90e71dd239f472c864104a90a96728920100ae0a9404144bf8ca612fa152ce752b820a920c0c00300124bba083c105000202940538181020e00240288073267e39f43098e58820f06040828001020e12262448e5900ae152405384892402184e6e995b9125512261ce8393091115261ce83931cfa1226ad78e70820f060431f841b020a0004053839d072609fc0838e491cfa3a1423f88b9251a310a083d2012b82041c0298083054b207419d871d1246237c90d41079b8e041c12ac05712b506060528001082a400c023804500f218fc08280a70c2606046f68de71bf64ee42608e010d6e579439b8dbf00a6215410c8cd68303029c00080a50c7e04140c0881f242249242148079082a400c023863f03b50606342807902be020c07180531a92374a083c5b10b4e16842d68c20820b000405280a7020a041c0048049008a011c0c082550e521224af285110c7e184c9dc93651c7e380433081531e1a3a8419492f5048a152445888b710fe203c15281ad07de49122a4d3b92842152478446138012247c491921124920cec214808300aa076cb068de483b7076cae945119c6a37d43208eb90cbe1a7448f924925360534aec44898e5201240238045082a029c2888e351bea373432080530106207c19d9249124606b434e82d70cc2197c75e8ec109123ae2288c7290012011c02280a70a2222dc9088825123e020c9b2805300aa19846e08ddf06624c4a288c729014e144440f808300a60154b068dc08a2318fc21480a724921444491833b0106014c6e281db1b7d1446924863f0852148c05393650d4219842888de71c0a06b416487691c0619443d84511814e4d9433093b9249218fc21484152842076c71f8e431c82122635b874f0ca24b7212ac0a5020a041c0048049008e01140538e2f1cea582c6f692ed1b92014c041881f242249240ed84288303041c00481050002029c0c0808300ae0154b068e0c830302940838047008a012400781050002028c053833b12460604244805704a9122619d8923103e484420a80a71c92394490d8de90e521adc33e942126ca399433086511cd21d3c31c42558c82029c40f9249035a241c1d6833b1246207438e94991e3a237c6a687230412095443441819c6a38bc716863f0e52199434e4107820a000420a80a5014e05740af9003020e129c26285110c26020c40f881d24221c740c092a31c6a39440cc892b004a01cc244461382ba057c0288057004a06647164511814a04140838001082a400c05386130a22020a309c4c5094e029c40f833b2422248c0c092a329323942288c15d02be01444bd8024820f4bbc052410580020294017802d01a211e49b440d1838638d2000c0a5014e056c0af80010d6e04140688027005e00b401586130e52041c26287c8820f056c0af80cf048238d46f386530a8a10f2068c0a702b6057c288810701924cfc06386150432090445b80d121cd))))) (q (q (q (ReplayFast.packedGroup 6 0x169c1c985ad02be031c0648219094e1b340d4813900d6019c034813704fa483c2bc80d50c8206ac7578eb31ca24acc6e6413982b6057c06484a7018e08640ae936f02720094246863f03561204873448d9d66120639489c08273480409c427980ca15220d5c03b035506a67178e750076123209cc19b04f2269c60c8a9502723b2c7748065129502960008d87092e0294053800500ce288c51440c3942239f2052c03d0149000e00080030936361a001c64900061f2400186492996000c3248001014e0e741c9827f0352030c096806719a904de05381370b62169c2d085ad1cc23ae47748ed327ea494209bd5c1073a0e4c13f8480825b00046c340c3814e00043248003035200149b48137007a04b40614137800a4da400186490002029c60b936f181a1b8c26081368353359c73c8e49104a06a4002803d26de1ab20d4ce7900ca3a1403380691b924d5470884d5281e218a001c001014e0e742d38393073216b43a087350ff2000c33c867504fe06a40028d8700ce01a42bc833d09a657045488e1089a7312c6248c95188106a600186790e6a1d0400080a726d204dc00480a4800700040018005014a00f46c34137835204dc73c8e7d1d0a392473a8dc900ca117c4a54137800a4dfc06140038012029400140c39ae635dc6bf8d6f1ac6117c41740a582b6057c06386d90191000e39a83930b621d04000839d0b42361c033806b04fa4df490184c72b822d7c5b0848116c6137c7744001814e05740af8001014a000c06181370336134c26d874103b6104c01280711451136e0018001026e19e422e882889a7117428841378002000c22e864909b6029400180c30c263a3c09b824d09a5184e72a846308ce3944b038e5889a7029400180c3026e0e741c9827f2be212060738b6318322a54152c4d51d9504de769846308ce3ae4b038ee88187029400080a7073a0e4c20a900301860014039827d0c2604dc51441399cb2371c2678e60826f000400186490cee11743a086a88187030c03992ec81871054052900300020e741c9827d0c26000c22e8001289e105405290031d1e57041c9839d04fa000c22e93690732030c9fe922726120cf477a846d1b9a385c76084cf062232da061c0a5267d000e74780a50002029c1ce815d0726057c09b8139000610548018481285609f473895c1148200940288077267e0e4c1ce827d2b8228fc5218083103e207438e80c326aa39b2061c5b10b4e16842d68daf1cc24944a468e208007000405281370272030c3a080031d1e19240538eaf267e001400c801700a2020c40f881d24221c7430a80711caa4c9476986b70ce61c5438c84d3048a1b8c15281c48c2b000c00080a5026e030c757933f1b4a3a3c09c80a7000a0144041881f103a1c74205839d0726373c27980911da60a0c9aa82511caa01d44fc8fb31c3104de00181371dbd09e61ce8393255104de09b861525da1054052900304f2015c0298dc684f30e4c20a80a520060e7413e8e8f02be057430a80250332305c09b800126d619dc053934d04f1185609b800126d6105405290031d1e029c1ce839300a201cc13e8613038609e2309c67726c509e630982791d6633d401795b88c27056c0af8e3f1d7200b442a80830432207c0679211289909e60ad815f0e4e09e410c80cf094e184c992886110c6236c19d84f70106133c0178dcc8c2738b4728802d115e512a13cc8d71c5a215472841378c26029c0528e8f0006001409b827900a2005c00c80010c9236940148083103a1c743d880711caa4c9476986b70e6a19cc30a47b1873a0e4c6e784f31da6306414190de8c2700140008073000a029c2798a28826f014400c8ecb200601dc0398e1d026e054474d4279a55a129c00280191d1e0294000839d0726184c13c900300e609f45af95c10e6a4d5a13cc00500a2000c7478001014e3694288802901062074410871d11b609e2309d2ad0006000423d8ede84f301447698727264a13dc72a80711831000e0008279005200ac00192412682363a001c0a504f200b40178613000638d230ac71509a61b8a309c0a5097f056c0af8704827300b4017815b02be030c9208e35098204e213cc0a50c2a4cfc13c861500b210fc74780a5014e12fc0e18611010620749578c470c262a5460c93991dd1184e02c80a70106207c908815b02be4b1430986690432033c25384c528963ae2308c07125d912fe1ce839304fe039c412843f258a2a5460c84bf1cb109e630a80010c92029c35b87350ce61ec437186e5094e130426282190482184426284c10ce61cd435b8059014e1c6412287ef04f221547598dcd099a2cb23f7c4c5014e01640418855103a394438e94a48c2301648738e350106207c40e92110e3a109c30892c5099a1c646e2824504f2529471647b18c2a02940ad815f01921b84063461980324b9a269c6b7071616842694615800213cc3f78059014e020c40e871d103e00142068e8f000216c42d385a10b5a18543d8807510d2184430c86691b5e494471094a3012220040778151156921a62d885a70b4216b4962886924a2133424a8ee890d3132c26a84951ba5185602c8083103a1c7400280710c2a21a42659325092a3962434c05901062074957800500e22094223806f0e3a3984a4f8e20904b19a43388e608fdf029c59447c98cf21ab23d8c43f1956) (q (ReplayFast.packedGroup 6 0x212a767c3b723913b2e804830b1fd53b063cb81351e893af61f085f32616559224cc499011935ae7d481f51eb1359e6c48e9104023c1a363c6c71af6359c0ff8d6a9d7311847cb4e4d87c2393275acf6b1efa07a47d44eb3857a0cca757cf7d20ae05348434e0d876e17247064ea784620e8a750c7e91ada07fc6be47e99ad239cc1018e82860b0c143f44e3b9c763daa614c5d718513a767918f2903f23cb274dcead1e0e080c6c44e798b921fbc0858e789d2f1aac95886750fe93a3e33a87aa9d170edc8e48e85908a5382712c6ef1c493a0629085b28f9317b41f087c9027a4c2a73ece7522d139e6a8591d49ceb39b40f681eb1f511fa61eb830904a61fa2738c961102e1fba736d10b1ed607dc85e4e69878206c408c82f69ccb019c9e64e6187ca101a726c20d04fa47cc06986ef1c9a3c4272ec06b27bd3966141827d0cfe395603588b49ca30fbc0c64e4da35a5592717c3ed1c5d39267be8cf521fd390e98993d49c8302fc1214e3f82620c52666c5d7199938f62f992909c773d640f18fa89c730f3c1a483f69c6b0eac3ed4e338f4a1fea717c7130e2236ca701d57f074e21b47014e2d8caa0bfa712c7890ff538860d082f89c3f17bca744e1d989625c270cc825296205f270bc19f1b6d368e155820d07da1c3c2618da30d0647ca708d565246a3c42706c7dd12ca136a705c38f05ed3816a54827690e71f4c10883a2861b46bc439830d112536a60628da89c0722841fc4e018bda46d26fec15d057e472a6fac5c9076e37d40b24dfb8ec653126fbc1192b1937d64b291be9be355fc420c86f108137b63a687b5101537a60b880c528f1379e03a81d69bcb1dfc17d4ddf822604640124ddd8be24a426ecd1b102f1375e8ec83f89ba746c41fc4dcf87a60d8c61a85a09b9b1d6c6e4c3c325f1187e30e861e873b0e5c1c4839d1b25371e1cb838905f1343e0998d0e9b8b0b043ac480b901627e26e0c2f905f636fe02581b89b6f0afc0124db38782472c8f382c10c7136be94783dd2a910c3612c830d02f136ae3b187bc9b53176c0b94da5906e055a655c7a31955368e13f8d8b050536561e1815b057a36526cdc4a10946085a6cbc213050d36561f687cf0f461e746c9d1e726f60e8a6c7c047248d362e03888b49aff0b041d14d638c4218743d74d51986a4a426a7c085093935368d883f29a97012421e4d498eaa18e26a3c4c10a1133d603581d299af08341e0800123a2090a66ac2e10745333608e8172995b1c4c31c4cab8f3a18e2625c8a907ed31261e9817e988f011c8274c37827a17b40be4c2d92c622a430a4c29878204740628172913b0d7c1fd4871913a21c2611c7090e1a18e2610c45f27e530663e3927090b3175c42c412d88ca04b260ac05f2739303e2329326981b198c9fd453b88d614ea55ac46121b1152e32b854a955f0f7ca9446458bc2474a09cc63d027104de32281369523137460c4a4780b2412a05bc3b1016d29062709596947f17b4ad44a338c9a57ea514c3af29cd28960fd9472944700ec862489580924cb2289c4110a251f2e20888948d6b1f2c35a420b832a082a457c3b3115d20962f988248f930f6c3e444db876e136a510c03b2895284603294a494131964ad249fd8b8254b24fcc0392841049e2b9812692f30134a0e495b83d24db24a5c4152611246e33c891a9227018c48944bf8caa12fa07ac2e701e924f620a90029257013c83849298bba560a493c07923f924561f3927d27921fda46fd52b24de0ff246cc5b909de181245cd545043d22be2e395a290fb171c1fb91d92b4521a62de83af0c064834acd4861a49a4da41214859838619540dd8855823605ca412c3e10fd520061db85c9107a46e40b294f7237d1fbe2e0810b076e05923e4c5eb29a91ec62fb83eb0fed152e21a85db0a951c162f991af235605f418587ea8d5b17842de86028c2b0d8c1fd4613a4f605f22d0c5ed026605f22a4c60324de1faa29ec27f05060254a7945118756538a26dc5c902cd134e026853d2a49130e1f6870f0fe912fe02382410379123625b84c30b650c663289612862f0c641bd831681eb03d4a42448180ae237a1c9c393090208040f79006890340640f3900e87273c9479381e91e590dde79281dd1e4506ae7fd900703c23c9a0d4c67d0e2904e633087b50d3d04de16b81ac825b019499340c38a560b5c62940b1a67248da052c0772c19000e25e86e2800304b4000806d090e030a000c12d014a030caf8813700020294053839d072601ac033827d000604e472a8ecb1b9e4db4125872910c20a8c43f83770542194c9b48219037202c209cc0671bc2029400095f100060e4c035839d00ce09f4034805105461034053846108ca3acc72c8e1d0ca64adc9b4819326da15146d4885f237a37ea001c0671cf239f46e48465099a2ed2000d5f100063b3c0008d7b1d020294053839d07263b94061806b00ce04e4611827d10fa2162061d37f0009029600180a702ba057c22e80a5025a124424b813701863a047678ee5027206a472e819b004a48046eb84cd135506a609c92b32bd904e603580671cba4acc6eb4137801200f400240c3873a0e4c09b84bf000a01ac033827d014e056c0af8705000a480c0338b3516421ca40614137814e0e741c98137000a480c96f806b00ce236413e8b20826f1174053839d02b6) (ReplayFast.packedGroup 6 0x30dc5c54c31a9e630c2a74d1af252136de8f38db7074530c65ae94e92a3230c2a96c6290c3a1dfa861c3ab218638d28edc5110756476aa94c605108e05faa91c1e9142154661458b269a6f16ec2dc85b71a6d54563ba854caa270d7c1a48b249bcb0bec3a792031bc953cea798b3d052e2c82a86c3a707562d52a7bc351171553ce1468291163d53a61458b4284a70f7412954e7915e476492854e187ba1682396c72d12d95356a9e8928a9a7068c14c90c8a99717543bb87e0911705544198835111620f418a83751e4d531609992450b4152ee55791ed2ab152d62e38a2884a746bc445889302f2094c18954b1a3da1f72a54d3c911fd519e1d1831b04f9343e0988d0ea897512ca334e3f87b238faa4cc6590f010386a2b80e10c714cfe00d800d267d51be1e385dd2931508600d82c328dd03e619780f8a3c3019c8f053fd80165082812c00b0012038a6a4d1d71a9216ca070c619003e038274ece9d04064ff27fecffd204a07ec74e54a590060b1aa51c3e71d2f192474b40f981f21d5c16353e187b24f826d4c3c71b515076098941ca93f07bc87f48558bae0f1c05f8854a45701d4915489b83c63e7212fc3e904bd0b2e1ac90d484370eb410d82d30596226aa4ed1af0b41526e9c4803f002a0492a4cc23d02e5524612b90fe85bb0e9416e548d8096090aa42c3ab0fb951f628d85b2a8f34df49bf5477848e0c4a95ac681256951d608791d49c7f212c4478e3ea8e708241d688069c7f0aec1a18e3ea65718a4995483990720b72874c3e121d2540aa38c34305b93f1e0058fc6a8db02fc0b95469a3725562167c86d100e0b3c11050df8266425212cc849109a201c43a82b921be0962a33c7531959518e1e483a2a8c3090c35b945f8caa1b8aa2bc01d002e0382a2ac09d0949513e00d801501c912e62e985b30972153216cc0ff05b14d5e1f093569c3b0f5470e544d9f42419c0a690a2a89718d401182c69c2346bc8d58e10a8830e94a20544787625562a22d3f312ca27f216ac3b705a9312e1aa8fcb14510b564b4897105aa312aa07d40f113d51061ea835707ed50fe0998154a87b46bc8d58f112aca034c3778286a8571bdc3f34e338e9e1eaa3b3c3bf0fc11d7e1f58e328c371d7c3b3861aa84f19dc31c542180120392a0ec3d9111646bc1898179037e034c13e5241a48220fa16ac3b705a94fee9fd93f4907320e4443489b9136258c3ec54038caa500aa0dc32d04f9505e32781baa7cf09849f3540fa35e3c42a03c1fb2245500e02081ba84bf46bc8d58e19072e384212dc25f06fa096a9fec1f720014fee422896323b94fd62e48a28a7e70ebc2e1811102c94fbe1e783f6a7d30edc2e491b90fb938461f08e10986f0f6461b51c983f645a283ac04f20e90b5641e91b923920b548df53e1827a17b418a951902f939861568e60a7bf068c86a53cd8c961e029e4c961102e28a29e3c00d002a0212420c841113d4ede1ea9506a75b0e9c1104cad8e2232b29d5c6b70cfe1c529d4c64103594e8e0989086a7434bb4039806709394e760048120a3a30f148e8539b85f6012c17c53879026212a9c2c169244d4df6009800901954dee00f8011018d1c161ed870510754db62f983e102f93c461f08f10a6d74b6402082f6a6c71174510535da356548a9a6c693269a538a9acc6290d554d5e1fb91b11c79365e315867b1b2e00929aac1ed1ed54d363b194baa68f084c05d93fea67f032c0b9530b81464c2a996c64f0c960bf2994c6510dd54c9e13f8281042646da985c0ff02e54c2637780d305014be632886e4a5ef55cc3fa85f90d061eba97ac0750501387670e87eca5df06740cd827e8e5b24cc39652e78bf21fea96fc3c3199a047491346118506184413f52d985ee480c0dc52d580ce4bb2968c6550dc94ace3e992d0a553189c372430fa3563b4c3e383d9235e46ac788830f01a6224c1038282a5370f941dc8406861f0f6c2f98825061e05f26bfc7d11afd4a66141827d251b19fc45a47ffa70200f400980c68ebb1d743ff4df78bb60f0c6fb527ba7124e040b946b38e9e1acc3bf52718f26534a932c5150a9a15f49b45251874e0fe2922c84b248320dc0aa5235a53a1dfa913d20329120bda710c75b1c41486e4ab87dc9c3317cc1f091af23563862901c2f70cb20bea8fec20920e147de8d78a3ea3a30be432a8dc0a37b0ed4a7151b58a5a166425850e992de213c2d04841a3562092112c8410449437e0df8334a1b719548fb50d987aa0fe2862c06f0285430e8e283f89f630d947d850b18b86042c29a4951907620fc8d588e912a21fb2745c10b1d1541c637d8daea0af1e4c287813d0ab5413e1f38406a09707e487b50099eba3d240fc8f62a00716547f5c8e70a613f2e8ec83f69f671e4c7cbc50f0c2717b43094f4ba96a0562793c5c31e4d202e3a6880a9dfb3bf4861950d1ee93bf677e81ef03f642c2794c5c307523c9e08581649e3b019c035827c9e2b22d413e4f0d8f221ef217ac3c105ea09040b94f098f9a0f042ee892905e20b949db81729e033df487f81e121913a9e1e082e11d4d3bf67a581e31eb53be608591d49de30f9415484069c830f040d88e409dcb18ac31887148fbf0f0437087cd0fbd3b6e9c4803f002a04823efc15b0bba24a4365823d0fbe0b9c0b94ed783fa08040f391049da71bbcab24da59b4a))) (q (ReplayFast.packedGroup 6 0x1f343908729000635e2992c6810ade1ea2779c63f08de4d4a777ceef08e21a7439496509ddf1f4c2d783a10b4a167c73f8ecd1dde4ad433e8ef31dd61ed4392869a92b739fc4ad93251dd63b34a4a8dd4ac0f013cb03567b8c7a3bbc7498ed8a9331f443e69498acf31a749da9632acef207495792e30a9e1eb278bc6650fa21f343e7881d06764abc49192e301d21c84350869d0f2618f478b949985de5262b3ac69f0cfa3bec10c80571d06235c74987271dcd4c563e887cf0f521eac2a78303262959ce40194a0ace31e3c78f5315a62a4b8ab37c5730f51509e3e987d1082a509ab32c7452cc959b63e985af074216942cf8ec31d62105495a566b8c7e3b22b34c02900563642752c7cd0f6a3a942a1952c99a7334c37b8cceaccf396c7298e931cad59963e987cd04724b42b31c56f0f655986234846f1d61597e771965d9d92118c6c4565b8a8e1dfa2c1c5230b05596632d8978acaf3ab43dc8f1eacab15c4a56487b854221ec43f871d1242284434d863d1ccd594e74c80651c9d59463918e7b0cfa3a1ab27c67b0e3d1a7e3e987d10332104c32d863888ef1a84933872908ee3baa0d4c7d30f9e1a7c7278e950cca4ee49b28ea30e4206a234fc4150fa616bc3e883a10b4a167c0cc8655256a18e432e867d0d3e3aec76187b924cd1a7e31f93b90d3e1ee4787564d9da23adc2318d7cac9718fc31e8ebeac93519427e947a87e713bc628425387a60e9415d83f304a6227aa0dc3972835591e08592411e4d591637c8c18a5170f4c2f3928aa3fb03748fe5643876a3142717c7cf1c5d59062f385bb2a514fbe1a593eeac7f0f9c3fb563d82624a441a19244a3970f048e588730e3158ee39388d69cdb39b40f581df1eb158e622e808cac6f0c0c38e93448927124c0465635846e24aab19c05703ce020a971c67125c5375e01d81ae8c13375c304563183be3d82b17cbbd09d62f32b16c4f117654e7600a939cac570e44203562982620f6411456278ba205cab10cecf269605f2aeaca2926961682a07d40f07f550ae14d92509c6b38d43db83f6999b252471a494f87560a6ca909250914f1cbc43cc933121d0fd614d83f48ab73334aea86d50b7a156c58483d32c42333458b88a707922c0414d887924a1229e66685b50fc216f42ad8b0907a658842db8b11199a1dec5828b19074a0d5c1fb8879914e23ac303455bac4216f42db8b1112e625dc66695d50b1e16342da8591077e1b6c58c86d5162e253c58e83e70dc2240c3f086c916022c143ad8771122a17e45878b1310f21fd43c48cab160e04f41a2855a90f325cc4bb86ef195a2c0c104828f01ba0f7443c494f8b7a33342db8b112baa17f436a894f0a1615f42de8ccd1632575436a8b172c421634589878f161e588ca15494f8b7a5754b108ccd0dc216dc5888903160a2c0457f95470346439a2adc7bd0ab623de47b894eac4b19dc2295623a4de181ab10c5bd199a575436a8b1709d22c3ab0fc3e12a05587606e94eeac371784301507181ba41c2a9cc9fd0ed654e27fec07104e53a7674e8ffca26344c423784692259415e2f690569493017c5244e1f87be387a09bc037026d566e3258cb4aab70ebcacd52ef8b9e556a29ed2ef0a7922e61d688b8a3df01948f74c518b763142a6fc3d529bd585e1e18ddf1c2e0bfab04c3a92c11543e2f2950f0c0558562b88458ab9310540cd95c8ac230ed43ed560f8766059ab06c1ff03fa07c47a8560b870a0cda9f2c19b27c958267e58166a1eb3dcc0f090f4ac0b150c17d560192ca5502affc3d30b4157ee03a92fcabf355045a155f7a6ce0bda22cc07708b157c60098009018d211e4238604a99b2cdc57f8b39165e533459d55ef8d0a18e2af6c3e11831352e2628d4aabd72c9c1b18b36abd307ec0f09112a26344c42319136abcb3dd47b784611ee15696ad2854caa1f543c48455e3871e0e1417c55e180ae473aaefc01b001a032aaeec0f70241576e0ee81f31ec1576624e8413085a18e2aebcefd19aa3a0c6b481ef1c953a861ea8c188fd33a843f44ccd8b7616f458d45198786333208bc519022d57562de85b91619574e0408156ab030b04ac0487d876621f287bc9a509d6267a750cea103fa080474f4ab58fd22ad276bced721ed573e1d48166956b39ec6b48e83156a39da86cc3ab21b1572e32a86ea956b016455a55c98d0a567aae2c5b90b6e2f1aae1cf7303d643d2ae0d593171d4c8e32893230dd556fe6e086290efd56f6325864f05f156ee326843aab7346c492855b787aa4a22467c8cf114d56ce40987beab6316e4ac945498bca152276bced72b6207a40ff8f5cab633b5c7b181e51f093a0609092d8857f0afc74055af8c4258baad5c6cf0daa10f2740c39b05823a02ad4c3c31c2e0bec17c81991bbd569692682fca3ef47dc48455a3857a0fac1994117857e045aad0c655294d565e30e95feab1b0f4c1fc558396b630dc5b355818eea145aa6bc5bb0b722f4229fc53f29ad55fe5948ba105222d7aaa4c83d115d551632984349a97194c6a551b3871e0e1417f50e580da4a12423c84702f908a62f3822902f940261e991b299ab0ba466a4e7d8f9e0af48724e759cfa39d4aa281e303f64022aa2cf4d03de42caa9ec65f0d3954661cb838905fd43dea8c90ef21ee080c7ad5519aa323dd40f68f6caa3307bc0f59122a9e7) (q (ReplayFast.packedGroup 6 0x16ac6ac854d0b06198c6f787a90f56153c2b98303065237ac0328d2f25c61c5c46082452d0937ae7298deb1c1e27e403194049bdf1a0c737867b0d06526434584571ab2167c2d5854d0b061f3c69783030f5a153c57892e29a5f52646e180650d1634bc9ca8af195e222ea6e1caf110bd34be03294992c96198c34581c91b8634bc48f8af1a4222bc26e1c6fb1e2534be3e78953092e348c78945838f9e3adc6ff89f90a5622b438e92af1a4a1974341867b1cbe3bec03292e325ca153c2c187ac9a4b1f443e787a90f56153c19492e31cbd254e697869c8b070c0c0e487030df63502045c58312a6022c390866d08ae1a2ca4c84971d9234946be8d830c7e1ed434c891f242259f46ac8d5a9a4b254c6928d598caa2a82692c08b12a63b2422b8f07005e0164a4c866d0d1618fc692891f1246484419d80830d1608046ac89f92cca3a226acc2012cca37ba2c1c95301163b24a4c87210cda115c34585831426202c31f8d590a4651ac73f8d831a4a24749578dc29a4b1c843458d250d31370e3368dc29cff148c31f87210cda1ed42958699123a4abc6ad8dc3ac32153ca2d4d59a9321a2c2cf85ab0caa2a842a68bb68b073c1c2d2868b0f1216ac21f85790cda18fc6928699123e247490892af1226356430785831de535660468d5c92a7202c764808b1ab218fc390866d0d163ab43dc895304061a6448e92af1226370c6c44d599d5a1a2c336872126ca247495789130c7e254c6e18923067635649cc8e2b1bc63624b0c854f2ce5370e5098dc29ab31a2c7898e2b1cde284c2a08d891ab200bc0414dc3943e383a4a9c06512a5356602c806300be35645098dc29c4759946b44a138082125c955408b8116115c7838f1314263b22697cd891a5b07bc7374d258f121264a4c9656942718fc34587d30f9a1f3c0e186552cca1b8c9688dbd1d22129c10c8035084e22b4458871d105657d46f1854101d239bc12295228117202c04587252cca3a42045c45701161874405868b1a4a52645098d2d1912125c74d4d258cda115c34584992c9634b46448699092e247c74d921115422bc678d8ec92cfa3822550c04b28a1287e02084972819202e22b8f068117115c3e987d10332195431c861910163c1ca4c808b14271e24b2b408ba932115c21f8a130022022a405c1990fa21f4c31c80110376186422b843f09323c1c50f880b0116284a405c68b05920bb44058aa1092e3622405c45709321a2c4054a1f8d16115c24c82c9143e0bb4578880b8e4a59946f78e7710163a2255ac8b51cdd287e21f8457093201f4509d6650f9e1fa45098a1f0e4a1bdc55a408b892e022a24ccf070f6a3c6a22bc4950932349422b87471c46141a22bc64f08ae1a2c3e9839f0fa20e540cc8d2f140e18e4748867904fe1a3c7374d2f9a5e19e473781e71d2134be327868b0fa61f440cc899f0c71349632784571e25348e69186fb0e0634ba691cd250df2348a347c24d1885126624c8d888d171174b1c868f249a1a2a711d6650e8316bc2cf81c3098d1a3e347845d0d62070c3a0468b8d16597a3a0c5af0b3e1b644958741098d1a3e34796390d1659346be8ed108ce581c7734937acc235d42308d708d1f1a2cb1c868f126e35d423096071ae124de34596390d1e11bc23496071d611a3e9608d7908d23b32345c45d0d1e43943454795a84e066432d95ef1cbe24ac74181e72ce91a3eb41879508ba11c43478e23126e07bc73f931f1ca539fe21f81990cb657bcb334e239c461a7c73f87b90f6a3a94a4c8f1a9cff169420a81990b3e1f4c2d783a10cb64ad478f4e238fa21f3c66093251d8533063dc87b51d2a526475f495b882a1f4c2d783a10b4a167c0cc8ebb0cb6519495a85431e1e1ed47854937882a10fc3e985af074216942cf81991d92196c83a869f28ca57bc95a82c90cfa148cb33895b1dd63c3c2a18f0b0e9a1dbc49b871d19774c3c22a8e2292b71a7c32e865b12b61a6c39087251aae39fa4adc057123a1c7421f8e931aae256a347c795087e117476494650a8659ea346c30918bd1a2e3ca942708ba35f46b8892b249a32ec347868b0d1a1b646444cbb83321e546b8865b2bde359434f867d1b02169420a859f0fa616bc1d092b51b0a509c6be8cbb1d2635e265dc45d28ca148c34f865d20ea0b2439185431b061ed43a6876f1272247c34d81e91aae35a23cac4150fa60e7c2d787d1074216941ca859f0f9e0e6c0cc840b2d0618fc23786552bde4ad431c865d0cfa4a14028807700e601b42288d5d067a0a1c6ac8d651b0a36041888257032632ec65b8cc103921bf43ca93b2a50b5a0c237845d250a3622620cd811aca0e7c1ca827f1ad207a4620568590ca0722b41cf07284f066432794269883093462056638fa21f3c3409662abdf1f4c3e884152bdd581620a8ee2a4cf1514b0240038fa61f3435087212d0239fc93380031dd539fe3e987cd000639fab40c7290e463a1ab3fc7d10f9e596634187a8a8d7012ca3552398fa21f3c9924e6780aa020a72dc5a50826066432d859f0fa616bc1d092b51cd611c4a4c84792cb2399c6f581390056248c19d814d0106383c0289238981b3034b038e5a981b5264733863d08d2016434f804f181e3034731891d124619ec957833b1cd6244c0418e0f005637ac176854525f548e62b89238acfb11844fc56518fa6) (ReplayFast.packedGroup 6 0x1948e78d6d05de2a846c18d5b0e9a1ed409c863d10f6247c48e82471272245c957876d0ede4b8c97285c10a4e154c26486b511c5197e26684cb1bb514ee6d68d991b7257846d044239d0e079c73142559a5a3c1a0d4c07d073e0e841ca87e90402575a093cf1309963b8a05ac07101c5023e0f786650e5259e2045c65f0352509c20a853b016a13743a0868b0fa206640e1865518de049c04795332bde19f404584af1b5a36c46ce8d990c7e0952045c19903521954af780b509ba1d0463794270a76022c3458eb7084659b473b8e531982015c4aa465f835202d426e8741073e0e540cc875d0846195463786ef2bde39dc32f827f1ca60934622475d8352509c20a853b016a13743a0868b0fa20664017875d0caa31bc093808f2a6657bc741865d0cfa397c77d8881849a115a3aec53b005e06a405a84dd0e821a2c31f92a32422247c3ae812711021c84a9e475d816a13743a08c6f0cbf197c0d494270a76066474181ef0caa57bc725465f8352509c20a853b016a13743a087d1033208040f38e5f024e023c34295328a77022c29d94271dc514ee29d81a88b07133c6e8453b816a13743a081990eba160c6b881c30caa31bc09388811aaa57bc6b487210cbe14ec6b24881882a02d426e87410fa61f440cc81c30caa31bc09395ef0c721c8432e867d1b623a1c731853b83d214ea211c4150fa61f440cc84231d751d7620a80b509ba1d0434587d3073e1f441ca81991d6e35f40e1865518de36b4af786391d0612bc72f867d1df609fc1268487198919663da92391b09160e0368fce816b02d477b4483848a09346088d648353022c77140b581163b8c34587d30fa2066420a9427016a3adc0e186552cca36b4af786391d0600d472f865d0cfa3bec1268457035235f222bc1e700ae50bcb1940b5882a1f4c3e88199016a108e33e86550c7102d6b328199016a108c32a95ee8847108c72581ef0352388a211c1e9040235940d4c48321c902d605a808b0d160e7c1ca81991d7639dc32a95ef2cda394c13f8cc1049a25546218057090635c205ac4150d161f4c2d783a10b4a167c0cc80b51d224ee432a95ef256a06a4787949902723c2a05ace91123a1c7420a87d30b5e0e842d2859f033202d432a95ef256a398c65d8f0e816b247438e80b508fe4c7a05ac39f072a09fc3458e6f049a120462184831b11023e3e987cd2b95022e32c808b0e8202d4047864f0fa61f3439a86e2811f3b242c1808b0e82049c05a8ec901161d04345808f038631bc6d684231b1a115c2a0875d1c96080450f8d648ebb115c0f781e9143e35a2211c63f087e13345098d1d117612749088881084600e42918e091b7a05a476d408f9d921c84345808f1e0e198c31f8e36811f022c3a08c6f0caa02d422b88f31cde023c0f789f8811f39bc22b8e9103d235f422b868b03d2079474f808f15423bfc24c8dff0eba3c0a556c05f099a3082479c7d10a82584c55684cd1bc502d6789808b0e8202d4093c7d30f9a517a05ac08b0e823b2421f8c870996115c34587d30fa2167c3e685ab03321c840e186550dd631bc10c80b511e654cc54c8aad093a12bc6ce81ff1b422a84047854d024e36d42958ac091e73b2426581c301161d0463787d30f9a19543758219016a115c345862b11e612bc6ce81ff040207a46d08d551b322a8404780410d06049c6da81bb1b720b246f648f39d92132c0e1808b0e821f4c3e686550dd6086405a863f08ae10fc3458d1d093a23cc2139211191102d605a8dac91e731bc32a81c3007200d46c888f31b3a2a840ff8da09913132c334868b117611140288fce990f193c26587d30f9a1b8c327868b0fa61f440cc87210b0634c468e8aad0d4a18e2637c7d30f9a195411c86ea943f010449a4a1380be13349ca445788ae3b224a9cc890d4a285c31c48f38fa61f443e68199038619544798dac922331cc2c08c8691e718e435286e29017070c6da445788ae19660458ef688af115c2c1c4af038636f222bc08b0e822caa093c4af03863642045c80b024e160c045868b11e6125c22b8d891d5a18f43319423123e247490892af0cb1115e47984970b06115c74d46599d921f0c32c48f39016160c22b8ead11e607b44a98e9a91e7183c045868b0f9a1f3c63a8c7718de16ec1f08548824f202cb3581268cb3198c017935302a2586452384270a1e17a424f85bf11e5049e2c1868b0fa21f3478d86592902049c3bf85231d923ab47048039085222b438e81531b12284c715891112a7287c7374127a9021964331858301161a2c3e887cd12a63aa474a8df300721dfc2918429115a4abc69281272cfe38542a78063088d3496331843f0d160e543e7839b2ca6393c22381ef0a9e35b43d68a130665254e10181ed1a5e520450f8d851ab6049c0a78d5c8b07526478d808b1e3e526422b868b0b06254c3ae8d591bfd27e60f38e828ebb3adc3218af11cbe01943388193081a167c3e687cf0b5603fc29589f90a9a22b438e92af1a4a4b8c972867b0a9e3bec3d6830303921c0c37f8d430eba35124a9caf112a639ba697d0731ac92bc63e887cf0d060ca43d549538e4206fca4c964b0cc61a2c2cf87cf0b5635642a68af125c6153c3d683031b864d140f78d2f1bd659f4908891f12a6125c2c34deba0e635c2697d0731ab5160ea4c84570d161f4c3e8859f0f9e)))) (q (q (ReplayFast.packedGroup 6 0x2962204c7cf14de29a431586350f5259c453141c98006391c0c884131d92190c20a8ee30f9e18c431584090046006431a82d31d5a277422e857d048e1ea4456924b1e3e1c74957866d0e9a244c47e8e2b02920c9c1818e6f00ca072497282450dfe1c7c78949dd8f9a259455387651545259620a8ee30826006400880872cb90b5e0018e470046004416482d7024a38224adc41708323c6478d85b292ab26ac947898892a749bc2ff493d81ba40fa49cd62b0485248627189a4922f245c26a84cb2019245e88a84cd202124460ad85d109ed23ce55f95411471238e55384c913c1235e8f6851090bb0f9495f429f90ba0a7a45ec5070a16173427b48818032007c071487f8bf216ca43dc3b9209d20be2ec87e0903b3c9c1d986d9146d132626492231017202c20a84170832196c305860d08be3b7c77185b29017104c305860d1d923b148eb47e988c63e823cac46f1d711db622f8f9a8ebb11b423391768aa7154c7674741ac0222ba350c0190022021a345c195032e201a29dc9330e55132629d89b90992196e307860b0c1a3bd477b91d68c2f39c4a7d453b89921db430344c9933e132430b89af0a7616044dc46178a76185c1db85c91d162b942878f270216196641f88e90a5d185e2bf857d15da3a2c569453b8b9214ec25384e10cb6242c345857d0cb23a2c560453b8b924fa448587410eb913264cf861709ba14ec35084c90b921d743b6d3e912151d76301868b0bc615f456046a189ba16043508ab089932b4c55985d3099114ee30b853b12161d063a085c91d162bb430185e315911a2e34586028e8313743508e8b15711ad61ea83f68d431734264468b8bc61784562465b876e51a232ccab909c22b2230bc4af1c19154e4b294fa8a7720f48dc8ecf0a5646fa293c75b01fe37d227bc7cf0bee475a264c4170826131c0518e0c891319ec39c935086430c849e744838c3a189c373447780b200b430b44578c821a72211c09118290e8689895e4854f0ed42dd87dc854351640c64247807610a2045c5cf0ecd013e0278003127a569a001c0031dee581c04541a9811a3622001c08b000600ce248808c8007022c32d800300662a8412381a90542355c3ca42a181161a7c32e868b1da237e46ab86730cf200ac73d8ed51102395a0d4c2470116196c0198aa120ea0bbc00184dd0d3e1974495821908261a2c3e987d1033206a476c8df91aae18f40158e7b04021ca40478eef1cae248496e887f1daa0a84ae3814d048a374470d83272ad506a60458d570332022c32d95ef0d12091c01990750352396c045869f0cfa5a0483a82470332196caf7868903521694209859f0fa616bc1d092b500660bbc32e892b0432106c34580570a76020c19d89230d3a1a8423c863d12b6235c7444247811641d401982ef000624ac10c869f0cb61a2c0cc8d751b06355ca1395ef0cfa35a46be8d652d02360432c81e909064b0a019c00301161a7c32d84130fa616bc1d085a5072a167c1cd81990066091c6ba8d6d284e57bc95a867d1afa359419a8d8506123102123c00301161a7c12386851dc5091e0198003011624ac10c869f048e1e547688e7b1d32395c33981fd00ae58ec76a42478066000c045869f0cba1a2c34487e90386091c6d38e7b1d32395c014872908ae015c8e7824d1dba19ec76a42478d12022c34f865d1256086432d804f08261a2c3e985af074216941ca859f0736066495a867d066a5a0426482471ce63a8c4408e4e848f091c7258e6b0f7211dc490887f2a260a9a123c057239e3a3446b8f0e8067355c04540038116355c6c4805901161a7c01986830fa6104c3e8865b25ba19e434584230fd213dc1238f0f1d46070c3dc8db1000600a4ae6424789ee022c3458247091252042a18d4b2cd113de77d81c313ba36b2211cd890fa6022c20987d10cb600cc96e869f0cf241d41778e911e0e0804789824780b22774607863d101500ce045869f0cb6091c0198d692ca21c9c6be86731b0100ce123872101161a7c3458e910e521c9c27b8efb1cc6108c33a81c30aa63c3c014803323de13a4247891128c913de045869f0cba1a2c3e786731cbe070c6d68029262e115a123c08b0d3e1a2c12385271d06392c3398e8709964b9445e88db0e8213da293c68b01161a7c123852700b21f3c35a86730cf6397c78181c303ce132404191ef103a1c74957934525c61e5c64646b580b2022c34f865d0d161ad472f8e630996111445e88db19da1d06253848f24991ad6045869f0cb624ac34587d30fa206640f3882f1df6070c33a85531e1e00a48f78953249a1b646384527873e0e546b48d651afa19cc13f8d810996093466386a519b1091e34582470a4e35a46b28d8103d220ba293c689087e022c34f868720ea1a2c3e780590352149c35a80830052070c2a946b5903a58dcb3b45539b3a20bc6d845279cc6070c4ee8d98848f1a24045869f20ea1a2c33d824700b206a42938e4b1cd6070c26480830676248c60686a10f72393a293c08b20ea1a240d4869f0cf614ec748868b0a4e58ca29dc68903861322293c08b0d3e19ec49582190d162074410833b0e3a4abc43f8923268a284497182a70d4209141a587931e2e3aa2264c08b0cb61a2c0149669154214ea123c08b0d3e19ec377840d0cba41d4164892b0432196c34587c31ad235946c2819303d2) (q (ReplayFast.packedGroup 6 0x26aa264c4c90f72467c3db91688f731ed43dd9170899345bc8d287b92339106677284191a62132431886230dce28dc50d89b8946f10647e847f18c62188c65d86e68833106426486310c461fc43738a1b8c1e330245ec6310c461b923f8c18708333b9448884190b1624440ad87cf0bae475c2fc85888833349477289110f9e3514318862b0e323b940ad84c90c46004420c826b117a06e424b862b0c461aac2028ab288333b943f885f90bbe1674318862b0e3224444dc83bd02b60f9c26487cf0046006400f8407117a038c24a8585028a350c1d18275067a104c20c836d023a240c2a6875b143616ec2ff890b23721f5a50dcaf3146e2bd4ab18a1a9a870ef40ad862b00320e5ca338f1489933b943e786310c56006400f84c902b60f1c6a183e70e320834154840701c6519c94c4d45958a14226a1cee5099234c6488818c9a4b18ac3118415003200442098d24899325dc32d8ee50c6218ac38c84c9003e0044064818f041a0fb43e786310c4600441dd82a904861b8c6768cd70375132637084c8914f229c3034d2f87c2543a696d5892b0d34963558d4e926f24dcb2648f39212242c8d591b92aca23cc57e4d1d877a101a676c3bf080d33662748606998b0aa442e4cc18c62188c20b841326f6131c65dc5d90dc9278e4f195ec99130eacaac4c87abfe46c4ada4c6f83ae31164e084e9135531062de83a92515308615e92d8899313244e74c15938213c44cf4c0dac5e13bcb164aef882a104c577917908c22bde2348f8e95df105420991730f2a4612576cf2702163d2a572c13304512b86aff8ae883af075c56ec3ef28752b6622e858a93db0fb44f64ad3a50e0fda568d54912152b26270860493cb27942648aca958303747f74abba9ca242a4c9c5bb0b722aea0ebc1d71332264c4e785fd14df27740c34993932629bc15685bb1356178c3028909235e25524c9c9ab0bc610144e485bb0bfe242448591af237222ac4c6887b2522264a537d04f077a13244bb41d79526075c16484dd0f9e2b0494a85f913262b145378976958b056c2ed91d695831b542fe8ac50c4618d43c080230022047c5604ac58daa188c31a87810826105c2ed84c702d22b062c28abf882610642e9854c95730f74aea41d7957218ac0118019133226344c9929510f60d9c15681d7028a568a55cca930daa273c55ac5bb2c5129be2de85fd14dd2a4e54989a490f70d9c43d4a9389c226aa543c10902a929beb1489b893c716f42dc89e290b7151c0b947df9212181a119c9dd04661b843158623003200440dc82b303ae2a1a119c9dd0bba0f2c0ad87cd0c62188c37387df10b605cc119824114de18ac00c8a93080e0f8c916862b0c46006400880850d562ace73a897c9527006431586230046004431a83ff07460b1c18d8a87810a1aac4be8efd13120a4c4e04a6f879617740b9824102b624e41ff8f089273382c203485b93ba18c431186e70fbe24a41e581690c46008c31a854726ee216c49c47df9252008c008946f08021f7c2a3812493bb17741e5841500320044209892913ba05cc53787450e86021424e938c94df1b5449483cb0bba27740b989b914de101c1f1904f0a8e27244c989d72b8a564a537c929079617744ee81730c4618d49bb4a6989c6127ca5b4a63a7e6542c2984a5f8102056252cc159106e228c1fb4a39abfe04cc9224a1f86aa0fda50bc20901ba36ba4fcc4e32a7d27b6387828293d34714ada49e1aa121f024eec011003e1b5436b80ca92cb0f2c0b9494186ce4fe249dc3ab1b9d1dbe1dc876e868b0aec1a2879327c1238e86390b903ce3d52459c7cd02b617748eb4799a3b205923b7c2bd06ce0bea3b0c3ab1c711bfe1f183328c87278454980af14551026069817a85af0f7ca8741af8046004420981af23ae056c1c58ec50fc2102409082d71c0d10260ad8409245d14a60ad8023003205147138529099204cc5744529826627b2204c80b0b02238a16bc52b03932b7426489e8835f1f343e7862b0c6a07240d787a91e3e0b5c3b18afd0f1e2ba216bc7cf0c6a18ac3d48f1f082a3b8c011801915ca15540a28e2a835f153c1c680030736072429180230022104c764852b1c12049417c82d70a52190c20a8ee30f9a18ac00c8419081211742bf86ff15da2bd43b0876f0af23c7c3cc81af11764b8c55a41af88263b240018e4700761f3431886232422492451081af094e086437547998cda0c0c19387991cde250445f92e28edf1f3c57b85e50f9a2bd40018e470c5618d43d58af106ce39bc50b8a8703ba0eacadb46ff8afe0e34001839b0a46008c00884131d9214ac704812505f214a43e687cf0c5618d43b18aef15fa1bfc3c487ab06ce2a341ea85488dff1f341c6800307360be47238415083215e478f84992686126c7378d8903c2286a204c7cd12ca2a9c3b18aa28393104c764864300060e341cd81c905ae297c17c84090dfe11744b246ff8a9e104c76480031c8e1054771862b0832091c45692af25c639bc57892630af1102656c87cf15c218ac31a8ad10f5259c20e4c4131d92000c723803b0c861054771838d0f9e0e6c3158023003218d420c854d03920b2417c811d081211742be82470f5222b445988b71e3e4abc49d880f0e9a244c0d6876f1c5612640a48327093639bc0f08d8888131f344b288e283930724204857d12ca) (ReplayFast.packedGroup 6 0xe6c49049378006391c3e887cd05920b4c9e68f1a9243192c65d93cc91e71f443e78e8e917b4c042a382f69167000c72387cd05920b4c1688f1b2966382242dc61d0f51215e1ca839b0f120cd462c481d9a4e53c4679480b86aa321a0b1c10b02c51fc600082768f730f9c97346a183ea087442b42238346088a32dc65b06ba0d54632465b989a0d8c62a463580221954b094623801a4c4220cce1f235a4a3a20ac1910c8e00eca9a41af857a3862008c419082a1a844dc801102b61744405865b035e2a64305812723ad06be35089b90022056c2e88c6f0b02188c31a877f11e616940d7401180220612350c5fd00220632315c3a5143d076e2fb87f2810f0ea435a401f87d61fe200cc6932335004604389c10022076c4dc84190032007c62289ab01c64a044c487b90df60f7481b85092c821b844e7402387c6008a2fdc36724ad15ae2f28aae8a530f7cb2242e787ce33b2119d01d292245120ebc3e5055247ca043c08703ae076c4dc80110db2179c1198909235e004420c8019003e038c940895484672a4c30241d78022076c4dc86d9132502264a994ce810f076c537401183b600440c3402386ce510a008c5fb03b627740eb8089098217ec008808700460ef42ee8173024a22cc2ef81db13ba056c04484dd0a5226e43158623003224a41198c2f05ce0bc41f280850d56101c1d185850ad648f49f386071cea2424a748a008bf7076c4dc88bd010e022426e8ad90c0e242c8dc85fb09fe27244c189cf076a5504a718ab08bf728ac5538aa3237a2a720ebc5090111021e043815b0a52175c8eb81db1372022428481d70a0a15f42fd463187c21682043c0870bae0ef404489290982216a043c8bd0112076c4dc89dd0022006427f808709ba18c408e8abf0eb6181c48591b91306273c32fc5bb2c2118c60088623037213fc0eb84dd082a260c4be89d7133e26ac4c689cf07c202040d185bb1832574426a8f4e882f38ec0f081fb2231104e10181f91eb1072694981c903e207d40ee9104839326640ef904a819f0f9c3fa40898c6202240ed89b9082e104c06784c7252e1fc42da85db0bb2179c0e48603121620f48dc86a1103a27d2067c65f03b626e404486d50022007c0638529158a177c067465f9a4a18c64cf89210cbe02240ed89b90c6218ac3118cc1182a176c1de960315dd2486044865f0fe200649bf47f1882e104c3f884c691030ecc79346a18fba53ec1da89da8cbf197c4cf81db1372075c04486d50022105c209801f018e131c2e989d7139e25dc4d589af0bca53ec272920b24fd197e0448529158a177c36a81db1372033e4c186a1139d02260ed89b9019e43dc06780890c4618ac357464383e2439a044c0cf03b618c431180230032004400f86eb0dce197c15689dd2386032c04493e521ce2bbc50386431241033e31886230dce105400c80110826353c49b8011110218c431181b921ce4cdc008801f019e3f94ad6913c926f076c318862313ba1baa440c1db152626e232fc4190e9114a644096051bc6169429484dd0b3e1f343e781db1372197c5668acb145a17942dd85ff121646e4b08875b035d197e20c84d51e2514a63e687cf03b626e420c84150a523bac76688811baa13545668acb145a1794b2145298032007c49b80e30832197c29449378f9a1f3c0ed89b9159a2b2c51689118bca1a862dd83b50b0720443ee41db8c1a182c0ed42a588ca11c47c641db8c1e076c3e6801923ae029c90082a51415076e30784190306006400f860b01c6076c8eb89e50a52197c77584d51ba914a620c84151daa160c76641db83b615fc29442a5883210545488a95054a3ba20edc6a1133e105420981db1aee57cc6b747b981ba262239dd0e72bb643d220cc7b91372278c0c1841912221ee44dc89e30ba2056c49b91d712b61f5431184150c6a104c0d78ec91dc63bdc22f8ae114f1106648887b91372278c2e8815b126e475c20c85030e7629e2488ca8d126e256c3ea87b91372278c2e889110c4618d44058aab035e2b862c0877e951b256c49b87b91372278c2e886ef035e1d6c546895723565592546c3ab0fb124de3dc860b13711cee20c841500320044209873b010e24da4adc7b91372278c488895b1a622a3457e8af5154e0f542bf8ae92a0625bc4278ae09a631ee44dc89e318df182c459495b8f72202c4dc41af835e256a4f1c7b91372278c2e684190a021b64209841726f6131a51bc4051ce9286e0f981dd03ea3d8a4f1c9e3030a1ee44dc84190c62188c008801f0c1a182c06486eb055e006400291d7071a0e7c001824293c71ee44dc860b0c1a106400c8011003e1f3436b91d7019e1ce400249a5a16642fc0f38f4c933343bc0f1912292433f4c0f18fe291e7182c8eb47b98dde1ee46378d3111e6269451b899891e7286c20c82ad07ca24846988ef70bfa48bc63785e50f72075c3778019003e278c07189dd077a264c73086051a864a844794d318f722a4a68fcd4d2bfd32eeb2d82f68fd345f43f4918698df10640eb89d692830ee44a04af3a1922ace87581e9217928de2dc8ea0943710640eb86310c561c7a490c73708311ee620c86d90daa075c4eb89cf1da625a48dc85bb0fba0ed44c144f7a962559220cc4f713723b94637841889ef106426e8ee50f72004420b84130b9a13dc2638d1f00011ee620c89c11242))) (q (ReplayFast.packedGroup 6 0x3c1c0018e47011a36240f081f31cde246c7484037811e015478380371dc6018c096864d0b4a1f3c2d594111e3e03c471585790aaa3212047c06300aa3c1c01b8ee3011e19d409c408f80c6015478380371dc616942d5808f0af204b4078d3cb1b12119ca0f8ef6811f00dc77180551e0e018c0478f1f01e20e541cd8c830f22317419e8679027328cc09640f1811e015478380371dc60b4c9a18e6f19061e449a2885f2492018c02a8f07006e3b8c078812da61a5972078c00301e2391a047c0551e0e153c061808f1e3d03c69d393bf1e3604dc70440c38fa21f3c33a87a8811f00dc771806308821e3c63d40638f9e018c2a7808f1cde59fc63b967118e5023e00880551e0e030c789867300c6153c01b8ee30006391c3e987d10f9a1f3c5028c7518ee4c6431c8f1b0c761934764808f10be4d1418187970f663c7a061c0551e0e00dc77187cf0dde31dc061812d04f2049c37b8ef70e8e31c2061c6ef037e0e7c1ca8e9104fe1a3a031c0551e0e00dc77182d318da03c4789866900c6230443280c31cde01940e2812d8f9e31dc3818c6a818716942d580c280c74b8c2238e6f00c64d0c71540f1802231b402a8f07006e3b8c16980031c8e1f4c3e885a50f9a16ac3398a0518ea4c6431c8f1b0c761934764808f11764b8c73780c3a6862bc42bc408f8076484492482470ed606b202ac1a905a6023c5788e6f00aa00dc77186630006391c320802d08d24c5430e867b1e2604b477b80c327225862061c0031c8e1f4c3e688bb117e4924491890708ae086439086e4811f00dc771808d1b1211a40018e471e3e015433186410d12030c982845709321c8404740c388d201640018e47005a5732047c0031c8e1f4c3e887cd0ca24be43bf82190a46150c5118ec880ab000c72381fb035100de0018e47006e023c78381e3061500de02a803726c23c1a01bc055018600dc77b84712596362201bc0550006391c32080f11c1200dc924891f24723c7c25e86610006391c32086890fa61f3460984990d361c84a1c40f182720152061c0031c8e190402a92391e3e030c71580f1006e382409cc65312f103c642992490e3a247c98781391cde3c6c0cd86572bdd00de0018e47006e1f443e681ad026e0b241928f1a8187015491c8f1f0006391cb0a85710c3a4e9c4bc8f1b1c1204e4927813680ab48e478f8ec9018602346c4805501e23c1c19b84551c550cde19b80031c8e00ec73343378006391c323803b0f9a207c19d92112492248c12381ad0272148c16486ed1e3503c633b95fc80ab0154783808f8c9250a202ac08d1b123bdc0788e910186000c7238ec90c8e00ec91c8f1f0cc2023c39493651cde248c493833b0ae2020c02a8e2a81e33bdc0618ec924723c7c3e987c30f9a1f3c19b8dbd18ea31dc2cf8c69095a12a411e95970dd61ba495c8c332c2a194439c8f072a8238ac78d8f1312c21d3409c87e51132247407885250aa2144a2cfc0c3066e36f40018e471d92191c01d92391e3e1f4c3e684a7144208f495c92111e0e247c330937502721c8497c8f1a866f3bdc76485af0b3e028c25784c71765030e76480c31e0e11bc0d440c39d9219dc0618d8908da57f477b40c38cee3b240018e47071a167c1cd85ab00da4e4c98c8e0905fe3c6c2a680c286174c7c73742d39d5a02346c482d3066e0c2c783864b0d1a3b8c2bb895a8d1b000c723864103ee00b42349305123e492442b464b9e3e0c2c78382d3066e02346c48ead0006391c3258ee3271e0cdc75680031c8e36240fb868d1cdd192e32081f7005a11a49828d010686410a185c2d3061623cc78f430b80223ab449b82d3066e023400187d30fa20e341cd892105f233c46748a6506120c2c7378e2b0cf2585431c8ee30c9a597219bcead066e23cc78f87b712423c6a19bcead00061f441c687cd0f9e0e6c78387bb2cae3c6c3d586b30c3a22f2169c64b05a63b8c342808d1b123ab40a896151c550b4e008864b03361f4c3e883371e0e19e41698638866f3ab40468d89066e256a42bc8b303590cde33180031c8e19040468d8908d2192c19b8ead03ee0cc4b2b930502a6247470492af01e658642a781448c970c0c75680031c8e02346c481f7005a0e543e7839b1cde0cd419985771dc64d1442f924928923c6c4598573035a502c3208f06866f3ab40018e47011a36240fb802d072a1f3c1cd885706060cdc3258e6f0666050403b8ee3268a217c92494491e36502c45993a91e0d192e42b8ead0006391c0468d8903ee00b43e987d10f9e01e40e881cb1dc618641698f0708d2198c63b8c4308324b12169cead0006391c0468d8903ee0e341cd864b0c9a56f478d965d05a6313a19bc39507360cd403a833690af3ab40468d8910ae01d44ad485790ae3c7c43196631dc5218e42b8f1f1cde3ab40018e47011a36240fb87d30f9e19c44aa886314224bcc1228e2b00de378c12b964f1e252556737867110ae3c7c75680031c8e02346c481f7005a1f443e7924b12aa3c6ca2488530e3a28449798e2b00de15cc6f187b304ae19ec78949558f9a1f3c359933911e6148c7648ef31e0d215e73780511d5a000c723808d1b1207dc01692e910be4924a248f1b12ee01dc771895510ad25de756808d1b12256e0a88e2a92ab4ce4b2e49538fa20e543e7839b066a0ccc33a966e9243000c3e8838d0f9a) (q (ReplayFast.packedGroup 6 0x50820cfc19f289529be1e1938494c70fb497b4a5387a2380a15fc399057d293e1a892709477000c753469f8d3e4302519c00319a90e761cf839c943b17e493586c91241282e2fc89210fed28162fc89ff877e0f9c491c92324f927d612f889e8e2f16ec59c46ff86ea4fba1f8cad30c0500864bf86330c5a066c144802107e20eec000885d0dfe1b5c38b898728ae26d614489f5207e092c88d46ff87761bfc4ff8289000221740c189b51396262c4e9812d876204b24ffc289077606740cc82430dfe0314000885d13fe282c144819d03320eec12180c5033600749b3945714de0ffc5028e6f0496378a505ca3b14a6289c52749ff833e066400e83672bed21760ce819f0f9e0f9c1d146ff93960a240ce81990776090c0518e0d12e50fc601083f113291b8e3e6946287e3261c148897a804325fc0cd819d002e06641448021077621749768242804326544bf819d03320a24519833f07e2008455893af078e090c06289cb0dfe255c31986250dc6282c19f835f0692287412f89fe804328cc19f83ef02c2008455b8a6313952ade1f7835514a9008636b802094674ec414486330c4a2ac49d783c7033a066412180c50dc6282c51983ab13952ac64b989cf07d20fb44c889d3144e2712557c3ed074528ce0cd95b51466228455e8af92372322237fc19f03321f64a42875b0b8a0be437f4a33946656d2555cf1104a2559240fc647103d2a9e2e396089427066c5098aa321fe078c8a04aa383ba07d488c49a5934a07740f98f5c940b2814002471b852a1c6cab34a0b8336067450546098752182254cc19b002e06649c08f008193100405391e68043003c00e8a9900421b840644a9d87d20cf24d5c19b033a26aa54cc19d03320a2454c80210792090a54cc19d03320efc1218004952b16ec48e4a9389d23102496c6f709c624b2548cf5f03c63e62546c6f91d791cb6396956494ab4ebc52a4a0b87da282a53cc19b033228da537c19f03320f0417b4a658b762b92356c83d12161ab2531c3c10a4d296e0578fd4838b13340e248638a1e218a293c19f03320be429382f6946b17dcabd4a33913e46bc8d58a14945b078c6b24a2ba416586a511c5e72521287e0988fb2942b3c44984956494171c3c13f4a018bce27ee2dd8602937b04c4b2349658786589a420c51903091eae2ee8964828721040434021932a25fc14d89bc800b00141f389d30c6e00141f383e30c5a1eac50083e5079a066c00b80210286282c2f98a1f13f628543c8813120fe092c126954a943f066c0cc8a1f0f2204c483c81dd20fd287e51a828b149d282e0cd8a1f14161e4452781c1026241f250fca150f22282e0989084940f068c8644a01800a0f8c4c849f58dde08cc128824d20291bfe5058a5a80c704a437f400580c6189431b80050f9a1e045008f1a80c700141c68407000a27d4002819b0332018c73781dd1c8d018e0cd8a0700c527d61b38a1513fe18dc3e7862d0f5628743c88f1e800b06740cf89f5077e0012505c765156d001600283a293eb000450591e691c7238c4fa90fb03c23de2509c19b03322bca508c9a51eda07848774a0b877a0ee44b989cb131617249e494fa940f003c00b8084800b003c00b801d02b6031c0024a05833a067c1dd8001074528064e289cb0eca262a4fac1f303ba3d9a4f2c34107f51bfe0cd819f0dfd275e1e989d713f9278e14e91a893bb3ab48f349db875e312a4ebc963115218aa4e7c15b0f9a0f2c8f349c9913e16349dd49c1a87a227a4dcd00907f526be1c2833293570fa414348f38aa249823d0c7a111e5267e1f4820d0506056c1e383a305860b1448380b9017e00924ccc4e329e913c62788bbd09d22ed2278c4f109ca2f6a4c9cbfb17fe1e445cb498d931a3d048468153208926364c68f3302a241624c6c14f029a3e0a4c4c2830a2609f24c1c977253125f60b9818692ef004c00480c892b730d40be4959857a54da4aac7c50b82225a49cc15302a2411a49bd1b1251d24be146895892471f943fb49218f421e6c13c491f87aa0d8ca818843010d24761d5952107f1214e8ea88530b4124561d187530fc1241e106827d0c6a090a480c5f72c7d1e661d48799010d23ce2fc87f291830dfc2d048bf86c656d245ed24502f922ee1e287e0916717dc2e787f70fca1fe244cd61d251d21961d483631f963c9a431c5c30222298a42bc1331f2d214e474884a838f00b40f080572196071a11fc231047e0e8a423c4e3125d207e017846d00ae579a3f2c67b0d6e0b4a3e1c6b70cfa09e23ddc3ab053a56323d9c5b70c051de621780c1098d1d868e287608eef143c2f085588e8f179c423471d8f5e39f43d440998d7202642524011802256a2359c0112c2d1a3e0088e168d1b00446db46578022532a325c0111bbd18e60088cac8b4b0044717459f802236ca2c1c0111b250e76008839c8aa30044655453d80223652292c0110a79144e00896128633004418c44bd802254ca256c011184512a6008891489330044aca44578022567a22ac0110ef1111e008922486770044a88433780224baa192c0110eed0c2e008890085a7004493b4279802218e2012c0110049091e1dc8938838b119498d8a12835315149fb41398a8a4952096c5bb0bca160a078c5c12a71023e1a4935680c7000c7258e3103c235a202acd2319a6331a01bc03700aa) (ReplayFast.packedGroup 6 0x29361b189c4946305840c248d3a76e1bdc4694a1d86c6021a50cca031365284e036938091f71f14208840f11c220ec3f788fb13e1166e208840f0b3621440be4a0b875656d24fbc36323b527ae20584110ec6170495d851093bf1e4c1ec813d0c25155e2ab94bf2c3d25561d583d31c6923062bf840b082227ac47389b30bda27fc47c88512bfe23044aa8a0313ee0c2c50589df0b86042c2974a0b8bda27fc47c885107961e041e685a093ef102c547808b0eb642c40c189f6940717b44ff88f910a218c24aac8c10afe16044d985ed13fe23e442895ff026629f4185936d15bd23062bf858113d626cc2f689ff11f22144aff88c112aa2b6c53e85c90306279a4aac411081e25542e18a8b030627ca460c5ed13fe23e442888c1134127ae2c0857f12d2212445088f1140616344ff8acf15c617042e18ae713d61f340ad83cb030629fc1e9929106c605fc5388a0515d61854a2095652b6a298412883a7149a09dc5184a038b0215fc50185f10bda2b0a501c8f11092104420789ff159e2b8c47d8ae71406239447688e1108a1f1c575830b14fe3ca494889eb14e20f2c502c3eb0f01280e20584110a5a14bc3ad810b125227aa47dc40b0822103c3e2876329b623ea4ffc411081a04cc2ac453587724b82299c5330b1e14d24fec169291a04924eec519023a0f0c96f822f05ed274e5e884e117bd272e15e948905fd271614e83fa938345a47d481eb223126ae2eb83770a99269e8d791ab155526862078411112d155e2c7858d0f1e155a4cfc9fd01e225842ca88eb0f6526561a1834919d50fd61d383f4800b0f9c1df85d90009264614d8a929317079c0f990ba8143084c05049878096505a4bfc20d050d25ee1c791e892e70f5454a453b8a76257a491c9230212043c61249239836042c6774005800a248a49ec00513fd24de0028a049243001450548f3800a2872459c00511e51f0e00287c290bb001449047e5800a1f923c0c00511651ace002899e8caf0014359464b800a576231cc0051a9118de00286568c5b00143254625800a2afa2a8c0050c7112f60028550895b001425e44a9800a12b224cc0050951115e002849888ab001422b4447800a11521bbc005088d0cee002833a864b0014192430b800a0c2a169c00505a509e60028278804b0014012423f847e06e2030c061269106763818a16833307cc7b5402183ce3d62007c37703ce07cc7fc4005801e06640028219033a25ec0108a98833707940f88f48833306644bd8021052e26520ccc97b0336003c0cc8f01142618b4312849b0d5d0676007819d03324e2c0024633926e494a2cfd2912362469a293c6fb1279105e8688f8703c2441a182c0af1be222ba10dd5871a5a464c2378fa081c339b488590d503c23e2a064c1df2231018e8b4910b03c6435200ec5c51239005e20b8e3b217a07bc875400f81c203240318289002e007400783ab13a6269c86c83d50bde227c8d587ed0dde038c4d5808f1321003e031800f055a2652070c063001e06740cd870f07da0a1c00b801d01c5032606489ca801f018c06486330c4a003c07082a90dc9038603183ed0f9e03244ca86330c4a4ebc07086e4801f274c064821b00c60c14293897b001e21740cc8e450c6618b4312863701c2167c9d7878114aa2a24541876521d9217610d806307d226540cc835f06de4352007c00f002e021431686250336066435584168a4f018c06482890336003c00b839507ae39bc29381e115f1149e0cd819d143227045014305856e086e3168625001e005c10d40638c5a1894007801700c6268410dc0850d5629e44bd40c7a34e04c46ec406380c60abc063899481c3056c1e391e6818f031c3e7806301920a249d7815b078e479c1e689cb07560fe444f91af1389031e4e98063055e265406482891396261c929889f2356387c4d34063819218cc3168625033618dc07089a1080a10042018afd139625fc4c387c5076a0f74063885d13ba479c4e98e6f060a095c4c880631d79031e3e2897f001e066400e815b1c8a3aac06389731b76149c10d898a95fb37846f191e69343032414489cb132a261c929889f235e268257cc0851b112776200840313b927064e090d8939f0f0473e49c5930e268694789a6819325ec4e7819b001e005c0cc80c90e86021473a40c992f626840648995138a0d840078017010a2be2064c7cd019126864e7897b001e066400e840307920f141e58995056e25fc063898b12e60d4c0d18fc5015e1b544d049cf867e003c00b8405010a4c744e78af90dae0dbc1f482b095f327144ca897b0f9a0a2431686250336066415b82b50d560f2499e91e707f60fa41f6889f13224d744e94af5aa2e55c43f94a218d6e1d22489c4af08be288499a891295e703bc02d87fc900b016c048880495e30b0cab64aef8c5e1b9a0c0c46703012ba62e2849f0b350c6e2dd8765129222aa0a4c00d0012052207ec327063603f24e4c3d3285627244a746ad8d5a556a529c28d14a508fe001823e8ef3176c3bc4a1f87b2287a405c3a51015058e2e181628f2b11ac3ca4ae1871e506a56cc28f23f92b4e01f93d4959b0eec77845fb87c617ea565c6471bad0e761c8839c813312ec04c4ac5800635821ebc0031c8d0b3e1d682ce860b095c182430d87ae0c3255fc6831b2d2af60ad8de8956f0efc9774ab182ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63e1f09593045215240c78b948c670d9c31948c995a22362418cbc929ce2ea2382c3e116621bc45d483a907f222843828bf113c62f5a382c6d727d22fd2378c2a9253619661b38bf30c67289c5ca420b8b8e0f8455387052b9d037e14e8b3081271c6c5b3820d0be61f1c1e98219281e167c1fd8b95113e09dc1f491af23562dfc1d1936d0fda4edc1d282b9025e1bc4449809301be20c4105440d878e10345fa86d7140a27cc4948bf1172a2d9c14a814702620d24714909504a6421c5bf823d05e2589a206cbf3081a2dfc1d583d306c6476cada8be3114230a48dc852daab22f22239c63317ad10361d58bf306ae56d445091b9081910462f88bd6881f46ac5eb93b70db22fc2206c765254d102e1c88e1887e32dfc9fd8b131142242ca208a0117520de60c18bee835f21244b4882526da063e3c48129004506261f18367035d059632c852d0b7a179c0b2818911da180c3e2837f1212242c11491af107a04a44788a8b026628a49488ae714d629cc3d2802283130594296840f0cb216f457d87c511d9059629685e7081e19642de840b11da180c1bf83791212242c11491af107a059407f818914524a440a78a6d14ea0fc43bd876f151d06260c4840b0cb2175449b8161031d102e29685e70cb216f4239840d11da232477084790b1506260c484730b09062632c852d0b7a058423988ed0312175420587670a863b1a207c52d0bca19642de8411081e1f1c9ed4975877e18da28bc5d50fc20e1c36d86c9097a22cc28b855092ab0ea409e85ed12b525361f5879d0ff5146e28d8dc491f717c406e8295137123d633a80d8918b23146a587aa91a702ec06080248cb3196429688d30f8e23d2469c6590a5a273446986d5137e26a427488f9ac4654aa469c9a30f8e16e447648c5809a5492460c5150bae15f43bd811d0a324da42a646598cb214b2299c3a50ed214cc1fb46598cb2271a3d0c9290d860c9438587a08cb3196446985b5118223ec46248d391a6273432c89750bba23e447dc93713a923e64cb83630bce0fc232cc6591365234e469852c91eb16ec47648f187de2312476c411081e179c9ed48d38bce234a0c7c473031d234e20784110f8a16ec44b890b13f51966099865887e31044207860307e224241bc88e0919f16ec51588aa9193102c208840f1d8e4f6a462c47303190fc6208840f07e20dfc9ed48c18b76273232cc52d081a10442f085592412243447c885102fa0dfc32c85b90b76268c4e686d5137e33644d445579a961eac026852f8ca610f2296c473136d12c60e0831688eb043c25844738a5a11d42ab8a7f0bda14bc54788c114ee27fc47a88f9118a21442d083dd147a28d45428a8108e629ea2abc52f0306275418589cd0a5a155c4d948c3855225022abc9010f1217b43e28411081a103c099856111e2225c2e489748a5f14bc2968a0315c514be297840d0aae1f1c208840d081e17ac3c793bc8a5f26cc296c8c31192171c2bd84750816104420789ad021614bc47288ed108a1fbc79389cd06f214b453048c9918615ec2058411134626b42e1810b0a5e23b442287ef110227343708980918725d40c18475132d1966208840d14f114ce467853289631da42994475918226744d48475138e103420785f106c612c44df88c90d22139c23989d511862314468894d09ae1efc37788d2896312c42bd86d50cb111ce205840d0d22139c23948d38f12076a23ac4751345232627385ef081a103c46948c7a4ea51fcb1344d98b8e276a23ac47509632a644d9447588ea27542bd84d9096215ec253859b0cb3271c4d689eb1399166e2e8815b0bea24a432886c310ba076c3858457088e4a7404c84a51f8e1eaa258c4b1137d14b62f988e089b32a244ba4475918e17cc3e38411081e11d426c85c71526238444f8a1c89b317cc1ea87c70962104420789ef13ce27c42df88fb06c6238432c889f0dae0fdc1d389d888eb230446385f307aa1f1c2058411081a103c26c88c911c226842cd889f118623944b4862b104a29745338a570a5a14bc3da814d08e923262df89ac89b3174446088c70be61f1c208840f0786136444f88a311c2204c2df85c515362b5c56d83630fc21d6c3e086971419136646383d5096213642df85c515aa2b5c56d83630dae0fdc1d38a2e89b3231c2f983d50f8e12c4208840f11c226842cd895712d2209426c8ad515ae0d8c4aa83f715b60e9c36b8a2e89b3103c20888e111ca0f0c2e8840b0a5a14bc3ad814f09b21f844e648c78af6286226cc411081e1714abc8a0a89632304258857b0816103454c8a9f15c613b41b1869108e6231c45489c5141d12c625885bf1182102c2068a9b09da2b5c1b1869108e6231c45489c5141912c620584d90f8e103c20885f311c2232454a84b089b32a5454189cd14862a549d783d313aa24a43ad84d9081610343488473118a25341b187c089b30f2c4f98ac709b22942521ca9515064ebc1e988c115522a941e589f31486136454b4a838816103c5414a9591822a5254cc5ed13fe49e4aff4a9589da267226cc0dd09b127ce1f687808cb327cc32c8ada95070eac2e28a8295272b5c32cc40b08221962544c40b082226b432cc5c3021619647944a83a97a556253ec34b23b529e64d088f10ab129c6a858f2694c3265c18589d494ab0f2c3c044d9881a103c2f884d902fd) (q (ReplayFast.packedGroup 6 0x22cc37783f10e5d059e054818317de179c06f8bf1169a2fd41da8c5109d22f5a06fc0a9003a2f5c2f8816717ea0c2c36a8bef17921b3c36185b91592242448591af11964a3c5208b6701461c3c15687ab1166037c07f8b952c7a2dfa0b3c01d01520ef40b38b67146a39842618bef067e1e242dd818b16fe0c6c5f9418b946a2fbc156887b06a5059e5eb85f101524a3c8d78909030627ec5f740a988220b545d483d302ce2c4c5a6801d1362062c5f8829b2856539c44f88a1179246bc41e817f02fa0d1c5b380a917de27ccaba83c50e221c4c5bf93f317c60c9428b8632815305941e9942b114220f414d855b13221824b0780ef015220121a3cb4d03162fc456c8bd683170b545d48b4d003a2f5c1a38b67146a062a1a3c3d3051a56e494742d582ce2c4c5a6801d06162fbc2f3855b05aa2fc45eb83fd121620f41a38a2916fd0d1e481888117c50b561858bef0daa2f245eb88af241a2b220b3cb13169a2fd40b38ba9082217241e9894f17e20ecc00e820516ce28d45f7834725110816146847282cf2c4c5a68bf50b9210440b394a916fd063e484860282cf2c4c00e8167031e2fc447f8961102e08145f792830dde2f5c4b3888109ce2f8c165c5811771081647f896111d617241fe8bd6831f2c4c00e8bd7031e2d9c51a8186831f0ee43e283b3048a0f74104928f01ba039c424901d100e101415c880082cf007414482cb235e037e43d9291172900765fb801d16ce10645eb409382ca0edc2e48ecf02ce55640778031104d023e1dc82bd100206ba00ecbf7003a023c06f8b4d0cb2063c06f8b4d012614b45bf8b4d07961b540c18bc917de2cc4aa386c30b72068c1028b95028e4132102c3e104521524ae8950f02521e2406986ef0b0a47ac0e6863681bf024c36b8bf101be26741bc418f812608145a682d517e20a6c5d4818f06f10b561028b4d01260f2c5f988ed0a59081637882d4811f2fdc00e8bf5011e081232ccbf107e30a645984205969a0814049852d16fe060c5f785bb07e10d4eb148b94840b024c1028bf105362ea44188378840b23c4296408f97ea2fdc00e8093040a2dfc1d8808f17e20d4c06fc0df17510d4e4d681830b762fba047cbf517ee00741028b7f0762024c14486591752023c10683e107d23844598889f06a60fda32cc99706f1081604983c702b60a242f986f117522fcc3828b950cb20812382c3ab29a2210c9f74659841a0fa47268d7f04170734256408f811e2e52102c0df17e1024e1028bf51626024c5d482890cb22d3414d8bf113460f8443e88af015e082c19f883b04be2e5232cc20517ea024c16acba916620a7436b8bf0840b2c4c0498ba907520a242f983e10cb22d34106820516fe0b543f686ef27d20f8442488a11e220fdc069834105060fa45ca4659812614b65d48347852e2cc2102c3a90be60f849f48b3112d2212445087eb26da0fdc3c48129067e0d1c9678b9481272c4c1028bf501262c4c5bf8b3117e6061c084808b13421d6c5a687052abe2fc444386d5102e22bc5e44093962608145fa83bf07ca0a24049440f81da2fba102c20513022dfa165c95729f508161f282890772024e32c8406803b2fdc296891d05962ea400e809317e905ae0d182050f6a557c98588b881270f2c3e68b7f02b605ac36b8bf106aa024a0b5c5f307c22dfc1d283f9113e46ac3f686ef0fd646bc78880d326da04a45a683cb0f9a1e240ad8b7f17e60d5c3c88b9523d62cc4aa381cd0396068c86a816b219100765bf8ba912e62fbc2f983e1074a0fe444f91ab0fda46bc78888a1237226a4207801d179126a65bf8ba9074a2d34aa08bc917ae1a8c2678bf10a022cc41af837122c50b2e48e852d17ee0b2c4d4499d87ca17cc10682a90dc238445e4890911b10b2e3e68b7f133a2d344d98b312a8e068c20282ca93671f344ce8b4d16fe2cc4aa38a06933b0f941de815b041a0aa47268acd064226724d4c91d06f214b45fa89a917ed26b61f2820d0552384490d49a98b762dfc1f8cbf3115646e41f8499d972a051c9d14997855a16ec1f285f3041a1b647088bc912122b245eb491d8a5a2dfc5fb83e116260ebc4ce8ba9123a2fd44d4899717e126a61f086d7169a539c4d1c6d5179124762e4891c933b2c4c2968b7f17ee26045fa899d17e226845f98705969a2dfc1ae8b312a8e1c124d0c3e5041a0aa43708e11179220eca5a499d96261b5c15686d5169a2f240668a5a93034fec5f947058346534c20290d48a5b2fdc2f983e10e0a056c1e1898117de14b45fa87cd17e6289c5ca83e9057a09dc95983a3169a081c1098183175218541b183a7113e2284a078e1d12b646ac43680d30dde04a43f5878923d607340e584470c5a0bfc0d093ac8a5b17cc1f08183175243641d5808f113e22845ca91af235646e41f482bd26da1fac70c81290f120cfc19e8bf30396476c5f18519022e234c29649818e0a2fdc2fe818f031918ce2cf8b94831f1bc45f98633144e063c5ca85b7057a4b7c5f148ed8c663982418c6f1169a0a9c4ab91b9235e06bc71e8b948e0b2fdc5898705169a0ecc4768bf510622fc44c08ba9132f46a45eb498197e6240c5f18a271e4e2e5441e81ae906323b45fa8705169a0f8447886d5106123b63828b4d11da2ea44788bf111fe255c8d5952b17ad23c61dc86591cc123b62e483e11239) (ReplayFast.packedGroup 6 0x26d41194a5782622e62529c42f0939278e4f1913c94a34bc4a264a4388263ea251ec9150ff9246688b91872146464c8cc913d03d22462224c671089128ae07483e70d6e28aa490c3e7124128be7fd901903c6401a510c3e30e2514362fe850d181a2882515c0e9241e0a12510c6b114192876070930d00c51ace1548cc503961aca43fc7cf10fd28662dc85b71a691d7e2fc875e941f07fc1018f7293df02fc0b4813f827e2bc24d1c9a32b8607f44f749c1a1fe45040f190c883db1f4448e40c9a1ce03247c181e1220503260fb963080c7018c06481ed03f242f23ecc9c10fb23e2c0f7910a941b439c50681f903be444a506d15d03c6440a064c0c921d5281e154820d077653fa501cfcf048527fe30e90d693f7057491f49f18e92288438f49ef83ca3d824f6c24313ce2a824f5cf1d2701279e32a824293c7445c0f38fa093b70aec084947093b313bc29449d58bf255ea4e6c29116e1271e33a8e32938b2f4c2708be0937f0f3c1e88cb6936f1d8c86149b389d22e0a479c55111e51e963d2833892e74b4c4b98be893632c2c5db93f316ed0cde8b1906702a63e8205ec337017a0092068c0d1162204245be49ad935a13a42708bcc935b2f6c2778bc493531f3c1068aae93473e0c88181e72241235603d88d503aa187421e49a1980e2fa44758b84933f2cd45968b21061a2caa4cbc36329ed26562f395288d7b1af4a2a4961932e25844ca8cfe933b483c3fc499792c2265a4ccc141027e00924cbc36306aa33a24cac35d19c926461b0829107f50b1e1638629116926065b7841917bd25ce603876b1709259e5f68b89021e302c5f6899f171125861a88994927b0af419e491d8dbe1b3413c4337866e009247ec08d00f523c62dd85b717d51f663ec89c089a7134c26348d580f6235424e45318ec614c202ac0e900aa4652476d1790f2a2bdc8b948eb821e267a19bc33727fd236698f949523e5071e32381c6917300fc3d54887801604943d540bf817202fa36ec6dd0f0921f616186e290f3083415582429087545cab887b88bff16ec2f186fb0bfe21e48f14199833242f2418c3210e2612a413f4827897a130a40cc0150012049240bc14d20b920460e68a9c901b0ac43a448098ed21f02402d1eb039a160a299c1cb23d5069e1aa810f0a6502fe05f8024834b06940d386328ffb1b7436582788fdb1bec4cc47eb8c424fc232cc97725d918ce31986588fcf1a4c1ad87c08fb3080c9aa472f845608d41d140c787a6031a389c7d124b106ee02581ba82cb0594579470582ca201220ac1650829186e0b2861a800f0594003470182ca2032378c1650ff919660b288fc8c6705944044609855e413a2efc3d90262042cb10455b8e021f9c33684d68a7b03fcaaf452da416181a18dc35d063511ce6bf871c88230d246a8408f86ce023a207c5bb15762802206c6930e650ff6349955f06b620621f8d34700490de6424884b100e223ca3b430d8be20c321a9c3c90f010d1e084955e861b1bec06e928f24662662167c5e509c2127c94780dd0e0653ba165ce3f252106ce1dd8e7d06ce12f40d98dc683170dc419c4177902222aa07ad4e324161eca054c4e92c85007600e8bef0bce007407a8bee803b0b2c0bb80a9003a0c2c2068ba881eb05dc05482cb0d961b743708bc91252007436b8bf10bba056c1e487cf11b2242c465818b16ce0fb410686e3122a2f5c2a88a411166028c07a87aa85972c4c1678ba907520f4c05481770792007420786d713e62fc45b3829507f20b2c44f42cf803a05dc185818683170b2c484417788222fd4054801d02ee2fbc0c5840d03062ea20c5cb1303162ea41868bf1059e2f5c05483d3043226c40bf817d01ae036c04988a10f762cc20c5cb130152062c5b382a927d221249488bf3172a4fec4a08b7e83172c4c1db82450316212441e8f2717c616045988bd701ce2ee404680dd01023cc2186cb13003a28d45b38bd705ab4a3c167d3e9109105de0bb8bf4859746bc0c5d28f17ad024e41e91b9012505de054801d0f9e03b40ad83c702ee2d9c1f6820d17ae0e8c0c58ba9075608145f884e918a108161f6870f0556130c8f987570d0612b20c5c01d07da02a41e3815b0f9e08341d182b917ae16ec1548acd067e062c5f883fd1212242ca0e91b9172a09dc5bf88ab17e5062e1f687cf0746130c4f6818b0eae0c7ca5241778b760f745eb816781ba574206fc3dd09d20374b2040a9803a2d3405480df17520f4c1d3820517ea0f2c0b385970bce2fbc50289f312522e545b38209051a294c92880a3113e1eac449830d057605dc0a38b7f06920bc484a4167815208145fa83cb01be2ea45a6801d02ce2fbc50289f3172a2d9c146859e840b1f145a680df17520e9c1e980a9003a059c5f7820517e20a6ca15894f114222942e091b912662f8c3ec82cf16ce55d45eb86ef0e5e139c16542cf8412294c16780a30a322dfa102c16717de037c5d48b4d003a28d41028b6682cf50ec06fc0a902b62d3400e87cf077a037c5f881670bba0c2c494893d17de19442ef8bd715b213a45b382d51792142437388d90d6e085448480cf235e4a445ca853d063e2dfc5f9835d22c50b5600e816706162fbc06f8bf117ae13a430380a9003a059c1858bef01be2fc42ee893d17ae13a436485df125219445a68909121e46bc4999291172a))) (q (ReplayFast.packedGroup 6 0x36e2dc85e50c0a242c44189092356387c8d78bdd1692269c9b686190252250424b8eaf05ae14f45bd40ad8b7250ec51e8055049e039c2a7903b059e093459e80078b721794302890b1196242446891ab235e1f1c5b18b6d130a127c520956526da209406b80db0f164f6c2ad80ad0256107c3e58006849b093c2f28605121246ac1ef8e1f18321bbc126840514d6458a167c5b9059d093e07385fd145640ec28487450e6e407481f8b71049e2652539cb0f115e2d22535ca831659297658e80af16ad09368ca824d2279294637b8b6a849b09341288749222e3ff481d46c18d820e8a51ed43b126e177407649ed878e27b24aac3d912a9207e3e28ae8847f078440f41ab8caa08fa007c00f0355276e1d789da8153178c05449dd872e277229ac3e30a691a8e1d386a2865b0cb4915495b80aa007223ec47d25950d06154929a84a70d04129489d87a6256a3dec055168d18ce1e284470fc1108614e889c883f16e406b86fd2a3a108420f863288eb0eb41ae8769021e11d43de87c105be0564aaf803b083e10743308924941b4a546814a0381de1c124f5c291113924be1d3892e8113179404449678df22d8245ccbdb16c61be45f0461997222f14ad88bdc86430c7483741bd8c5a1eaa023c1bd0096011c3d5431d807a22e20b8c125012e1eaa02ac5fd287601540b8829f85520eec1f28407041a280a0b8d43b00aa17f491782a907760f94203817113aa0a7c4a086d712ce28f214fc05502e250ec2fe922f05520eec1f28407041a18643698a331afe29720b8d43b00aa17f491782a907760f94203820d048a0fbc10c817113d614244d68ef7227a0e8c190831f063a445c4f1919921460a7c0304171a87601542fe922f05520eec1f28407041a14244d68171127e186451989eb14a2090a30cd43b141a01520b8d43b00aa17f4917850905520eec1f28407041a4a04662867f141a28cc6bf89eb253213cc9c782430d6e186418c801312ee194c9b38171093a49945334a0d85520eec1f2836d080d27663c88b0692cf0f941548843204a39340e592ed140d13265818419161d0156a1d805509921b5c15785fd12ce250450685150f9e17e493e8187157a14624b3d43b00aa1b5c535884312ce179c4ec4a6b855e0eec827929506d928ae5b880dd17c12876ae08bce941b29dc2ea85bb14f658a420c8b9093b3180c484890b235e46e446a849508322f7cab78b7a92cf16ec4c048d596da2dbcab78b5890873024605840f171117566058b9d144e301a294cb210e062cb2264c4c928760154157852912821b5c2ea4529899250ec02a82af0dae1bb447885e712ce14a44d0860325a624244d391468bff2a145b845d591e2179c3018909235629dc53d8e1f0ad758a45c8452996de2d944758b588a4f2db406e8bdc89930154a1d85f924fa1b4c490449596da4a3c5ee42d796422cb40e9c419167503262fc929515e90156a1d80550dc203242ea893701ce149a064c0550dc226b42fe8509019257140e99295059d074e608956b19ea074c2c5800900ea235202ac0c905ae125460892950afa17f4358808d00a91256a1d8c110bfa33d442181d50afa19e402ac4f10a1601548c38fa108d2464a16bd43b077623c454582d7252a0f8c24a84070512179c5358603121246bc8d58a810ad629cc5f08c0909d217fa24ac0e911e210141b386ed13424b4c8a391a101ce29ac128904085af50ec54588f1019255c442181d514f254b433c82d709922db46048bdd09d214a216bc0c903aa19e4a1d8843037e17f4917840507fe0db45358293147639248a0823383f64322064c5fd2876032411986e10a1226b424a89d905ae240c2938e6527fa53f439d449587ce125216bc9d914ce07a64d685fd0a122a2488b913d093607a48c94233819250ec1dd82d7080e0f9c1f180e901ce08cc53b42d785ae0324a1d83ff092a27642be8a7e892b17e451587f885af0324a1d83bb11e20b5c20383e701d2039c1198a6a85af23c4064943b05ae399424a894114565584119898796b628345b6449585ae399453a836d29364a546d4852685af0324a1d8a8b14fe23c45448a1d092a278c4c389411456558453c84e916c60b5c5f049878dda268453a92d31b52261c4714a1d819250ec54583ff0bfa48bc75a801714761bb44d092d3228e08048ce4a0dab262dc2286d629173103262fe943b080a287437082390a1226b4547850d141a126c0644a8f966e276494a916306a22c9250ed43b080a2a2c11c8a1c95172cd45908b2d01be2ce2544c5fd0a1226b44f14a7f8bfa0234278850b13c5276653f86e113b12a169478be095070d945ee49d9966a2c845958b3b0b722762540cbdb251e2daa53fcb3516422cec38b92bd0a510b5e37c82d694f758a45cf4a7997323014ac98c0094eb048c0688a7494ef2d6c5b68a2716e1149e07489ad0a4d29d637689a125a641aa533c5fd0b15149e16785b9179a2d842938bc4859f29ac533852917b60b3c5e64a739806559c6054a6d960604245ac4a6b96d62d8c46f8b7094cf30145f0830d17a5298610081e722312976254861110f128f6940870d07ca08341dd8a3d0959296e10081f321d528f63898d7f06d9280e0c389ed9b5203144f641ed841a07340f6832093d7083478e820d13d6280a4dac7cd0bba28f2490c7071241205e40b90948467) (q (ReplayFast.packedGroup 6 0x197e003801d0b7216d2270c4e113a655045a4460584023d621c0d54116350b661d6829906b2068c302822101460e0416c46058532088a2dec793215d16d61f08ae48a530f7457244158dee3af2208c3d30821001e2fe8007031910262de962884a30e9c45f41bd9e4e2f1a003c1bd000e10240768bd3178a09442758bd088130f840de8007135a2f3430389092356541c5e240899402482c15340078812022400389d51389102620480ed077a001c0de84151cc216d4ae28a1c882b03b40de87bd29ae14a2204c0ed0112001c15681bd081224a43618415178a137427295c50c0a2eca20ac089037a10545e24409a9ae001c0de82ad00aa102429480ec882b0f8420a460582d60c9220ad50f099e5742204ccb10cbe2802044c00713aa06f45e9800701da0ef47308055037a02242db8415081216d450c8a271a0916d6460836c881303b400381bd00aa022420a800702b61b3c1de8e6107ca0ab43e68831072e1f7c36185e5000e46bc20495c4882b16ec15683e50c0e34dc69c89091c22289c8d791ab042608546858415142902262f281bd0c0a24248d7808925222e3a044c08901da1a840ad86cf000e0ef473083e5055a1f34418839712821b0c494875b0bca18144858883121246bc0de8409179e2de459585b5178d1a860de87bc8113179430280ed00aa06f4350852901111a8602a8007055a06f4294865e811332bc0448ca08a5314a45e8465f921646e44848cb1195e55bc12f8367193d093e14d824e8a0b02bca61447f874e0e9459f440d821e1da4aaf424f874e539c1be8224837b06f4003840d09de179c2fc85b92af6093c301440d837a17f40c685e70b72181448491af252217e4003957b049e1034464890508fe13ac94a8b0688ff4a545ce440d80aa4a545a0424fa52a1b020dec65f0bfa06340de89ad01da093c484890f1266015423f8c0518122d5c2068b3a88ff46bc2f392912356015400385fd08fe2e6424bd52b172111fe8d588250f12559437791af1e22034c9b681290bba0ef40ad87cd004647ac0e5927b12521944a4786e7042a52ac28485471319093e2f3890b237224248d5805504ae125ca9584ef049d11d6afc8bae837b197c2fe81bd0319107e1f492e0837b03b400383bd037a1374270841f0bba1f84730875b138a0cfc15683e5121a204c48491ab235e285470882750e921a243e08bdc883f001c15683e5121646e448491ab235e015412b8a151c2209d410a87490c921baa204c2ad07ca25d423f870d0f4e0cf41408129081110560e58782859f4e249b541bd81da0ef400382ad121246bc2f39291121a204c41b890b11ce220c3908055059e17743f08e610eb60cfc0de8c09173e2d5c3e0894116762e2434b8475178615f45f641bd8d86001c1de8e61055a24248d785e72522242c46591ab00aa4db47888a152aca2094097812b0cce11fc0de8b9117362e4c4c78736837b0ef473085dd0d860ab448491ab235e285423f9565104a199c9b6812b025e3c4419f87e10eb61b3c48688131216232c3908245037a072caa3878524f61d2c20f84150f821f2c7be8f590d42290220ac9092356559441286670dde46bc9b6812b025e3c4448688131216232c39085b90bfa107c3e086890e92141422e87cb1482547437e80d7005218fc20a8925040243223e5c90d102620dc48588e711062d245ea847516f5107e4658bdd1386107c5f4447f920625d40e6836c859f001c15683e50bce242c8dc8909235646bc02a82cf04ae097c7888a152aca38441b381cb042608543c18a6713421bb4969919708fe463426a824e8f070ef428a85d706ee04fc0b9802500924ca44d5416b8e1a05aa16cc2d90f55120e2ee84830c6506f63e6815b07960fa415e83a304264acc0e681cb088e06f431686cf139511d61ae810f08ea04bc0aa465b8cb60d643c147378f16107e270841e8d8324248d792911731103614c840c8cbf179c2dc86028c33083443c800113ce000c41845e3857247d22dac10f2abd156e09883511179089645780af044915260988b9c82cf0d342584007800e059c5b044eb8bba24da0b3d43b000e13ac0b3453d880a40aa275c5b529ae24dc2758bd28a530ed42f28bcf01ea180c50e8bc7121646e432f956f0eb62de408e876e84a31ef40548bcc82cf001c1ee84eb02ce0942275c4191789094669996291419001e2758251000e14a42708bdf17c255044ab9295235e288c5c8452989d60944270800712222f7a275c25109c201545a44497980655045a8425180aa001c128847796de2cf448285e316c50b5e5a0890517390b3e2ea95411681095e605954116ad094600380550c0e24248d7928f0bce093e5a4890517bd0936320846908ed054e36084a4815b10140704007815a001c27584e11769001e51e85b9049e0934a1d80ed0dae16e405680070bfa24a41ef950f0a0a039c81d938d04a21eac833913d28f210147d0815322c5001e51e85b9049e093436b854f000d09360568a3d181a0b3a0b5c6a50e91036e1ae8a86815b02b42708a3d28760efc2dc8055138a2d8c2f38bdd16920f74ae882290c32180ca87854904ae04a4485890f04a21e24011883d10da220c4338b7b14e60d742ee816b0a5102b651e943b0b72153c2fe805501da24a43ad824f015a14243a280db000f16e42f28605121246bc59e80071e21) (ReplayFast.packedGroup 6 0x29341b0842491234a3c14a8dd2897f0f843c7885687bf12fc91b4171870e26ba07cc10902aa03e40b8425d87be0972443c1ef0f7d21f61b382bd2b7a1aac65a86750bf503e607c883282231da408893f3240a557a40dc1331d791fb61ba881a8f4700540048e808a2f145c36486db0ee2154445947998d921b6c479885d0a371dcc28d478390ee4c0a382c17d235e227ca1544bd8d921b6c25e46f586c628e2345c3a304ea0cf20cfc89f0b2e53a2023c655008d03be4fa83f68157067c98387a30f05021e2f983a907aa1f1c0438e1d11421bdc34585f30752171c1ea80872c1222743cc889f015603bc8d7870502fd102e1cb840a89631e4c1a7813d20ae224425846f3ab22497230dc0dd0fd9065e37a86f30c3506560ca8197112521e637b84f68a63143c298487387aa235ca8148698bd255f22b2c7f90fee522c33d920f0f5e1594ace4781878a1e02428c2af000208341f283bb0c32288430884ad8e1a12b240fc851103d219e25e87b0904f1dcc22b47a18f8e143ca6e95028b371e842cd45a5a50218442d241b3877606ca3e5c20d077e28840e687fc8f7b171c05788af298227e239bc2bd05fd18160458651077e173c3e683e50552083456680010dc624540c182e5131219642d2d025140d14361b8841f06dd142610683e910f912fe33e8495a63e0a02212c69313c11026307913c87e7454c7ef84af22c50b460ad83c71351081636786d70bba1b0c1e5815b0f9e0fac0cf820507e5088e0998171892a28a2083c50d145103e62c791c080731ef401c80070bfa088a01cc509000e10240b880f90bfa18142ee801d0ece051c09985850b12497c291854308ba1eac8239099097e00e4212907b116e203c1b6909505a2041c1a68ce68a13001c00e817101f214242d283452c5216ec69c460581f205c400389610c0a04cc39b8ce719f218de31b858f2c511cde4058cfd068a3452302cd0719ee344c09885e7074a2272204c171000e03e430285e108121cdcb1e8869183d1026673840918391cde0848c1f068a30aa302cc2719ee179c434450999ce2ad467d419f8d8618cc30e873682e350ec0b8836701da056c2dc83c31cfa001c2fe89dd0b0905c6a1d87bd01da16e42fe8171135a14243028607121246bc09985a121460f743028a3f01a617742dc87670ca203e41e580070bfa497c3d58b61033e577c9be814482e308140b847bd800e03e400e94d72c36242c8dc8ae506e61f745e847838f3a115a39bc70b11651c3e1ee949c8d971bdc5e246b38ef647422dcc0f90b722f4a31bc3d90f26184a2dcc00701f200748748bce8b4b34244678d0a89df13bc41d4525855a2502286c10906ba4902277c8ef23a5067e0ad87cf0d6626a494085a5033d13862938a3e892b04249204225876e082411241718d9e1b0c36b83bd02b60f9c3e788b30e162ac44ba84571442085c005817088ef18b40b943f391661c2c558863708ae1c4c8368887042d0b6e19a82c302890b5e1c48406841f0a5460142058d861b3c41340f995ba03e20f4d20f0e3219fc2fd41b3840a26a207cc0f92875052e58888af169503e607c81b3000e17f4302822302960ee40f440f9836603b4a1d83bd02960f9c0ad87cf0b72001c2fe801d03d217743b38651041e14244d686e70d761adc1d180cf01f204cc851420f8bba1d9c328875b077a001c361820f1cc2209c1b6420f803a1784301890b110624248d78ae50a5212541b9837b167a2d641ae82db03462c820f4c5b90bc2180c48491af0a5228fcb1480d30dd216e4301890b2372138416b8477055a1c3c8dd8e60836716e40d9820f07e6052c00380ed0b7207a400e85e10c06243c499890b119624248d7815b07ce0f043e785fd0a1a13bc2949583041a37f415483411466390412185250146351c3778a4121ce1cac45381f5165907a600e85e10c0624248d78da303d118260f39080841f06cc2dc820f07e758a45c5420f8366052c1dd820f0c0a03b40ad89a90c1216e410283f30a191826154836d05cd0fce2f085b915ca58a41b983f31739083e0d98007003a16e42f08603121246bc0f4c5292b0506ce0a587cf0bfa07a40d988c31c0906ce2dc80070d9607a41e0814b06ce181430480ed0e6e1e0a008c3eb0f9e0f0415e815b0746083c43983671cd206cc008802300ea495a3c1c5e10b722b94294837316de0fcc5b541e9829616e400381e901da50ec3e786b3003a034c2f091f70c0507a600381e901da00743c185b90d951e0e0a5833f0b721784301890b23721e0c39bc0070bfa17741738767047a497c3d541e98b72001c39b81e90d9700742948b5c83d3052c2dc8007003a1784301890b237217f43c186d70bba1d9c28489ad0ca21b2c8b188b3080a1624a45831903d2267a3c1c52911a91cde00385b9003a1784301890d106e14a4536943e8d4319ec239465f8426107a302c0070039095e4fd8124829750ec32f86a1000e03b42dc814b003a17842dc85fd0c06242c8dc82570447240c2c2414b98122e241ae8b57000e00742f08603119e242c4868c0b10da20dc40987371252028c0a587870eb62cec3e081a30c0a088a3a5c13302ad1a862dc800701da00746048a7b0d42302c3e6874a8d4316e4350474b8bc2180c48491af0a5228fc5b880d30d651cde3d586c181fe50fa350c8cf171229ec29488c316e1)))) (q (q (ReplayFast.packedGroup 6 0x46bca1e817b026231820e7c0ed05920e049a38a6708ba37dc04d83b9048a1014304826b27b24e3c0e7832d054e181c32b89af102e3fdc84e816908463f02153ca6708ba242c8dc8591102e05a44738365069a328c1538d10865b01d4196922925b1073e1308df702b60f941dc87cd039e1a32304c09b080a299c0768df70f56470c24d80630c11086e8d785e704351eae04d840501da37dc40f86098bce230430382e5921246bc10d41cf87ca0ee413081cf1231086e9488b24813717f40c38df71282086c49f809b126a0b946c584c18c3a4aa2172c591126e491ca1686091e01026e4a083b905920e041f2821b127e17f40c38df7126a176c917840701a61f343f082f105ca1eac1d184c10136162e2c58eaf0c13278c32b86091e8d24666bf85658d92159232bd42509d2295a2c5c5e71182181c48491af25223c44630421b85920e041f283b9080e25042c594d9050208542fe81871bee4f641648381271e086c2c886570c9232d232bd2d1046516462f385910e2e1ecc48491ab2c522e64630952b18b5086e6fb85db0fc218ccaae82f12b36073c3d5927b09821314119821b093a2ca22c5c3b905920e041f284070bfa061c917858b1282195c13a8e5914663f3411985e70b221ecc4848e11191e022461f465785920e041f2827d042a0e5c1dc84070bfa061c917858b268e37dc19f89191f9a47c438a81b90cfa195c17f89ab01fe179c2c887b3121a20dc0ac815500fa04a403d491987ca09f410a952d0e29162e6fb85db0bfa1f343f087e50db613ccaae877305e21f0c28987ab098212ec2b6858b08ba246446089ab938226ac55949af935e3af41bc49af9d7a30124d6d4d90502073c1ce49ab954627024d3c92b0a8a0bf24cac2e103552266a3d889891cf40ac8ad88e71fbd261e10689ec927324e41008faf1f3615547a34939a33e462c2aa90a6846708cc52d8d6a846745041198f7c926f3ad4530949f2281205e40b899491cf108c8b645918b2231e219bc08d0a1613c419b48c1a57a2cd244cc04d05fd13fe27f816b08a9207e3ec924701c11d1e3038be709d22f52347c68f14dd184e3c4954e831306245ef4591990231f40548c388ad72f9c4408b168acb1b6c13c44e5903e2412219c94b00f50e06003943b00220ee42a783dd026614a42c786130f1210cc1f182bd06ce0e0401185fb0c4601d40a2815d12820bdc001872f25b110ce29485bb0866240c5ce8637180d10ce2a78fc8870303fc1ee85e10a9e14a4099858f117a184c19f8789288657ec92b4007800e00720f4c8af0701037e9a587ee800f50ec008800701bd06262728bc0800f00440f480070daa239c2dd81888453132458e418987ba179cae8860304520624515422987ba574406e856a83d3001c36a805507ba179c2fe92950bf249f4490843311e2152411495d1076a037429380f517a9037e2b281e901d2039c02a85fd01be15f4278850b2076465406e88b881bf037c49b45658bfa061c46081e90bce15942c885b70e8e2f5437d84e9113115961ee95d101ba28ac45c8d2e83d3001c2fe818703d2176c91785f907ce15922a4d6291681037e2dd83dd01be1d7cae840df81be02245a4422987ba1524114493787ba179c44b817f235e24243d98d3f1a7a2b6465944338ba61df42199215023a061a473cbdf0832302a44bc0dd17bd1fd620c8d1a8eef03745d2475f81ba2f6a3a3cd3b0832350238cc0ff1179191694784e92b1d18065a18ad9174913861f587190fe90dfe28781330b6e179c27486010e8e2424485837f235e23bc44b8777147d102e36a803880232d64008943a831306244844011807217f40c380110816138436c8c9889c31b5467085bb0bce2ad465e82bd06ce138448489570f6658446e68cda89c30f8c8d78e1919c64a54270801c88171b640ad840b1402242c8dc89090bce0ee432283e3057a0d9c70c875f1cfa2cf44ee83b501ea2d923afc5bb19360ed4b0880f50eb6372466f4645881616ecb148b5a88171b545b74011807203b42058b6d0ebe256c6148da90bc224e407f86031212242c48691af235623bc47391b9106e30dcb0f8937127204cc572943f06e6261c3ad87b70022191466f4987a3aa1f6c66e4937997e14c465c475f8ebe2dc4513893707c60af41b38e19121228045b7475f8ebe04744c3801d0c6e24dc3b7875b134e16ec5b749a78bce180c572890b06e646e43ed8b6e8c6f04cc31b49878ebe07a42be893709e2563c511475f8bce24e4b148603126e24248d781e9003a16841b98b6f0bce022407a8c9683d3056c3e781e90ebd24e62dd85b719b924de65f80891925102e2fe81871206179c20587b316c9102e2fe893702b61f3448491af144624e42db8cdf19720d9c2058534927324242fe893716e20f8449c8367130d24e6ae8898707c60af470c8a2a926f176449b8584902f24e440b49a1a10e44e42aa9148933f01ac03149959e8e3e2c0a78f368d7f0384a5787d889df13bc793434f869e546a0f4c1e90d7e14d23bbc4d10eed263e3c98b9e931b0d4478647978f1e1e5c5cd498592b62cfa446c4e917bd0de62748be0849303fc6d4417982620de40bc824b049222324bac3d31a3d24161ee950091e7194498048d783de3fe246ac3d3119717244a748c981ae016c04948bf870e5062453c0770289224e33d8278884b) (q (ReplayFast.packedGroup 6 0xb341be841917b6256c20c80050df203a45a4828f06b50df6166841917b61be440d435b85664512166c005180a00143228be0853f29945c3421f81ee0492002c0052875065e14c87e70d26065c3984005800a087c10682a90bfa00e40c389ed1599087e076829f09d60074002809b043e16245c18b7b170a00e41bf863716fa145c5b9429f843e162404d8549167e179cb218b86843f00e410f80ed09d60074002829f059a2f74274837f0c0e2fa44848517235e288c5cd42cd8072087c07684eb003a04cc002835d05923f2428b814706da425214fc039043e03b4275801d000a1624600881f0c6e2f9c28b8b98843f00e400285fd053e0b3410f84e9111a103c5ee421f859a087c00e85f90bce0e041f38c0716aa181c487890d1266204c59c869306b5087e166803901da176c1de85e10c0e04cc484890b121a46bc43688370b420df41b9821f070314b4b218b52843f301c5aa8b3906ba0a640d181552616087a166c589112e300a02ac20d05521692002c2cd002201542c48039013600142fc801d0a92181c3878908859b0b2401c80550dc217f40c38047059a015436d86c90bb21d9c370858929460acc173836d097a13844598629063226ac95e8607121246bc596928f16410b3602a80390dc20b242fe8187008e015436d86c90bb21d9c370858929460acc173836d097a13844598629063226ac59a408981ba2c3a02ac05500220e045c3831b0112261202ac039059a015400e87190b7600e435685292c362c0c590890d1b520d6441b86c08e33015400e86ad0bc22dbc58d8b3902660f746d483590e31233e2dd8529119e2db244bc40f180114b6296956e8b272c5c9fd8c008b13102c2c486d90071162604d80ed0b260ef4730836d0b26275401c82ad098617f43ce84ff0b11164e04d82cd0022164c94a8b87156a2dca2c9c01d0637164c5c342cd81360f9c16692950bf21fdc3c485e7112e0c6c1658b9a912f0b2c5ce42cd859a00722c9c5bb0a510b3607382cd16da233c5b742cd8a520f742c985bb0b42301c5aa889710920d74a629473059a551c8024915961e0374581478783462cb20dac787036a05ca488c98f181123c644b8b6e91cf40e47f8855520652306034814490ff40d40fc902290fb0aac8f947778eee2d7242ec3ad03460d6416f4175876e1f14099850f02163c9cb10883b235e23bc4348175147d0e1e1c3960a9063186c91989048b331c2c3a444d78b32135a40fc5e10f6616dc3b493c128e91fd63fa8d1690130d7440447dd87d253e23e5c3b910f91ee60ad87ca8a6317042984657878e195a2cdc6d50b351eae2e18ef88bd717acabb472f80061cba38bc3bf1cc114260ae850887030b241c040078592001a346c3e91061197e4fe81228caf056c4da46258b8226da304c7d1122917565ab85d516a1180e23781fb12490de61bc8c048bab237c5a445d3ab6624c21adc29906b61cc471287be8b4729745e9459191721c0c528458b96c613a45b5454993662dea292c9492c2112e63e48b4088e7177436186328857234c0b9442391be2f720bac17509a21562209c53709190fc61f88a431f150fc61f891c921a90fc60fb841321d50cde9098dc0865b01bc97a42f382be197a172c543134d0a9e312821308e509d617993e28297052c5e3425f941e44ec0fe8f9c84370a6c14c8b26813717f40c6809b05920e0401c85fd06820aa44c381868137026c01c41cf87d2072c49e4117839a24f204dd43b01360b241c08525022e16ec2f38603121646e404d82c90702073c10d801d15ca0dcc3ee421b93aa29ea0e7c5bb2c5224445a04117813603b408b8367057a4b7c04d80ed022e179c36a82c90702073c3d98bea839f0d9c156887b0daa242412f8c0a822f176c1648381055a17f408b957b13aa168c2c48585085613fc08e9514822f1b542ea409b813600e205dc3ed0aa209946bf40a98766591a04dc09b05920e042fe818d030e48bc1dc8519023a37dc48180bb080a489c1cd82bd0582045c054801d0436073c40f808d0936470c031421b84d6298a08bc5fd030e026c28c8df7023a06341dc82c9070202ec2029227057a27744818117028e17f400e818d080a0f940e7881727b224d414391f11f9a311c03141178bfa15f419b40bb8bfa061c6fb809b0a3202ec0c6894105920e04917811d04361f3c0548147022e009400e8903039e0f941dc8407245e3a5c13a93d9132a26aa13ac3e50772101c4a08937046628cc0dc82e104ea358c196421b8bfa06344a0809b030e146405d8df7043600743d68147022e0094164838107ca2504481811d0a32073c1538611072e0b94196d58112820ee49c7807127b226844d6877d05fe193c49c42e5854e0b241c0828101a624d449b942d0b150a9e7e691f1037226ac9ec8232843717f42be850b09e20234358913d0c0e464c7d089090402086a054c5d30a2a17e443f84b909421df43ba885d0aa21ee204dc5fd0b0a0b241c0809b252a1e6447885492c522e645ce80a91721073e2f0871705ca180a0bdd11f1ee2080c89b409b8bfa063404d8fc8815b04cc00e409b85920e0404d83e5077217f405682bd06ce061c53785db1bee05cc089817b066615cc2fd417b84d2072c1f840ad81da37dc0ad82c90702026c1f281cf01a609a4131893502f6207c51980ac82f7179c46086071212) (ReplayFast.packedGroup 6 0xccc00e8289037e168442688750ebe096a241c40f12021e24098838b1096223c0b38b3487b7103c0c18b170616300c1f383b9166a2f6c2f883db1282101c5cc833f02620e2c2ef884b17ce20dcae9858117790f6e2078b3512021e241f385f724fa0ee43e7840504d60994ad18b9907b204c41c5834d1c26212c2f183a2873315ec5f3438ba5220de62f88bda862b4a0c9cb8900850b0d4414242f987a63802142c79107b61d8c4c68dfb0fda251213ad4bf0bd5094e2f983e11b4a05f20cfc13113ca067c129417f86aa043c51c40bb8dda554a002c42b06b600141b28342800b0d6c002837f05520df420280bb27bd001615482ad017610141dc827502fe001213ac39b0f9a1f4c97c82f8800b001418d840501760ee417b82b927d612541f2834f06860f6409885f12522212c4478a4f050a0c52002c0bb080a0bf41dc93eb06b60ab420787e3068600143499171138e45a20bfc34301fe0aa41be835b055a103c13a8047076a4d341c0811d02fd09d620283e507720d6c156840f0d26029c05d82a912060de413a8261042a0e2c241839906361e642c2439986b6103c3498a2722d21f2c24a438b86b63b6c070437986fa24a44178379081a033477680af1fb502ee154954701760c6c1ad82ad081e0a241a186930e5a1bdc1a740bb86b6029c6e5865503860ee405d95730b3a25f21acd09f22ba053c83242cf86fe0d641ad415d80fa183c3ae87e8823f000415482ad274a480413482a9055a047c1f282710a920574167806f12b20d6c94187ac859f0e2c1cc853300124e6c16794131aa505762d392570ff6029c0ae4533926a14ca0aec15d218a2cec5928c950039152608f82a90716056c1cc92010f4615ec917411f855a0aa4134839902be0f9408f93a523be0cca08fc2ad05524e940ae815b2402409449f8067023e205a299cd5f248e354a296c39b00060bda18ec31d27b114961bf84950a5a0f9c1a785f10a4914b624a837f063617cc00282ca8a531634a82452586860b2c1a282858f120a1400e45178be253a2285c4cd084505fe023855306f100c61db94fb0aa638344ab8031235e06540be8a0302fd13ee85b81e71ea113e62f8817c89eb0af41f492b30c66045e1f487a7022d13c615e894107c60d9c3d38335039a0aca002c0051325071600281c489d3001468744e1800a292224ac005172d10ae0028b688847001427a440f800a2fe2206c0051795102e00284fa875b001427c4381800a2f921bfc00517010df60028b4e86f3001458a435b800a2cca1a7c00517b10d0e0028bfa863700145ff4313800a2eea187c3d310c90b661db83b1160901a603b806909390b362c0947a853f0834a30428f86ca297a107c5f11061082e9ce92fc837712a41ce8282834b215c42987b72989065e3c991d311ee0d3a0c7c7d10fa609e20c4c29305222eaa096ca73178904ae1f69496820723240be40f587a60ea444840f18b821492076c3010929035e06b8c810eca314a06bc7630ed2315a04dc20f16dd016e3c783e12a9900e62ee815b1252564404c8038808f00145fe4039a53a115a008c7971221001e28780f0800b03b401c85fd0bce063404d800500222e241f080070b721b6459f83e5077a102c1568b87053e16ec1da801d008e2df40c7805b061e2dca023c011013600142dc86d9167e102c5c383b501ea2e1201cc5fd1ca200e4008809b000a16e40038b7517120ef45c290e9144e00745b9805b0a921f7a01cc0470022026c5c18b7d0b6e00e2023c011013600145c4401195ba035c0238103002216ecb148b9a81af50ec02385bb020616d400e801111d60ef42dd85e5000a16e40038be900b6063a023d43b008e102c00380050b721b645aa83ad055a0f9408187c707c2035c5ce83430576288c098884910963af4403888f0dde081ca64831281af040ca1d83bd008e102c00380050b721b645aa80d7051e007402d89090c0e15f40c440d78816179404d8beb021e1ecc48588831672301c969885c80b746ac8d785db1e224db4ab2882501a604a43778789268e14cc1bb813f0855011e081812d032e040c04d80050bfa082c00e81bb0a1613c43038909235e46ac788936d2aca209402d812b2642199c3c582cd0dee035c37e89bb18062d440d2804721cd0b365ef8b49008e1e1c87341bb8afa06ea105c103032e43a43188c01180e2d4c424886d11060b6459b4197832e50ea0ddc103037630045f485b7084506eea1d8197020617940dd87b30e8d06ee48491ab037616dc5f3952b17a906ee0dd890d1026242c441820b11be2f9c2068b3484172f545ed87690fce2cb20ddc0050ba9065e04d80050b7206ec003410da1d22eb2081c1030faa026c18d4103820600142058c0a820700141bc8103000a302c602895b16ae0014303890b10da220c16c8b3a820700145d88c051812026c00380050b7206ec5ab89d10c0e24248d78a3f026624344098837121e24cc1ae81550e962f84086810300a6035c3808197167506ee1e3820d1b520314154824313ce06ea0bbc20d07d21c4c254820d07d21c4c105887c8073237c5bd40118b7617940bb40078072001c008800516de04b45b8400780720b34003831b08322f745ef840f16f50c6e0028842859b026c01c80050636233c605828fa1d2301a01cc0390daa00141478b7116d62d8c2c588f8851f))) (q (ReplayFast.packedGroup 6 0x199c5df83ef0c6e2ddc5d9812f04a22eda333c6d50c8b2ef431bcb2907aa2efc526889f2356541c5da4615944e2efa303c31307aa0eac1b183f7113e476c3048bb68bfb0c4c2bd85fc84a32efc1288a27171909465df831304a2182444f8ba113222ca2128cb5f04a218543034633948a09da303c303168a2ddc3038ba08c2b2efc1898609113e51045d04609a3561822128c31304a225a45df8609ac3e0a3a128c313107a22bc5858183177e18248d7889f04a22e82304c3130c620a3a303cb8d006e09dc0ad93b11615180e0c189228bfb00741f085a1109e25bc2f5d503177d179e06688231f7117965978b2302fe2c9a26dc1cd05610c165d3886316e90be65858ba1168a2ecc1828b5e827b3fb4845908f09c2423209dc01d0bca04f45c640938bda0f4c1d587c505f20fe444f88a1235e065441e817d09b604ec04880928bcb00741e9803707561c84aff880b235e227c1fc8289238e47fc3f88b76886f15ec21b45e3a256458c39491688bc3187c95845dd88320d3a2edc5f1069d1766349835a8bab0ae42dac5c90b690c762e4831c8b770c447f645b9813e0e8a2dbc343144e0c6a2dad1b910da0ed43ed8e210441169e155922081af035c2d38c8a8b07188442d4199831e160a010c1991e02077401045a78faa035c63f876b18a912be25792cd2802102a2d2c6470359167640e906a850b2c6c58e8b11160e0a1458c415d82ba1fa43b68f948b2f1bb409180d10b2725cc835458f8dda048c068897320b5162e8a6915508c63e0a198c99706622eb22c4c7e10c121b7229dc3c728d9025e04b80248333066487f43558a7653ea018c3b706aa00c2043c71b010d00c62f987c70b8e0edc43c80308ad71fd46614553a14e3ea40a690688a670d7c1b28d188a5319a402941e383c63cb480781e12001078e2948f2503c63c8a294c1fb11ad142e285910d03c24382285c1fb03de42d2241cfa1099a3cc2029c053099a4d6c24144f5a1ce57a444d8f608907119c285440f8c3e50d20c5c93d03150e661e0873687170bfc15e836e86f30dbc4e7837085ef123c35842a585ee23b43ca82a486ab17cca5d42cd859a4932198c35f0692317a18eca6929f50bde47682f708da117c7cc42f79f22119c8ba42bb8c3a56fa148c35d298909d62f68410842317dc1c8820d04222674a4b425b88a653ac33e81da837f04a41b0889c834f09d4a8141438f260d24aff91af27c2227c37f40f98286069c00e80f910162eaa0d3c1a7175603e60a180f91806103c0c18592834f103c07c8c030286275c1cc417987d2201207cc0f9030a30041e5814301f22eac1aa83d3074a103c0df8be7021e04bc60289f3140a096c5b58b99117a067c15d859702f104be087876906aa0f4c1d285f32882537c45e88a11146069c52c878d025e220c409802f05be20243238602837f103c0df828f8af600720dfc0f91756202c0a140f98286103c1858c050be606fc00e813318020d743c7818301f22c5a0dfc40f06f230040a1840f0732042420793f3107e20dc2bf8b35051e2ef20a1c143173206fc6028a271801050e59a8b83037e30140a18bab035e20f41b382bd081e0a444618b5105ee300c0c186b30ad50bde0a18bab17060a444618b51037e30140d791b906ce0af4600808f237a2c5c96f8be68523050c5d58b83037e301420782411806023c1bc424187c60af41dc87cd1282029c94f82b2828706fc60283e11802103c1208b17166a0d840a1878f003a15ec4328be684832e0c0df8c050be63004207815b0ba20f0c513836321d22e6400e8553180609041488b51074e13d42c88e1c85232e0c2a98c030f9a30040df8c05144e2e640ad82770a65090620785d117060f0c17b824105e205cc0df8c05180243a400e8a2717320d8c2f98129028222744f783a716a109065c1855318060bdc0df8c05180243a400e8a2717320f842f9833102522cd43ad840f06c60fbcaa6878906724b3c18e8b6b056a0a441208f6c85ef103c5c183c30ba2154c3f08c02848315fc0408bbc837f16243ad8c011706103c0df8b170ba2060c1e18bab06c6096c2418c030f0227cc502838f16d62e641c5884b235e20dc44f8155125e03fc5a8817304820dbc17b44838756282c44e85291141096e1b183d3081e04c40998b99003a28142bd8c0323b62f9a0dfc1bf04b604c494a8b9884b7162420785f718022e0c12d8b9906a24ec45d5830b24fa24042418c030e9e2dac1db8551137a1df45f341bf8b121d6c6008b83003a04cc12d8b99028e0d443c98a1f13be06fc5f3858f17561dec6668c0284b72e0c12d836727622eaa2c4cb830b122eac0df81290b16051c1b3825a8b172e0c2c48bab081e060c58b854918060edc600929517320d444de83988b13103c5c185491806154e1e98c01081e0eac1b18dcf23b60e6400e45498b9e22ea299cb6b08322f6a1bcc183162d0cc6600825b180a4db48d7889f0be618541b18289113a282c1d38c0316a21f343f88b6b13d62cd212dc40f07d630043c08c0304b62eac1d5836306f2227212dc40f0bee1f3c93e8901037e250494a83310c46096c5b58265166a1f2c9ea83db9aa614d212dc40f252a00742f683eb0f02300c0c18b1712021e742fb83b9057a0f74b1080ff240612620dfc40f0bee49f437783e707b62dac1ee848317324a5415e83671282) (q (ReplayFast.packedGroup 6 0xd0c5138494817712542db8187092a01541a1818d120613ac1c08a1f003901560c680cf063601542ee842a80ab14940c3805501f20ab41a183e3077a0dfc0678e61063643a400e810f008e1d940cf837d02c6175c0b680bb0701067e30c8e4d2aae27ba0b1c34306fe043c0238765030e149402a80f9019e0c6c1de835b1cc20ab410c81a3036a0f5c87686ed0762056c32892a70d1a255c4af8207042646bc8d5886f142a089caab80a302c5043e0c3805501f214941ad82ad06860dfc36b89292a8e0df4361875b034643240cf83250702043c42e90511106526c4a38f59040220220cfc70d039a0a048f08020819f14940c3805501f20b3c1a1837f02b64a54102801d008e0d3c09983b10eca033c0d9842b07ba2414a62884901fe46e46d495430819033e1a1837f030e015407c8525040a011c3b29295003a04cc1de835b07c60df40d180cf033e0014203832b2a8e23cc83b419f80aa03e4292818706b64a5400e813306fa0dfc0d18205008e0ec41a78209120a0a2c424886d0441033e1a780cf09861bbc21583dd120a0374145878280ab0d0c1bf805507020d740cf804707620b420cfc37f0a4a0d0c02a83810ed20a8c18d810f05ba0df40cf956712d6204c3f3835a833f0f8c0c38005033e10aa16ec3fd06b50a8e0c38055054600741c0834306fe13ac02383b106ba0b469a6835a8547153c2c2417390324bf202dc5ed00b501561a1834f05461034271805506361bdca95896d126617643954055854610340c3834f0be20dfc1a1835d0bae0ef402a804707621d94a2385c512ae25744af88d1110a233430d89f90856028c0b980ff02360b7c503835b03460df202ac34f0546103427181870e420d0c29283e3077a0dfc49492950ca21dc400e8133298e0014215855106b6528c42c805523f60df2151c34f06fe0d0c1ae82a3000a091406e80e70a790a8e1a782a30856039c06e834f08561bec390834306b60a4c349901b0bc24062151c1870bae0ef41bf82a306b6261c1be81b529a50a8e0c3852507c63472150c3c308ed058e1bb82a082771d8c73c40db8276058c06d82a305a226c2162d0e9051d0a8e1518313061617f45e142a38546058c5bb42a381b60b4458593f51781058e1518313058a0c2c5e183e10be60c4c5df808b0ee6036c1688b0b176e042c4408163097e156c5c682dd0daa1b842b284f119510b7618982d110461b5c302824116510b1615182d11616036c5e087ef176d0a8e4818bc105460d9c15e83b901b60b445858ecf01fe1dbc9018775011e0c4c5e185f709310a8e1688b0b01b60a8c07f8ecf12062f02151cb8d07b20a8c17c801d186e213c4b785eb17850a8e189857b1202172c1dc93310eea0b043aa82ff0a9a49344958901250619ec1f387cf07721dd416082fb080a1b6400091ca81b7036c5bb831305460c2c41d91ab107a2efc5e18825035e1e445c642a397820b145da883b235e007461b8b8d01b621144b182d116160a8c5bb88ff11862d12151c83b235e4a3c66582a3147d0b16189857b176e0b445858bc11d0a2efa06dc2c5062620fc41b8bbf06a6036c1858bc305ba20ec8d591af0c6234a4a958d2086a721144b182d123ba2c2a06dc2d1161634ac09980da858b0b44585883f110a0b145c68bbf13b60c4c3ad876501162f02162c2c905f24a5416e883b178603e416881230626180c5df82c50dda1672162d1ab2aca0f8c04595910ca21e1435482c520d238643918725080a102217cc57b06250b761688b0b05ba21144b191dd177d0b7616e8bc105920b4409183130c061b5c36a85e685bb0c4c1688b0b075e20fc44288371782022c3ad8bbf06ba042416f86d506261b5c04582d10a8e056441180cd1f6e10147da81f316510b4609d8183062509460aa85951fd620d209dc13b174106fe1b2934c833f1ee4726410387a6232c44f88a1235e040a09dc19f027647fc5df836307f6227c8d781bf251e2ed20dfc13b16bd067e09d8e51177e067c0df8ccf0daa0d8c66883ab07a6373c8ed801d0af633220dfcbbf06c606fc1d583d105b906fe5de819f0daa2f020cfcbbf06c604ec0df8bc316be0be41288b77074a067c4ba8b8d252a0072128ce5104a22c2c0df8bc301f22efc1688bc11206166c1028bb7003a287c5c642d19ca204ec5af83d1177e0d8c8ed82d085f304ec5af83d101f22efc1b1828d168a1b5c5e083ab05bb30ec5da425182760fbcabf8251178204ec5af8bbf07a2394431282d1976e0ae62bd893b0039094609d80f902c20fbc36b82f882770b4472882b9146a09441e980f91392253c09d85c10af62eda168c2b907da39441f78bc114aa061215cc1bf178509460df8bc307da39441288a550f9e0f4c5a28bc107560ae431583f91c722ddc14487f117190ae616882b91ca20fb452a8bc11142220c8dc8c89176636a40628bbf01fe0d8c2888bb70a322ddc3b282dc84a30fb472885f716160ea412883530f021fdc6538c9d07a617c420884d9171a12f465242519ca228d422b88a11782094407c445796162f047288a35133603e45da8103235e227c128c7bb1651040e2f883d3020631220dfc1bf0c0e2efa0dfcbc10c6e06fc1d380f90dae2d120dfc6451ca2199c5df83d504a2240c2a4877308ae2ed42f78bb3176e127c30a84190b7e1e845c68b5f003a045c0df8b2884a3) (ReplayFast.packedGroup 6 0x3962021c00500860ab4044819d02962dc2044c089000a0abc15681c106164a0c4808b3906861cfc04680e711e2252c12e41c1808602241568be11676302c36a87430e8a30240738a2b17a60d3c1e89034833b1d0c0e080430112001415782ad051209645ab8b3b033a2f4c28080e71456089404680551256101474e4225811a304459d800503c6000caa384670b62366c4a59655080a14d41738b9e8413060c002419d841200141e8849f033a089212ec05512563a749e181e284b3001494186ef03820abc1448259142e2c7a12cc089011a0ab407381c10102037479841c1808600145f0814b8e724a0a021c2ad029602240218b2116c62d841e887430e8a2db41a7919280870ab4073814b01121ce43a1874500862cb45ee808d069e02047d4404381ba1c0c81e903707620d4c81780431e5d06762e2845f10e2110a0a5c00505120ab415786d50306052c00e857b04b206740e0841916da3a2c58141c197ba3a2c587419d96de2f7c0ce8b548297153c14482ad055e022436a90e916a62db4046801d0266052c5968bdf010209740a38b91069a07047608f3b27863ce212ec1330296001412e8133029608242e48ab90c622dec42483b906ce0af42da425d83062c3a112c1831639052e104890510ee0972044c005055e0ab414485810112060c112830b0afe0074192814b16ca2db425f8b7082970824a708849109a20f443a812d0296220412e8b1c864b2d4c5a584bf16ad0896156800501ce10140c180890b020abc144857f044909665a58bd5033a2d92112c01d064a09645a58bc7162208945b2425984b205d2192c0cd180e2f445aa8b1b167223c40578fb084b3143c12c8b0f161a04cc19242598fde1c3c41d4089800a160415782ad05121b542bf818308061014200801d02ea5384424883d01122d545f5888116350226a70884b2412213c424813307ba17b43e283b507062c6457f8b01162212c48e98209160e1e24044825887071f1441e83dd27ea1fbc5be8b4b041217541c1417596ca2c0c5b18b6f0b8217b40ba446b9d162c02234c1470c464bf461044679256070c444446583062c02231c08d00a911860408aec813302643cf856488bf0eccab4445d8546117222cc67d08b1117616e873288af150c02a43b5876e0ed45804445874e25d2221c0af096511063058004860b1d3c449420f800a083c00e8441041e0074215852307960f141828b088883143c50289df1715083e0029295171628c4584859b14aa03e41f6813116ba11045d1820f174911060028a5507da2d742cd80f90dc21802215c75b0ed21d8c5ba8309175d036e06d80f888531a843fc40db81b60b7459b4189964e06245ae408388ba020a213c45d0d31108e22e869c883b1174211440b88ba102a1d6c45d0759103e22e8428881b1174213440988ba11121fec45d0885036e34a80da87f311bc06d43d789ce036a1e8c4df01b50ef623680da876311ac06d43a188d2036a1c0c46701b50dfe23280da86fb118c06d437788c2036a1adc45f01b50d4e23880da869f1a5c06d42dd8d22036a102c20505b90d0e39e840e80a7119c029432b88ce14a2192c5f109c90c6e23584ae849b07ec12641a787aa069a18bc67909550c4e1c6852c8613152400243078f020012077c3e101dd0bee1f4868a85f3063c31c42f5870a547a173c2e705ea3fd4183902885eb0c242dd42e79d96404a16fc1090262041c2c6963c85170b7c07c415382a616ca116cb2d0dee2cea070c57b0009026628d85648073192430583cb0132038424286770d5211cc01c84850cee589c40c923682bb2f3c1b18ba281c3026449483cb0306173c324860b0f9a05742bf849b05ce00743ad92b10d56504c7768cb52b221fcc17a828b0042038415a822d0a190a2e344828b05f23234aff8363270e1f0217ccb372bd6016a173c01d0dae1d0c3528473295e196c1b88f8b225643540f985e482bb02642ab860f01b602340ae409992520f2c30587cd0a8e14fc04c96268177036c32d8371011a02ea16fc59111721bec5b840438086438a16ed16522ba1c9c89142d182661052167c6850cf20152152c0bb01b50a8e27680da840b0a8c102912085471ca4392915e8517319463384bf18c5089e7bb81e121f108163919124836b173c00241b38742036a0cfc44101b50636008801c82db1b440b68454830f05ac90e416d831e51f20b1cb3b165e2ce45938873166d02ee2c5958b1efe119c8a540818102036a055c0772865015624e82a501b5011e20e80da800b06340c3805501760d9c1f183c3008e00142034047808e007405585dd063502ae94a80ba808f061c02a80bb06ce0f0c0ad834321d20c6c73e820702c6011c17380ab069e0a24002907101f1058e1a1818721d20c6c0b183810f9e015405d836707c60af41e1815b0faa05b447289570a6203fca938de52a5a495c011819f237a0df20cfc2771bcd05b62e087c50a1e04cc2f691af11de238451f855909a20d3a0b1c0550176061c0ad83c31cfa0d9c4ee410f8ec23222067c55f0b2a157205dc18d06860d6c24a8131019e043c3c480bb1096176c94840bb892a0d4405d8047106e204cae98dab01b615f41c0410f819e1e2424a83d9003a13a42f6835106b605f44258837111e204c0ab8887062d033e06783e7092a1fdc2fc801d09d2051c2de40cf8636))))) (q (q (q (ReplayFast.packedGroup 6 0x2c34002808f17a60c2c5e88bcf1d162f1c0638b8f252a250400e8043026611bc07c40c782222de400280931746023c5e98209161a0c2c5e88bcf1d162f1c0b3813101f215ec237408f979e031c5e8808f144e2e3a047c11116f2024c5d18209011e2c32063c11116f2024c5d18209161a00144818bc7144e2e3c4a08043035e20f44408b470c0a0904595409387de057404980c7161a2f3c1d480052b6a227c4508609107a06f2049c0c7161a04445bc800517a603d41f5830717a2024c07c8a3516c20b545e2409397a603d45e7811116f20fac1838bd1018e2c3446a8b2b06c20a740698093003903d65e980c7161a04445bc8b8f08ca03e45e7834b12aa00740698bd1060e0fb45b080f51789034e1e983490009031e5e7811116f2056c1b180c717a6289c5c7812f17a21f34069889f2b6a0e9c5a386d704ee03e438d8b6081a704445bc8363018e2f4c0978bd10f9a289c5c782bd21d200742f983c302b646bc8d5936d1e2254bcab2812901a61e24377851b02fe0bcc20f81cf042a045c0bc862d088e38b20bfc0c717a646bc2948f10825f0f4c00291db141607045e340c782222de40028363078617440ad83d30f9e17dc0638b8f057a0fac5028bd11276476c00e8bc70a2a054a088c11117462f3c0028183161a04bc5e383af17a6031c5c783eb14aa0ae45e8412f979e04440c18b0d17460d5c1d2817f003a09d45e985f31c3a1b2c0974275818e4a545c74183946204465e7800503062c34084827517a20c2c5e983e1052200742bd800503062c3413a8bd106162f4c08880f907c2022c3ad810905922f1c55b85c327e618144b38950822300145e78183161a042413a8bd106162f4c1f08291003a1b5c5a3857b165604445e34275a7f62f3a063c0c717a20eac2358275003911ae0638bd1079e0fbc1818005179e0cc41a4d1db0af62f1a063c00514aa0fb45b08349003a166c07c82950a52031a1a4c3492bfe17b48d7889f125e2d1c36b80f9052a167a232ca3102cf001451a8b6112021e245e2928f109604c44478167165510961e9870487ef122415a890101d108b61b28b3b045a1cb21e6cb370f1e2cea192cb2b008e2cba09dc0991686016c00e8b53000a04eca8683cd16960d8c1928b5707aa07041fb4325a52a2d049f7889f235e0c921e6cb5301322d0c09d8b552a1a016c00e94e312c622a41b18dfb0f120f3435a8b56879b001494a949716820f3453e413b813204ec0c243af8382510209dc00500b600742bd8b5301322d0c02d801d000a15fc5a589290eb60f2c0ad80050a9604ec07c86d5168e00e40239181069e2c7a09dc425163d02660028183000a016c00e846516aa2d4c1d780990af611aa04cc3bf000a04ec203804301f20a241858b57144e2d041f085f309e202645a3892d169111ae5808b4b02162cfc091835d20b90ebe002805b003a11945aa8b0116a60c2c5ab8a2716820cfc1b38b1f167e0ebc2bf84610af62d2a232c46516962d4c002818308d5119602d83c581c20072192d2910be22d2209dc3e316820f9c5138b5680b72d4c1e28b4300b62d2c192800503060c2c580813b16a9016e5a983c51686001402d8b3f0972119407c854f026611be480860f0b020b7423786b1214d11be1dc81470c464de42bb832f128211bc955926700a912e65a990e916ad11965a983c51686016c59f80431282119425c8b5688cb001402189410a9e4a0c51a858127da2cf45a480e7033e04cc0a38ac0878b2d4c1e2893b16a90f162328b3f16a600141e2854d168228145ab855baa6225bc42795fe8a9b050c5a94465874a373c5a9405b86ba1534002846516aa0c2c02d8b5688cb0d742a6800508ca2d5c0c189010c262c02232c35d2aa211922a6c0050eb61d940458b548a93214456645478c1e001229fc131173502be58f80af15fd14f651a80048a6324ec5ef452d86c62f72169c6c305a514a65e280dd16c1149610688d904f91446a6a86e88a0701cc02a4501808e46d2276c899087913ae2e585810a8a14dc2a195a489d317bc496415388e6054a273d3d900c513960c6912889bf27345d8418983120a7407c44c3898644ba22fc45f22f913468a6915506fa3e0a12ec66f04b91126032844889873dcc1be9134897f011c8be42f58bee0b741fd88a310261efc3e087890eb60bd43fb438b87160dc225ec4af1f16458c1c0835322b64d848b444b3a2fa3e841fc9192896312cc25883bd07623e12259d14d1f060fe48ae44b19efe0d4c8a744af9f16454c1de9162895757fc8d7889f07f649441b1835f1879055e1b2808102ad11161b18444893b49b490c8334892b09ac35f447788ee0d6c1c08f9488ef3e6c1de917688e716e42d94471a65a0bf4a9686ae885310a43fb446f80861ac2236c2dd0f7d0ed62e394b8837f0ed40df445f9f420df48c34257841a0fa413b8256823f0aa41f2820d07764a04308811f204a090c51994fc8887121c2428e748847132c26690268803140c00242af8cd2132c39382ae87fb0fa41068f1c82ef1b4c0bb43dd818a06121d6c0cd041a260a1c1c82706110d364338707003d0cde3ab87a885cf012402a42af855e102202fc05f099a09641fe42afa58e0eb2156c083276a108a12ec0610622250a12cd2c70839089619193728383182444f419d8b060cda0a5d19f23321c8c8d14089a3c2) (q (ReplayFast.packedGroup 6 0xec47a1448980223bf44c58a1b1ead0f461e8808e890303e459d8b1f0d462cb2237c98118150f5e1eb80f882bf04e40af91e488d7023c07c84e31749119e3289212812b54b498c4005812a00121fbc3f700090bd617a800488cb13ac002445f88ce00121a6c34d0009115e3048004807300e400244399112001221bc86700090b36166800484b7096c002421184220012213ca5500090c5618a8004825704ac00244138c0a00120edc1db0009103e5028004881327cc00243af918e00121d2c59b00090e8ea4b800487372594002436b92020012045c08b00090da6b24800486c3589c00243578f62001219dc33b00090d26998800486170c2c00242c7a5060012162d2170009095e2fa8004848b15fc00242258bee001210fc4fd0009076630680048357174400241398b9a0012020c001135624dc02094fd057a06aa08dc005003e1adc433411586620dbc2f140ed8cee03b207ec05901e7132c334809c817f104ca9240bba136428484284e11fe9025e04b80bb1f3e0ec47d340bb87f20ef48c84097a2fe3e4c1a9917a808b03cc1128045012d01e62d981d9043d01be00285d102b608341e38209005a01e493d806f2c4e36a429d80bf01760fa416183a30b5603f412240bb800a22d430e860f059e10e42c0843c80df08241b8806f00f24bf400e865b21bd01e600280bb103208240168079002a04e42c082c4817700b403580750412072c1b4881680df00140168209078e174403796271b5214ec08a857f0c1e10dc05d4115a71e01e44f7406f800a01bc2bd881880df001408a802d04120f1c2e8815b24f602fc08d82ab04ce00141b88257058e07342bd925501b2196c2bf806e82370f1c10683490236197a12bc371041a0e8c122c65b1d590456002802d078e056c00680150a3a045407982570afe091212bc0050bea1a0c3428578848b22d401b8256820b08dc00e40c582fe16ca05ccb8910162ec2016c0050c1e00b201fc97322dd00b61ab803f04120f1c106802d12c20dac05c8da9048a00141b5857f020902e6002803f04120dac4b080b9018a15fc2c0834b803a1bb40a3834a818b001401f820906d625840168357078e17440ad8361018a00dc30584d3096e12ba1b0c20d048b21842574105828e205a016c005007e0aac01686b10afe051c104801d12c20da400284f301b255d433a8236805b0014104803f12c20da41ab802d0b0212f2016c209007e25841b483570172086412282390dda39d406b90d31f12459c884802d020a12021abc005011a160405c82090afe007401f8e4306d62584376834b92e604cc848432fa12e45fc2aa9174860701b4a1940b9807e02e418181c7838e0012181c00504120dac4b083c713e60bfe00e82d5828e06a63d682368173082437081a9000a056c05c85810aae00e4049c093000902e600280b9058b183c05d4237802204cc84941a9800a08240d4857f003a00fc242858106d608dc76b85e4846f001410481a90afe007401f84850b020dac11c8e750bc906a601f820906d6258437086d7017206a441482fe835302e41b589610dae19dc17f40b98aae2154871406f8c1e12c201fc005007e14241f4815b041a1b8c1e380b90352589c05f806f047a2b820d4c00507d2056c106803f0172142436b83c70ba206a46488287294215ec2c441a9817200fc104865b06e208341f48237000a2b4c30781a90b0212c211bc005078e17440ad85888173001401f83e9078e08342e8815b017214ec08d85888173001401f86d704120dc419c88f5041a0fa41e385d1017224d43f28286817300141e385d102b6183ca8f86570b121a0422b403f800a00fc104865b06e20f1cb1380b90ba214ec0ad8237058a26643d242c5800a0f1c01f962702b608242e8853b01720dc432d82371352007486f8005065e1ec211bc005041a0fa4389905d1d5a442c1d182c3058a0b549ea88a729423e2c8ad8ae1205600ac11b860f21aa0784338818122c50b561f48339102e1ea449a834a858b00144cc8817038f15fc046416782ce023a071d207081d012e5628a2d1af900fe002815b041a0fa41e387130606082410c82c50016002408d804b007e013416a81c70dbe038c14384f30f86024a0e3c6ed06e227fc32d80d91cea035c88490d322a23e248b38665038d0d2e33d828686930834a7f43078b020012162c00504120dc40ad820d07d20f1c38982d5058a0ccc1cd82570af6196c1b890df00390bfe28384b085ab12b443e42c5800a4bec56982090cb60dc416286b10c1e151425842c5800a160497d42b98e464512147c3b905fd09d61b7912a83bf19ac26580650139066e0cd90c903be28420cdc9a503fa066a0efc1df03ee3d6a12cc1c928063b5a120c4cb099a44942a090168437237421341e999ea05ac72a41c19eae07747b441bda1e207847b741838e921f0c02a417f80e648ea0bed2812756331204ec2590811025604e8095242d05e609d81e9011d059e15180f882bb04ec10d80f8825f11dc22f411187b204c40be85f117a903d60ab8b3a81a7034c2f9800501ea2e6c2ef87c9051e2fa207ac005144e3a2c874828f1725034e01880f9008600140b0894107c2034c162859681a700140218941011e171c5c295d5003a15eca228be88063023c1f08030818f2e4c30b8b9c8127183c02a408f82222de40498ba30412) (ReplayFast.packedGroup 6 0xa360968be1030a2e9419080e1003a2f741468530864306145ee8321003e14f42c383a5252a26fc2004321825a2f82146c6d717ba14f41d28b63174a2d2400e828d088904b61c8832117ba14dc5d2812d0daa2f7c74590e90a5910a604b858687232c3c190c20917ba151c3f183910daa43a4190808f003a03841228bd50aae12fa111c35d044510065ea89f717bd0e4629d8be085af0e4416b434d802649ca1a5c5a7050656641c480cb06c10b4e880911f03ce3e020a4c7212b56052485290791e8a289484d4259848a196c9e388c1003a121c24891e108021c84099854a8193565cad787a8803f085c2148371085214f41128401003e1ce4385873505a60964064921925ae075402a865306990b4e2148217060e09142f2801c803f10a410b865b044a0c1c29e801f05a60ac436b824506950b4e11287f9070a007c0ed8429042e196c18384010e921a9412282d3069511ce267902088cf132c26a902285a706d41694429842e10a42a0847308ce070caae81190735150629e8275844a1b4436c834d056230c4198827488cf100421481ab0786056c1228217060e14f423982b108ce0e0c01c859888cf08943e795af2646565c23387af07d6007c15e8ab10a8111ce122801d0a7a039c10b82250dae1b4c1a6814706620dbc09985451fd9119e1ab83a306de578a21ec48d087910a60c282178086119c43d83b9058e1c2c383800106d60f9c29e82250f9e09140ec84290f5e0e5c3aa847302a61b6410b446784120c1c06883070412048c1b5830b08ce164a2a6c2452431152e8448fbd211a422c5568fec8a8b149c478893b0eed1506aaa81528a730ac44f840e38c8e038c565450ba3b62fb2284c50b0a11145636a809483a7074c5904347a31e46641c08fae86430c842358515025b2c3c29c808b0eb61b5c09d812d107620fc8d7888526da50945ee804312822cb41a38b7a8a73034c5ef451586422f74587853717490c8626e815b0a72082412280e1011e2f54023853b118a00e428a8321095914ee1f08ba517be2f741d5836323b656d45ea845788ae227a29cc209174a0074aff884f12de54c45ee446b89c611ac0b3853917c20c2c1838245030a2f745ea801d0796287c2078b908a73138c0b3851d21d22f7229bc3d5123e2194296c01d01c22f52294c30b0309138e271808e88d7023c271816708d62f7c5878bdd1d160c1c5ea446b811e138c5ef8529041211aa294cc8912c622a42968a0a8a3b091400e44e389c603e228dc6610d364b24030450995223d3a275c3bd07623ea2256cf9506a64602232c235256e118a1e6d0a30762429a105c15b04150e86275909c86fb417c799837d20c102fe05f8c0884870eec154820d0486000c1f28cd706810e360a38133031a0a2c85443778d620c1c370835b8412165a172c2e506b645541a9915686b70e841c0915c834f2cdc5938b3b034e2cba12dc2b712fe0ad206dc10b165d02960529655279608d2052d655014a14541ad83b123150296b2a917d06ee464a04bc09701c20c1cb1283070a8e0294057c08d025d025e1838547011a029402a894b060e151c04680a501b6038402a801d012e02bca5681330959036e1838547011a029402a80e104b5033eaf5836506be2eb205fcb1901a6301a057c01d01020f32052c0af0882038400e8307011a033c09980a50d62010c9b480011e8e188c05f9414814b02bc070801d019e04cc2a38307011a0e340528f4301b611660218748814b033c2a38307011a038431184651af635dc052837f1ae50e36070801d019e04cc2a38307011a0e34311845908ca35cc6bd837f1aed1196067844101c202bc00e8307011a119406d8fa888cb010c8719369017f1b6405f805b158a35a410e8d54871b3d047a1837f27da3cfa067c0af0a8e03842a1808b003a1514104830701022bfc59c8b370b9217b4099810716461dbc0a38b2525221e4c513884b167648241b580cf0a360e041d0909e815f151c05785450a8606146d4892b071a0dc41e1838a871b02bc2a281851b5224ac2a183070a4908d611a85090a3a0e047d44235a326461c1d08fa0815f08d407085450a860c1c926838d06e20dbc1c5890307320f0c00e8465019a023404780af002e3ea47d089270a3b0dfc28440af815e3c82232c0811672023c02d874115fd0e36183808d07190b967c18f8106fe3e1211ac0e10a8a150c183808d0c9a1abca088679046a4934a0a82e5071b119428e42e586de0e2c31188be846b0c1c32686af0ce6504433c80e10a8a150c1c6823506e20dbc172838b236654641cc88bf056259cc14342e5ac6a210211ac3070a860e342a2808d05ca149425e823520ea549c1984525811a0bf428e42e5860e0234172438d860e1ac404686d9071a0b96172851d8cb612f21c6c3070d621b6449580010a86151429b838b071a11042464515a2fa45dc1bf91808987145426140c3872a030c28344d186e2196c268437786ee461a28dcd632821145628a835b077a3dc228acf6f070244b221dc64d2c4a490c00480e1087509763da825c89e313c438a4509a3160d4c7cd450786e224f41b7425d8e9a097227ed31f0a4903ee2d685ab01f513c60ed812b291503ee29c80fa89d742641ad90a285470a8c25f44e180fa51341a9855289a7196c1b884b089732d745b78b6507a627da256cf411e7a))) (q (ReplayFast.packedGroup 6 0xf61af83650ad500160e3803d003a00149e3808d008206c404b84410a42018c96b806b00861b6436894a7135501ae0d8806325ae399400f8139030a056c36a959d0e3e187439c86d9294e30c42a28a2e80c7092c36c880c807b4c340e380050362025c9e38521088200f403180f9000204e40d082b90c3e03a4ace8437062a0452031c03d000a071c9868441012e06c4370801d01f201ac15c806304120622035c61f01d2126408d811480c70ae41498174807b00140e3808d261a124422093c71182399404b81b100320ad41598405041208e476d80d5003a00f436f83f70932018c72e820701f2052c02d814f11cd00f61598239007a139a02dc5270f1e28aa020c6a50d4e05ba013cfff03ba245c80584cf221d0016046824523c200149e388c1008202340d884a7093612440ac8043055205f403593d904d63f3c9c09389004e0b1c06a81912cb2016c43f835903f241647ec908d229a02440b288ad26c5016e1638019094e0074103814f01f2016c0d1821303f21a4c11b92cf1709084e19793631162236c20e84cd099e46220a7c21303f23fa40a78ff2842740a480f8fed12264082103c1c903f23ef47eb85551fb907267f38fbf0aaa3f820bec159000a0aa4046849b008256840314159800a023424d93c71182010400c817d007a4e049ec81590a7a115439c868712f654dc3d6417d800a023404b8041030a05f415b825908aa1ce436a8df707864f644bd82ba82fb001499d808d0936010409c823b133e49ea0acc3dd056d0106002840506de00140ac81cd0081056648e8455056d0106002861d016a010411c94a6816b081c1b8404186de189c30e843706e20af41f4808d048a007404b833f00fa24d49ea88110f1219ec0c2825b0daa0f0c096877f071603fc019c159106623bc2f480970266094c8e98bec800b00cc0468005011a02d427f8041027a0f94106928107763c749c08906827b068407c4041811a00640d8930d048a4f1c05a88c109fe025c02091372276406484184cd06422504a4d820901a2414a020d30d0362010415c80f880834c3405a83e500820efc04586e1080e282418c89aa808306c405a83e5261a023404b8245041204f41b58551069219544a080d503f201049e9858e827b05f48fc4105803a04cc09e40b5a61a02d408280671f9e26aa0aed0f3099643e2082d30d016a04141b783e90081041605a8281011a06c498682450392568432a8fcf07fa154403483310f5a041205ac097027201ac05a821306e2196c12a822107120a0c4c483190da21b7c36d815d12e6449a110c13900d6088212ac385044349ec0c24213a7b2081e6fb8184816b4f6400580b48363087c046415f895215447e64005800a46da022cf450656426a010c28107d209fc1cb821323be204200cc02108f20084022815f0362006410f82c5255a16bc1038685043e121c221822106de0dc48e68444840f00840af81b10032087c48e854d090e110c1108254836319dc06c415f8042121401080192b92121c00b40459426057c10382e90562008413c81b10032025c1229219267a39d4025836f06e2087c00f8479048a0fa415e86d506721b44254921908aa1a042278811008a54649d08286867348643bf952d0b064874034833c85d3008413c801f040e06c40af801903ee1b5404b82452432007477e813b05c30a5c14ccbb101e32e9c5d68baf0ec61e3c07842798042087c00c815f0362081c24382b7048a48642224255856e1112103ca13004206c41038019043e091490c8e75044310142224207843e007c22c80430cfa13fc4f841b1890a00820d0c299027505be22a86aa82d357c40b4816f0715057e010848514260064010821f048a486411e86d90889012e12a804a8033006423c8020803300841a7815f04f21874225844f03860b142518aa10d0a1a0433e821f0672000c0d0843f0272121c00c8a092a8e0b8417482a10362022c12592d083630c1c053833f043e0dbc072812d0daa1d2414482b1003a143440885e9040e04a409d81b110d621b447788a10ab20fec2878ba683634eb41108b09076e2eba072c309098100660e182c5094616a405382390db200641b8836f036228ec1919409004900661b581d7003a03941c98a2b01f2149c145878f003109e6010821f0672195413c434f843e19dc23d864f04f20ce625081c30871057e0108487048a48643ec4021804213ec0af931f21ca1f620afc15f080a12fa125c54708b1057e27d802108fa4c7c872815f1296595419c83310a8e12c20afc42904ae13ec001836f06e2092c2ba815f030a37dc4cc424b89f6008423e837105da0bbc1b790e501c24c7c4a584d501ce14b41c98527069e02047c88f631f4a3cd47ba824b0a562d92296c239056113ee010931f011a005a062c25700ee15d406283de89ab0fa428344bf811a008498f8936804319dc357864f2572412498f802088fb4d8425f847d263e005a25fc09728c9111607c84f51dfa286c39484fa83eb07d40fbd60d219207dc0fc8f7483eb07d47a690c90402433a0fac4451f0a07d47b6444583e6501a1d2c571028d0e4614f9350860b194418242b9a27a0ae48a0437b8c424d621a1c6750d560d0c1638582851b25cc471421782aa0dec41c412d825a2f8404b828d0a8e085c163836b0b0e24844a580af8ca602ba190c1331a19) (q (ReplayFast.packedGroup 6 0x3c013824506920dac0168043000a006425382b304d209ac0a3801d026600448548ff5008a4282020c00f004e09141a4836b005a010c002800300320104154892b274a39d2020c2b301d21b34343864a805b003c013842d048a000c04b8005005a007c00e84590daa1b64a76877f1256144c14685fb091100b600280031ace009c007801914a600b404b934f08820824aee848c805b00140018233001e025c0138245005a10b449590750dc200743bf876f06920dac020805b0a26047a02dc0e907190106122834906d600741a08159071900b60028003126d003e0168185001e36a4495400f800a000c007802700be08ca016c027001e00b402f842d154200140018232801f009c2168003000a00640968041001e39d4025933d030a142427a836f06e20f0c26681e301ce12a420f82630e91003e001805b0e920104001800e80b7009c216851280831b64495400f800a003c1b783f0804f000c00280190469003e02186d909b61152003c33106de0b92001c097000a006400180070a8e04b4020806b0086016cadd935f204a19e4339800f0e76133c013811480d7001c02080970a2a151c001805b2b764d0405a852480b7001c0208019000a00862a3812e800f1ac410f82f7000e000c00280f900fe017c10f80050032129c39d80210312052a003c6b1048a087c17b8003000a129c02d87cb06920dac003806b00ff0b3c06c406b8e760634035898b038101ae86490fd1ef608fc899405b86ee025c379808b000e0824091809701f225cc06881a120a9001e3588245000a001c1a4867506861f2c3d482a9058e101424a4007800e025c379808b01b20ddc260400786d63f343588245043e001400c84a70f9600740c681470266426c8548f4501fa4282001c0050c9e01ac35886ab048a000c11c805f037236fc260808b0c46282440b40038c9e01ac35586750d624ac418b82f700fe08c43708245014e000c02d800700420622003c01d012e08241b581d7071a03e429a829301a22d645b7800716c901fe0358317027a016a035c097000a00642a3804128ca04ba032c9412625016e07c8065014e1c840af805b000a0064253806b1dae1ac410f89a300fe046c0f590f301e643e202dc655000a006402d81b7125628240ae80e501b1016e32a8097000a08c40b284f30d624e0c122816f0242075c00e80e70516406c02d914282431954550836f06e2048451d416f858e0de20b2c91d0cba08c40028019094e057496d913706d2519483a913b147603cc029913f072619ec13d80e906d60de20afc0050d1224da032c097000a0194a32848f126d019600c80051ee2057403285470082130a0aec055043e06ca032cf5b00ca129c35884f3043e3ddc0798f7282971c8426e805509e61ac48648115037a4d8c45692af01b219740a58f7103be3d6a0a5c1e121e60574523412186463aba010c02d06de001402f821f0032015432484f301b24e0c0104115844e432202fc02d06de0dc415e821f000a0ad415b83e9024229149eb805f0b5e08f421c405f856a0fa415e93d705ee012a016c00500be045415a82b7024200b4216815f1aa6052a0afc2b507d20adc355867524ae053e0378184829739d4025827720e900b602f8115056a0adc090800500320c1c10f805501d6254c13b802d0cb61b842c74121839a247208ac05f043e001400c8115029604840e681cb0002036409a414b843e001400c806b0cfe072c00084f3026b015434f81f482430fa476b819b0fba09fc327867507390456002821f0242268c0ac814b0032129c08a811b029e07ac0ae411b85a6016408d411583fa0b4c09a81148243056402f8019060e087c253815f196a09cc00a800900a2048432d81890237447c08d912082430af499695bd078604820afc1590296001400c821f094e06240bd805901f20814101825f01e644fa0acc00500d6187c289414b80be001400c8307043e04e40a5865b029e0564122815f00d619fc9a8814b0cb6087c09c800500320c1c02f814f02b209140af806b0cfe05941ab923082cb052c32d821f0272001400c830700be053c0ac824502be01ac33f96590e2213cc325415f857a0ad415b826b04de09941e08335066619ec3f2871d041637920acc5330cb6056415a82b702be18cc6ba84cb1b01057e6bc8d7704ed05660ac815f1346097c7b983170c85057e26587271ee105667bb81f103fe07947a98fa3062e3d920a7c35f06ca345a0a5c0051f1501ae76b94870335017e03582b5056e017c002824504de09ac11c8e751f9a50d46b183a280bf01ac15b8331043e001400c805f1f0245548ac80f90e46455c11c891b219a0784880405f866200147c58331043e129c02c814b22be053c2119027013a017c32e866d0a9e1ebc8b5414f866201ac15b82b5000a09a411c841682970164198821f094e03cc8b1413593460abc03f80651eb904567c3820103e6079c8b290d1062e441a035c33100d6045407c829d17162e941838ba7175a03e4122801d0bd204d40cb4115843e001400c84a71eda447c8908059022a046e0799124822b087c8908019223e00147b684a7048a0454247815f223a18ec3278d63005e10340cd9129115a090433692af148d04560fa86351dad01ae198821f000a00640c48f6d223e448403591250c3e545c9588ed680d70164031c4a701e5) (ReplayFast.packedGroup 6 0x25c22082090a8e4f1c24d8edb294e27c431495910a42091c2d9805b00c3027cac2405f8be226e41fd8a2b0a4e115c29380dd097100b61b7802c80bb070c1b086551b7d016e3e6804301160efc1ff8001254a1e1202cc36107360dc40b8405796ca0a545d3405389022c9a028c24500a20fbc10c8185125219441e5815b004e06d43e680e10ae215b446286b90dce12d425d812f27a20d82028c547048a03840138571163a056c46286d50072118a00cc5ed0266042c2e181a506e60064b2387b709dd013e0998424809b12cc27584ac80970bbc18440458cb600ee096803b22aa119c8af403b884611cc8ac403583920cbc01a821d16022bb4071402f89063e6a015c0ad0019009e0468547001f00340078689046a009c0178fa107623e5434482350056161ca32854f0ade3ebc98f9237002e3dac99c825d1f5900be00683f906a645f44a59199005e02c48cb402f86a60fe48be802b28ca439c0fd85870a9e4c7c12e9116805703842294027801e1a2411a800d0c3a009c1fc835322fa25e427040278d1208d434086850cfa18a401b8fa11b0e3eac7b58faf07621c8c7ca802b1f5a18f43da851b004e493400b402b8c3a18a42a1877f0b0e10d40da84b70ad1003e006802b1f423ea40178677001e11dc04b9268805f00ac7d48fa1005e4d7c23b402f80563ea43588fa1025a0c0479884cf0e6a3eaa007cfa10c5219e433986770cea000c7b58fab1f360d1c18884cb0aaa003a015c02b232600bc9a0944c805f04bc4a591992c4a038498f9117248645f4017800d01020544a268061095e206442f9453059249242d290e6805700ac01d812f0d6219dc1de8045060240c426787352305011609686b080770e040069341029a4d84831402b877a12b4015945d09c100ae1de84ad00564efc270402b9e0a08d401b82570ac61232006c00d0a8e428a006c02b2132003401d8045213a0e042498f46808b00ec006802b0876426201dc00d00564264853835306fe3d1c965909c801b00ac0069098805700ec015841b09ba0ef41d090491e8d00ee0228f470056121484e803b09e642aa01dc05900c600ea022c49b005500ee022802b09360234022402b89ba0f340158045090e00ac02290a7213a11ac390812d009a132c2668fc121563fdc025908704e23992015c03b0056013201dc4dd079a091425390a708363f0421c8035259a0c6c02584a3115a22c439190871056236c8558a4b060e10748408193007601440278ff7012202cc378810102c24e74823404f80ce140a01dd433213a13347e18ff68057429c39490870e4642ac39084dd079a08f401584a7048a00ecaf88a4b28663eec840909d1fee19c402e804e8077429c390872321561ca4843823d005612ec26e83cd0272129c35b863f0836389c715877900a61b943f592f921b6000c856907b00764d8c45b880f026e06b482382c923e2089403c405389ba429c390872321561ca4843823d0056129c35b86db12520c14857866114964e848408ff700ba013c84e867d09e21f0a027c4cd0139013602690a725aa3fdc0e28a132139013626e83cd214e3d1c022802f094e4a8ca00840a80971ca418d40459e8e00bc1de841b09ba0914235812d0e42011485380550c7e4864840866503de015c1564045890a1cd484e84cb215500ae28880cc801b003421684790922123c2458a5308820c1c7138e2b087a123c8538479213a198c00684a70916428c2488f4700b2014c7fb80f321560114823802b0096147c00180831042236c2058729210e09c4a27404b8b52123c8538479213a198c00684a70916428c2488f4700b203cc855844103b20c1c1228e272aaa148485786290c5e4a7427890ad0e4218f43da821b081500362488f47008a411c015844103b211e484e8059091e429c331848b21460c1c1228e271c560b3483d81fb0c8206046078ff721561af42d9852f144a093400684310e4208645778520808b0c1c026852f094e11e484e8059091e429c331848b21460c1c12280f300a642ac7fb804d088207647138e2b096e123403c80f72bba0f0c15f955501ce42bc09582fb031901060638b06804b0d941a88c60803329c43d5400fa68a4cbc2244005800a007c00187d10c5207d41b8836f0582003c1938329030a27c43a4800107860bea007cefd000a1b540fb801f0db204ec14b8bb1012e0914078801c800b000c1bd8629000a00640128041009e10bc4959075008a522c0ea800f03120a2c8a24045848a000c16083c10fa218a402286c7026a1fc44d4807500e20cc43d6810509c901161b790dd278a07b42d687588083153402a40258032000c1bd82328033001400182b5056e099c130814f0782029c6bf4005800a0adc00187d106f60ad400c8025085e470a016c33105a90066106933d003239d2012c20d00061f4402a823901d6110c00cc185078e1432007c22512990016001837b126d000e00280190006024c2a38003000a003c0168041004a28dc025892b20ea08ac1b383da804b003c02083e3005a009c216800500060064529804504d207340e5864b0942305c26280a1004a0b0c2018198808b003c020802d0086009c00280030032294c15986cd0c9607449b780e700860acc1f18003000a02f4161872f080a0fc2020c00f005a010c013824506920dac02082a901d20e3400e40418082)))) (q (q (ReplayFast.packedGroup 6 0x22005c01106de0dc415e83c3000e002c1558009000a06ac122921d243e204400b88a68023002400882450025005691d85b28027001c1f49219002659cc055897b0939004e90c800707d214f40c592ff0d020cda008c331000e14f412282fe80170024005800d80ee1134015400b8012001c2a38245030d002600281ab02b6001c122800d001200b4008801306e20f0c93d800b02ee006a005c3c30a8e05ac0d582a10a32002c179852f002a063a00dc01306e20f0c008805d000e0914006815b005a0af495981ab001249ec2a3816b000a4bb400d862d094a032c1c5804900aa1104353929d0375006e2a3816b05e6063c32980158d4e0152009c0070a8e00440b58245005a003400480050026005401d806f00360f2c1c38033028a1c24aef86eb0ca6016a00dc007001a00b400a803b00de007400281ab0036018201dc15b0786510c97e84690626520a009c0070a8e00440b58245005a14f42c1939f066e063c00983c30fe23702009c0070a7a09142a3801102d64e7c494800500de0322008c245001a00242a3801300220dc432d803a802b0b6c0c54011800e0aac016800d000a06ac29e8547078649ec00880150037051400bd2fd267d005615e83c302b604b40038547031609ac031923c80230f0c0ad8583002a18b400889cb0196502c17340158016006c1534013848a00b40068009000a056c003853d0a8e409440191e104c609a4b3992ed031601642c1801306e20b8c9b982eb0a320bc427680c300a9004e75980970249003600383e900590026004824500550026003800905560a241228739000a4df40d58015012e110403a81472ce6004c00e815b000e0a1c4bd8389073e08541b08153094a05ccaaa80fb24ae24a419f800c8013001c122802d03960014009803f0e1212942a3816b0a7a025c00480170315002600280090a5e151c39a8068805b0074003853d005900fe003854702d6004c122801d000a14f40199585007e0dbc19881a8807f072c13f8397042a0cf400bc441002d00ceb398623065a4bf41a540178356056c2c182f8800b00140e38005048a001c00b800504ae06ac0ad8547006e009c0628567091a04ba006c0070a7a04ec0198298800b005c01f86d1000e1b6436a853d003a04cc00686230372151c04b842902c64f54002403f803a001c36c86d50a7a025c01f813b02c6033c170403f8a8e005c2148485025a1cd489e9145099644e2019c3d3095500be003833f25fe0cc200bc441002d00a619884b0802f00a4060800700be4d1c00b93d90e8606ac0ad854709762254167805502da116a00bc0170e7250c401480c1010a06ac9b8809700be1b5436c815b09761b448e192350089005e36c8029006600fc02f812d0a8e013400b873d090a019401781e1122e4442032cfff21cd013636a8033048a019201fc5470976117a019c5470052030402f86d90066491c495804c806710a49b880c1012e001c9a386d50db2151c01988d3027e0dbc292868f0dd900ce04b85470066149499c8095009900ce214800706de0dc44cc8433039d00a6003805f268e1b5436c8161007e0f0c008839b01fe00a419f836f05da072c03581cf0f1200cc122856f11f900ce09680070a7a0074036807d006501b6214801d012e001c29e807b090a005c0b1406b800e0dbc0e58129028250dc00e8097000e14f40d38743002d00a604b80070a7a00a419883e90396256492b82bd02820672014c4a70a8e1c84035902b1fbe458c7c584bd012200a4416840a80d7151c036803b8e7200ea01fc09706e2196c376803e80cf001c19f9537066101162a3816905fa011202fc00704d209b48128743238611048f0854700be0914052800e80bf151c36886c523c21b540d5815b085259cc02f8055096e01940018e750c520be42834065803a025c003853d02c5018e0938ef680bf05fc039847925da131a02dc547011e033c1f9401f8276007c02d80a917261e445f6405b93b22c7200fcb1901522fa2008c1ab0541001e003801f0022016c096841916da00f6874851c8023001c008812d1456137c01e806300be2ec2031c01101ce1b5c158901c80b704b42a3808d00c60f4402d80811f41018e031800300b5018e00380110a8e188431486af0db214e202dc007003f074c09640078022291492d80e70f9e007c2149295000e252c2b481db27ba0d340088274800f0cc41b7801f011a151c003803b054a1c2c9af40118a8e004400f82c706d6252c21480af12410046008805b041203840968063048a08a4035806700ca11ba033c0e70a4e019a032c5c9048a02342a380e10086009c0948571014a041c09795bb1d1601945be406b98162cec5f68c09076e0d942304067811a2cdc5b6800301021c0c9958f2e80c7018c1148067181617fc06f8bec80cf3c44069884f16de25bc70f4063945623c4069891480b708242a380e101ce04b436b86d5048a551404683d10132023c24f805b122a171c28288ae80b73cac8168081064900461048043012e004400e85971282018a008c043077e016c00e8011080e0f8c031c14700c304cc00640118086000436783bf01161b5436b842903b2025c22083ff141200441b68785253a01843894011803a1b3c04580430a8e0e0c4a087730d4a1eb40088133030611e40a4405b80860004367808b0daa1b5c3e6842903b2) (q (ReplayFast.packedGroup 6 0x2ce43e6815b07de2cec005800f04ee00aa007c36307de01bc23f837101dd001e0028003275e03e41f7829d0842227c8d791ab2bfe0074003800f0016005a007c0050a8e09140b3913c8017056c014820d078e01bc20f8245006d001e0038b9f1bba2f82003c00501f2289c24b4003800e0fbc005800f000604ec1d3802d002600bc6e783d3003a0384200402f800a001c07c800f000604ec1d385f1084a04a46e780350039004e1f68012805b001407c8007000604ec14d800f00160fbc016818506c6109c17a83eb0085000e003800f00161b8401687cf07a600bc0018b1b075221946e783c517d5000e10683ed0dc2056c03783c31afe000c59c402f800a0f4c1b180f90f8a0eac4fb893b1416007444f88a3048a03848d7819510260b742008ddd0f82040c5c989731622056c13b402d800a03e41f7836307a600b400e80e1097223ec200402d800a0d8c49d85ed013623c44dc400f800a001c07c800f048a0074aff91af113e00662108b368027109c0c2400f800a2f742f88007001603e4007813b009e109400e92950a7d003e5ee85f1000e002c3708c07075610445cd8097252a161a005c00501f2002c0078c0900662f72007c00707de004c00e80e1002a00640078bed10ca1b84028813a803300142f9800b01f2001c00c813b084a006e09480268033001c1f78013003a03840058015000a001c07c86e100661002009c0070026002c2a7858707de156c00789030171004e002801301f1002e00280f9048a0074005801398120b445ee400b848a00748748007048a0074005813b060e004c12486f4801700141f7801501f20e9ca15889f235e373c3188c08800f001c00580191762006c086801c803f009c094802e803709140028007001600645d880f900662e9200cc00700162c9c00186210c5e10da005c00b06d6082494a879d003a000c00d8aff0032025c597401b80160dac3ce803a8017002c5ee800501f2002c60486f72aca25bc42783e10b42105400e81290069002e00d801d21d2002a00dc00b048a03841048547000a03e4013812905ba006c1eb8b0f17aa0f842f98ebd02161c9c11688bc8037006c8c9400b800a002c122801f18161b6c07086b10059007e1048b1d00163a2c008c0e117d9002e00e8209163a04cc00c8bed0012302c9fd830717120ee415e8367100220d407a400980322fb404589030eb62e24084800a800f002401c803f00822e7c1a8800707b204c41048b1d01c22fb4b238011076e007c3708c0a80830104021c245000d0106003836b0ae6009a01fcc0904122c641858c07173614fc5ee803f0be2177c1838be8807f11041b5878907b249f43778bdd0be213e4426884b102a4824017801d0f3600ee0018b3680732eb40028039003a2e2c3c9835101f253cc50f884b174e204c183846c807309141988b8b174a00145d680f905ba03845d3842b0f82145c4a24033804e04a420a4009800a03e4019853f001100ce01c8129144e00ca01cc007006b09140134033800a03e420a8b90805f00141eb819f09ae1582007c00f181500b62c380270ae2151c232402b800a014a014c005056d00863708412803700143584017800a0ad200ac3e107a62ec2009cc09163a0c3c5f6400f98122ec41b183d312760f1400740118216222a007cc090a16302a006cc2d1911002e1ae829102660dcc10b4009882a2f72003c1470055001600586d9012e003c0028245011a151c0139313074a0022002c0050086003c00383e500161b5404b82090a7a151c00e81470f5a003403e808d23c21ffc04481e9264e0c0c36895a105ae035419f836d059204ec0c68133050a0ecc84280bb261a4adc01a400d800a003c00380970412003409183b91cc2524c009400d801e00341b680050086001c29e87ad001610a427f80111412004e003853d0f5a0014021814700161b5400e8097041253340c68133210a3d140f9907880230b0400580050a8e0a3c3ac85a908bd003600380051cc20ee4006400f800a010c4a0800d812e001400586d506b5002e0028209012e010c00589410246034400686ed0b25003604b8007000a010c005894107ca1f340da808b077e1b3c3c280010ea61d4422081528017002c00380050412025c096800d0e2e001404580070412025c021812d0a8e0db41c1804b05e21c340b5874901da0234aa283d10cf21cec1be80db15fd003602085f12522212441e91b902f1002e006800700160012006c007000a0f941048043019a25dc1068acd0a92047c94692ed04f9002e566854904860db2002c00503090026a92812e800b001c2a3815b03560014004808d001a002c155820d0da62184214801109fa15c4007838f072a019c228850d0d5e12c2008c007000a0024046800d00160aac10688610041003e12b84fd0ac60f7c1ca8014801b0f0c1e5812d000a00241e8808d0a8e025c1b8865b0dda3e0c8b0808101ad002e0028009011a151c005937d06c251740978429011a151c2b8800e801700240468005000e151c04b8429075e002c976800d263e4f74921894b0ae225ec8f5802f06de12c2006c009000a025c1d7812d07a202340ad854709a201546c79371007202541c58470801700240028097075e02342a38361025e0024214808d000a001c2a39237248615c4acb84d31252045c08c8113266600a2004c00b001a) (ReplayFast.packedGroup 5 0x49f4009836b0cf60d049a84013801a08241f38003080a0d9c00980170486006632c83ac802f001400682090616000c04780f90132003c3de8b1b162206fc57f401388820014006927d06d619ec9a8400d800e2ec45d680170026007400c8003011e001c5d7895708ea53ec0068b088033001c5d28013003a2eb400b8baf0006023c2e28007093e1f144348097174d004e001808f000e2eb400b8baf0b8a03845d3842b0fae25744af88e9119a09140094017800e083c5d383c5002e001c5d2800716120014003820f174e240c5ba8003011e03e43de834516860cec5c54017800e083c5d3890316ea109c1f583451715004e0028003011e17140b38500801b001c001808f175e17140068b7500de22ac5ae870f12ad0036003815b001a2e9c001808f175e17143e78519023a004c424884b2372223caac87d706e60dd43ad8a4f1716273c11783988027001ca7994e104ee2d72006c003011e001c5d785c50f9e10ac05b8a1f0fae2dd45c5895704ee46bca708b5c800f001c5ee800d000e3024002800701f24edc4b888a90031003600980170a52003200bc00d000e0f2c2048015800a000c04780f9061a2db2009c00717b9003e0028003011e03e458c87bd02750036002800d01f2000c0478c8912c622a40038018801b301c003c003011e025c009800d000a005c04b800301f2023c3ea800717da003c09d953b17a9003e0028017012e1f540038bed00060d8c07c808f001e021c588400f800a005c04b87d5000e2fb40078b930f9a0d8c07c815b0e362d9413b806e8027001400b8097001e000c07c83ef011e0a2414d813b0002004c3ea87cd000e2e4c02b8bed04ee0f545be806f09b22c42009c00501f20a7400b809706c60fbc0098b2f002a476a00bc09700060d8c047801700260eac4f48c88802f001404b800f000603e404787d5000e2e4c19d840f02760f2c1278b10801b0034009400f828600740708005001e1f5400383cf06c603e400b813b07ea227c8d78110802f001400783c90faa001c001808f01f2289c5f6840916ca0c345ea4013800e2faa007c003011e043c00991a7113e46bc0074013800a004a003c523000d002e2e9872a800f001407c8003011e0d8c00383fb114a24cc22e80070015003e6ee8bde800f00149d78007001e004e07c829d1671003e002800301f2155c21383eb07da004c005829516b6287c28e400b86c60fec44f91af2bfe1472003c007001600748748b3a8017001c005800f1675004e0028003011e03e42a382a2801f001400193af011e289c5ce8557048a059c023854722f9002e00383630016001407c8b3b0e362c82005d3af000e))) (q (ReplayFast.packedGroup 4 0x41048b1d0b8e004c5c48a29107e23a4604800b1816002400e808b0eb642c41228046802700340008c090016302c1048b1d00120074001808f0b8e004c4818bed002e0d9459d401781161dcc1b3875b0f9a005c09480230f4e111c3fe86bb019a168c6cf8534802f042cb23815506e620d480188bc80270004006800b1816022c3ad8c090006023c5cf802507b204c41048b1d0b8e0b7c5c4890317da042c12888bc80170004006809717da08240008c091d162c72000c441000a002c000800d24fa1bbc104830b000603e42358bdf161e0d543498b2c80172f74000c441000a0034104927d06160f9c00180010772002c00a8013001d002e2208005001a00041dc820924fa0c2c1f38003011e03e4186800b16362dbc3de809900270aa414f88c30031002e2208005000603e4271800d24fa1bbc1b587890412004c57f869306ca002a009c441000a003400083b90006023c24f84e324fa1bbc1b5867b061603e41db83b5063a211c04c80a305120e42000c013001a005c002800d06d61e2410487cf170a005400785f105960eec1548211159a000418f8b9a802f110493e86ef06d61e24104830b0006023c070801d0bd2005c16c955912ae23444778307003d005e001808f16362e1c2e3822280270034104830b0b2e005c2208005001a) (q (ReplayFast.packedGroup 3 0xe001820900021f8c00680bf21d200741228209001a002c004801b000a03e400080030fc602fc5138b9d011e171c9b68a8d020e21245b78b87107a46e44618178801b00340078021002a2f72007c00f17b90036005800d007a0002006c0050002000c04780f9004e04a49b68a8d1092212c41e8837115e02640108b6d02ae2c82005c00501f20004001800916360f840478b0f099213a401081a115fd002600280030002023c07c80310b8a002416c84f70dee2c3a004c00501f2000400187e30faa02fc0188a27160e06bc41e91b902f2230c1144001800200340058c0b1812082458e8009003a0044001800d011e) (ReplayFast.packedGroup 0 0x380030002043400e8ba5000a000407c82450065)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40026 : (runProg 6 (evenMask 217) (s40026,get4 s40026 0) p40026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h64 h72 h76 h79 h80 h84 h103 h108 h118 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s40026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z7089,(R u1 Z3 1)⟩,⟨Z1008,(R Z4268 u84 84),Z1008,Z1008⟩,⟨(R u80 Z1640 80),(R (R (R Z4898 u8 8) u72 72) u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6218,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u12 Z161 12),Z3550,(R (R Z7331 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1197,Z4539,Z1197,Z1197⟩,⟨Z1850,(R Z5401 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z6470,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3738,Z7579,(R u12 Z460 12)⟩,⟨Z1359,(R (R Z4753 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2070,(R Z5669 u124 124),Z2070,Z2070⟩,⟨Z2804,Z6666,Z2804,Z2804⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z3991 u8 8) u72 72),(R (R Z7758 u64 64) u128 128),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1477 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2279 108),Z6016,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z2994 u124 124),Z6830,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,Z7119,(R u65 Z31 65)⟩,⟨(R Z1117 u54 54),Z4313,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1730,Z5139,Z1730,Z1730⟩,⟨(R u113 Z2508 113),Z6278,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3615,Z7375,Z244⟩,⟨(R Z1224 u8 8),Z4576,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z1905 109),Z5445,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2653,Z6518,Z2653,Z2653⟩⟩,⟨⟨(R Z507 u76 76),Z3795,Z7635,(R Z507 u76 76)⟩,⟨Z1391,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1391,Z1391⟩,⟨Z2133,(R Z5762 u103 103),Z2133,Z2133⟩,⟨Z2840,(R (R Z6730 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z883,(R (R Z4014 u8 8) u72 72),(R (R Z7850 u64 64) u128 128),Z883⟩,⟨(R u93 Z1498 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6060,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3042,(R (R Z6862 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R (R Z7171 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u118 Z1140 118),Z4382,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1770,(R Z5328 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z6390,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,Z3651,Z7502,Z291⟩,⟨(R u93 Z1287 93),(R Z4624 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u118 Z1966 118),Z5531,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2726 113),Z6562,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z558,Z3856,(R (R Z7677 u64 64) u128 128),Z558⟩,⟨Z1414,(R (R Z4801 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u108 Z2175 108),Z5849,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u118 Z2878 118),Z6771,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z941,(R (R Z4036 u8 8) u72 72),Z941,Z941⟩,⟨(R u93 Z1531 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6106,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6931 u64 64) u128 128),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,Z7257,(R u1 Z102 1)⟩,⟨Z1175,Z4447,Z1175,Z1175⟩,⟨Z1821,(R Z5362 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z6434,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3697,Z7533,(R (R Z347 u72 72) u79 79)⟩,⟨Z1335,Z4672,Z1335,Z1335⟩,⟨Z2032,(R Z5584 u124 124),Z2032,Z2032⟩,⟨(R u118 Z2780 118),(R (R Z6599 u64 64) u128 128),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z671,Z3878,Z7709,Z671⟩,⟨Z1431,(R (R Z4817 u8 8) u72 72),Z1431,Z1431⟩,⟨Z2215,Z5976,Z2215,Z2215⟩,⟨Z2952,Z6810,Z2952,Z2952⟩⟩,⟨⟨Z992,Z4152,Z992,Z992⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2383 45),(R (R Z6166 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3207 u128 128),Z7003,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7096,(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R Z4280 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1659,(R (R (R Z4902 u8 8) u72 72) u124 124),Z1659,Z1659⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6232 u64 64) u128 128),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3570,Z7343,(R (R Z190 u72 72) u84 84)⟩,⟨Z1201,Z4546,Z1201,Z1201⟩,⟨Z1854,(R (R Z5412 u84 84) u124 124),Z1854,Z1854⟩,⟨Z2628,Z6484,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z471 12),Z3758,Z7585,(R u12 Z471 12)⟩,⟨Z1369,(R (R Z4757 u8 8) u72 72),Z1369,Z1369⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5677 u124 124),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2817,Z6690,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z3996 u8 8) u72 72),Z7783,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1486 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R Z6028 u64 64) u128 128),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z2999,Z6836,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z7126,(R u1 Z36 1)⟩,⟨(R Z1121 u54 54),Z4330,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1736,Z5161,Z1736,Z1736⟩,⟨(R u113 Z2512 113),(R (R Z6291 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z264,Z3619,Z7393,Z264⟩,⟨Z1229,Z4587,Z1229,Z1229⟩,⟨Z1925,Z5467,Z1925,Z1925⟩,⟨(R Z2675 u124 124),Z6528,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z512,Z3821,Z7641,Z512⟩,⟨Z1395,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1395,Z1395⟩,⟨Z2153,Z5775,Z2153,Z2153⟩,⟨Z2859,Z6737,Z2859,Z2859⟩⟩,⟨⟨Z904,(R (R (R Z4019 u8 8) u72 72) u103 103),Z904,Z904⟩,⟨(R u29 Z1503 29),(R (R Z4853 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z6070,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3046 u124 124),(R (R Z6873 u64 64) u128 128),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z7204,(R u65 Z68 65)⟩,⟨Z1151,(R Z4390 u103 103),Z1151,Z1151⟩,⟨Z1791,(R Z5334 u84 84),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6402,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z295 u72 72),Z3671,(R (R Z7511 u64 64) u128 128),(R Z295 u72 72)⟩,⟨Z1307,(R (R Z4640 u103 103) u124 124),Z1307,Z1307⟩,⟨Z1978,Z5544,Z1978,Z1978⟩,⟨(R u118 Z2768 118),(R (R Z6568 u64 64) u128 128),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R Z562 u76 76),Z3860,(R (R Z7687 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u12 Z1419 12),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2180,Z5883,Z2180,Z2180⟩,⟨(R Z2891 u128 128),Z6793,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z962,(R (R (R Z4040 u8 8) u72 72) u124 124),Z962,Z962⟩,⟨(R u93 Z1535 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z6122,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6950,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R (R Z7282 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1180,(R Z4460 u124 124),Z1180,Z1180⟩,⟨Z1828,(R Z5373 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z6442,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3710,Z7555,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1344,Z4688,Z1344,Z1344⟩,⟨Z2038,(R Z5595 u124 124),Z2038,Z2038⟩,⟨(R u118 Z2784 118),Z6614,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u80 Z708 80),Z3882,(R (R Z7722 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4821 u8 8) u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u108 Z2220 108),Z5984,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2962,Z6816,Z2962,Z2962⟩⟩,⟨⟨Z996,Z4164,Z996,Z996⟩,⟨(R u93 Z1590 93),(R (R (R Z4886 u8 8) u72 72) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),Z6182,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3233 u64 64),Z7047,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,Z7103,(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),(R Z4296 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5079 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z6246,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3578,Z7350,(R u1 Z195 1)⟩,⟨Z1206,Z4553,Z1206,Z1206⟩,⟨(R u108 Z1859 108),Z5418,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2645,(R (R Z6492 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z478,Z3762,(R (R Z7604 u64 64) u128 128),Z478⟩,⟨Z1380,(R (R Z4761 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u45 Z2090 45),(R Z5705 u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2828,(R (R Z6698 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4002 u8 8) u72 72),Z7806,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6036,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3006,Z6842,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3388,(R (R Z7136 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u118 Z1128 118),Z4347,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1754,(R Z5316 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z6356,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3635,Z7489,(R Z268 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4596,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1945 u54 54),Z5479,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6536,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3828,Z7646,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1406,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1406,Z1406⟩,⟨(R Z2159 u44 44),(R Z5792 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2865 u64 64),(R (R Z6747 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z926,(R (R Z4025 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1507 29),(R (R Z4858 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6088,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3050 u124 124),Z6890,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3467,(R (R Z7214 u64 64) u128 128),Z88⟩,⟨Z1158,(R Z4411 u124 124),Z1158,Z1158⟩,⟨Z1811,(R Z5343 u84 84),Z1811,Z1811⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6410,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z299 u72 72),Z3680,Z7518,(R Z299 u72 72)⟩,⟨Z1321,Z4652,Z1321,Z1321⟩,⟨Z1990,Z5549,Z1990,Z1990⟩,⟨(R u118 Z2772 118),Z6580,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u12 Z573 12),Z3864,Z7694,(R u12 Z573 12)⟩,⟨(R u12 Z1423 12),(R (R Z4809 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2205,(R (R Z5951 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u113 Z2927 113),Z6800,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z982,(R (R Z4045 u8 8) u72 72),Z982,Z982⟩,⟨(R u29 Z1555 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6136,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,Z7310,(R u65 Z126 65)⟩,⟨Z1184,Z4491,Z1184,Z1184⟩,⟨Z1837,(R Z5378 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6450,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3718,Z7568,(R u1 Z421 1)⟩,⟨Z1349,(R Z4712 u124 124),Z1349,Z1349⟩,⟨Z2047,(R Z5614 u124 124),Z2047,Z2047⟩,⟨Z2789,Z6622,Z2789,Z2789⟩⟩,⟨⟨(R u80 Z712 80),Z3886,(R (R Z7732 u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z4825 u8 8) u72 72),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u108 Z2224 108),Z5992,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2978,Z6820,Z2978,Z2978⟩⟩,⟨⟨Z1000,(R Z4179 u124 124),Z1000,Z1000⟩,⟨Z1617,(R (R Z4890 u8 8) u72 72),Z1617,Z1617⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6190,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3254,Z7060,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,Z7112,(R u65 Z27 65)⟩,⟨Z1095,(R Z4306 u84 84),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5107 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2498 49),Z6258,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,(R (R Z7361 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1214,(R Z4560 u103 103),Z1214,Z1214⟩,⟨Z1863,(R Z5428 u124 124),Z1863,Z1863⟩,⟨Z2649,Z6500,Z2649,Z2649⟩⟩,⟨⟨Z502,Z3773,(R (R Z7622 u64 64) u128 128),Z502⟩,⟨Z1385,(R (R (R Z4765 u8 8) u72 72) u124 124),Z1385,Z1385⟩,⟨(R u109 Z2116 109),(R Z5747 u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),(R (R Z6706 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4008 u8 8) u72 72),(R (R Z7817 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1494 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),Z6052,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3023,Z6850,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,Z7150,(R u1 Z44 1)⟩,⟨(R u118 Z1134 118),Z4368,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1761,(R Z5320 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6366,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3642,Z7498,Z281⟩,⟨Z1254,(R Z4612 u124 124),Z1254,Z1254⟩,⟨Z1957,Z5525,Z1957,Z1957⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6554,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u15 Z525 15),Z3843,(R (R Z7659 u64 64) u128 128),(R u15 Z525 15)⟩,⟨Z1410,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1410,Z1410⟩,⟨(R u108 Z2165 108),(R Z5814 u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u118 Z2870 118),Z6766,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4032 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1527 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6096,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3061,(R (R Z6916 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7240,(R u1 Z92 1)⟩,⟨Z1169,Z4432,Z1169,Z1169⟩,⟨Z1815,(R Z5353 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z316,Z3690,Z7525,Z316⟩,⟨Z1328,(R Z4664 u124 124),Z1328,Z1328⟩,⟨Z1999,(R Z5562 u103 103),Z1999,Z1999⟩,⟨(R u118 Z2776 118),Z6592,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3874,Z7701,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u12 Z1427 12),(R (R Z4813 u8 8) u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2211 u44 44),Z5960,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2942,(R (R Z6805 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z986 u84 84),Z4131,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2363 109),Z6154,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3180 u54 54) u64 64),Z6984,(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,Z7318,(R u65 Z130 65)⟩,⟨Z1193,Z4516,Z1193,Z1193⟩,⟨(R u108 Z1846 108),(R (R Z5390 u84 84) u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2605 113),Z6458,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3724,Z7574,(R u65 Z446 65)⟩,⟨Z1355,Z4730,Z1355,Z1355⟩,⟨(R Z2055 u8 8),(R Z5622 u124 124),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2796,Z6658,Z2796,Z2796⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R (R Z3985 u8 8) u72 72) u84 84),Z7742,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z4829 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2241,Z6000,Z2241,Z2241⟩,⟨Z2990,Z6826,Z2990,Z2990⟩⟩,⟨⟨Z1004,(R Z4257 u84 84),Z1004,Z1004⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z4894 u8 8) u72 72),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),Z6200,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3261 u128 128),Z7082,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,Z7091,(R u1 Z4 1)⟩,⟨Z1009,(R Z4270 u84 84),Z1009,Z1009⟩,⟨(R u80 Z1646 80),(R (R Z4899 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6222,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z164 u8 8),Z3564,Z7337,(R Z164 u8 8)⟩,⟨Z1198,(R Z4542 u124 124),Z1198,Z1198⟩,⟨Z1851,(R (R Z5405 u84 84) u124 124),Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z6472,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3739,Z7580,(R u12 Z462 12)⟩,⟨Z1360,(R (R Z4754 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2073,(R Z5672 u103 103),Z2073,Z2073⟩,⟨Z2807,Z6668,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z3992 u8 8) u72 72),(R (R Z7765 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4834 u8 8) u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6020,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R Z2995 u124 124),Z6831,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7120,(R u65 Z32 65)⟩,⟨(R Z1118 u54 54),Z4314,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1733,Z5148,Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z6280,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3616,(R (R Z7376 u64 64) u128 128),Z247⟩,⟨(R Z1225 u8 8),(R Z4580 u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 Z1906 109),(R Z5451 u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2654,Z6520,Z2654,Z2654⟩⟩,⟨⟨(R Z508 u76 76),Z3799,Z7637,(R Z508 u76 76)⟩,⟨Z1392,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1392,Z1392⟩,⟨Z2136,(R Z5764 u103 103),Z2136,Z2136⟩,⟨Z2846,Z6734,Z2846,Z2846⟩⟩,⟨⟨Z894,(R (R Z4015 u8 8) u72 72),(R (R Z7851 u64 64) u128 128),Z894⟩,⟨(R u93 Z1499 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z6062,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,Z6870,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,Z7174,(R u65 Z65 65)⟩,⟨Z1142,Z4383,Z1142,Z1142⟩,⟨Z1787,(R Z5330 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2530 49),Z6394,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3652,Z7506,Z292⟩,⟨(R u93 Z1292 93),(R Z4627 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u118 Z1967 118),(R Z5539 u124 124),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2762 118),Z6564,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3857,Z7683,(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1416 12),(R (R Z4802 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2176 108),(R Z5851 u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u118 Z2879 118),Z6773,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z957,(R (R (R Z4037 u8 8) u72 72) u124 124),Z957,Z957⟩,⟨(R u93 Z1532 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6108,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,Z6947,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R (R Z7264 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1177,Z4448,Z1177,Z1177⟩,⟨Z1822,(R Z5366 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6436,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3703,Z7535,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1336,(R Z4683 u124 124),Z1336,Z1336⟩,⟨Z2033,(R Z5585 u124 124),Z2033,Z2033⟩,⟨(R u118 Z2781 118),(R (R Z6600 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3879,(R (R Z7711 u64 64) u128 128),(R (R Z693 u13 13) u16 16)⟩,⟨(R u12 Z1432 12),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u108 Z2217 108),Z5978,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2958,Z6812,Z2958,Z2958⟩⟩,⟨⟨Z993,Z4156,Z993,Z993⟩,⟨(R u93 Z1580 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3211,Z7010,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z7098,(R u65 Z20 65)⟩,⟨Z1065,(R (R Z4284 u84 84) u103 103),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4903 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6238,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3572,Z7344,(R (R Z191 u76 76) u84 84)⟩,⟨Z1202,Z4547,Z1202,Z1202⟩,⟨(R u108 Z1855 108),(R (R Z5415 u84 84) u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2640,Z6486,Z2640,Z2640⟩⟩,⟨⟨(R u12 Z472 12),Z3759,(R (R Z7587 u64 64) u128 128),(R u12 Z472 12)⟩,⟨Z1370,(R (R Z4758 u8 8) u72 72),Z1370,Z1370⟩,⟨(R (R Z2081 u72 72) u103 103),Z5678,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2818,Z6692,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z3998 u8 8) u72 72),(R (R Z7786 u64 64) u128 128),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1487 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6030,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3000,(R (R Z6838 u64 64) u128 128),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R (R Z7127 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1122,Z4332,Z1122,Z1122⟩,⟨Z1749,(R Z5162 u124 124),Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z265,Z3620,(R (R Z7394 u64 64) u128 128),Z265⟩,⟨Z1231,Z4588,Z1231,Z1231⟩,⟨Z1931,(R Z5473 u103 103),Z1931,Z1931⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6530 u64 64) u128 128),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3823,(R (R Z7642 u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1396,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1396,Z1396⟩,⟨Z2156,Z5777,Z2156,Z2156⟩,⟨(R (R Z2861 u54 54) u64 64),Z6740,(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨Z906,(R (R (R Z4020 u8 8) u72 72) u103 103),Z906,Z906⟩,⟨(R u29 Z1504 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z6078,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3047 u124 124),(R (R Z6880 u64 64) u128 128),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z7205,(R u65 Z69 65)⟩,⟨Z1154,(R Z4392 u103 103),Z1154,Z1154⟩,⟨Z1799,(R Z5339 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z6404,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3672,Z7512,(R Z296 u72 72)⟩,⟨Z1309,(R Z4644 u103 103),Z1309,Z1309⟩,⟨Z1983,Z5545,Z1983,Z1983⟩,⟨(R u118 Z2769 118),Z6570,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3861,Z7688,(R (R Z563 u76 76) u79 79)⟩,⟨Z1420,(R (R Z4806 u8 8) u72 72),Z1420,Z1420⟩,⟨Z2182,Z5899,Z2182,Z2182⟩,⟨Z2893,Z6794,Z2893,Z2893⟩⟩,⟨⟨Z979,(R (R Z4042 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1536 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z6126,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6951,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R (R Z7291 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1181,Z4463,Z1181,Z1181⟩,⟨Z1830,(R (R Z5374 u84 84) u103 103),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3713,(R (R Z7556 u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨Z1345,Z4691,Z1345,Z1345⟩,⟨Z2041,(R Z5605 u124 124),Z2041,Z2041⟩,⟨(R u118 Z2785 118),Z6616,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u80 Z709 80),Z3883,Z7728,(R u80 Z709 80)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4822 u8 8) u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2221 108),Z5986,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2965,(R (R Z6817 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z997,Z4167,Z997,Z997⟩,⟨(R u93 Z1592 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6184,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),Z7055,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,Z7105,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),(R Z4300 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5089,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z6250,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3589,Z7351,(R u1 Z206 1)⟩,⟨Z1208,Z4556,Z1208,Z1208⟩,⟨Z1860,Z5419,Z1860,Z1860⟩,⟨Z2646,Z6494,Z2646,Z2646⟩⟩,⟨⟨Z491,Z3763,Z7606,Z491⟩,⟨Z1381,(R (R Z4762 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2107,Z5719,Z2107,Z2107⟩,⟨Z2831,(R (R Z6700 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4004 u8 8) u72 72),(R (R Z7807 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z6038,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3009,Z6846,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,Z7137,(R u1 Z41 1)⟩,⟨(R u118 Z1131 118),Z4348,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1755,(R Z5317 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6358,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3637,Z7490,(R Z269 u8 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4604,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z1948 u54 54),Z5492,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6538,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3829,Z7650,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1407,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1407,Z1407⟩,⟨(R Z2160 u44 44),(R Z5795 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2866 u54 54) u64 64),Z6756,(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨Z927,(R (R Z4027 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1508 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6090,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,Z6903,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z7232,(R u1 Z89 1)⟩,⟨Z1160,Z4418,Z1160,Z1160⟩,⟨(R Z1812 u103 103),(R Z5345 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6412,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z300,Z3684,Z7519,Z300⟩,⟨Z1322,Z4656,Z1322,Z1322⟩,⟨Z1995,Z5550,Z1995,Z1995⟩,⟨(R u118 Z2773 118),Z6586,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u12 Z579 12),Z3866,(R (R Z7696 u64 64) u128 128),(R u12 Z579 12)⟩,⟨Z1424,(R (R (R Z4810 u8 8) u72 72) u124 124),Z1424,Z1424⟩,⟨Z2206,Z5954,Z2206,Z2206⟩,⟨(R u113 Z2928 113),Z6802,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4046 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z4875 u8 8) u72 72),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2360 109),Z6138,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6963,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,Z7311,(R u65 Z127 65)⟩,⟨Z1186,Z4507,Z1186,Z1186⟩,⟨(R Z1839 u44 44),(R (R Z5379 u84 84) u124 124),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2602 113),Z6452,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,Z7569,(R u65 Z434 65)⟩,⟨Z1352,Z4716,Z1352,Z1352⟩,⟨Z2051,Z5615,Z2051,Z2051⟩,⟨Z2790,Z6624,Z2790,Z2790⟩⟩,⟨⟨Z722,(R (R Z3978 u8 8) u72 72),Z7733,Z722⟩,⟨(R u29 Z1468 29),(R (R Z4826 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2225 108),Z5994,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2979,Z6821,Z2979,Z2979⟩⟩,⟨⟨Z1001,Z4183,Z1001,Z1001⟩,⟨(R Z1627 u16 16),(R (R (R Z4891 u8 8) u72 72) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6192,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3258 u128 128),Z7062,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3341,Z7114,(R u65 Z28 65)⟩,⟨Z1101,(R Z4308 u84 84),Z1101,Z1101⟩,⟨Z1712,Z5117,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6260,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,Z7368,(R u65 Z232 65)⟩,⟨Z1216,Z4563,Z1216,Z1216⟩,⟨(R u108 Z1864 108),Z5430,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2650,Z6502,Z2650,Z2650⟩⟩,⟨⟨Z503,Z3774,(R (R Z7629 u64 64) u128 128),Z503⟩,⟨Z1388,(R (R Z4766 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u109 Z2121 109),(R Z5751 u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2837 u103 103),(R (R Z6708 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4009 u8 8) u72 72),Z7838,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1495 93),(R (R (R Z4846 u8 8) u72 72) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6054,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,(R (R Z6855 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R (R Z7151 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u118 Z1136 118),Z4374,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1762,(R Z5323 u84 84),Z1762,Z1762⟩,⟨Z2522,Z6368,Z2522,Z2522⟩⟩,⟨⟨Z282,Z3644,Z7499,Z282⟩,⟨(R u29 Z1255 29),Z4616,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u118 Z1960 118),Z5526,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6556,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u15 Z530 15),Z3847,Z7661,(R u15 Z530 15)⟩,⟨Z1411,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1411,Z1411⟩,⟨(R u108 Z2166 108),(R Z5819 u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2872,Z6768,Z2872,Z2872⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4033 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1528 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3067,Z6918,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,Z7245,(R u1 Z99 1)⟩,⟨Z1171,Z4434,Z1171,Z1171⟩,⟨(R Z1817 u103 103),(R (R Z5355 u84 84) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6420,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3691,Z7527,(R u15 Z318 15)⟩,⟨Z1329,Z4667,Z1329,Z1329⟩,⟨Z2001,(R Z5569 u124 124),Z2001,Z2001⟩,⟨(R u118 Z2777 118),Z6594,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3875,(R (R Z7704 u64 64) u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1428,(R (R Z4814 u8 8) u72 72),Z1428,Z1428⟩,⟨(R Z2212 u44 44),Z5964,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2946,Z6806,Z2946,Z2946⟩⟩,⟨⟨Z988,Z4132,Z988,Z988⟩,⟨(R u29 Z1566 29),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6156,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3181 u64 64),Z6986,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3545,(R (R Z7319 u64 64) u128 128),Z139⟩,⟨Z1194,(R Z4523 u103 103),Z1194,Z1194⟩,⟨Z1847,(R (R (R Z5394 u84 84) u103 103) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6460,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,Z7575,(R u65 Z447 65)⟩,⟨Z1356,Z4731,Z1356,Z1356⟩,⟨(R Z2056 u8 8),Z5623,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2797,Z6660,Z2797,Z2797⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R (R Z3986 u8 8) u72 72) u84 84),Z7746,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1473 29),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2269 108),Z6006,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2991,Z6827,Z2991,Z2991⟩⟩,⟨⟨Z1005,(R Z4258 u84 84),Z1005,Z1005⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z4895 u8 8) u72 72) u124 124),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6202,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3263,Z7083,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3321,(R (R Z7094 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1011,(R Z4274 u84 84),Z1011,Z1011⟩,⟨(R u80 Z1649 80),(R (R Z4900 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6226,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3566,Z7341,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1199,(R Z4543 u124 124),Z1199,Z1199⟩,⟨(R u108 Z1852 108),(R Z5407 u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2617 113),Z6478,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z465,Z3741,Z7582,Z465⟩,⟨Z1362,(R (R Z4755 u8 8) u72 72),Z1362,Z1362⟩,⟨(R (R Z2078 u72 72) u103 103),Z5673,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2810,(R (R Z6670 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z3993 u8 8) u72 72),Z7770,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1484 93),(R (R (R Z4835 u8 8) u72 72) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6024,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R Z2996 u124 124),Z6833,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z7122,(R u65 Z34 65)⟩,⟨(R Z1119 u54 54),Z4315,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1734,Z5150,Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z6286,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z255,Z3617,Z7386,Z255⟩,⟨(R Z1226 u8 8),Z4583,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z1920 u103 103),Z5464,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2660,Z6524,Z2660,Z2660⟩⟩,⟨⟨(R Z509 u76 76),Z3800,Z7639,(R Z509 u76 76)⟩,⟨Z1393,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1393,Z1393⟩,⟨Z2144,(R Z5767 u103 103),Z2144,Z2144⟩,⟨Z2847,Z6735,Z2847,Z2847⟩⟩,⟨⟨Z900,(R (R Z4016 u8 8) u72 72),(R (R Z7852 u64 64) u128 128),Z900⟩,⟨(R u29 Z1501 29),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z6066,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z6871,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z7180,(R u65 Z66 65)⟩,⟨Z1148,Z4386,Z1148,Z1148⟩,⟨Z1788,(R Z5331 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2531 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z3656,Z7508,Z293⟩,⟨(R u93 Z1293 93),(R Z4628 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u118 Z1969 118),Z5542,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2763 118),(R (R Z6566 u64 64) u128 128),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3858,(R (R Z7684 u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨Z1417,(R (R Z4803 u8 8) u72 72),Z1417,Z1417⟩,⟨(R u108 Z2177 108),Z5852,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u118 Z2882 118),Z6777,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z959,(R (R (R Z4038 u8 8) u72 72) u124 124),Z959,Z959⟩,⟨(R u93 Z1533 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z6114,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6948,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z7266,(R u1 Z104 1)⟩,⟨Z1178,(R Z4458 u124 124),Z1178,Z1178⟩,⟨Z1824,(R (R Z5370 u84 84) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6438,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3707,(R (R Z7538 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1337,(R Z4684 u124 124),Z1337,Z1337⟩,⟨Z2035,Z5587,Z2035,Z2035⟩,⟨(R u118 Z2782 118),Z6606,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3880,Z7719,(R (R Z694 u13 13) u16 16)⟩,⟨(R u12 Z1433 12),(R (R Z4819 u8 8) u72 72),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u108 Z2218 108),Z5980,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2959,Z6814,Z2959,Z2959⟩⟩,⟨⟨Z994,(R Z4160 u103 103),Z994,Z994⟩,⟨(R u93 Z1581 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),Z6170,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3228,(R (R Z7015 u64 64) u128 128),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z7099,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R Z4287 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5074 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6242,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3574,Z7345,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1203,Z4548,Z1203,Z1203⟩,⟨Z1856,(R (R Z5416 u84 84) u124 124),Z1856,Z1856⟩,⟨Z2642,Z6488,Z2642,Z2642⟩⟩,⟨⟨(R u12 Z473 12),Z3760,Z7599,(R u12 Z473 12)⟩,⟨Z1374,(R (R Z4759 u8 8) u72 72),Z1374,Z1374⟩,⟨(R Z2082 u72 72),(R Z5681 u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2820,Z6694,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4000 u8 8) u72 72),(R (R Z7795 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1488 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z6032,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3004,Z6839,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,Z7129,(R u1 Z38 1)⟩,⟨(R u118 Z1125 118),(R Z4340 u103 103),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1750,(R Z5313 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z266,Z3632,(R (R Z7396 u64 64) u128 128),Z266⟩,⟨Z1236,(R Z4592 u103 103),Z1236,Z1236⟩,⟨Z1935,Z5475,Z1935,Z1935⟩,⟨(R Z2677 u84 84),(R (R Z6532 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z516 12),Z3826,Z7643,(R u12 Z516 12)⟩,⟨Z1400,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1400,Z1400⟩,⟨(R Z2157 u44 44),(R Z5783 u124 124),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2862 u54 54) u64 64),Z6742,(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨Z907,(R (R Z4023 u8 8) u72 72),Z907,Z907⟩,⟨(R u29 Z1505 29),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3048 u124 124),(R (R Z6882 u64 64) u128 128),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,Z7206,(R u65 Z70 65)⟩,⟨Z1155,Z4399,Z1155,Z1155⟩,⟨Z1800,(R Z5341 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z6406,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3675,Z7513,(R Z297 u72 72)⟩,⟨Z1315,(R Z4648 u103 103),Z1315,Z1315⟩,⟨Z1984,Z5546,Z1984,Z1984⟩,⟨(R u118 Z2770 118),Z6572,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u12 Z567 12),Z3862,Z7689,(R u12 Z567 12)⟩,⟨(R u12 Z1421 12),(R (R Z4807 u8 8) u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2187,Z5907,Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z6795,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z980,(R (R Z4043 u8 8) u72 72),Z980,Z980⟩,⟨Z1553,(R (R Z4872 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u109 Z2357 109),Z6130,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6953,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,Z7307,(R u65 Z118 65)⟩,⟨Z1182,Z4467,Z1182,Z1182⟩,⟨Z1831,(R Z5376 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z406,Z3715,(R (R Z7565 u64 64) u128 128),Z406⟩,⟨Z1347,(R Z4700 u124 124),Z1347,Z1347⟩,⟨Z2042,Z5608,Z2042,Z2042⟩,⟨(R u118 Z2786 118),Z6618,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u80 Z710 80),Z3884,(R (R Z7729 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z4823 u8 8) u72 72) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u108 Z2222 108),Z5988,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2968,Z6818,Z2968,Z2968⟩⟩,⟨⟨Z998,Z4168,Z998,Z998⟩,⟨(R u93 Z1594 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6186,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3235 u64 64),Z7057,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R (R Z7106 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R (R Z4302 u84 84) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5105,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),Z6252,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R (R Z7352 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1210,(R Z4558 u103 103),Z1210,Z1210⟩,⟨(R u108 Z1861 108),(R Z5423 u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2647,Z6496,Z2647,Z2647⟩⟩,⟨⟨Z492,Z3765,Z7608,Z492⟩,⟨Z1383,(R (R Z4763 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u109 Z2110 109),(R Z5722 u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2834 u103 103),Z6702,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4006 u8 8) u72 72),(R (R Z7814 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1492 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),Z6046,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,(R (R Z6847 u64 64) u128 128),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,Z7146,(R u1 Z42 1)⟩,⟨Z1132,(R Z4358 u124 124),Z1132,Z1132⟩,⟨Z1759,(R Z5318 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z6362,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3639,Z7492,(R Z270 u8 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4605,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u118 Z1953 118),Z5512,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2705 u54 54),Z6546,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u12 Z522 12),Z3830,Z7652,(R u12 Z522 12)⟩,⟨Z1408,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1408,Z1408⟩,⟨(R Z2162 u44 44),(R Z5799 u124 124),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u118 Z2867 118),Z6758,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4030 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1509 29),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨Z3054,Z6905,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,Z7235,(R u1 Z90 1)⟩,⟨Z1165,Z4426,Z1165,Z1165⟩,⟨(R Z1813 u103 103),(R (R Z5349 u84 84) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6414,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3688,(R (R Z7521 u64 64) u128 128),(R u15 Z314 15)⟩,⟨Z1323,Z4659,Z1323,Z1323⟩,⟨Z1996,(R Z5559 u103 103),Z1996,Z1996⟩,⟨(R u118 Z2774 118),Z6588,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3868,Z7697,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1425 12),(R (R Z4811 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6803,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4047 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1557 29),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),Z6140,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R (R Z6981 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,Z7314,(R u65 Z128 65)⟩,⟨Z1187,Z4511,Z1187,Z1187⟩,⟨(R Z1842 u44 44),(R Z5380 u84 84),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2603 113),Z6454,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3721,Z7570,(R u65 Z440 65)⟩,⟨Z1353,(R Z4724 u124 124),Z1353,Z1353⟩,⟨(R Z2052 u8 8),(R Z5617 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2793,(R (R Z6626 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z3979 u8 8) u72 72),Z7735,(R u15 Z741 15)⟩,⟨(R u29 Z1469 29),(R (R Z4827 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2230,Z5996,Z2230,Z2230⟩,⟨Z2982,Z6823,Z2982,Z2982⟩⟩,⟨⟨Z1002,Z4184,Z1002,Z1002⟩,⟨(R Z1628 u64 64),(R (R Z4892 u8 8) u72 72),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2409 109),Z6194,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3259 u128 128),Z7066,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3351,(R (R Z7117 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1107,(R Z4310 u84 84),Z1107,Z1107⟩,⟨Z1723,Z5118,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6262,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R (R Z7369 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1219,Z4564,Z1219,Z1219⟩,⟨Z1867,Z5433,Z1867,Z1867⟩,⟨Z2651,Z6510,Z2651,Z2651⟩⟩,⟨⟨Z504,Z3793,Z7633,Z504⟩,⟨Z1389,(R (R Z4767 u8 8) u72 72),Z1389,Z1389⟩,⟨(R u109 Z2122 109),(R Z5753 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2838 u103 103),(R (R Z6710 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4011 u8 8) u72 72),(R (R Z7841 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1496 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6056,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z6857,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,Z7159,(R u65 Z62 65)⟩,⟨(R u118 Z1137 118),Z4379,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1763,(R (R Z5324 u84 84) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6378,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3645,(R (R Z7500 u64 64) u128 128),Z283⟩,⟨(R u93 Z1281 93),Z4618,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u118 Z1962 118),(R Z5529 u124 124),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2719 113),Z6558,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3848,(R (R Z7666 u64 64) u128 128),(R u15 Z531 15)⟩,⟨Z1412,(R (R Z4799 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2171,(R Z5821 u103 103),Z2171,Z2171⟩,⟨Z2873,Z6769,Z2873,Z2873⟩⟩,⟨⟨Z934,(R (R Z4034 u8 8) u72 72),Z934,Z934⟩,⟨(R u93 Z1529 93),(R (R Z4864 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6921,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R (R Z7247 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1172,Z4443,Z1172,Z1172⟩,⟨Z1818,(R Z5357 u84 84),Z1818,Z1818⟩,⟨Z2575,Z6426,Z2575,Z2575⟩⟩,⟨⟨(R u15 Z320 15),Z3694,Z7528,(R u15 Z320 15)⟩,⟨Z1330,Z4668,Z1330,Z1330⟩,⟨Z2030,Z5570,Z2030,Z2030⟩,⟨(R u118 Z2778 118),Z6596,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3876,Z7706,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1429 12),(R (R Z4815 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2213 u44 44),Z5968,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2947,Z6807,Z2947,Z2947⟩⟩,⟨⟨Z990,Z4134,Z990,Z990⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R (R (R Z4880 u8 8) u72 72) u103 103) u124 124),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2365 109),Z6158,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3182 u54 54) u64 64),Z6990,(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z7320,Z141⟩,⟨Z1195,Z4527,Z1195,Z1195⟩,⟨Z1848,(R Z5399 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6462,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z3735,Z7576,Z455⟩,⟨Z1357,Z4732,Z1357,Z1357⟩,⟨Z2067,Z5654,Z2067,Z2067⟩,⟨Z2801,Z6662,Z2801,Z2801⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R (R Z3988 u8 8) u72 72) u84 84),(R (R Z7747 u64 64) u128 128),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z4831 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2270 108),Z6008,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2992,(R (R Z6828 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z1006,(R Z4265 u84 84),Z1006,Z1006⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z4896 u8 8) u72 72),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3317,Z7084,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3323,Z7095,(R u1 Z18 1)⟩,⟨Z1042,(R Z4276 u84 84),Z1042,Z1042⟩,⟨(R Z1654 u128 128),(R (R (R Z4901 u8 8) u72 72) u124 124),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6230 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3569,(R (R Z7342 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1200,(R Z4544 u124 124),Z1200,Z1200⟩,⟨(R u108 Z1853 108),(R (R Z5409 u84 84) u124 124),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2626,Z6480,Z2626,Z2626⟩⟩,⟨⟨Z466,Z3756,Z7584,Z466⟩,⟨Z1368,(R (R Z4756 u8 8) u72 72),Z1368,Z1368⟩,⟨(R (R Z2079 u72 72) u103 103),Z5674,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2815,(R (R Z6672 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z3994 u8 8) u72 72),(R (R Z7775 u64 64) u128 128),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1485 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R Z6026 u64 64) u128 128),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R Z2998 u124 124),Z6835,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z7124,Z35⟩,⟨(R Z1120 u54 54),Z4318,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1735,Z5159,Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z256,Z3618,(R (R Z7387 u64 64) u128 128),Z256⟩,⟨(R Z1227 u8 8),Z4584,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1924,(R Z5465 u103 103),Z1924,Z1924⟩,⟨Z2666,Z6526,Z2666,Z2666⟩⟩,⟨⟨(R Z511 u76 76),Z3806,Z7640,(R Z511 u76 76)⟩,⟨Z1394,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1394,Z1394⟩,⟨Z2146,Z5772,Z2146,Z2146⟩,⟨Z2850,Z6736,Z2850,Z2850⟩⟩,⟨⟨Z901,(R (R (R Z4018 u8 8) u72 72) u103 103),Z901,Z901⟩,⟨(R u29 Z1502 29),(R (R Z4852 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z6068,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,Z6872,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R (R Z7187 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1149,Z4388,Z1149,Z1149⟩,⟨Z1789,(R (R Z5332 u84 84) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3660,Z7509,(R Z294 u72 72)⟩,⟨Z1304,(R (R Z4639 u103 103) u124 124),Z1304,Z1304⟩,⟨Z1972,(R Z5543 u103 103),Z1972,Z1972⟩,⟨(R u118 Z2764 118),(R (R Z6567 u64 64) u128 128),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3859,(R (R Z7686 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨Z1418,(R (R Z4804 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u108 Z2178 108),Z5879,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2885,(R (R Z6778 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z960,(R (R (R Z4039 u8 8) u72 72) u124 124),Z960,Z960⟩,⟨(R u93 Z1534 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6118,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6949,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R (R Z7271 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1179,(R Z4459 u124 124),Z1179,Z1179⟩,⟨Z1825,(R Z5372 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2586 49),Z6440,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3708,(R (R Z7545 u64 64) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1343,Z4687,Z1343,Z1343⟩,⟨Z2036,Z5589,Z2036,Z2036⟩,⟨(R u118 Z2783 118),Z6608,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3881,Z7720,(R (R Z695 u13 13) u16 16)⟩,⟨Z1440,(R (R Z4820 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u108 Z2219 108),Z5982,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2961,Z6815,Z2961,Z2961⟩⟩,⟨⟨Z995,Z4163,Z995,Z995⟩,⟨(R u93 Z1583 93),(R (R Z4885 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6178,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3232 u64 64),Z7025,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z7101,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R Z4291 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5078 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6244,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3575,Z7347,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1205,Z4551,Z1205,Z1205⟩,⟨(R u108 Z1858 108),(R Z5417 u84 84),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2644,(R (R Z6490 u64 64) u128 128),Z2644,Z2644⟩⟩,⟨⟨(R u12 Z475 12),Z3761,Z7601,(R u12 Z475 12)⟩,⟨Z1376,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1376,Z1376⟩,⟨(R u45 Z2084 45),Z5693,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z6696,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4001 u8 8) u72 72),(R (R Z7796 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1489 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3005,Z6840,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,Z7133,(R u1 Z39 1)⟩,⟨Z1127,Z4343,Z1127,Z1127⟩,⟨Z1751,(R Z5314 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6354,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3633,(R (R Z7397 u64 64) u128 128),Z267⟩,⟨Z1242,Z4593,Z1242,Z1242⟩,⟨Z1937,(R Z5478 u124 124),Z1937,Z1937⟩,⟨(R (R Z2678 u84 84) u124 124),Z6534,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3827,Z7644,(R u15 (R u12 Z517 12) 15)⟩,⟨Z1402,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1402,Z1402⟩,⟨(R Z2158 u44 44),Z5785,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2864 u54 54) u64 64),Z6744,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨Z908,(R (R Z4024 u8 8) u72 72),Z908,Z908⟩,⟨(R u29 Z1506 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3049 u124 124),(R (R Z6883 u64 64) u128 128),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z7209,(R u65 Z71 65)⟩,⟨Z1157,(R Z4410 u124 124),Z1157,Z1157⟩,⟨Z1801,(R Z5342 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z298,Z3677,Z7516,Z298⟩,⟨Z1316,Z4651,Z1316,Z1316⟩,⟨Z1987,Z5547,Z1987,Z1987⟩,⟨(R u118 Z2771 118),Z6578,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u12 Z568 12),Z3863,Z7691,(R u12 Z568 12)⟩,⟨Z1422,(R (R Z4808 u8 8) u72 72),Z1422,Z1422⟩,⟨Z2189,Z5939,Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z6797,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z981,(R (R Z4044 u8 8) u72 72),Z981,Z981⟩,⟨(R u29 Z1554 29),(R (R (R Z4873 u8 8) u72 72) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z6134,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6955,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,Z7308,(R u65 Z125 65)⟩,⟨Z1183,Z4468,Z1183,Z1183⟩,⟨Z1834,(R Z5377 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3716,Z7567,(R u1 Z408 1)⟩,⟨Z1348,Z4704,Z1348,Z1348⟩,⟨Z2044,Z5610,Z2044,Z2044⟩,⟨Z2787,Z6620,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z711 80),Z3885,(R (R Z7731 u64 64) u128 128),(R u80 Z711 80)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z4824 u8 8) u72 72),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u108 Z2223 108),Z5990,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2970,Z6819,Z2970,Z2970⟩⟩,⟨⟨Z999,Z4175,Z999,Z999⟩,⟨Z1606,(R (R Z4889 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u45 Z2396 45),Z6188,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3237,Z7059,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,Z7107,(R u65 Z26 65)⟩,⟨Z1091,(R (R Z4304 u84 84) u124 124),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5106,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),Z6254,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,Z7356,(R u65 Z226 65)⟩,⟨Z1212,(R Z4559 u103 103),Z1212,Z1212⟩,⟨(R u108 Z1862 108),Z5424,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2648,Z6498,Z2648,Z2648⟩⟩,⟨⟨Z495,Z3767,(R (R Z7611 u64 64) u128 128),Z495⟩,⟨Z1384,(R (R Z4764 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u109 Z2115 109),(R (R Z5729 u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2835,Z6704,Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4007 u8 8) u72 72),(R (R Z7816 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),Z6050,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3018,Z6848,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,Z7148,(R u1 Z43 1)⟩,⟨Z1133,Z4364,Z1133,Z1133⟩,⟨Z1760,(R (R Z5319 u84 84) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z6364,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3641,Z7495,(R Z273 u8 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4610 u124 124),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u118 Z1956 118),(R Z5524 u103 103),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6548,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u15 Z524 15),Z3842,Z7654,(R u15 Z524 15)⟩,⟨Z1409,(R (R (R (R Z4796 u8 8) u72 72) u84 84) u124 124),Z1409,Z1409⟩,⟨(R u108 Z2164 108),Z5800,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u118 Z2869 118),(R (R Z6763 u64 64) u128 128),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4031 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1510 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z6094,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3056,Z6906,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R (R Z7237 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1167,Z4431,Z1167,Z1167⟩,⟨(R Z1814 u103 103),(R Z5350 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3689,Z7522,(R u15 Z315 15)⟩,⟨Z1327,(R Z4663 u124 124),Z1327,Z1327⟩,⟨Z1998,(R Z5560 u103 103),Z1998,Z1998⟩,⟨(R u118 Z2775 118),Z6590,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3873,Z7699,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1426,(R (R Z4812 u8 8) u72 72),Z1426,Z1426⟩,⟨(R Z2210 u44 44),Z5958,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2934 113),Z6804,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4048 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1564 29),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z6146,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3179 u54 54) u64 64),Z6983,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,Z7317,(R u65 Z129 65)⟩,⟨Z1192,Z4515,Z1192,Z1192⟩,⟨Z1845,(R Z5381 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6456,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3722,Z7572,(R u65 Z441 65)⟩,⟨Z1354,(R Z4728 u124 124),Z1354,Z1354⟩,⟨(R Z2053 u8 8),Z5619,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2795,(R (R Z6628 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u15 Z742 15),(R (R Z3980 u8 8) u72 72),(R (R Z7740 u64 64) u128 128),(R u15 Z742 15)⟩,⟨(R u29 Z1470 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨Z2989,Z6825,Z2989,Z2989⟩⟩,⟨⟨Z1003,Z4187,Z1003,Z1003⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4893 u8 8) u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),Z6198,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3260 u128 128),(R (R Z7067 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3352,Z7118,(R u65 Z30 65)⟩,⟨Z1116,(R Z4312 u84 84),Z1116,Z1116⟩,⟨Z1729,Z5129,Z1729,Z1729⟩,⟨(R u113 Z2507 113),Z6270,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,Z7371,(R u65 Z239 65)⟩,⟨(R Z1222 u8 8),Z4567,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u45 Z1873 45),Z5434,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2652,Z6512,Z2652,Z2652⟩⟩,⟨⟨(R Z506 u76 76),Z3794,Z7634,(R Z506 u76 76)⟩,⟨Z1390,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1390,Z1390⟩,⟨(R u109 Z2128 109),Z5754,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2839 u103 103),(R (R Z6712 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4012 u8 8) u72 72),(R (R Z7842 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1497 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6058,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,Z6861,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R (R Z7169 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u118 Z1139 118),Z4381,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1765,(R Z5326 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6386,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,Z3649,Z7501,Z290⟩,⟨(R u93 Z1286 93),Z4620,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,Z5530,Z1963,Z1963⟩,⟨(R u113 Z2720 113),Z6560,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z554,Z3854,Z7674,Z554⟩,⟨Z1413,(R (R Z4800 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u108 Z2174 108),Z5848,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2876,Z6770,Z2876,Z2876⟩⟩,⟨⟨Z936,(R (R Z4035 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1530 93),(R (R (R Z4865 u8 8) u72 72) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z6102,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6926,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,Z7249,(R u1 Z101 1)⟩,⟨Z1173,Z4444,Z1173,Z1173⟩,⟨Z1819,(R (R Z5360 u84 84) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3696,(R (R Z7530 u64 64) u128 128),(R Z323 u8 8)⟩,⟨Z1333,Z4671,Z1333,Z1333⟩,⟨Z2031,Z5571,Z2031,Z2031⟩,⟨(R u118 Z2779 118),(R (R Z6598 u64 64) u128 128),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3877,Z7708,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1430 12),(R (R Z4816 u8 8) u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2214 u44 44),Z5974,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2950,Z6809,Z2950,Z2950⟩⟩,⟨⟨Z991,Z4147,Z991,Z991⟩,⟨(R u29 Z1568 29),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,Z6162,Z2382,Z2382⟩,⟨(R u118 Z3202 118),(R (R Z6991 u64 64) u128 128),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3547,Z7330,(R u12 Z149 12)⟩,⟨Z1196,Z4531,Z1196,Z1196⟩,⟨(R u108 Z1849 108),(R (R Z5400 u84 84) u124 124),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2614 113),Z6464,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z3737,(R (R Z7577 u64 64) u128 128),Z459⟩,⟨Z1358,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1358,Z1358⟩,⟨Z2068,(R Z5660 u124 124),Z2068,Z2068⟩,⟨Z2803,Z6664,Z2803,Z2803⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z3990 u8 8) u72 72),Z7757,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2273 108),Z6014,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z2993 u124 124),Z6829,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z1007,(R Z4266 u84 84),Z1007,Z1007⟩,⟨(R u80 Z1638 80),(R (R Z4897 u8 8) u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6212,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3318,Z7086,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40026 ok40026)
