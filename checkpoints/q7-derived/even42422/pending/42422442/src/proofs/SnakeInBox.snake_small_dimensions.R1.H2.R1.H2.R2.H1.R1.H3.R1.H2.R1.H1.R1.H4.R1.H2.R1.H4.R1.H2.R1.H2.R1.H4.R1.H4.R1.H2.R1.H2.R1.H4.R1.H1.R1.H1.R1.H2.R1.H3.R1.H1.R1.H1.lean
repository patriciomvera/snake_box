import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s23492 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648446742556) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 1130533258775068692) (lf 11611234443) (lf 11611234443)) (lf 8707854107422429315212) (lf 16443416757)) (node (node (lf 13624254603) (lf 116561923440716) (lf 13624254603) (lf 13624254603)) (node (lf 93089501971846011145191444) (lf 1130531062167699512) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14564384981) (lf 9445872513899808129212)) (node (node (lf 9731940489) (lf 7527136368864564609070) (lf 9731940489) (lf 9731940489)) (node (lf 2056383) (lf 1099005862830047336) (lf 2056383) (lf 2056383)) (lf 1585320401457348688) (lf 3178801)) (node (node (lf 14966579343) (lf 1130538755527983112) (lf 14966579343) (lf 14966579343)) (node (lf 1026937276964864197) (lf 1153040262869221412) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15638257865) (lf 3162487))) (node (node (node (lf 4630618117) (lf 105564659515436) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 1130534358420930582) (lf 846771849111306380) (lf 846771849111306380)) (lf 16309215443) (lf 17114783959)) (node (node (lf 95117487743109) (lf 86871887822876) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 1062957274601717828) (lf 1499191) (lf 1499191)) (lf 1827019) (lf 17249067201)) (node (node (lf 99516339626131) (lf 109963377180726) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107757) (lf 630578719991365640) (lf 8389107757) (lf 8389107757)) (lf 1876069) (lf 3408193)) (node (node (lf 1008911880251736208) (lf 137998105100300) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729796874311) (lf 140750642348100) (lf 57729796874311) (lf 57729796874311)) (lf 139104127639725) (lf 3383707))) (node (node (node (lf 1543577607) (lf 138550143057966) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 1044925283906158628) (lf 131403384971407) (lf 131403384971407)) (lf 121510330671253) (lf 16577798329)) (node (node (lf 17043571204107) (lf 95668115193886) (lf 17043571204107) (lf 17043571204107)) (node (lf 135801968320663) (lf 130852286480454) (lf 135801968320663) (lf 135801968320663)) (lf 6241755165) (lf 3178761)) (node (node (lf 100615985488019) (lf 139652204838996) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 639588118269378572) (lf 4228309039) (lf 4228309039)) (lf 15906676933) (lf 3293515)) (node (node (lf 1026919682631049348) (lf 1130493675953225742) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 119310502109321) (lf 17114718443) (lf 7084252365015470014480))) (node (node (node (lf 1188959098322862084) (lf 1490998) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3691421747) (lf 1044926383417786406) (lf 3691421747) (lf 3691421747)) (lf 135804250415255) (lf 1153056760108089528)) (node (node (lf 11745222791) (lf 105564659515436) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 138005084799056) (lf 12953526455) (lf 12953526455)) (lf 6510338079) (lf 3522845)) (node (node (lf 1269907) (lf 1130511267736879112) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 140747555258390) (lf 1581121) (lf 1581121)) (lf 6912794663) (lf 3228003)) (node (node (lf 12416508041) (lf 140754333843470) (lf 12416508041) (lf 12416508041)) (lf 1663115) (lf 9224480056519836713138) (lf 109960827043856)))) (node (node (node (node (lf 1138821) (lf 100066161770526) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1130493676490096662) (lf 1417261) (lf 1417261)) (lf 15973564558) (lf 134705544077493)) (node (node (lf 24740957888523) (lf 139651667968076) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322573461) (lf 1130534360702631992) (lf 134702322573461) (lf 134702322573461)) (lf 14564368585) (lf 14093884496544902398014)) (node (node (lf 3422724115) (lf 9298059828740921819182) (lf 3422724115) (lf 3422724115)) (node (lf 1400987) (lf 140754334580840) (lf 1400987) (lf 1400987)) (lf 1153045214564942040) (lf 3424565)) (node (node (lf 12953313437) (lf 698139315498287116) (lf 12953313437) (lf 12953313437)) (node (lf 1026937276964839556) (lf 1153040263003439142) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7449976939) (lf 3342711))) (node (node (node (lf 9463472261) (lf 117659287601196) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 140754333909014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1744981) (lf 16577650871)) (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772698647) (lf 1098986071620747332) (lf 31339772698647) (lf 31339772698647)) (lf 2056403) (lf 141304224555201)) (node (node (lf 117110136348821) (lf 109964048269376) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980123837) (lf 738665111048454152) (lf 16980123837) (lf 16980123837)) (lf 7047258149) (lf 3547567)) (node (node (lf 1315079681447600132) (lf 1044920335097200652) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729259986953) (lf 140751984590918) (lf 57729259986953) (lf 57729259986953)) (lf 130307497500845) (lf 85771570872336))) (node (node (node (lf 2617368583) (lf 109963242962996) (lf 2617368583) (lf 2617368583)) (node (lf 1071952929991475342) (lf 1071946881670430756) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 9003002018649834406036) (lf 17248985273)) (node (node (lf 96216999387275) (lf 109961766567966) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076626847213796245654) (lf 135250333057094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980386013) (lf 3293449)) (node (node (lf 118208171532423) (lf 698134917183275016) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341871) (lf 972854491232206860) (lf 8523341871) (lf 8523341871)) (lf 15369543845) (lf 3424597)) (node (node (lf 1324114369164140550) (lf 882790748645785614) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 118760746287240) (lf 140203773452463) (lf 86871082516496))) (node (node (node (lf 1188989885118226438) (lf 116561118134336) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16308936883) (lf 1071947981182058534) (lf 16308936883) (lf 16308936883)) (lf 999917878962176150) (lf 2072827)) (node (node (lf 9346855575561) (lf 112161729380396) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526453) (lf 1044953871208480856) (lf 12953526453) (lf 12953526453)) (lf 15101321431) (lf 3178789)) (node (node (lf 10478164998020038606868) (lf 137997836746760) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151800) (lf 828752496758816804) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577847527) (lf 3211625)) (node (node (lf 15637880997) (lf 747682760227078164) (lf 15637880997) (lf 15637880997)) (lf 59928820162573) (lf 68727329300533) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 116558836432926) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 1130511268676403222) (lf 3020201997) (lf 3020201997)) (lf 53331750395977) (lf 69826975162455)) (node (node (lf 42334217805837) (lf 1753174) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 107762541969476) (lf 134702859460773) (lf 134702859460773)) (lf 778315) (lf 9445881521099734106302)) (node (node (lf 14161191059) (lf 100067638165556) (lf 14161191059) (lf 14161191059)) (node (lf 4362575925) (lf 140753327317100) (lf 4362575925) (lf 4362575925)) (lf 1594336947366314084) (lf 3277113)) (node (node (lf 15101075615) (lf 738675560435449868) (lf 15101075615) (lf 15101075615)) (node (lf 12027736550504451858438) (lf 140749837041720) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040943819) (lf 3375485))) (node (node (node (lf 10000375941) (lf 98967723868206) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 1130511269615927332) (lf 7449468971) (lf 7449468971)) (lf 64327403610133) (lf 17249001717)) (node (node (lf 112711552966797) (lf 9298077833243826683932) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 10402529350) (lf 65424633159703) (lf 65424633159703)) (lf 9224371956932425629850) (lf 3195139)) (node (node (lf 954862087519248530) (lf 116561655005256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992669) (lf 8560172030501967134728) (lf 12684992669) (lf 12684992669)) (lf 7852564549) (lf 3293509)) (node (node (lf 12148121765) (lf 1071941932861472780) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 140751984590928) (lf 57730333745221) (lf 57730333745221)) (lf 1067481769849749676) (lf 98965710602256))) (node (node (node (lf 4765048839) (lf 1474612) (lf 4765048839) (lf 4765048839)) (node (lf 4362461229) (lf 140754334023716) (lf 4362461229) (lf 4362461229)) (lf 1761367) (lf 17248887001)) (node (node (lf 96217938927759) (lf 138549069316126) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737953558581) (lf 118757658394704) (lf 35737953558581) (lf 35737953558581)) (lf 14832803997) (lf 3326223)) (node (node (lf 963857191810515078) (lf 698140414741495816) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575583) (lf 1153022669206519822) (lf 12953575583) (lf 12953575583)) (lf 7986815079) (lf 3391835)) (node (node (lf 12282290311) (lf 85221681266702) (lf 12282290311) (lf 12282290311)) (lf 1663051) (lf 7986913395) (lf 9297933711458680799248))) (node (node (node (lf 13490004103) (lf 138551351017536) (lf 13490004103) (lf 13490004103)) (node (lf 1089971177462849682) (lf 1130538757541249062) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1108007568553951382) (lf 2072701)) (node (node (lf 5435957263) (lf 7084360467899201519662) (lf 5435957263) (lf 5435957263)) (node (lf 1564861) (lf 1071975468972752984) (lf 1564861) (lf 1564861)) (lf 17114587351) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 1130531058946473992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868503918762827780) (lf 140748494782500) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1908841) (lf 3244397)) (node (node (lf 127555698213028) (lf 1130511268542185492) (lf 127555698213028) (lf 127555698213028)) (lf 112713566560397) (lf 16443662549) (lf 95667980976156)))) (node (node (node (node (lf 1409359877) (lf 139648580960286) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1044920335768289302) (lf 59926403915789) (lf 59926403915789)) (lf 5839167571) (lf 17114783987)) (node (node (lf 112709673787531) (lf 138553498501216) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759956) (lf 972885282054144068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810635) (lf 17249067261)) (node (node (lf 29139004465171) (lf 9371846808334429126708) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074925) (lf 1130538762775740532) (lf 4094074925) (lf 4094074925)) (lf 1925351) (lf 3506491)) (node (node (lf 15101075601) (lf 1130504670935449612) (lf 15101075601) (lf 15101075601)) (node (lf 48933166964805) (lf 107757508804676) (lf 48933166964805) (lf 48933166964805)) (lf 68726792429613) (lf 3473789))) (node (node (node (lf 13221666949) (lf 112161863598126) (lf 13221666949) (lf 13221666949)) (node (lf 7449468943) (lf 90170356006948) (lf 7449468943) (lf 7449468943)) (lf 117112149942421) (lf 17249001705)) (node (node (lf 7527046286980976582794) (lf 9371900838335818137628) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802102669463) (lf 127553751547974) (lf 135802102669463) (lf 135802102669463)) (lf 6510321693) (lf 3416479)) (node (node (lf 1237015) (lf 116561923440716) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 972852292208951304) (lf 4362592311) (lf 4362592311)) (lf 16443580645) (lf 3227975)) (node (node (lf 15369412773) (lf 140747891376140) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 1153052360986968152) (lf 48933703852041) (lf 48933703852041)) (lf 1957999) (lf 116557896908816))) (node (node (node (lf 10134610055) (lf 109963377180726) (lf 10134610055) (lf 10134610055)) (node (lf 167128854790160) (lf 91269867552806) (lf 167128854790160) (lf 167128854790160)) (lf 65426915254295) (lf 1153056760913527000)) (node (node (lf 10671480971) (lf 7379517379178834346028) (lf 10671480971) (lf 10671480971)) (node (lf 171528109367348) (lf 129752774836304) (lf 171528109367348) (lf 171528109367348)) (lf 9298167940976408625308) (lf 3375389)) (node (node (lf 237595) (lf 1130494775062216712) (lf 237595) (lf 237595)) (node (lf 17114325175) (lf 1153022669609173012) (lf 17114325175) (lf 17114325175)) (lf 7449927751) (lf 3490145)) (node (node (lf 127005875364007) (lf 1071941932995690510) (lf 127005875364007) (lf 127005875364007)) (lf 1679563) (lf 16443662515) (lf 9371756716550672252944))) (node (node (node (lf 13490069641) (lf 117661166649416) (lf 13490069641) (lf 13490069641)) (node (lf 31339638464533) (lf 138001057890360) (lf 31339638464533) (lf 31339638464533)) (lf 53332287332425) (lf 139104664527069)) (node (node (lf 5435957257) (lf 8264961095818015064110) (lf 5435957257) (lf 5435957257)) (node (lf 2056381) (lf 1062977065811017832) (lf 2056381) (lf 2056381)) (lf 17114587295) (lf 3227943)) (node (node (lf 10551960982613777399822) (lf 1130534357481406472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 1071946878650286116) (lf 125907840344261) (lf 125907840344261)) (lf 197919140266056) (lf 3482023)) (node (node (lf 127555698196616) (lf 1130522263658627092) (lf 127555698196616) (lf 127555698196616)) (lf 1062970472097464516) (lf 16980549845) (lf 116558702215196))))) (node (node (node (node (node (lf 90119) (lf 94568603549726) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 1130537656821645332) (lf 15772000427) (lf 15772000427)) (lf 1062970472097415308) (lf 139104664461525)) (node (node (lf 13624270987) (lf 117661435084876) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 1062950677531951160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101272279) (lf 9335178535360133824700)) (node (node (lf 79724123619464) (lf 7822284274044454305838) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466539) (lf 1130537662458789992) (lf 1466539) (lf 1466539)) (lf 1585320401457315920) (lf 3244337)) (node (node (lf 122606218043535) (lf 140747891343368) (lf 122606218043535) (lf 122606218043535)) (node (lf 954875284611965060) (lf 1153022670817132582) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638241481) (lf 3252619))) (node (node (node (lf 2483200005) (lf 109962706092076) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674276) (lf 1130537656955863062) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14430134419) (lf 17114783927)) (node (node (lf 112709673787525) (lf 7379472334386467536924) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772796951) (lf 1130533261996294212) (lf 31339772796951) (lf 31339772796951)) (lf 2056415) (lf 141304358772929)) (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107741) (lf 7969624018563054534664) (lf 8389107741) (lf 8389107741)) (lf 7315726437) (lf 3440961)) (node (node (lf 123158188507280) (lf 85221547048972) (lf 123158188507280) (lf 123158188507280)) (node (lf 44535120453641) (lf 1153040265016705092) (lf 44535120453641) (lf 44535120453641)) (lf 130307900154029) (lf 3408255))) (node (node (node (lf 2617319431) (lf 139649654702126) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 1130531060825522212) (lf 131403384938639) (lf 131403384938639)) (lf 134704470204565) (lf 16577667257)) (node (node (lf 25840603766799) (lf 9371729702649489375262) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010591510958326464662) (lf 138004682096710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369885) (lf 3211529)) (node (node (lf 118208171532435) (lf 9372081013107238862932) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 738667310071709708) (lf 4228309023) (lf 4228309023)) (lf 15906676901) (lf 3457357)) (node (node (lf 1368103) (lf 747682759824424974) (lf 1368103) (lf 1368103)) (lf 128106595131529) (lf 140203773485231) (lf 7379400270195359711248))) (node (node (node (lf 9740205138888510980100) (lf 138550679928886) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11289920813158069854226) (lf 1130531060959739942) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 135804116164759) (lf 1153055660596461752)) (node (node (lf 11745353871) (lf 7527172396562072010796) (lf 11745353871) (lf 11745353871)) (node (lf 12953526455) (lf 138005219033168) (lf 12953526455) (lf 12953526455)) (lf 8523604055) (lf 3359007)) (node (node (lf 1269899) (lf 85221278531592) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 140747555340310) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040927463) (lf 3260771)) (node (node (lf 15637880999) (lf 1130485979774369812) (lf 15637880999) (lf 15637880999)) (lf 1679437) (lf 2007157) (lf 112159850332176)))) (node (node (node (node (lf 1204357) (lf 105563719991326) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 747682760361295894) (lf 3020251173) (lf 3020251173)) (lf 130856783528078) (lf 9298262528114529304756)) (node (node (lf 24740957921293) (lf 1736788) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973625493) (lf 1130537659237564472) (lf 101716973625493) (lf 101716973625493)) (lf 15101272265) (lf 14093884496544365527102)) (node (node (lf 3422740499) (lf 112161863598126) (lf 3422740499) (lf 3422740499)) (node (lf 2056363) (lf 1099008061853302892) (lf 2056363) (lf 2056363)) (lf 843877) (lf 3424567)) (node (node (lf 15100797085) (lf 1130484879725854732) (lf 15100797085) (lf 15100797085)) (node (lf 1468229559387750471) (lf 1153029269094957112) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16040960235) (lf 3449251))) (node (node (node (lf 10000343173) (lf 1409068) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763625100) (lf 747687708499165220) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 51133264076869) (lf 140204310421687)) (node (node (lf 95118293049477) (lf 7527172387765978988572) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 1130537660042870852) (lf 65424767508519) (lf 65424767508519)) (lf 1728667) (lf 17248821441)) (node (node (lf 117110136283269) (lf 117660629778496) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 1153022668803866632) (lf 12685058221) (lf 12685058221)) (lf 7852630117) (lf 3178821)) (node (node (lf 1315106070263595045) (lf 1130531059214909452) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 48933703852101) (lf 140753326932038) (lf 48933703852101) (lf 48933703852101)) (lf 139104127393965) (lf 86871082516496))) (node (node (node (lf 4764852231) (lf 112162266251316) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260750) (lf 1098968479434702884) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9002984002601856041108) (lf 16443580633)) (node (node (lf 9731956875) (lf 112160789856286) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 138005219033158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101304989) (lf 3326217)) (node (node (lf 118209782210711) (lf 1130480481410842632) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 140746884251660) (lf 8523341855) (lf 8523341855)) (lf 9003074085041038983332) (lf 3178841)) (node (node (lf 12282355879) (lf 1130511268139532302) (lf 12282355879) (lf 12282355879)) (lf 127556839309448) (lf 16040911023) (lf 6420241635954756255760))) (node (node (node (lf 1188989885118226436) (lf 117660629778496) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12282388627) (lf 1130534359494672422) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061571222) (lf 2089211)) (node (node (lf 1140973581) (lf 9371900847131911159852) (lf 1140973581) (lf 1140973581)) (node (lf 1515701) (lf 1130531064315183192) (lf 1515701) (lf 1515701)) (lf 1843423) (lf 3195173)) (node (node (lf 10478164998020038606860) (lf 972862740790706184) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1153022670682914852) (lf 1613893) (lf 1613893)) (lf 16040911015) (lf 3228009)) (node (node (lf 15637717129) (lf 1130494775867523092) (lf 15637717129) (lf 15637717129)) (lf 59928551661581) (lf 68727329169461) (lf 138548129792016)))) (node (node (node (node (lf 80273610948740) (lf 117658348077086) (lf 80273610948740) (lf 80273610948740)) (node (lf 7315234853) (lf 85222218055702) (lf 7315234853) (lf 7315234853)) (lf 53331750395921) (lf 69826975031351)) (node (node (lf 81000834017446539126980612) (lf 138552827412566) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 138001863196740) (lf 134702322458773) (lf 134702322458773)) (lf 104576584825608356753915930) (lf 9445881521099733975230)) (node (node (lf 12013723795) (lf 7527172400960118521908) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 140754334613612) (lf 4362575917) (lf 4362575917)) (lf 1892581) (lf 3326265)) (node (node (lf 12953297041) (lf 1130493675819008012) (lf 12953297041) (lf 12953297041)) (node (lf 1468229559387742214) (lf 1153040264211398712) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 9224444023324234301610) (lf 3391869))) (node (node (node (lf 11074117765) (lf 100067235512366) (lf 11074117765) (lf 11074117765)) (node (lf 3154436111) (lf 90170355925028) (lf 3154436111) (lf 3154436111)) (lf 64327135043605) (lf 16577896681)) (node (node (lf 6346382602072256233604) (lf 9371864809538799108124) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93694038668630720082395158) (lf 16844980294) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510321749) (lf 3219847)) (node (node (lf 954862087049461892) (lf 9298122893429356281928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 74772159971336) (lf 16980091053) (lf 16980091053)) (lf 7852564517) (lf 3342661)) (node (node (lf 11611185285) (lf 1098963530625744908) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 140753863868496) (lf 48933166948361) (lf 48933166948361)) (lf 1135037413930401964) (lf 100065222246416))) (node (node (node (lf 9597689991) (lf 138550545711156) (lf 9597689991) (lf 9597689991)) (node (lf 3154485265) (lf 1130504672680280102) (lf 3154485265) (lf 3154485265)) (lf 65426915254355) (lf 17248886969)) (node (node (lf 10671497359) (lf 139648580960286) (lf 10671497359) (lf 10671497359)) (node (lf 1405158271937331252) (lf 138003205521488) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 16980353229) (lf 3211543)) (node (node (lf 963870386419851410) (lf 738675560167014408) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114341567) (lf 140747018387470) (lf 17114341567) (lf 17114341567)) (lf 7047274567) (lf 3318163)) (node (node (lf 15503646887) (lf 1044920335231418382) (lf 15503646887) (lf 15503646887)) (lf 7181279307) (lf 7852679219) (lf 95667175669776))) (node (node (node (lf 9731907717) (lf 139650862661696) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 140754334040102) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 14020088513050675216444)) (node (node (lf 1140957193) (lf 7379508373079091216430) (lf 1140957193) (lf 1140957193)) (node (lf 1548467) (lf 1130537661385048152) (lf 1548467) (lf 1548467)) (lf 14967038111) (lf 3326245)) (node (node (lf 1302559) (lf 1062934733338279944) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 972867685371740196) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 197919140266084) (lf 3211631)) (node (node (lf 127554490237064) (lf 85222083837972) (lf 127554490237064) (lf 127554490237064)) (lf 130306960629957) (lf 16443662517) (lf 100066027552796)))) (node (node (node (node (lf 2483101701) (lf 95669054717996) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 1130531059885998102) (lf 130303739125925) (lf 130303739125925)) (lf 14430150867) (lf 16577880279)) (node (node (lf 95118293049483) (lf 2064508) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002839869819446395028) (lf 1130522266879852612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056413) (lf 141304359002337)) (node (node (lf 46731190509587) (lf 112162266251316) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074909) (lf 140754334679156) (lf 4094074909) (lf 4094074909)) (lf 1990887) (lf 3522875)) (node (node (lf 105563720745104) (lf 882790748511567884) (lf 105563720745104) (lf 105563720745104)) (node (lf 57729259987013) (lf 1044942872669372484) (lf 57729259987013) (lf 57729259987013)) (lf 68726792233005) (lf 3506557))) (node (node (node (lf 13221798021) (lf 116559910174766) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 90168208523300) (lf 61026049810447) (lf 61026049810447)) (lf 134704738771141) (lf 17249001689)) (node (node (lf 7527046286980775231620) (lf 139648446742556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617327796375) (lf 138004279394374) (lf 100617327796375) (lf 100617327796375)) (lf 8389369941) (lf 3514795)) (node (node (lf 47830836371475) (lf 9298113888429124780108) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592303) (lf 1044909887320621064) (lf 4362592303) (lf 4362592303)) (lf 15638241477) (lf 3260743)) (node (node (lf 99517413499013) (lf 140754333827084) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 1153055659521900632) (lf 57729796874249) (lf 57729796874249)) (lf 69826438324271) (lf 1179664))) (node (node (node (lf 11208351879) (lf 112162400469046) (lf 11208351879) (lf 11208351879)) (node (lf 167130062766096) (lf 137999849930790) (lf 167130062766096) (lf 167130062766096)) (lf 65426780905495) (lf 1153056760913526968)) (node (node (lf 11745222795) (lf 7896026213243641315372) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719541) (lf 138004547862608) (lf 106115288719541) (lf 106115288719541)) (lf 1826911) (lf 3391773)) (node (node (lf 253979) (lf 828747552714588168) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 140747421122580) (lf 12819226783) (lf 12819226783)) (lf 7449927719) (lf 3514795)) (node (node (lf 1035927981531652230) (lf 1130534357884059662) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15772262603) (lf 16577880275) (lf 7822284257551779889168))) (node (node (node (lf 900799099506311300) (lf 1638472) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864357) (lf 138001057972280) (lf 64325255864357) (lf 64325255864357)) (lf 1549287205854937160) (lf 9445872513900345131228)) (node (node (lf 79724190736521) (lf 100067235512366) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564851) (lf 1130533264412213352) (lf 1564851) (lf 1564851)) (lf 1843297) (lf 3260711)) (node (node (lf 10671546511) (lf 1098963530357309448) (lf 10671546511) (lf 10671546511)) (node (lf 112713432342661) (lf 1098968476817162276) (lf 112713432342661) (lf 112713432342661)) (lf 197919140249672) (lf 3195253)) (node (node (lf 1400875) (lf 1044920335634071572) (lf 1400875) (lf 1400875)) (lf 990904631520952460) (lf 16980549813) (lf 117658213859356))))) (node (node (node (node (node (lf 1161938600137375748) (lf 95668115193886) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11745452171) (lf 1130538756333289492) (lf 11745452171) (lf 11745452171)) (lf 15973728458) (lf 139104664461493)) (node (node (lf 7453250302387237781643) (lf 1671244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 1130533261190987832) (lf 99517816152213) (lf 99517816152213)) (lf 14564384969) (lf 2089087)) (node (node (lf 1204243) (lf 9298023799943902789678) (lf 1204243) (lf 1204243)) (node (lf 1466523) (lf 1108013062084804712) (lf 1466523) (lf 1466523)) (lf 1585320401323098192) (lf 3195187)) (node (node (lf 8191210140077751713934) (lf 140754333794312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026932878649892996) (lf 140748629000230) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1908965) (lf 3277175))) (node (node (node (lf 4630683653) (lf 112161729380396) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 1130538756467507222) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16309182611) (lf 16577781975)) (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508531) (lf 1071964473856475204) (lf 65424767508531) (lf 65424767508531)) (lf 1826971) (lf 17249050849)) (node (node (lf 99516339626117) (lf 9298122883533751631926) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559221) (lf 1152998479547695112) (lf 12953559221) (lf 12953559221)) (lf 7852597349) (lf 3506497)) (node (node (lf 123158188490896) (lf 972862741059141644) (lf 123158188490896) (lf 123158188490896)) (node (lf 57730333745223) (lf 127550328799302) (lf 57730333745223) (lf 57730333745223)) (lf 139104127590605) (lf 3506559))) (node (node (node (lf 4764803079) (lf 100067638165556) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 1062939682415673380) (lf 855780147877691534) (lf 855780147877691534)) (lf 9003002018649834406084) (lf 17248985321)) (node (node (lf 25840603750407) (lf 98966650126366) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653869361651925158) (lf 134150821412934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305045) (lf 3227913)) (node (node (lf 118209782145171) (lf 139652339056726) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 1153022669072302092) (lf 8523341879) (lf 8523341879)) (lf 16443547845) (lf 3244369)) (node (node (lf 1324114369164197927) (lf 1130494775464869902) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 128107668906121) (lf 16040943791) (lf 85771570872336))) (node (node (node (lf 9740205138888510980100) (lf 139650191573046) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 1062940781927301158) (lf 12282405043) (lf 12282405043)) (lf 135804653068439) (lf 1024123)) (node (node (lf 6420178585566483398790) (lf 7822320301741961707564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515703) (lf 17181139024) (lf 1515703) (lf 1515703)) (lf 6376054815) (lf 3408159)) (node (node (lf 1286173) (lf 137997836664840) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 1153040261929697302) (lf 17248559295) (lf 17248559295)) (lf 16577798375) (lf 3309923)) (node (node (lf 15637733513) (lf 738675560972320788) (lf 15637733513) (lf 15637733513)) (lf 59928820162629) (lf 68727329415253) (lf 116557896908816)))) (node (node (node (node (lf 1138823) (lf 109961766567966) (lf 1138823) (lf 1138823)) (node (lf 3020251149) (lf 1130494776001740822) (lf 3020251149) (lf 3020251149)) (lf 15973728398) (lf 2023543)) (node (node (lf 42333143965709) (lf 138552693194836) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025317) (lf 1130538758749208632) (lf 134702591025317) (lf 134702591025317)) (lf 1008925627905638600) (lf 141304358953199)) (node (node (lf 10134659219) (lf 7379517383576880857140) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 1130537662727225452) (lf 2056347) (lf 2056347)) (lf 942181) (lf 3178809)) (node (node (lf 12953313425) (lf 698140415009931276) (lf 12953313425) (lf 12953313425)) (node (lf 1468220762355195910) (lf 140749836959800) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 15906726091) (lf 3187075))) (node (node (node (lf 11074084997) (lf 138550008840236) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 1130504672546062372) (lf 1433647) (lf 1433647)) (lf 64327403610181) (lf 140204310323383)) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 140750642962500) (lf 65424767508503) (lf 65424767508503)) (lf 2056395) (lf 1157564759124213952)) (node (node (lf 810733704834072708) (lf 112163608428616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 882780298453483528) (lf 12685058205) (lf 12685058205)) (lf 7315693637) (lf 3195205)) (node (node (lf 1315106069726666756) (lf 1062934733606715404) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57729796874309) (lf 140753863868486) (lf 57729796874309) (lf 57729796874309)) (lf 1135037413930598604) (lf 94567664025616))) (node (node (node (lf 2617434119) (lf 117659824472116) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664227982) (lf 1130537657895387172) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9003002017000365523092) (lf 16443580601)) (node (node (lf 96216999387271) (lf 116558836432926) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653868811560468630) (lf 17181139014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832804045) (lf 3244301)) (node (node (lf 118209782145159) (lf 698136016694919176) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575607) (lf 1153040261258608652) (lf 12953575607) (lf 12953575607)) (lf 1892455) (lf 3277145)) (node (node (lf 11745419399) (lf 85221681184782) (lf 11745419399) (lf 11745419399)) (lf 1044953874296242312) (lf 17114718383) (lf 7379472327789397770256))) (node (node (node (lf 9731907719) (lf 123158187999296) (lf 9731907719) (lf 9731907719)) (node (lf 16308953267) (lf 1130537658029604902) (lf 16308953267) (lf 16308953267)) (lf 1108004270019068054) (lf 2056435)) (node (node (lf 1140973577) (lf 138550008840236) (lf 1140973577) (lf 1140973577)) (node (lf 1581241) (lf 1062968269717995608) (lf 1581241) (lf 1581241)) (lf 17114603743) (lf 3227941)) (node (node (lf 10537312397) (lf 1130522262853320712) (lf 10537312397) (lf 10537312397)) (node (lf 46734412161093) (lf 882795692287361060) (lf 46734412161093) (lf 46734412161093)) (lf 16577781927) (lf 3309929)) (node (node (lf 15637880969) (lf 1130504671472320532) (lf 15637880969) (lf 15637880969)) (lf 100344827939109294114947084) (lf 13724904574675183108148) (lf 9372080975723843518480)))) (node (node (node (node (lf 1089541) (lf 1294366) (lf 1089541) (lf 1089541)) (node (lf 4094009357) (lf 137998776188950) (lf 4094009357) (lf 4094009357)) (lf 53331750363153) (lf 13798732086116386390070)) (node (node (lf 86321394720907) (lf 139652339056726) (lf 86321394720907) (lf 86321394720907)) (node (lf 6936804533563976614036) (lf 107762542051396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827037) (lf 9445881521099197104318)) (node (node (lf 7748434236364146507923) (lf 7896107282434980642868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 1108016360619688046) (lf 4362575901) (lf 4362575901)) (lf 1925349) (lf 3359035)) (node (node (lf 15100780689) (lf 747682759690207244) (lf 15100780689) (lf 15100780689)) (node (lf 1646665) (lf 1153051259327840312) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3416479))) (node (node (node (lf 13221601413) (lf 105564793733166) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 137999715713060) (lf 7449468967) (lf 7449468967)) (lf 102762089264516544363790356) (lf 16577896665)) (node (node (lf 7526974222789667537028) (lf 116558702215196) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107859607) (lf 118757658394694) (lf 101717107859607) (lf 101717107859607)) (lf 6510321741) (lf 3227907)) (node (node (lf 7822230220957683957892) (lf 138551887888456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091037) (lf 1044909887320539144) (lf 16980091037) (lf 16980091037)) (lf 6778560549) (lf 3162439)) (node (node (lf 15369347237) (lf 1130537656284774412) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 1153049062452035672) (lf 57729259970569) (lf 57729259970569)) (lf 9298226494919463764140) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 139650057355316) (lf 10134560903) (lf 10134560903)) (node (lf 4362461201) (lf 882796796832153638) (lf 4362461201) (lf 4362461201)) (lf 65426915254343) (lf 17248755897)) (node (node (lf 11745239183) (lf 7379508371979579588652) (lf 11745239183) (lf 11745239183)) (node (lf 171527639580724) (lf 127553751547984) (lf 171527639580724) (lf 171527639580724)) (lf 14832738461) (lf 3277079)) (node (node (lf 963870385950048390) (lf 1130493675550572552) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 140747018469390) (lf 12819292335) (lf 12819292335)) (lf 7047274535) (lf 3375457)) (node (node (lf 15503515783) (lf 1130531059349127182) (lf 15503515783) (lf 15503515783)) (lf 5167996939) (lf 16577896691) (lf 9297942718657935556624))) (node (node (node (lf 110510650499205) (lf 112163608428616) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339638579221) (lf 1130511270958104632) (lf 31339638579221) (lf 31339638579221)) (lf 53332287348821) (lf 14020088513050138345532)) (node (node (lf 44531361882121) (lf 7084369475098456277038) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548459) (lf 140751985139800) (lf 1548459) (lf 1548459)) (lf 2089183) (lf 3162407)) (node (node (lf 10551960965571011592206) (lf 1130533257969762312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940565910847266820) (lf 1044925280483409956) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1621353597059760200) (lf 3285391)) (node (node (lf 1044936279761125512) (lf 137998641971220) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 121509793800333) (lf 139104664576181) (lf 105563585773596)))) (node (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 1130533258909286422) (lf 130304812884133) (lf 130304812884133)) (lf 16309199059) (lf 16577880247)) (node (node (lf 112710479093899) (lf 2080894) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857884217955877012) (lf 1044942876092203076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810587) (lf 141304359002305)) (node (node (lf 29139004465157) (lf 9372080995515052818484) (lf 29139004465157) (lf 29139004465157)) (node (lf 8389107765) (lf 140754334695542) (lf 8389107765) (lf 8389107765)) (lf 1990891) (lf 3350935)) (node (node (lf 123155906789520) (lf 1130511268005314572) (lf 123155906789520) (lf 123155906789520)) (node (lf 40136939708425) (lf 140750642266180) (lf 40136939708425) (lf 40136939708425)) (lf 13429720636300764741676) (lf 3539325))) (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 137999715794980) (lf 61026049777679) (lf 61026049777679)) (lf 119311307415701) (lf 17249001657)) (node (node (lf 7527046286980976582788) (lf 9372080982320913285148) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135801968418967) (lf 129752774836294) (lf 135801968418967) (lf 135801968418967)) (lf 6241820701) (lf 3547567)) (node (node (lf 47832447049751) (lf 9371900864724097204300) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 140746615816200) (lf 4362592287) (lf 4362592287)) (lf 15638241445) (lf 3293511)) (node (node (lf 125906229502117) (lf 1130484879860072462) (lf 125906229502117) (lf 125906229502117)) (lf 57730333745161) (lf 69826438291503) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (node (lf 167130062749712) (lf 91269867634726) (lf 167130062749712) (lf 167130062749712)) (lf 119311441748119) (lf 1153056760913395896)) (node (node (lf 96217938911367) (lf 9297978762848117375020) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639157) (lf 138004682096720) (lf 12416639157) (lf 12416639157)) (lf 6510338135) (lf 3440925)) (node (node (lf 1286299) (lf 1130504670667014152) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 738672807629848598) (lf 17114325167) (lf 17114325167)) (lf 7986798663) (lf 3539297)) (node (node (lf 11208532105) (lf 1130538755930636302) (lf 11208532105) (lf 11208532105)) (lf 13758980235) (lf 16577880243) (lf 105562780467216))) (node (node (node (lf 1006739467) (lf 138551887888456) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864341) (lf 1130522266074546232) (lf 64325255864341) (lf 64325255864341)) (lf 123709622509781) (lf 9445872513900345131196)) (node (node (lf 9731956877) (lf 9297978763947629002798) (lf 9731956877) (lf 9731956877)) (node (lf 1564843) (lf 1071984265065775208) (lf 1564843) (lf 1564843)) (lf 12986944728738600517712) (lf 3309863)) (node (node (lf 12819095703) (lf 1130537656016338952) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 1107975676206120996) (lf 125908377247941) (lf 125908377247941)) (lf 15638257865) (lf 3277173)) (node (node (lf 3154485291) (lf 1130531059751780372) (lf 3154485291) (lf 3154485291)) (lf 1062962225558880396) (lf 16443547861) (lf 1277980))))) (node (node (node (node (node (lf 1106053) (lf 98966650126366) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 140754333892628) (lf 15772016811) (lf 15772016811)) (lf 14899822734) (lf 139104664330421)) (node (node (lf 1155085) (lf 138552156323916) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 1071957876786708536) (lf 134702322573477) (lf 134702322573477)) (lf 15101272277) (lf 14093884496544902529118)) (node (node (lf 1543675923) (lf 7822320302841473335342) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 1130538761970434152) (lf 2056371) (lf 2056371)) (lf 17248821465) (lf 3277107)) (node (node (lf 10671595665) (lf 698136016963354636) (lf 10671595665) (lf 10671595665)) (node (lf 1026937276696404100) (lf 140748629082150) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1908937) (lf 3309943))) (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 140747555692566) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1089988771796639890) (lf 16577781943)) (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (node (lf 65425170178103) (lf 1130534361507938372) (lf 65425170178103) (lf 65425170178103)) (lf 1728715) (lf 17249050817)) (node (node (lf 117108525670533) (lf 138550679928886) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559213) (lf 639585919246123016) (lf 12953559213) (lf 12953559213)) (lf 7047258181) (lf 3522881)) (node (node (lf 1351717) (lf 1130522263121756172) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 17180524614) (lf 48933166964745) (lf 48933166964745)) (lf 139104127590573) (lf 3539327))) (node (node (node (lf 1543626759) (lf 105565196386356) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260774) (lf 1130533259848810532) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8117540287063797563540) (lf 17248985305)) (node (node (lf 9961448974183116652550) (lf 100066161770526) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925142) (lf 138005084799046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101305037) (lf 3260681)) (node (node (lf 100615985488007) (lf 139654889193596) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 140746884169740) (lf 4228243487) (lf 4228243487)) (lf 16443547813) (lf 3391829)) (node (node (lf 1324114368627269638) (lf 1130504671069667342) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 127557845983428) (lf 17114718439) (lf 9371648630159615164432))) (node (node (node (lf 1188989884648439812) (lf 112163071557696) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12148170899) (lf 1130533259983028262) (lf 12148170899) (lf 12148170899)) (lf 1108007568621101266) (lf 1040507)) (node (node (lf 1187857) (lf 109962706092076) (lf 1187857) (lf 1187857)) (node (lf 12953526453) (lf 17181925456) (lf 12953526453) (lf 12953526453)) (lf 8523603999) (lf 3490079)) (node (node (lf 10478164980977407000588) (lf 85221278613512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17248559289) (lf 747687703466000420) (lf 17248559289) (lf 17248559289)) (lf 15638257831) (lf 3178857)) (node (node (lf 12416491657) (lf 1130493676355878932) (lf 12416491657) (lf 12416491657)) (lf 44535388872717) (lf 68727329415221) (lf 9371900831738748370960)))) (node (node (node (node (lf 1204359) (lf 112160789856286) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 1130504671606538262) (lf 7315234859) (lf 7315234859)) (lf 130856783528078) (lf 69826975260759)) (node (node (lf 42334217707533) (lf 139652204838996) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996881045) (lf 140754334187576) (lf 103915996881045) (lf 103915996881045)) (lf 778333) (lf 9445881521099734106334)) (node (node (lf 12013707411) (lf 7896026217641687826484) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 1108015261108060268) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 942183) (lf 3211577)) (node (node (lf 15100797073) (lf 1130485979237498892) (lf 15100797073) (lf 15100797073)) (node (lf 1468229558448218118) (lf 972878680488017976) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 15906726059) (lf 3219847))) (node (node (node (lf 13221568645) (lf 139649520484396) (lf 13221568645) (lf 13221568645)) (node (lf 3154468879) (lf 882795697320525860) (lf 3154468879) (lf 3154468879)) (lf 48933972254741) (lf 9372058511608756486326)) (node (node (lf 112711552835717) (lf 7822338307344378200092) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633258007) (lf 140754334285892) (lf 65424633258007) (lf 65424633258007)) (lf 1663131) (lf 3162371)) (node (node (lf 954848892909928580) (lf 7896161336625625464904) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091061) (lf 882780299124572168) (lf 16980091061) (lf 16980091061)) (lf 7315693605) (lf 3227973)) (node (node (lf 1315106070263537668) (lf 1130533258238197772) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 44535120437257) (lf 1098997064119550032) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930598572) (lf 95667175669776))) (node (node (node (lf 4764917767) (lf 123157382692916) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 1130538757407031332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003002018649834291348) (lf 16443449529)) (node (node (lf 9731956871) (lf 9371900839435329765406) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 17181925446) (lf 1515577) (lf 1515577)) (lf 16980353237) (lf 3244303)) (node (node (lf 819742003734659206) (lf 698139315229851656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 738668409583337486) (lf 12953575599) (lf 12953575599)) (lf 7449944167) (lf 3359067)) (node (node (lf 15503581351) (lf 137998239318030) (lf 15503581351) (lf 15503581351)) (lf 127557845983368) (lf 1144045712696983726) (lf 94567664025616))) (node (node (node (lf 110510650499207) (lf 1572928) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308920467) (lf 1107976778201088038) (lf 16308920467) (lf 16308920467)) (lf 1108007568621101206) (lf 2056427)) (node (node (lf 44531361898505) (lf 9372080991117006307372) (lf 44531361898505) (lf 44531361898505)) (node (lf 94905178124558540946620442) (lf 1130533263338471512) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1827031) (lf 3260709)) (node (node (lf 14832345229) (lf 1044920334828765192) (lf 14832345229) (lf 14832345229)) (node (lf 11953940565911115726917) (lf 90165322760228) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1108016365787996326) (lf 3342697)) (node (node (lf 101166211170440) (lf 882790749048438804) (lf 101166211170440) (lf 101166211170440)) (lf 130305886871749) (lf 16980549875) (lf 94568469331996)))) (node (node (node (node (lf 872488965) (lf 138549069316126) (lf 872488965) (lf 872488965)) (node (lf 7315234829) (lf 137998776270870) (lf 7315234829) (lf 7315234829)) (lf 1513254010118275088) (lf 13798700558169410289718)) (node (node (lf 95117487743115) (lf 1835104) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759972) (lf 138001863278660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810643) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 140754334629998) (lf 8389140541) (lf 8389140541)) (lf 1990885) (lf 3391803)) (node (node (lf 15101075613) (lf 828747552983023628) (lf 15101075613) (lf 15101075613)) (node (lf 44535120453701) (lf 1153055657374416952) (lf 44535120453701) (lf 44535120453701)) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 11074183301) (lf 109962840309806) (lf 11074183301) (lf 11074183301)) (node (lf 4228243471) (lf 90165322481691) (lf 4228243471) (lf 4228243471)) (lf 102762974726248130400632852) (lf 16577896633)) (node (node (lf 7527046280383705464964) (lf 9298113862040845713436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 138003205521478) (lf 135802102669479) (lf 135802102669479)) (lf 8389402717) (lf 3350935)) (node (node (lf 954862087519248516) (lf 139651399532616) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564735) (lf 140746615734280) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 3211591)) (node (node (lf 12148056197) (lf 1107970729880502284) (lf 12148056197) (lf 12148056197)) (node (lf 57730333810761) (lf 1153051261475323992) (lf 57730333810761) (lf 57730333810761)) (lf 1135037413527748780) (lf 112159850332176))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (node (lf 4362444817) (lf 1130511269750145062) (lf 4362444817) (lf 4362444817)) (lf 48934106488855) (lf 15638143161)) (node (node (lf 96217938911371) (lf 9297969755648862617644) (lf 96217938911371) (lf 96217938911371)) (node (lf 171528109367350) (lf 138004279394384) (lf 171528109367350) (lf 171528109367350)) (lf 16980353181) (lf 3326231)) (node (node (lf 963870386419851398) (lf 747682759421771784) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292319) (lf 738671708118220820) (lf 12819292319) (lf 12819292319)) (lf 7986864231) (lf 3408225)) (node (node (lf 100617059360903) (lf 1062934733740933134) (lf 100617059360903) (lf 100617059360903)) (lf 1486246156249423882) (lf 16443662547) (lf 7084360451406527102992))) (node (node (node (lf 13490004101) (lf 116561655005256) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864371) (lf 101165472202808) (lf 64325255864371) (lf 64325255864371)) (lf 53332287348809) (lf 141304224719085)) (node (node (lf 5435957261) (lf 7896026214343152943150) (lf 5435957261) (lf 5435957261)) (node (lf 1548443) (lf 140754334449752) (lf 1548443) (lf 1548443)) (lf 1826975) (lf 3211559)) (node (node (lf 10551960982613777399830) (lf 1071941932593037320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 1062939679261327396) (lf 117111747322053) (lf 117111747322053)) (lf 1621353597059760200) (lf 3342703)) (node (node (lf 127555698213000) (lf 137998642053140) (lf 127555698213000) (lf 127555698213000)) (lf 130305886822541) (lf 16980549861) (lf 112160655638556)))) (node (node (node (node (lf 2483134469) (lf 100067101294636) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1071941933532561430) (lf 130303739076749) (lf 130303739076749)) (lf 14295916691) (lf 17114783975)) (node (node (lf 112711552835723) (lf 139654889193596) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 1130531062973005892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827027) (lf 17249067233)) (node (node (lf 46732801187861) (lf 7896107283534492270646) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 5239505895649074839560) (lf 4094009373) (lf 4094009373)) (lf 133056612319460) (lf 3375425)) (node (node (lf 123158188507292) (lf 85221546967052) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933703852103) (lf 1044942872669454404) (lf 48933703852103) (lf 48933703852103)) (lf 139104127639757) (lf 3359103))) (node (node (node (lf 1006706695) (lf 1425454) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 1130522264732368932) (lf 96218744414351) (lf 96218744414351)) (lf 134704738771093) (lf 16577798361)) (node (node (lf 1171471) (lf 6715398556030482104350) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 138004547862598) (lf 105015642742935) (lf 105015642742935)) (lf 8389369933) (lf 3383707)) (node (node (lf 10256777044238822162438) (lf 138552156323916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523358271) (lf 1153040260990173192) (lf 8523358271) (lf 8523358271)) (lf 16443613413) (lf 3342663)) (node (node (lf 125905692565637) (lf 1130485979371716622) (lf 125905692565637) (lf 125905692565637)) (lf 128107668906181) (lf 1648378493627318318) (lf 139647641436176))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 137999850012710) (lf 1466419) (lf 1466419)) (lf 122610110881943) (lf 1108019664322756792)) (node (node (lf 10671480967) (lf 7379562415175108132908) (lf 10671480967) (lf 10671480967)) (node (lf 12416639157) (lf 134150821412944) (lf 12416639157) (lf 12416639157)) (lf 8523620447) (lf 3490077)) (node (node (lf 1302683) (lf 882790748243132424) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 1153022669743390742) (lf 17114325151) (lf 17114325151)) (lf 7986798631) (lf 3195235)) (node (node (lf 15637733541) (lf 140747018035214) (lf 15637733541) (lf 15637733541)) (lf 1925323) (lf 16309182643) (lf 7527172381168909221904))) (node (node (node (lf 9597722763) (lf 139651399532616) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 1044936279022436408) (lf 64324987297813) (lf 64324987297813)) (lf 119311441764553) (lf 9445872513900345000124)) (node (node (lf 9731956873) (lf 9371765740242601426990) (lf 9731956873) (lf 9731956873)) (node (lf 1564827) (lf 1130534363923857512) (lf 1564827) (lf 1564827)) (lf 1585320401457348696) (lf 3326247)) (node (node (lf 14966579351) (lf 1107970729612066824) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 140748494864420) (lf 117111747289221) (lf 117111747289221)) (lf 1908967) (lf 3342709)) (node (node (lf 11745468587) (lf 1062934734143586324) (lf 11745468587) (lf 11745468587)) (lf 1062970472097464460) (lf 16443547829) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p23492 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x343c37f4d039a06324a6a1c559071d335e01880e701da335c5a74d4182da00c405a446f88de1bfa69fc53116f50fbe1f784b09a7b31e40344d3b808a0e3a69cc6190a3d34de0228d069a6b17641874d338a16325a698c6c700d134be38e87888f0f1d4c3c34d2d8d86018a695c65116fd344639b8c92992b011468880628abf2dec3228b7e80d7157c64a406980d200040354d29803a0dd2693c2ab0ea61bf468f421588a20a840aa420d842a08341774d258ca62dfa691c6db0dc93486103830e990b32143964d1d803a33a2686cb7516de343468e8b74877f00e41df4d1f8ac2072268ecd1b0c7e2df42ae8c969a37005400e801916ae2db421e853b077f0efc1c34c8b8552322c0344d198466071a68bc73d19fa071a68ac0451a2701a4688c6cb1a1f1c7439f8c929a1b2dbc0228b7300d21b2c38e873f1a0e342e6828b7c9a1305b40188c5e9a0f157422a83909a0b18e45bf42f3855209f463182f299cf339c0334d038e6a1e3436080669a0310f40974cff8c7a2dfa67ec7530df933ee32a8b7e99f312841fc4cf78a3a173a22fc5230aed117622f845d096133d6677857699e715dc678c38f19df31bc3b34ced85722df2675c235038d33a6298842d06e9339e365846f8e3a1cfc1c741a181ce03b45a78ca1048608fc65c83f707e2088c202832709d60682236c46d093e11ba672c41b08d5338e2ea85450a3d3386217837499bf151421d879299bb00740334cdb8aa2174430b845b16dd33660188cd782da328266ac2b105e5334e5bf865516d1334600d8017168521e622b8878999f157422d83908d93330c022876d00ce0b2e3a986c885930b2417d82ca999b00a407d8ca6999705540a9800b01a601ea367c7830d9d33260058007029d0bce2aa804d03910a7e08382a9039204fc37d87750da90a6e14f82f30535331e2778466981313cc23548d786ba30220abc31706220c4c46b415382ae003c0a94cc587b2101a2dbc10d025916ce2db85150b65020e206840501060392661c5530aed330639a8c92997f18c45bf4cbd8a92070265dc439096132e603f80b2996f0d541614151821a054265ac5130a2a173a3b7c71d0edd32ce2a08bf099631e34657c735071d086600f8219035932b60868132995704a414c4ca980fe0392653c07f016d32962b681da8e370bbc394871a8e171e2c3854ca3844608ac10080b4994301fc05a4c9f82c6057405a4c9d883a17823bdc78f0ef5326e100801299331a342e74c97808a31f264ac2ab0391324e2b0838e992301441c8477d8eea1df2647c265061d32362b5851e99170724644c7270d81321e03286eb8dd632163c786c299071e0c3814c818aea071c63fc7270ecd1c063c6870098fb0e3c63dc06518f31cd43c686c098ef0eec1d0896498eb07fc1224c73951609e450147498f161d223c9c3c1005e0e1a35cc7930d7231c63ab84fe98df1e3439a4c6d893a12bc1fd4c6b80aa01ea634c527075a0dca633c2790a52008c0d74c658a4e0ec42bb4c6385aa1bd43c6870c98c3181c33f4c5f821a04ba05ec4f906be1a5205cc0b9001202f262ec4cd06ee0fea62dc3210b3619d2392c7590eb61c92340c66b06a613b435186930ad20ca4264868118b3162c09b4c5589da315262bc669099e17e43414c558cd61a8c629c3530d2931460ac84ff086205a2627c4d30d011ace1ef866f09ea170434a82fd0b2504de334867f0d02175429f851e826304c40058136870700e41c146b1800a1acc3584c4d8a021a2c625cbc30ea931261ae8696870314ec1c04c478a9e15e2622c5290359132e0d184cb0335310e136830e988313341ff4c3f84ca0b1261cc17b1872039261ec039026530ee614870e987300440a84c378f1a1d9a5ffc15d17fd30d608681548d2f19ac34b47118eea1c42619c03b00250fce2a083f3071130c626684b093b707fc11049d993b627642584c2f98521da2616c54900760e12398c7530e6130ae0bd814f00220392614c78f0dd5309e087830e8de7043401b829302651ade35b86f2810b058c04248a5811a023c4524c258eea1d325ffc4b105f205c2371cbff0dc5308e2638c0a850f0a1c2a385d90c1530860d98012982b30543714c1f8b72092a35fc6e30d7e1d542804c1d8a8616c260dc66b03b615ac2b68696983304340a74c178b9a038c1254c158f421d52609c1270246004a608c0e3181f07fc1254c0d899a111a605c3d907f5302633584f50b9a1a52366c7830d991dc63c18770980f19a43404c058f1e1cb2601c6db0ead30065e5875697ff1e843c84bfd8e621d4c3784bfb864e2f9a5fcc7090f161b725fbc2ed0b0e1982348c66b0d212fd62bb8bf38e5a1e3c3b44bf18b1616ba3cbc7090f161e5a5f7c1ff048d2fb635d879a97d7021c2ca8be6825704ac1bf844e97d32f0c3c84be783fe089a5f2c669066616ac3414bd38cca2f4a5f1cbd506c52f8639086db8f2a1b6a5efc1b1065608825eec1170bc611225edc26517b307fc195830e97af0564261816897ab2f2c3904bd3898619ca5e8c545070d1c9e3c686f48d7b1af43934bcf821a004a5e6c41b08912f2e3ca879297931c7c5e3c7a10dc52f163d286e78eb61b9a5e1c7a10f3d2f060438226977f0cac11146df8f3e1e8438f46bb8d761b7a282c15909720c540b4450387b60fe2247c505091e140a5dec3df0809) (q (ReplayFast.packedGroup 6 0x117c6238b6d0a422dec5bb8b790886162c61e85f3191908f63b9805701d20e942a983911a0e11445be8237858205520c0c17d16de334c0748553047a0e541cd8b6d087a0e0c3b98cdf16f61e4c289854103022d9c14f8b5d00560aa46ba86f50f1a1c3416a827316fe04cc31d8105046e2df214fc02b00aa0a7c03d418196ee06043b9802b01d2015c03d80e70ae61d9c3b5878d0f061e04381829f16ba1b5411681db0542336c69246d58ee61d3412c429f821a317c00980a709aa0f741ff423d830235fc07441818ee603a42908527030105f65b7823d02fa2d5c14f85d599fe2df214fc29f01d111be1ec83fe841b174422d82b1041908f611e8b7287e308d464043ef8b162ef2153c55308dd0a7e1d284551a0e1cd43c6874b07e108f667d817d96de05f45b98b6916ae03a42a982a716ce08f45ae8457053d08f65b9877301d2154c5ab83a516d20a9c5b3861516da00bc6938b7d147a28e436a878d0e961d9c2bb8d1b08be14845bd8b77047a1144232846308f610a41f7423d8baa03a42a98d7301d2154c0a9817b169e08f45bc85690b16147a36ac0e90aa632ba153c0e9074a2d5c2a9877300ae0a9c5be856d0dae2d7422b83910e7a1cec3a987750eda1b5466b82a11ab6329236bc2a716fa15b407483a50aa635c46788d5a8c2b00946328bf307e50a9e07483a51a0e1cf43a9876d01d2154c2bc80e882fb05f442442378ba20ab422d820d827e185c69786d682fb2d5c5b4877301d22dbc1cd8b6d19be2dec13e829b0ae207c4692877301d22dbc1cd8b6d16d2337c2b8860d0cb61dcc0748b6f07362db466f8b7b0ba20e54017805700f611cc2a98a3b146e141c68680ff109e2d0c5a7848f0eaa1e843cf8715041a21140be82ad16b9083615081cb05aa20c4389823704721c743c486150c2e138c345417d805e0e5402b807b01fe343442282a5054e083440e817d09021e4c28985411a22076a0bec845109a054c309817d02fe215460d85cd081131fe63f857690932dbc4248b6d01d2149c6bfc55319e521263b98cdf078221226bec4a708e135ee27b8d7987b210123a3c7950e8d0fce2938ce087df0e241f983ee99770f7c2d64441888232ea6bbc0e90aee149465f4d758aaa355a6b9c2a108de347a11ecd43047a345a6b8c05d058232926b7c553071d356e0748c651ab62db26b6c16d025935a600c806687e30fc45bd864916fd359606d80129ab703a4623857716f214942e28ce316f5352e22b8390997f32fc5bd4d3f8aaa3462698c5270a9e15d2695c0f300c934965be863b16fd346e2928cc29653154c678477396de2ca402280e90752154c3b9838e9a2716342584d0597e6330a3b7c6cb0ede15d2681c76f0d9531262e68c488ee703a41d485530e7a1cd43a9878d0eda1b0403380691a96117c5bb475f8b7e14443b9878f0ebd3346026829e989b13342244b7580720e1c1c284410819157e26f8c4c81d32dbc0748b750abe195c668455f96de340c0748b7316ea0e9c5948b6903ca2d9c02885611a0a2df422a82ab00d61bfc38e87890c2e17442af4d059a0a2dd2206c3d90961102620484a10819340e6958b7499a32dcc1d381ed165133063808258877f14ec1df477f8dfe17b438e877e906f00bc3c3c0ff00f51d3610b8d0d16850efe21e83be8b3b1e8438a82ee8863161428f41819a7e1e4c5b640e996ea060469280e887e310c423d42d989d61422074cb6f01d2015c5b3856116d201545ae803d05b22dcc22b83f085b3015c0298055078a2d9c5b48b5d05522d3c42c82331ab620da074cb6916de00f40038b290f0e2dcc3a68b671a4e2df46818b5d00b22d3c31c8cd101ce03a46608b430f1a1b04386806700322d5c0b6859d0b6e0d8413982d899a32dbc6688b289a07115c6b24cd1807a344a3a6cb2900b62d3c0768b6f16521e1c5b9805d16ba115c003800f1a0600646688b5702da04bc214847b0e9a1dd46984d0396de2ca43c38b7300ba2d7422b803d1ad2018a3c3c03d0f0e01745b38d1b1a051e1e5b4803d16ba18fc3258b7d16f6157422d82ad199e17443c34d6b8a6e162c2d84d698d961c7439f838c9acf0aa468f4d0b805601ea227c629059106060c08b2916ea3494685444b8896125c2274d0b96de07945b38b691ace2dcc6858d2780a2349a6b3c63f16fa07945b38d0f80a2343c0354d658ac20fc615483f090932d5c5b48b7b053609f44244d638c5211b2676c45108aa33b40aa4d6183420e426afc0c70d9e1ce26aec4a70942119a1f8c3f10721356e65b835506060912688c1ff04491cb6396878f00a23442380c7010de93436014810100f506065ba81811a1935662858d57855207226aac4071aa7129c2334d4d806a3532286c50d0a16116c66782ad0f0f1cf43c386169a7f10f421f8d3f16d9353e173819a9a4f341c0d0806a99fb0f64205459d806205b462f819b034a13140bf8508830334945b78d0516fa2da402281811a9e2d9c693873c8b1316242ce4cd7820e04fa1fac2b1199e0fc668f81a199fa1cf20c0c04501ce28f451c80ed01e62d3c5a1807f1a9e1cd43c686c11aa2005400e801916da2d5c66b816d00260fd41f88111096206040d08ca89aa301140334d4f8aba0e3a6a6c3f70709352e0798b43003a00645b68b5707ee335a6a4c3f507e212c26a3c17b02a5351627784b09a1f) (ReplayFast.packedGroup 6 0x349a61dcd4d04f630ea012c0250dd601a26c8c0271a9a2ff46744bcf80b22f3a6c7c10d186536362b081c69b17349c0798c869b13043c1384d8780b6324a673c3a90aa6011400d8ce69b0b006c0798c871afd2d9e2768692886710cc5b34d8384f206a26b0c5491ac10a7e29a829e9b030c3c2ecc5d904e135fe2948d269aef152401d83889a370b2c68d4d758aa60ea400d85290edd35ce294854f19ae349a6b3c0f300d1358601d83868edf1dbc0324d0987c60dca67fc03102da34242db842904e633fc1ba4d5f8eda0b2c0344cf3851604b2675c54f19e532c665886e8947b00e451e455b8ab633aa6adc065082e1d043624d4d84f635326acc3e31aaf14d41b94d4d8a6606ba427c535109d352e1ed85929a8b09941634c3b98760b526a1cb770d8131f60328c89038d15662ac8045002e03d463e4d3f874215d2397c0f70e5d2fd65fa83729a6f014c697c0fb00f5349e00f8211035900960128279035d01360268d56985f30bc2bc4d25804e0e6c0d78c2f1985347e24a846a9a371db42bc4d1788363512688c4cd08dd3416013853519c209e467fc7330d6e06ba5bccb790ae933ee014807a99eb115c1cf839099db00b403d4cdb988a335e61487690ae9334e12887ac999713bc67e4cbf80a601ea14fc02706ea06bc214829e8807010c6b443fd87fa12642014caf8ac2014411a878e977b00945de4c9d8a4e34143c94b4f8aa60e841c7873918de1d043b38b4e9927090c2b581da909321243c94c7f86ae0b1a212c4250bba045239dc73b071531860278d4a98b717bc28f4c5587c616b2629c4ff0e0e1d5a628c04b0f0208e46af4c4f84da1d2a624c2070a3d311e25284af080d30e62218388986f14642d64c2b89ee0612397c79307ce1cba5f2cb790f292f6e0b98bd389f6067a5e8c3e518d12ef6217837096ff0f641fc4b7d86b20c3a0b2c16509f6067239dcc250e752dee0268d7496f31d9c5bbcc6f0e692dce3b4857896df162c6714b6d87b231725b4c5250aed1e4e010879296cf14c41ba4b4f882e15d41f18b4e96bb13dc1ab8184800b00140634b57805e14ec1c24b4f8a420e12367c267022915ee2858372800b1b3c0024447888e129c1fd45798af6142c2bc4b438a8211ba51ec44317a128ee27c818494730f740424a37946628d4258484f87ce0dca426c4f719891cbe3978741082d21265f98794906f0f8c20b47a1809234fa3cfc555038d1e5629385748f270f9c634478580961e123c7cd170e691e362c2863f0c96178428f478b893e129c20347858e6a15841198d168f0712543ba477989d633123bac499080d1d9625c8c508d930ea436443f18aaa0fc23b1c05918551d8602c8c38846f017411b475b874a346a3acc0431a311d4e0268d5887eb01441fa475180a2359a3a7c66518b51ca63348c608d031a0462a412b899a04aa0b4c15902d105e60ad817882d705640b5416782b2059a0bbc15b02ed05d60ad81748d13199c34446878cce1a1a339c6650ce519d633286748d17199c34543f387620fca370c7290dc11c763ad87588da31c7436846cb8e3a1b2a1ebc75307ad1cf63a9873c8e871de43a147098f161c22383c7950e0d1c163ca870489271e8424946b58eea1ad23a2c7750f091d063c1874484c71e3c13146af8f1a1aba288c7650a211c663b185108e2f1d8428844938e9e124a383c75109250f5e3a083d685df1c6417747058e2e0bba131c70504c51ad63838262800b1ad400246af8d5e00123c4c51d0b5d1e060258d428ed7014468f474d874e34da3a5c66d1939086629782188e6b014464947158cd2313a381c66b18a504560b081148bc319b42f0468f8cd61a3a349c66b0d251a56335869482e305740b845938cde164a33fc6690cfd19f6334867c8cf719a433d418582be0612341c6690d051bd61918bd28dab13d462440bd8cd602f211ec4d317c905f618182fd058903a611e839516de03a42a9817d08a20e2c39e87530eda15e20bec23d16de05f40288b6700962d3c3b986d500aa01e40bd8c390396054a11ec6f509de11445b7817d00962d3c3b986d500aa03a43818b73047a1c4c1cd883716d91c4e2a98cf507151c0e22887730daa2dbc0be804b169e01445b380e90aa611cc1d2838b0e7a1d4c3b68cc318ca311c2908b6d16f200bc12183871ae21bfe20d84668deb1b545b7817d00a22d9c3b9805500962d3c66581cb01fe1dcc36a8b6f02fa012c5a78055187118561d886148457155463f81c8844b089417a822a8daf126420546d596ba05f40278b6e8bab15541198c8087e700941f942158aa6085461b8cc28a1b15046a6438386aa2f6a11bc10d046d0a7e1398132847b1dcc07485250a4e2dec66f8b6c83031c7437f417d847a03a45b7818116e60e942a9829f02fa2d7422b83910e7a1d4c37e80e919aa17520bec29f01d22dbc0c08b73074a1dcc0be802b0aa601540868ced07221cd43c6874b08f610a41758132853f08f40748b6f03022dcc1d2855316d20a7c5ae84571ac235d214fcb6916de06045b980e9074a08f46938b7d0ee605f42a98055021a08543c687671a3632fa10ac6f50e6a072410a8390847b1dcc5b381e116de06045b9817d16d208f45ae80e90aa60e9422b83910e7a1d4c3b68cc30a1a35dc5be423d96e62dbc086823d0e7a1d4c3b680e9074a154c6328cc31a36))) (q (ReplayFast.packedGroup 6 0x77c39a838f0af6295208dc5591549024e04986c118de1c9c108820900060974044853702360dc42ac88ab1492162c642c5af12261cd4515491385ee127418284ab19e63232455c209095e0584252849d02c630cc1fd86b19ad610121b8c211041212bc0b0849d02c628cc61983fb1ad62b042ad81df14b1046e12e8089008a010c52c81df14650226257816102ba12740b189a912de2b5455c80171c2a0e8c0228e0d122608445208c3307f60f2c54e88ab0112004c01b89fb1a5a3014358811b06e1244e4d4896f15aa2ae470a8e0d008a0e8c00b84af02c2057424e81631c26290461983fb07962a7445588e3002600dc0dd89fb1226047c0318c8506e1384e02283a3002e382a706c0450746005c0b0816307ce2a746198a411c1734cc6c5484f875e213a6fcc2210b65367e2738d9e99130194644855a99e717bc2f086390cfd213e6c98bfd109d31460b0815d006e33ca4e1c99514d2296462889c29ae7005c00e899a8d571aac0ce47dd8fa6334c3ee4c9385be0a62326c6530c9a19fa366c2f7093a1b32556c01b002e264254cc651130527fe4ff839d07662ae47098ab493ff2a4454e83a71532194455642b592ce0e844b1425d856a05840b1825d18661cbe37683b51c191bb64b383ad12bd097615a815d02be1cbc4a4895312ce08446bf83b701ee1bb44b58c8304ba0d840cf850713051cbe1dd83a915610ad63978e151bf2005c4ff8dfb0ae212bc252849d095628dc6c28d73008600fc0208ac114b227345098c93056a07e2704ca911aea28ba4ffc0171c2a05840b18c3313fe38066fd8a9093ff005c4ff8ab10aa6382a4ffc9ff0f2537f604486ae9bf338540b08163133e37e42a980451866266c00e8e089bf326444cf8d75808a35d2397cdf912be2524397896687e301441f84c5180fa03ac6284df99292000c184816105ee058c619822112a608446b989770b1615040b081630b62239c1bd80129bef00e42db4a6f9bee15ac2b48a6e9bef2c542b68a689acf01141c8409380d2359c0494d838b1632325decac9159a18c45624aed8aa215da366c64b0d9927fe39986cb1acd23a62c5878c8d9b194433f450b88aa31e2001c0031bfe1b344b9802d05ee0c24113850b154226b46fb8ad9093a12bc20083e710491b360018dff0a162a844d6801501e623a452280370d9a2be46fe8abc8d9b2a843668aa113fe360c3618c0508662c2c32589ff15422bb46fc8bbc9b0703cc0328045157923a66c986f10596359c366c3af15b1142e4d68015007600bc01c8df7148a25cc4ff80f30a16005470b8abc8a1726b43618c29035a35fc6c1853315f22a0c3268b0a800737fc17b8309044e000c36682f70612089c6ff80030a16085c17b8309044e1dbe257849d07fe383c4b346cd8a1612bc24e802f080200bc10b8e008a1712bc24e8949005e00b42008df71c01000e001899f000637fc00a809300c226a44d183a3008a019464b86c30a161584614899503be37dc0d68990812703e44d14061808a148c1d485530edd000e0798dff002a23a42978d270de20b2c70b852f1a4e1bc416586ed0d9a03cc10b801500c2000c04983e91561385e02280609c2719445664ad195a22ac41dc8ab495a30e8c1d38ad091d3085c17b8309044e12bc0b0849d02c623a461984011c03380441248e9842e0bdc18482271c2612bc24e83ff11d1385607c80f31345332615a8cc89c270fa40744e1189c237a2707c3e910491c0612c8701038d38361dd8a949c170114704c0651a061e52703c4af094a10126fbce071bee26b2703c211042e2912702ce05047208cc5344e05895e129424e84ab138608d44ec4e03867a0d8a700ce0107d20f944cd4e0193460fac54a4dff82c2058c0094dfd876a37ee2a98c969bf30f9c56c4df784262642394c4cf065e1ca26fac09102d51c8e2a0853f08891c2e2798629029611aa159c33905660d8c38587228b2319bc2c884b09bc3050c0a480128e0f137c333815909721c1a149c2931bc11816102824a8beb17d4302851e9be712e40454df18972022c60184fe9bdf12e40458ded980614026f5c0ad02e1128625384a108d537a60bc8de7982a13fa6f2cbc3178e0d2c6e981790b7202fc2074ba589de35f4207408b863e022c0b54b9f87b2100259dcb9f16760e745d24de3866a19fa6e5c4d71b9537862a381c09bbf1734124424d8c4213c43494249849a0bf41244ddd8c421b526edc1cb059137660e58dd782fa091a67bc4c919ed375621181149ba70d2c273868a9ba30f840424da3822e368a67bc6a9180d0a0628d8cf68417082c1404c1f817e307a6e7c5690b9d37362a385430d05372e19a8c068e9f12fc3a74dc98d4a371e2fd867e9b8b0f8406580849b87075c65b4dc1867e1a226dfc31d0bd619ca6dec1b104ce0a526dcc0a11b7136ee0ff80d50b9a0d741254db9812e004a6dbc1b103dd36d613282989b6715041c34db186661a94264867e8f2f0c743cb86729b5f2f0c3454dad84d6107c08a4dab8646130c6d4c5950ce9369e0d882969b4b106c2344da38bc60a626d0c05b002513f63cd871d09f9367e1a58689178a05e23cbc7970505367618182229b37184c344479984c216723a1c0d104950fb63cc874307d9366611082030b59365e09c860d058d36560e5824498f3010c1d3856100ce31e41c84d938a6a) (q (ReplayFast.packedGroup 6 0xc4d6830905ee088c07e87cb895e057424e8163017202cc01a83f88dd7000c4d684af02c212740b180330dd629943e587cd18662a841fc8c9f157a039c62380fb12e6007464a47cd895e1294203805312e61bac5328abd0f9603e468a47cb8f962af41d081eb15f11bae25784a50dd6016c20346eb895e12942038003135a058c019849d095e058461983f901eb03f464f40038dd6275c043800314ca016c010400381ea000c3e5c79512e503d600189730086005c07a87cb00c9000e37589d7010e000a3e5c6c118de1cd455e479587462af23b7c4e702f1000e02980028d632b0450f8a690d622bc2380c4c3064619d2166cbc906c50ad60b0815d1a010ac617b83090562089c4a48973042e1dba158c2b100421bac4a6896300b6255c02c89511292129417f830509560b34108895303d2256c16182a90e020ad44b5846908ae248a380c95706120bfc4bb8247046a23ea166c0210dd6253402c895100b6255c4b18093007a129425582cd12ee0ad44b5846908ae033c3f442b5856a0ac2166c2351982156a15ac3050956158c47442b180421bac4a6896300b6255c2b0805912a22524049896f056208d44bb896707420fd4424897f12be15a415a858b19c625ec2928b78856b259c4a484af06120bdc24e822712e60ffc10b8e0e8563253402d895712de258c2b08059007a071c37b86f90e4e301464187670f2a25cc0fb8701019a0ac415a89670ac234fc65787930a4a25dc4af897b0b1615a467142b192a2255c4b184a505fe0c14255897f059a11c422d82b111ed1c064a6805b12ae00f44b18561038e1be4641879512e61bdc6148d7f12a6150c003815d02be1c041048d4f03811c064a6805b12ae00f44b185610e011e5610b82588dd702fc623413582ba057c0ce4093812604d470a89488d63115c63c4135812603dc0798966812700840298093130e03dc4e8409381d603c44d14089804e14d43758d92804302240498021026a079456a41358112024c3e58021152a149c4d181dd01d2349c614876915620e6c2a987948043022404987cb026a07940ee86b1153a290455c83e70042084429a81ad072e1bae5fe83728d6312bc252849d09561ac4375879310921ccc2a986b71afe28da375ca91145e154c6bf852919ad1ac61d083ad152104d604480930f96266c17b830503ca07840ee89a9132e26441d68135005601dc4c4829504f2245a09ac0270a4e0eb40b0815d133e154c69f8769180a30a41ba81af18ce10a41398135131114c661487690ae5024e37582f7061214c411080930d62267c3e680f70f9d1f3625784a5093a12ac4cf8211146d1f0e34c867e8dd712bc252840705ee0c2429882210126022400184af093a1bac70388a30f960fec3e183a1072e2a723e1c0f702ba37fc03b80ff0fbe1f0c04887cc8f9705840b187ca9147000c2c582f7061214c4110808902c2057424e8305095614dc6b58c6d0b5e00bc1e18db30d9a07b42fc8449052e04b2375c16102c6265437587cb18d91bae0b081630dd6266c3e5c02f00251bae2b08397195e26c46b58be5135114c60b181610a620222049cab114ba268c0448003095e0c2417b84a502c6057c02885610126039c07589d101ca1014116858b0dd6088407481c70dee1bf4614873d1b26349c39a8a950a4214cc1ca802f1b6616bc2fc8ade8dd71584028816102c630cc54a81c70dfa1cf439a839b03d62b52049c0930d63022425784a504bb03fc203409394ba02240b0816302be024c072822d04ba14c6016801284bb158402889a3011205840b180e9038e004c37b802f1852364c54a409394ba268c044830902c20bdc17f8163048a27441198013005a088407482110f9502260498967156201143588e151346097404484af094a10142988c9514ba077c70580e88a63024c558896704ba0224001830902c20bdc0b18ad1073a1b3454a8c330441024e001825d011212bc184816105ee12940b1809307c614c470a86b1080a35ac1108c3313fe077c37583e71522213e64a8a548dd7267c64a89948d6305840b18aad186635ca298c09307c609740448003095e0c240b082f7094a058c4a483e712be30cc11086b08127000c12e80890a6e12bc0b0849d02c6024c4a489630dd6254c61983fb12be00841cb8e070b1616b44c1867712f614c41b9872b18de1cd40ef89568dd712bc252840505ee0c240d382210006097404485370b1616bc489864d85ee127432681ee8d9b14dc36640938006097404485370612058417b816301260e8c1d78ad1152230cc11086eb15821b362c586cd0b5d1bae25784a5023716e420240939c2a024c4cf804502c2058c08d8991186635cc4cd837180ca1b0c6028d3306e5046e022801b1ab5024e12e8089000612bc18482f7093a005c1b881a7109e088404983fb152235ac08d409381260dc417b8309034e0884412816102c6004c17b8309034e088400b8e1502ba00e41bd837f1146239445589f3023e01a437581a89157005c0228e0a86e309740448003095e0c2417b84a5093a12ac1b88221146e011400b8e150a6e15640328a490d82162c6378c8486e3005c70a825d011205840b18c3306e22a440ef81e914b229dc021857b80ca1b0c3608c050e4e0dcc035853117790dc600b8e15008a31ec022816302c230cc00b8e1504ba022403286c3180a) (ReplayFast.packedGroup 6 0xc51982b515220fdc07a8c46856b006c03286c3180a05740b187e90ab2355a077c05f0042024c55880ef007a000c0128537133e005c03286c10e4e311c02d8a590ab62b042c585630b5a127428f40ef87c6008401e809300be267c00b8d5a80bf017c00b80ef012635cc55689a300d21b143a082b5106e35da15ac02501de017c00b8019131235cc1df89a5008a024c03486c118de341c4db85650d8e30943938003004210a423d8457131a26e402c805d0d6e12aa077c0030876017c00d801d095e12940778a2f07ee1e3c64f40ef8006009421d805f003a05740b1821f03be02ec05983f714aa1e1407e89c880bf381c3cf8003004a14dc252858b0cee16b42d783e307ee082410f80a900be3314121837101f2297407782b486e301143f4884e8487058c0af824300b6039202fc04500be1dcc51780f906e119de21d879f000619dc25784a50f1d19de0ae8163016a16ac059464d8ac6162c6ff849d8c9a162c17b849d0cee1a3409b479f8042009400182ff1c0d12ae4e18e051b190bfe29b858b0ac6147c32684a505fe0c1425586190d2619142f0464d895e129432685ce8f1f03f4203473986e62ff40d646b7895e1294451864d81c2101a2acc3e30ab110ee70380250876159c0038021000612bc25286b70486101a21dc43b000e00840198035002a000c012830902ba0bfc52a8a2b14b201141ce8e070ac61adc52e824501aa03e403287e90d8608246028d59017110ee0038021038600cc00180250a6e017c703858b0c9a10ea397c5610f1d1be637c839d075e2ac237cca9107462a5235bc53705ee12742c5851f0b9e239421dc5ad015e16ba219c7b1023e1ea212cc0fd0815009602f800304b200941ca850d0e5e009412c8003072a143454e83af15a90a4e0198012804b0a4c12c843b153a0074001815d02c62ae402280251482087c01980bb0d6e0f8c1b84025808a10ec54e86f9006227ec35b8535008a007403280250d8629fc602843319c22c043278ae88df310ec54e8535003a05740b186b700ca1fa43618209180a342405d46b781f22b5221dc00302c205740b18541006a0fdc28683890176327c104821f01ce290400d843b14c2004c55c803d00b6017403289d314321b0c3608c2918de06b43c08ccf0a662bf45828a6f10f110ee00d80e700be010c03286c3185206b42998b0108760f3a20bc0f91abe15e2149c25900be000c70386b70002005400e801b0032096c2a9841701f21be41fb8e0913de087c1498aa919e22da237cc15d02c602ec10f8a2f13ca15042868389087a0f3a20bc41700051ade02f800302ba058c37c87390f9a039c05a80b30f3e082410f87330d6e1dca3e6c7391bf62ac23cfc3e311560ad239cc6f901f21e7c3618065007a011401fc03f0e7203f44e6479f81f2000c257815d094a12742558163180a30a43cf8e0118d20f8c05d8209043e31146fd8a368f3f03e402f8003095e0574252849d0956058c2a083f70a1a0e2405d83cf0876082410f8c45146e292c02285530a4a01946818d3e8df3000c003803500661f3437c83e301461e7c60288ab15220ad451780f91ae91f36019800700be12bc252849d09560824050879f1852311451b8dfb01f21dca3cfc7390d861cdc03280f91ade2ac239cc16302be0114021803f14b2273412180e48df300cc018803502ba057c05c80e70df21b0c03280450086010454889f3146629645098527004a332453b46f99c1230142938dfb13e628cc012843307e629dc562864f15691ade35b8c448d6332c46224559841202ea20bc2b502ba058c05d821f01d10ad61fb8a9484b712bc0ae84a5093a12ac0b18a3715220fdc10f80ba84b30084623805b04b21f3412d899514b229a42ac8a5c84b70084623805b04b21f3412d8059007a024c2aa82b5002e267c4c688e913620fc46458525132e18dc4d942b5804200f404980650d821c9c3cf8235004200f42aa809300b601645608a1f0d620fd46458b150c862a1a12dc021007a024c4d48a6115fa005c64442598042311c02d80930f9a096455c89a914c2005c64a4259988e1f340108059007a001c04982590dfa0b2c39e80651ae6005c00c899f131a262415a855318c2269212ccc470f9a0964001858b0042016402d803d01260bdc24e825b0aa6325c1c78d73002e1ce42a089a311d21d042b488a3026e315420b425b988e1f3412c80030042016402d8a5914263354564856911462b3212cc02100b2016c01e822d019a096455c8a5904b61e7a12cc021007a024c12c89a914c2005c2b08c7c84b3008401e809300be057412d879f132a282c6c2801714561f1403281f70d821b146288c8313d209640838dfc84b7024c0ae815f0df2320c0cd836104b523a64d4898d132a26dc1d483f491cb19dc45181368cef129417f83050956178433b86929157149c1b948a38b16326243ccb6f16011f363e683a907462b523e6cab907762ac23e5c007005200823cac053080d000e0018ad88e5b11a443c46eb86120bdc0ae8163016a02e4019822281df1cb46ab400381de000c4d686eb06120bdc11181010f9503be3e689d712e600fc07786eb148a006c3ca806511461b0c5418c291a9a2c2c55e8c970aba2c3c3188b1091472af43758a4500361f344eb80ef192e1574587863d16211fa629a80270fbf321c0d647cd8dd6)))) (q (q (ReplayFast.packedGroup 6 0x31b61918bd69457108430d85f3145531a61ec8c24958b0d2c2738ac51ba52cce1cd8b3296870d2c5a14c5584ca0b0a5e4c087179115ee19184c30af5314652a8c2a987316b465146d7892a1b5a0a7c055029d30d62038cc5197530ce2b28696984b13bc20249a789a2269a60fc5b90811306e00480e49823109c2584bfd89ea187c252869489cb13941a584e3027a2b125f2c285061d2f2635d864c978b01540aa4bbd805208825a1c1ff048a2fbc05f85b916861dba5bcc00b02a92dbe02b8ca496d3009c67f4b5d9a160a6a5abc02b05352d0e5e28dd2962b188c35b436b86d610d2588c5a30a3d2c3e07381a2961702ac1104b058c52052c16349d389a2274a1f4c4bf07d219d2580c78b08d12bc61328aad070619b45784a4589f20d7c5224afd84ce043414a4af9862e19ca578c26507060d54337899695d315a43174adf8362089256cc5ff03720a6a525c5cb150e10222c9c2070b2529165258a4513ad2b5618a83c495a3161c3314ac993721e9a3b9c2fb06061dca562cbc502ed2b064278d9702ed2af66b08497094e1002554c33f15512ae66e98c1f0edd287e2e68a1e956b0bec14a4ab18cde080c1874aad865606f42ff829693e7139c4f94aa98f221e74552c7cb13712a863118a3a941702c45054a9d836208a254cc1bd0bfe0a6a52ac0df14a92a56261867484bf097c2ce4a91868e05e2543c0e11ac92a0e0b0826717b129be261832314de05a2517c0dd145d29fe0928dea94ef07c402b81f8936f030c1a389b694df2fb437a4a6989b212c2532c121024a004a530c32d195529761958303050a088252cc1290349295606c8012949735c460d805b06e12926242846c948b361c60d805d0309290626a846e947713d43494a3386060bd414b4a2f81ae004a515c2690bc1287e1ae8c108b270f7c2c94a1984ce004a509cbd904d2147a4d4c4cd06ee26a42224a0b89aa05c2316c6db133d18ae316862a93ff312418749fb84d20c3a4f9c0c302f127be01a838893d300440aa49e5816206924ebc4f906be1a5a4e9c12902e127462e4851e8c5718ac28f49cd8406352a4cdc4891335272631186d493870ce45f149b98d7a0d8a4dbc4e502f126ce058846e93630cc40588226935b04f427281769353129c1fc49a7865604a40588170934b1224094899a934706e40fc499f8986022a1bcc3790a95266e1bb844a932f147c4ca81d90589265630e86270a3d26461328c7e931b06c40fc498989de102a4c3c1ff0445157e333855e834315840d0498387420fc24bfc3a71aa125ee1d08cea92ef14d46924973874232724b7c5531a7d21261d6884891cb1804472478f87b21e3a4b5c52515d9017e299805e88070cac6d343bd877a100a4b3c04f19e9258e0248d1891f70c7c47d484f89ce213a271c34509c5257e2758cfc8ddb13ac37646b1865e1ac2326c3230c99187e27a861e92b7131c2374957804e355a4a9c0511b1912ee25d8dbe87670ecc68e415180aa05424a8c04f199d1ec627b87b085271514149494f865233da4a6c4d71bc525261e18b56924700ec65e491386962f1c5e184e7109e05dc306813908d523ee2608df491d3049c0b848e584ca04a464948a389ce1e445e38bc302f221e611c8dd2909f0d2c34448378646130c36d8bcb02d2368c37a47e9839632da271c4e31b351f3627683590d251f2e2738bc7178605dc1568688878b13041e247b186b6038c0c2479f89be13fa3c7cb4307f51dce133868c8e830cac0ae80a50706126c0b8473989ba12e427f472f934e269425846f982962d72376c4c70a111b361ec84d30b560ffa364c4ff0d8f312c34446c586aa365235bc4f906be1a4a358c5fb0cf91a36123824b00fe368233bc32b05d606c46ce8da68c9b130c0b5461f8b8e187c347457b82d61b843ce86748ab3016c65244af807211046d944ab8b561c52252c5c10a3d127627d81a288771afc0bc43c5811a05aa1dfc61f1a710dc61af8a3a85ff14fc6c142b5803a149c36442b181fa336214fcc0518520a7a149c0391871096e26683d91a2d090e02a8c34834331840d0804c81eb05840b1829280bf09fc0d740258bf219fa001cc47004a096c07a896300be25ac02c895100b6255c2b0803d0006259c1cf8caf19ea0fd44bb873f12fe06042b48d8d045a228c4c140f580be009412d896b0562057c07a8ca9045a259c121895712c60e7c0d3424381ea090c70340f5804a096c07e82b081df14d407a405f856a0094077805f00060ac428686ed12be149c4b18553095e12944b38d3f0ece31bc20284070e6a03f4121895680bf017c012896f056b03bc25784a50f2a343401040ef81de096e3e584af094a1e546ff41a780a21cba07ac0270e7103be02f8025056225bc4b18553072a000c0b0815d02c60f2c2a0803507ee004c1c480bb007a10f4104821f129e254c01186b080bf009402f83c51531017e012805f03ca2a6202fc0031c0e0bfc3668021043e195c68681ee807f009c29a81ac804b000c25784a5004a00fc202839505fe008428686f8807f12bc252840500be000c01280ef01ea077c5198567087614dc2c5803f15220fdc28f864d0b5900fe55880f9056a00f401f40f580be2ac407c80ef0876000c012815d02c6296402180f5034e087c12d81e90176007453b83e30af503d602f8a5900862ac407c80ef0876) (q (ReplayFast.packedGroup 6 0x67270bc31b02d126961a486c892ff18044d248e5803625fa2e2c3331c2d164e19688e480bf008c02f43098b8a164a17bc3090006165417b8226842b014410a4e6f89de101a6f2c4e71bc91e362bf878c841b01441064c8b862a322a137c16104dd39b607e840891470cec4514e5989be396427f4d5389de354a735c4f701a633f2734ca3d0529399e19086729ccb0c7c0b54c8b991605aa731c545071138b60618e2c98e313846384bed97da1d3a5e0c8370c9a0c0c5e04e6184721dba548c0c315212c8607680eb01e22c8272fc4ef08d135066a08294963f03e407b8b1e8167003400380b2982b30542804e5d89c21b6436d8bc70eae05e4078850093df0fdc4f74e5b865e1a0a718ce310f491b1e36385009cb336bc3aa4e5789be370272ac3e1080d394e25a84b31101394626b86829c9f0cfc2af4e4d894612b420249d3865a274a725c31502d5329e6b083fc969332146534115865a299450c81149673016c0fb4b2396462ce40798b48964703e407b8b229c9321a423a886a9c8f223423a88929c8b12dc259888c915f12e425a84b3115d390e071819c8beb0cbc2fa86828d93137c3644c1184ce0c1c1348c109c830cb450c8a65053138fe6b884669c7b0d1c6f34e3b89c21afc0ba48b18146004a072c4b7097212d445840098012001c07248b7896e12e425988b68d2f0bc434b4d539aa610124f7c54113dd305660a81769bcf13846f3817696fb19ac1328b7c98ab016402d8c549c7313ec0d24e37896e2be271ac32d02ba38ce50c830e9c631c742804e2f89c20cf421d4e2d868e384249dc4b7096a12cc49d4e2b814a068a08ac1710026125c08a4de989c20cf46f44b0f89f62c3a714c25504ae206a4f4c00d13d134ce24b85e09a47354469189ac8be317c46994e2787b202a4620467b8c3e13d433d859f0d6519ee38a867b05e21a4a105c159023e082c6a84e1582be38540c24a958a7e16c23ccc3230db62f2c3268a95010e1e62712c1cb01aa09125f4cbe90ce9388e0b68b9e9837014c60d807a9c430b940e5817d0d89387e2a3860a9c3b01740ed4e1b8afe198270ac2bd061d2b661758ad8961706cc58540bd866a02f215ec2bd1c2932860148ca09c33004400780e49c2f169c2fb867c9c2b044c2eec5dd04e1282e1988a0a91d3134419880ab11d127ce1a489f299cb13cc6724d5b86aa356a6d0c34d1b41368e1948da2850709841414e1386520092707c0370441244e27789128fd309ac3f44e0d9c12182a705c3170ce9382630d842108cd381e289854319713816238848c8fd30b943f44da3869a368a700c1e50cc12fc65f8858b1b3512ae19984aa9bff0ccc2f7867e9aaf0ccc1874bd79aae2f5a6fec1b519710a0e18d82831aa137ee31186968f331654112434186821e62315c4f50a3e18ac2e386969b2b0d4c3508d948bbf177c21182709beb0b446a74d59869e0c9c6ac4de384da0b125a1c1cb06aa2d0a6ebc1cb06aa2fba564c33f15910ace13082b29b871e9c3454b259b8603dc07c8b249b872d2c0798b3c85670b44159426f8cda09bc1874ab9978e2f0c55c46878b721a1a6c2cbd70dea045c6c24dbf8db635426d3cd5117da12ea3d3c3230f461e9c4dcccaf1371368e3538da185c60da2012c4cf00490a0e08f82829b3b06cc05782249b37144c2e7467b877e134c33d4d97869e365617683688cf716942fb867a8e2b134c38a867f0b3e169462d4d938d322c526c6c58703ed0b861aa81cb05c2363437387a5109e374c30685b91bad3636170834b09ce1dbc0bb80bf027234fe69f86c49b0b178c6514aa186b22a8269fc3030fd128ee1ac86230d4228ea657c3231a7d1c260438cae84171b6436e859d0e12082a6b9c6a111ad35ae0eb82449acb0aec1224d5f84d60c3a3a5c5f10e95356e5e38bc315820c0c55c4d5983fe2fac3d186e51571355e13f86f48bfb17f43314d51863612f408f81689a9f0ce41b14beb8646130c36d8bcb17d52ae61a58ab8935b0d0c4d64beb8c9a2fac33a4d4b8db605a269fc6db17962f5c69cc27d0de92fe61a7836885072fe41414d338bfa147a60bc03300620a524e8c35b182d170e2e189d096f334745bc80b69a5b0a6401b82969a4b00ac0f74d2198be1ec268ec00d000e02da3e5c3450f961b6268cc4e7069605da68ac32f0c0e133c341476f86961dba688c4cd0802129c2264d0989f2038c680c3d90b9a102a04ec205013a28e2580c4ef160133fe23f841b181b0ddc6064cf7828e370a67ac53f0b5d2b26564868a99e70f7c68b4cf1839e09224cbc2650bfe17cc4cb4ceb8cde3482670c5c50b96147a66cc1470282004a4fdc66d13f53216018803305351f0e19785fb0f8502f626b8dcb190a162c05e4cd78bf61a644a64a7f89aa0cb453f4ccf884612c2582c357160929863008a60997b18042688cbc99931e2c2384ac189ce0d2c5e38bc3158133063068470997b04a465142ef8dce0bba65cc1f103f2015c0ed4cb786d20d440ce4cb183720a5a657c5951a2132ae3508b14994712045e64c9f806a32e264ec4f30309325e31182c6992732a40038cb897ab2f5437a4a77813629dc0094c338ac630ca645cbe106c532260a381411935321e02980570489321635b80bd0ad204da641c56908e12ef619581bb177931fe2b585ce98fb026c0424c7b86460f1263cc5b91ba5) (ReplayFast.packedGroup 6 0x23f447f834b00d62c240d388f9096e071423983730d91071625b8aeb073e39d20d3c50715ae259c575406b83d6077453181e71502286c1548abb0ea21bec38882d6809f014c3c3404d83d6013455d804d03d6069c0ee8b7714c501360d38c6f0e4e079c035804f009a1cd450a404d8aaa013439a8a78809f077403581a718de28341e18a5b009e0e3a035c1dd0786069c39381c5046a1e840e381c9045a01ac63787270ab6072415081c7045a1e84256866d0946126c33584a9048e18bc2b4844113b1091e22883910882273a035c2a103ce01ac22089c680d7069c393806b0882277211ac1c503ba069c637838f14b507162ea800103ba069c2bc8769180a1c9c1c580510c66091c0e28235158615a421c8a93115611941f18bd10f262afc4d0821f199907160e282a10881091e185866d060219ac1168247038a15a415084390c5e2a4c230852706ea2adc21483f319d227d43798ac6871707742ea81eb034e15e43b48c0518de0c2c180838b048e296c02589c500aa00b407f807b0ad210e452b80010cde19b433583c708ca11845e8862f14ce150c4ca438b94b6012c4e280ff07161d822eac1dd03ce069c63787270baa18cc52d804b138918ce3d08051139d175628785d5045a18cc02881c505562b2a319c30706020b1452d817b02a60e2e228838a8bab0c1c18082c5088114ce24284668a1f29e40288a5288cb297c0288ab2888303fc3b141a78ece079c0ee81eb0af22a045318abb1a1e07ac0ee87670af2298c55d81a703d62c1c0ee8a630cde19ac11682351b9e2bfa21cc66f0cda152428f436f8a5610b41f2836e8787154c2aa8a5a873b2aec54f839d12e10ee6293852515550e4e1948e76830701440c14049809217521c6c5630ad607ca1c2c5550aed0dce027845b07250b4e1cb83e50a5a0e3c0008372830715546404181860635920a8c32f0992372207dc6db17961c743b286f480c70f6461840418c7218fc031863f0c72010407d8151171103ee0c0839f01f607945c24181970e05460f280fa80830e141ca80410b0a1904319863f0c7203ec01781eb12920e1c21484cd078605445d980e91cf62e9c299818107722d8c12d8055048601ec150876b0dee30a46938101169506065d984290892328c20f83b903021c345b141518c7218fc1e180fb129216141ca802f070e13340f58385008218cc0a88bbb17522e0413d853305a61ba4393876b0ea20a845b281830892328c20f8bc48307060c12142d38356349c1098b4d0a1a2eda0c1c6390c7e18cc5dd81eb170214cc020827b085216142b2861b0306119427984e916ca1d44154838d0dee0b4c61483611a4e067c0b68b4c8307252422083db0a3d054631f863901f625242c28395005e0e1c266842903d60e140208633073e2eb45b8827b0a66060c37486ef0e4e1df42f6850f009a2d840a884650872328a0a8c39f072a2dc45d6827b0a66060c374872701f600bc1c384290dde1df42f6850f009a2d8438884cd02a2112420f82d50e1b0a845e24151872a2dc413d8533030603ec01783870852054421c41838356349c1098b470a1a2eaa0a8c6e90dde1c9c3be85ed0a1e01344b18b6116a6060c0a84439872a03ec017838708722dd41e1cae5159a0e7c57a43b985520b54386838d0e4e1d4a1c6c70f0e1a1dec3938e30870b18fc31c8af715ce0e7c567418198c61daa07dc0fb070a06045d44385874e0ee45d340fb967e2cf41cf8b3680c703ec031418187462ec207dcba3073e3a12031cb9d17520eac74240418082190431c863f17262e341cf8b908083018c32086330c722e5c31f858500822cac017894907860e1c5c6818116be01540f581e516d62e0c299807b070a043407d8b451a4e1ba43938c6f0ed632441508451178903ee5c680fb0f0a2d421c2c4cd172e2d646268ca300be107c0aa86e905421c9c3b541818c721904031804116562e3431f8b930c662e5c1e1802f08ae07ac0f28b6b170614cc2b08c910e6e1cfc61481811a4e258c5a28d3716a1010631f86390c822e4c1c28b5f171a115c020872b1a7a0e32395c6390c821cca1c2c6410c722e3431c8641008a0e143958b82870b018c32086330c722e5c2c2858703be2dac299801b1b162d1401a850d17220e145ca80f904261f8405488e68e57190431c8d430e561cfc39a4017802e34aa395c56103021cac3ac8b508e5701640c0817b008a35a43b58b5905423062031c6410c721cac59580630e6703e45c840638c7219045c5863f172618cc5cb872b16560ecc39986cb003a3a0c031804517193a1e021806499231584648472b8c7219047418633172e2e2c31f8b9303d62dac0138ce90e5607945c18b7717193a0e3208639171618fc7414e8597420e645d34e318bda143c0264ba397460e5c5d84dc189be38c46e04e8397260eac5c84c4b89c21404625884e9d03064c3fe4e7f831a2052496c4a7093211123f1c92d0fc210443f1492d882a104c49644799116225c23c887a8d8f137c3634e7d899a111273dc0e9176609ec5c84e798152089273bc6a90cfd2f36262847d1799344e39185ad0cde344a73ac4df062e0cfc28087550eae1d745e18bcb0d7a370433983630c1a178c167865e8ee709a467087729cb717ec72d467b8d3219ea709c6a71c251a461ae86909ce712e43d446038b4a180c3414e718906))) (q (ReplayFast.packedGroup 6 0x137c1c947038d3a1c0a388c2db1a891c361b381f88df71ae433a46f7802e084c0744575861615d2379c3a107762cb2377c30b002e0882368c13302e11b0e2dc8e4e8d830d142af463f8a4e009c5fa463397d2374a30bc0fd0041179e2d689868bab02a46114575802e088a2b9c117010e059a2aec32f1b8d156e18f821702d5155600b830b05f2088a1c5c3250715151e34c8aa088c30cc423043a987522cba29ec6510c7e1ada292c72506c5143e1af824c89d32ad41b444658bf61a9c4a64461814a2f9a22fc0a713a5116e26a80a702e1110e19a817087870c941e1443d89a61f0a21cc5fb082f0cbc14c43f384ca0d6464b43e797c205a21e1c26505b60a621dec2eb03620a6a0bac0bf02e90ee61a48e58876f0cfc36443b18f2212ea1cec75707372f2c25d4393882614021c7c6a706520e2e174836886eb0d3c63a40c78eee1b44063437389920dbe274850885e713841a18c1485af0ed459942d397da23ea161c33f06c50a9e19186db17960fa4326428d8bc6045c537428b810e15ea123c58b0b1e092a119c5130a3216c2106c04500361f7a044c3e7011107a62c58d9b0b59079e0138374839313241c941c78c4a119a0e2cc61141d069e1918be30e01041e2aa80f9041901a61b78c050ed2117a033cce917e63192032c04b1add013e63b810712d10136029803b894612b4203401d95762a7c1cb8ad6802f00ec00e801703be01344b28abb07762aca01dc03b003a2aca021c87d10ea166c411403b803a005c0ef8abb082e00740268964803b013400e804f12c225a400b81df009a00744b885270076154c4b788490ed21d9c4a58c0518de0b4c021854312e9010e2a9866f0cd235bc169800112ea22ac10f8042809f005c33784ad0cda128c2a48c8d080900ee00b81df009a00740d38970803b005c0ef803b048e005c0ef803b003a1cfc365823300d1007600e84390a9a34ea00ec01703be00ec0228a9f003a019c3608c6f009e01141c7855d03922c1a027c0450076005c0ef8a9f003a019c3608c6f0d86301457583b30e9a2c0c58386311611010e1f185b480770ea40e28578803319b4335856d058218ba00bc01703ce01344ac801914ae0ad452d4019802e296c01d804d002e25640e381e703d2011400c83cf14be03e45a7401994be193c53685250752011421c803b12f625bc07c8a6b0ece1db42b48c6f059629c44a88065141a00644f5828b087a32b200bc1e7009a005c0d38017009a079c021876712ca014402741a798ee25a2021c1e70af2005c02681c703ce15542b9852512fa193c4b483b712d9005e0f38017034e0ea402182a6834f005c39387670dfa0b2c37b8c0503ce15540e3866d0cd20b0c16b8549034e0a3430584430c922adc1de8a06834f15cc0d383bb0af10b5e16b83b90aaa15ca16bc66d0cd20a342a3860b085219245578527076a34a2161c0170e4e1d9c0f38555038e193c2b98525158d005e0f380170776041e1d48ab2802f079c0e38017020e1924557801d0585041e0f3801705ae041c00b876716ee2a4a16bc3b907090b0e293866d0cd20a342a3860b08520dd45f98384802f010c0f3855b002e105c56e420d8aea340c743401783ce15e40f38043165210e42b487a1139e2b2c5598cd501f2285468d80590086005c03289a1003201fc6c789f483cf071c0f48a63009a25c40f38a1b041a2aec123c3a315ad08360f48abb07ea083458341e7838e0b940f4804d12e2079c12342ab8caa2baa123c971153e298c55d839d003a3254119c0f915ad083631e8b0883cf298c55d804303ce26ac56b83a3002e1e1436089d518de32442288d4683cf2aec01d8ad701f20e8c3c289d500b201fc009810d13fa006464a41c7809a071c0fb41c98c762c220e3c57f0a7a19bc336851e838b0ea40228b28820f010c3b682cb076a3372027cc6f1add01360ee81e7009a013c0e28107046a0e540e384391ac2337c21e81c914f2296c16b8a148393071c66f83a1034e15a41e1863b0ae61d9c39381c914a62a24287855a839329cc02887510ab628820e3c2330736071a083c1c5009e01341ca81e703ba07ac0e482a9094612a42388d6119be10a421e8107151a29c45128a0505e62c62083c2f9060e0a641e183010586091c5298a0f14f227b454581070419091e1e18247141a296c4f58a6d055a116c13e890e848f0aac1238a2313c62854292827d0ba21dfc3b5424796f61bec3a2824708b60b5e56382f313e9091e155866919a2249448786170bce280a0e4c3c3072a09741238ab71ac229e452d8a151596116466889f50886197a0e2c04f009a079c0ee8235072a07141548d6108c210f40e441c586020c1c0e282c5048608d40e482a985520e841d68a9285532acc1cd8a9683930f0c1ca8d6119be10a415483a115c6069c53d846514be27dc57082ab0ba2072413e877e85530be4183829906020b1453c8a5b159627d456382ab04fa24420e2c1c50469097612e839b074a2a6a12ecab707622a4a11ac235048f0e941d08ad2846b2adc1db8ab2838b0714119c63b159d07161d081c4838f18ec55741c58c762b9a0d3c52515c1013e026804f072a00b402a806b895a128c12e807a809f07ac0ee8a63157615840f38a81009a0e54016830b09460c04334866b060e0b0c50d875105521bf439e804f048a27540c28233117e) (q (ReplayFast.packedGroup 6 0x3114000801b1ade2592034cad715f625c455d80f90a5e0e8c106404d809a19bc334806880cf0134337866900ce01a62a085ae80cf005c03480ef01f2019c5238afb1aea2afa033c0ef01f2019c01a80170426290c51a8045169d03be00b8955042625d2034c6f715b5019e00b80670342291a033c213042226ba026c01706160be4110850d0ae901260f180170092290c56b8a9f0a6a0134104806712e20ebc07c820d1575019e00b8209148614d401381e114c606b43748abb072e2dda026c1e300922a7c56b80510556078c0248a9f00d2014432a8aeb0cde126c33484a90b5e33d43918b03085a24c2024c06900a2012454b801701d219bc334804d12d20ed403382090b6633d41f18ae112ae30143b4896b0c7a2b8a033c3b5002e03a4013866f0cd203bc62283e30de216b4398853f15c20ecc32a8ad2809b013400b830b095a0be424d866900cd01260348017061612b417c849b0cd20124033804d809a00ec0148d2e809301a400b830b095a0be424d86690092019e1fd8df8809301440f1806900920eb429380170cda19a4083818312aa019c4bc82ff126a25f410a8b7280cf005c4aa80270cde19a42a78d310c7e1da41f18c29007e08242da853f12fa019c32a896c83070144034804901f201440f18107075a1654167866f06160c04334866b0fc224d449b818318fe38944908367068a1ab44948195034e22b20c1c4ad09460962083c01703e5012600b8a310a52060c108899d03da295c02489610776006c083404994ae005c51885290052085c0248d37139507b60f681e112c107b600b8a3101f235d45494183802e28c40c189610776006c6178c448307005c0f68a310a52060c55381e114ae260c549418386160be400b822104ba07840c1425d8052128c334866b03d233140548cbe8307295c00b8a310a5208b454982a9030507b610b88e680d3078c0288069153e07b410bc65504b907b600b8a311546084c18582f90446239a034c49b095a0fe40f18051002e07b429682ad0a96085c15b806901d21bdc0138531188901a615b8017075a08ac52680690caa28fa15bc01706160be41118a4315ae084c1f288e3072e2aea10bc66f0cda085a156c64900a10aae1d582aa845714b4013821319b507b656d8afb075a192457d80170cde19b42a58b0d03da085e2a6851e83db005c523802700ce195457741e38ca601420d0c217132501460288b09159e06840f1865715ee0e9c0f6898483c701445848acf0342078c3208657163a115457b4215804e301461481e70bd606ba0f1c05116122b3c0d0801714a2078c0f68a73130a324400d873f0d960e7c7434051959e005c5288529055a2bdc1d28051163a017e22a871280a3014458b8acf055a2bdc0d083a50aa6005c52885290c6e15dc58d87690ece30a4637805f18c21e045038a2913c2043415c8059042a0554539845103c2359c4c24051959e0ab457b83a50aa60684336866b00a229cc2b5822b056e078431b862f130a2c6c2288d6719de1d6a115c66d0cde2b3c1568af700a229cc646856b074a15c40d082cf094619a42548b1d08ce115449986590bfe178c2f88545122a24bc557842b085e1e5c13082e5123d01461d2801714a214a4028822b163a2bb46778d068457014400b8a51074a154c294838504561d9c1508c6f0ed50ab60d08643159e0e641568984873f03e45734399963a06841fa81e1159e29cc02a81a1073e0e841cc8aae8743015400b8a510a52337c58d896b042a1da40868c290742281a1cfc39f159d0fd658e8acf145210fc539839f07e910fe0f081a08743005c528805f0c9e2c6a1cccae7002e29440448d0d13750ab600b8ce714a1068600b8a51055a2c240d0898519ce2b3a156c399055a19741568b1d034226141cc8af7002e294400d866f0cda14e428f8567159e142c53942ad8cde19b42b2843083430ab40d083998cde0c1c254878c855b068400b8a8f05f20c1c58482ad159e0e6400b8a5104f618d458d439f87422b9a1ccc635052e2b9c1d08916855b2c240d0801714a22a3c1808307163a196c66f8aaf055a0b1c1cc8977159d0e6600b8a5104e609e4503802b087e32b2156ccdf155e154400b8a51061619b417c86690732281c015843f073e09cc30581330a7e043458982231452084c156881e873f005c52880270a5214c40d74399802e2944294853118cd06860d08a7315ee005c5288a8f05f20c041b4866f061619b425184a9159e0e641cf844108ce15b4160851f03ca198c29f854516122c4c1118aaf042625dc46c82d111bd110657b8acf07320e7c00c8e00873f2b3c57b84a309521cb451443998cde19b41d2839916122abc2b3853b0a3d068657b8a8f088228a4567839f0341110657b84410dfa1cf45678735073f0e7c573476b8ad219b4335862f08a20e441d280411611110656785610ed6254c4b182a1045a11044f04787805631aa3c2c33d062a12e472e816a8eff089c111807f1841058e1aa81ff04ca0e0c541816305ee305c0098c551ad51dee18182f505291dde04c88b0812b025409647659c9221b207ac5431b05008607a80208ec30b3c6ad475984c61672392c4b90f3e1c943a2475381a20d6c607474386b61d0a3a8cde9047239623a6c4ed0d1d1d1618a82c28e6f1a9c2554711869a1c42399c34f17dd1cae05282208e4f) (ReplayFast.packedGroup 6 0xa1418782b1188d00c601881e7069e2a0c0ff868d064a16542c5800313f607b41fb85410562078a0f6c1ed0a6e07cc1a7898d020207fc2d482b1048a073401883c700f507ce0ff834f03da16a415882450a6e079c0188a8302da04bc4c681cd0202122468541ed869e079c2ca800317b200c43b941e7860e0c9400b8297069e0da432285ff002e19bc33681f1039e147a0f1cc8d048900360068007016907862778cc4838b0b340bb41af8982023464541ad8b5626c20d5c477082a123a0d4cb01081204e42dc8ac4809b0134349404589ba01120d3c423028611aa0d0c011001e39020c1c4e1152104fe19a84d7024e37aa085c4d70b5626ca083c4df09661ae425d40958c4217bc034809481eb07fc07a410583fe303c07ac24517ce03d411040db83fe026c06d8dd081ff13b435183530d25031e06385be81f30c541f3874481df1b6c5e58d84815b11246fb8444812b13c4347408989ae372c4a68051152901fe36d8bcb18da2f74339406b89da1324349804d0d2901a62e384a480cf086c10e830e80cb19fc24a83bf0d2501863c58cc680bf01fc0188bce80a30ccc6ff85c5180e013e2d0851e809b15a462c8c068097188c3e6404982160a8c13186d3027d011625984fe806b139c01a403f8db21e4401f403d8986322c01e81a680870dec05683fa807f1934380803d810e16544ad403586962f1c5e1876f0d1602fc2dc895e804f0c1c33482f9002e0a543054023806a27bc1c485450d05007e19284e8803b13c4310868e80370b7c61f40018002018200cc4b709be1bea000ce4d0cd619bc63f800100a2191c31d801b003a15c400b830b095a128c180849b095207340fc80190496141c07f8d0b1a1a01ec5ff802f033a11340bd8e048033072c6c3803a8003007c013806700c200742b8801b002e19bc256866d0946126c2548001146e154c00c802304e600fc2b6851f19c614840248cc300721d9c6378c610722282401e804b1ae20b0408689c1145e306201fc4a9095a005c251849b146e006433686690cbe151430584290e7611ea011c061003e000425484ad002e128c24d8a370032006c00e802700ce15c417c83070046183423389151cd2197a011c061003e000425484ad002e128c24d8a3700320074033866f0cda293c2b6851f0a421c4a00cc01708a2115422b8a4f00322822000c01b003a01840138067002e19bc33682f9094619ac18384a90a5200042a28a3d0a3e0a542a6856d0aee119c3b48c29007e246448a81af03a6008c4868613140900fe00e852900360184033866d0cde009c00085450a3e28f42b6801f007e017c53c827913e900fe0228a8c8003007400d8061004e15c4337866d0002150428f856d0cbd000600d801d0a52018400f80670ae200fc5428abf161a154c661827b0ed21d9c6148c6f0cbe06bc6308001143a0e442288018807f005c18382f900360a5c00e852900c2007c0138067007e01340248553198600e43b487670eda30a463782cb043231840218999141e04346b6404384f623944da8a2312fa01740868013012a01ea01fc017060e0be400d829700ce084c2ba88d4803f009c033801d0036005c25684a3093612a451f8a7d0a522adc66187691852319c4fc8a3d15e6013c6a681ab003e1cbc2868042804f019c00e801b004e2a6c00b8a3f0a5219b43348ab712ee330c139804f0ed2301461481e7007e10a4305853f0087084c577402780ce018400e801b00a201ac294802714ea2a4c2a98cc30ed21d9c3b68c2918de0b2c6338c6111ca27c450889610056017403d8d7f02022672013c02714f2154c29482b5198618544ae87690ece27b40778c6f0389009e2948d910086019415a8ac700d2009c294866d0cd2301461481e7007e06bc21482730c1614fc1098abe80cb14a433684a30cd212a44b2897d12ee330c1398769180a30a40f38957007e10a4305853f0c6225d423389810b36115449940439b2214a40328ac7008601a63b48aed0c622b2a021cd91158e009c3368669180a30a40f38957007e06bc21483e3041209cc305853f00862afa032cd051b2214a433686690aa625dc66182730ed21d9c6028c6f03ce318421480650112280c318860b0a7e01a2044c0ef142d01962948cc30ed230a401f8209180a255c1f1876718de25cc0328089131e262c077c10d00560a7a044cccd137e2da44de406b802e12b4251849b095228c451b85270aa603a44b789730c2a1d9c4c989e718de00c463080651412270403f8bce80d3280450285510455019e11a801c80c3006c00b801d0ae207c2027ca7d04f62bca026cac704f629e2024c017009228b4526827d13cd0126639827b04fe27b200ec01d0cde19b42bf8430808b005c52782791409007600d801705f20c1c02281f100ae007402482951a1a005c521830b05f226ac11082111039012600e8045002e07c402b802b002e290c18584ad00f603fc08089d5010a26ac03e8013003e0844082810d0352286c37480470d5d0076022801703e2015c5218a8104f201244fe8a9f003a00ac00b8a4300f604044d5808915ad012600b8a4304f609e45818a3d13f9011600b81f8803b0aa400e401b803612b425187950092006c017806a803701240f1801700ce013400d80e91486291c4aa8a3501f201140308015169d006e034804f0af21da43b38c2918de))))) (q (q (q (ReplayFast.packedGroup 6 0xb442f5823487c721a420984df09760f8c3c884730a1918de52a81490adb378464d856c8c5718343438248801f137c44a4007801e001c099410f82ba07fc22a810f04fd187661e8c0a8c33327c5bf46178b3e265230aca4b0a3d017602e82448c0717141df454b877e1a421c2c0ab0025093e135801281b71a6429d402386e2027466c401186660d6c0ae81ff0b6a19a406d80e30f620e1403e88e90156093c011821719c200dc00885f70b4e152a027c5a7009d17f618b8caf1c0510fe63d8c03087d16be18d816a8727060c5e3875509c212d41c945898a2e1e22288c5af0b110aa633584f9074a0aa21ebc3d70a2117be25b850118021d3a2f6c1830dc612ea2e8c6db178116fe27086bf030504460888c3c8a5714ac2f6877d0e3116d63368c428b6706c45df45af8ee21c5a2c5c95b0b16308a23ec4c7091611f22c6c66d19c1162e0048db28af30b9469f45778d3e235a2b8c3570ae230aa2baca7f065a099416f8db519ee06845328a2f013915c666c8c890adb0f8463e45658db62f2c32687090e01156e239828a899f133c339455386420d2c25b85010abe1d543ab8bc31796213c73386750ba2155c29585970ebd03de3c280eb01ee38ba2a8cbeb0ead153e13288368a6b0b6c29a412b89ea04aa2a6c6990b8a04ae349861917f9044e303812b14aa213202ec11300b902f634e80bc80bb01740aa454585d200c229dc61f00a114de35188d68a6b0c9413288370a61130e26186d90f22156c38041ad83fe06b213cc4c1069609e43e58e4a8a631b943d1884f1a32183409c871087d31b643aa87910c9a0fa4280452f88fe0a2a296c53b00d1109e23984268a5318041e14095812a34cc03445278c4a186c28f45258836244a290c5a70d050aa61be837f00d20aa467e450d97860fe2021c4d502ba0f6427781e1008612c406580cf0846004a285c6990179141e19880a502e112862798de10309017e20d81e107b2303402f8c5c884f12844c443f98d161a242dc860d1aa5004629c85370731002e27a84d70cd2057434c867b129a372c30f80510bde17dc1fc8069012a12c421380110016044410b8e6d016d0fde19a8c570cd213440ae841b0766071c68b87230c360fda149c4d70525140e211814302421b3a1c4c45b03450aa6031841f14a9013627a804c852713d41544023866a135c011821700720a4c1c48541073113f632786550cfd105e16f841689d31a6c46b421d97961b6c636821d0de900fe01a803e8557096c15580cf0c2d116622c884e886313ac0718cc486bb1a94255422b898608aa035c35d00d50a2e1bb84310bc626a4496859505163172115c33f062e03e410e822a899f178c33a859513511316281851e85b3122c16c44bd817e12960bc8d9f0dce18343d28c791aa5128e18b8e0289371884663447d89da1a7c284447b89e6369222bc325191d11560b68e0f0265113666c8c2a84f72f1c5e1827a888f0f6419a82ff027e0574267866909620e94670841f150e33f220bc265082d110e21684419806098a21fc4bf0e4d10de1aa8dd88863133453786f5022e1e6c5e48446885f137c27088ce885b12d4393404d86a60ca4269804c88571a7c3a6441d89d635e21fcc53f07ef163428f43f59a6a19fa1f9c5950af50f9e0538a4087cb16e46d743e3896e13f425d43c586562df21ddc13919810ed60da8986838f106c24084ef038d03860e680e104910ece20d8481198d0eb635383290e290eae2698682857f037406b801319b21fa215dc1f7005a07c203ec2bf05760c3a002c04700fa0012136c61d04da0b1a1d3c4bd023e10da1d2c41d00c50e862c285fc873f1974020866287330cd472843918016001c0aa438d867e137c6e1438599b21ec2082c35503fe09140eb8669066604146dc81611abd0416199866906aa07fc17b8c4302090ae616f82b8804f19b40134067802e019a021c4d500850b5e1d682d683030bec0c041f3899e07ca0d3c4f3034d0dbe1938bf88343002c0d0430785be0fca17fc4d30c05012e34f804a85f3168c4e6420b863e082a166c0ab14ed0b2e18d8bd6858327a45bc42b986aa265a15bc30518210ace18882b2856b0d6431542b18a6e381a156c2df15e10aae623825a85530ca41a9804c8547106c23f8e5e809b1a740268702853f1a64012429d89f6384c0d1429586a61a8412642838a4a13fa035c69b00d509fe3348d5684fb0cc4395427b90f21dba13cc4c11915098e18d83c4843b178c10e425d853a193c14a42598c8618d414d41e385ba078a11ac317138619ca115cbd506c5084623e8210843f12dc27f421d822e2f3210dc4df0d1508661bb892d18b9085e26b8442842b2f0c2ce82310d15084e17285870cbd0846262836e841b1314243850883e717e465141ed85a20a0a0f1c1cb187d03ce5908b1f164e03cc5a0403183c60c94182803103620a520f3c24b1b0609120f1c34f064a0da435381e3069e079c5ec81ff03da2efc0de80330ee507b60f1834f03fe0c940f380311506087c14d853f03da027c05785a31c661a345098c87071907b601881e3043e0a6c29f834f03ce07fc1928a8306d216b42c5868d177a19144c641e383fe2f7a018c1ff03ce0c941a7803114ba0bdc187403183ce0d3c0ff832506d205b40188bbf050a0c3c0af81e301521aaa0f1c34f03fe00c45df832503ce) (q (ReplayFast.packedGroup 6 0x1d545e3842f03ba074403e82c704d60e1459088430ede2012217c485089e0e6e63581f6849b13bc31484668107046c0ea8082845310842ef8ab10a3d0756209890a83a7149c2ee8ab082fb01ec02a846c8107046c04a84ef01360d9c1b2815d064e020c6bb81b503aa07740ef817d08e61214247875707522f2c48488f30976241a0bec4ef08ce15646b88b00810713bc217853b0105046e04a811b082624fc46589390bda246a08dc93b012a026c14a85bf1276093446588190e4e1d5c462839b11a100ae193836702fa18a40ae829503a2074c08d802b00f629241f1807c805702ac004802b04521b5c0b8411b864e0d9c0be81d10c520d940ae870d0ca2161c000856700fa0b1c235826b023501f60a28c9b00f9159e055800901e505f6314817d089e08840a681450709119e706865e83ab06d40d981d50c76149c55885df057a397a0eac1d503ee119c2428c6b18363322233c65f0c16108466341d58ca219142bf81d515621a4a0eac5df08cd020e65c856b03aa020a29dc6510c72159c70e846c885f07c40f786510c72161c60d8d54849b10bc2808755178e060c46640958312026a00ec24d05f6007431085c5012a14ea07dc3230f4603ec3d2453d8bf614f421c45f788762a1a2fac2990a7b34b462f4533953201a2296c04f0d610df6304837c8a47134c2fa40f7897203da1fbc48119ca120431283f68a4324744a18d51117913c634c850e87e3148c1f844af895e1f9a265c7c11aa21f5a257c7c70fb2369c3f6443b82c2333a219c69b08d62e7c210847a87ff0ccc2fb85208137026c71c4235846a027c00943c988661ee2142c4fb08f107d61018226837f30941e4852d079d052e1428a0a82370e14343409b823618841d9809a824b138421d409b8236049404d84fb0c4213c423381a302f61e2a04dc125066213ec04d853302e21e0c0bd84ca8137049408d809b09f6068c3c3810d1bba143c1af853d0c6e052c32a8037148a07d204dc4fb0346121431084f106be026a092c11b0c4213c419884fb08da04940df80ab08e21e2c21184ae837f13c40b8849708e1049608d8621149213c40928d0b00a63322092c4fb0236188427884710f16129c2108423184a068c034850f0a7a29540df865503f1026e0a5809b034e0cc40ae84671aba125c0b8817b0ada0494704864104e20ffa357c413110918de31b8c508bd7135c31285eb00a11aae19f8755154a1d7208dc11b0f751a6e24b8d1e8a67026c0d144af94aa068a23dc5a9162108d611a801287ff2ac42be4285816213540ae83d904b103c6240847a81d703c40758b4a84bb17ec11e41bd934e282c058833102ba06f414280671562149c2368471090a2af212cc3fb095e0ffa08dc4fb0346046c28183310a6609640b680ab14aa097217cc4851601097658084f3030a0bec0d8825c84b314cc27d81a30236140c279833105f205c424b869b0f0629540dd825908e11a6e19882f902e2125c27d81a30a6613cc234463d8c6218f414c42f989f6068c08d8503024a295427d81a309e614cc08d82f90662061417e869b186a2a72144c33102ba17fc1448ab10b591a7600b8be48d370bf40de822085f3140c279833109ae085c2fd812505f213f452a818505f6100a17cc4d70aba13cc17c453389f6068c04d817b09e60cc4299877502e10ea659d82d707522e62299c4fb0236068c0bd85328453173c0f482288adb05246f08c9b010914ce092856c8137026c2994695896e12d4443456d8292050c2b646918976223a324c64914a91a1e24b84230da1190661e802b079915f62be85830a3d1876312846c8bd7186c31886408237046c44e42f988da382431886250c81046e27d81a309e6057408d84d50162282c2f587b10c3a108c17c8c691906173a324c4231cbd1876216861c8bd710b40a1861c885b096c5b6800085f3164417c43f7883617c4293837d86fa39f211acc9b1471046e11a84b7096a221c08d834589020fda11ac11b11d213ec0d18235028618da11ac11b083613ec0d184f30f621a1c238860d08f611cc4d288348237394c27d81a3023610b40a5817b068a08d2299c0ab1bc10d160ff813706890f8e2548533000108d611a83e2885b13ec0d187b102360f8c27d81a30f62046c21682348933095441f442d8c520cfc2798d6308e211cc2538e590b7230921f1c5eb0692219c42383e310e10d160a183311bc204cc04d81710932021209bc1ff0d05046e27d81a30236050c0a4817b0d1e02ac34880f2823713ec0d184f3023630ac19b84df026e10b43aa8bc30d16192434441378f161a1a08dc4fb03461ec426b84f30662057409b842108462954055821708aa00dc1818203044a169c293851f023611b419f8349068a13f458288f4826f19a4258846908e20f7c09b46938d1a147a08dc6251afa046a348c0ab0056085a347c1330026026c10b4641809e0e6208dc62508da11cc08d8e588453080c1144235846a1902346c4210bc11a1e72f847108e618341db468386622c2a32bc3111be9194e20d8e5e870b026c1c246498c1a16e45d2463f9276227c4448855111e104c31f45eb9276241447889030bd62402320c255106104de312863b026d08d649d86490c82221c11a885a8c93095441d46418e4e1d5c12a8bcb09762102216c42d10cd18fe1ce85008bd712ec6008726846b) (ReplayFast.packedGroup 6 0x13ec00384f30ca2195431d8295064e014c06f801f08e2129c2118c2514aa07a43bf8041040631fa029c09b001a0d443288655052a39bc1ef83e1081231fc2508041836607c2006c00709f600340ce403b802e1c32006c00d01c6026c006834f09e61be419381ff02be15140a28cc700763852010c43f11350036006800709f6010400f80210c522922010c4fb01361a9c0298071003e161c17680eb03e200840da81b1064e397c30e83650451014e176801f0b0e26340fb81f900b606d40758629069a084c13680810c150106006858701360bb43538007064e13ec029804100e201dc02c8b6f03ba076c075865f0a36144c28c8c39046a2bf40868cff0c15016604d800d09f6001c020807700e2014c2c382ed03e2005c0d881b50042067419384f306a206140a181d31936360432f40538df20672020c58705da07dc0fc84ef03c20f346bb841b1b4a35c4663401f82f60672006c09b000e13ec0068e4306ea07fc36282ed069e151400086a7064e04d40ce8095061e13cc70a814304e2176428b851d0cbe07940ef80930bcd0036006801f0082014c60d807b09e602bc0178d9d0b4616a40bd80aa8083007c006809b064e010432286390afe07ac02c80af02f90166112822108f60c0c3464041803e003404d800709f601043538059012902ae30e8527086502560ce836519390166176832700aa1e1c03d81b31b3a07c411085a91ae21dec0ce84f30156106c233401f801a026c00384fb003e0c9c04a86390b0a15fc076851f08f6080c6ce8227013e01646f0846c81db10840ce817b1811025604a819c816b0584613401f801a026c003829509f6007c2bf804109de0c9c0a68cfc812703cc020c0af0081007e006809b05da001c27d81f90366007c020c09f005306741b284a0803f0004049819d04b6007a006c09b0d4e001c19380410b0a00340f58029194236641124029808200344a481eb0afe1614322809b09f61a9c00382ed00020c9c09a819d06ca13cc37c818502921e1c03d844b053600a426c8229044a32ec2584015836228cc5ef400d808215fc2c286390c8a13ec04d82ed0d4e001c0068015010306740bd8ce4802b13ec04d80070d4e0bb402086450b0a15fc00686390fc606740d38a55002a06cc0f780e90a760a841428b8f18762eba006c001064e03cc09a819d06ca003427986f9030a076c0f781b1036630b42db8229016a112c0408a688083026c27d8007008103ae652846c8083067417683510082106c075817b01e103ae2798185029202ac0fb81f1036601ea055c4f31c7d010619382ed008205ec04a805300f600a40d9861d044232e41818b04812b05ec38681b30c9101061a884f305da1a9c37c81850292007c03d80290366089465c82b1186d007e1a884f3030a0bb4353898d0e1a07dc0da8d7108cd001e04d80070d4e17ac00f848517ed007e04d80070d4e25342f58dcb08ca384c0c48295064e007c327864b06de0da417e85a10d06010470c8c1b16721a3a020c4ef1cde10242538c7f073611c200fc09b000e1a9c26b80510bd60bb470d40098b22173a003c09b000e00241c582fd003e02c45ef401f800e026c1748009008205b40d8801e8083001c04d82e900120e2c17d8aad05fa151414a8327044e07a42d683df18490026277809b000e0ba4515815d064e002405884d5141629fc1ec836514ba2ab455885270a3e0f8c18782010082191c22e81bd052d010630e8bcf03c10026003809b05d20c9c1b28041000e026c1748008808305b40204059995201642364041836236f414d8645059900260d88bdf044a1dec1448a32800f026c19380071b2e010450580b1013606240ae842d03c2386400481328083001c04d83271b2e010202bc2270a860882020c00701360c9c6d08007012a026c1938451008211cc240848512761f8c015836917220cdc075816d16b603b459e8d0d00ae2e9c0558c6b170e15846688b6281db03b4708881481d72c940758c1b16a90106277800702ba026c193802b06d20c04020841b09a20ecc25883a107be149a020c007005607540b7816d049a186c055809b064e0da418082fb012a057414a804104de37541c28053160109be31284ef08c60154258807b07be161c6fe8526808324ec02086631c3e07e2020c60d0082161c3f1880d189621fa126c4ef0cba198429c8e0c83ab026c193836905fa025414a8227044207a42a185ad07be262400487630d0e397a015c2ed0135001e04d802b06ce0d9426a80b102ba0a5419384ef07b210b40038c6903aa07fc5fd85cb03eb16d423d41d58c5232d4140860b029a158c2b583e30cbe1174227414d8502173c23d81f4800f026c0158a0b016205742168365064e31a400385cb03fe2fec22a826f08f5001e04d83270056062450580b102ba10b40038c1918d213bc1b28295196a0a046c48ab10a4e29241f1814a8107137c40c402b8d5e026c193802b069e020c49d81ff012a0a5440a84e10a021d5455c863e828b12a42ef830e823712b4612402b8056026c193836501071344240841b02ba13bc32983b31a2618c415e8449088a2ac40b685270a92089203ec4710c7611a2015c4ef012a046c04d880501060d9c1b281d5127600ac03e81df03d6113c09c814d028a38ec1c28b2080fb06cc0da80170c5207540ae809b052a0c9c1268473091e))) (q (ReplayFast.packedGroup 6 0x1aac430424d905623ec3fe41a99136382c437405b8352079402d889c835322740d482310ea906a627084b5001213fc23980d50351016e25a834b00b508ce20985ee84530b9c5fc418188ca06720bac1cb1bb60b1409c8175030108961aa8c8e841307fc13e4127824e048c06480cd002507ae17281cb00f23632087c1eb066a19a41aa815d014a0e0c087821683d70d540ae81ff020a09fc47480c9019a093a0f4c35502ba0cc40ff80a508c216d402b81e682ef1d040f1827c80c30b7c03041338b9a039606a8408811f03540824089864612d41f4403185b600c2006c00d01c90026004888481071e941fc401d8a1a1b62006ce13115d002600684b501120074209808f041200243f587d301060b4c3c8879b0f8a2f1c38e813303121f22099c4e1068e05e40bb84ff017e07a2047c01d08260894004c83f003a1044044800d052a023c49b8947090a063400488d3017e13841a381790dca0a9c0c988ba811f0074044800d113606341a484df0822023c464848507f21e8c15381ea811f12d405582a71d0100760448233049a00740478841096a04ca00ec24d04660074044800d04521f52126c233003a001c40d4233801a022400e823304a608d6003882a846708943de822985a617bc27087ab03121ea2112c0070f59020e3f5874f0f9d007641f800d052a089400e818d090a12d411480830a0108a63aa8bc311a6137c1a483f8844b20fc25a84e10a021d545e3801d068e04940bb80bf02720be20f4c13908e62c0200ec83f001a0a5400e8e7f096a227427085010eaa11cc2928284803b007473f800c803b00740068295011207a41748193064a123c3ab8bcb0ffa02e404a889a83d3064c44e84b5068e049471e815b134a07a41578860803b00340c688150c5212d471e8139068e049405f801c83d3123c3aa86671cb208ec2ce889b01030c8c040416f902e1d3c401414f80e6040a05cc82b0e9e226a044c14f001a384c142814f02de0034353848f0eae1b6c0f48007011202e45a588a5045102262778dcb04660fbc04441e9801a07a4353818d091e384c0c98225108613bc3ab86db0eaa2f1c40c888f100213841a388fb1aa205dc4178855027228ac2ae852d092e18942384225831a123c3aa82311029053e11a848503d2002405f889d044a053a11ac00d03d206240c68007113a079426f84b50a021d5c36d87fd045237bc415423197862f1c2778de51a32213c25383ba84531f1447d87ce844b0d241a588c083d7064c45041e9852a00320f2c4130f75017e23f805e83c70a3c34e41db8d32180a0eac15f0551074e27a854c808b11d402241c5869a115a0e0c66d0749058e3528162837f001c44841bd83fe1b120ddc35503c503be19180ee80cb1a64032417d867a07120b1c48706e501861958162801b2214030800d02df104443d4061801a21bc030802f02de121400480bf029f205444e84e109490186242841302fa18840a780d300c105f6209800901a6053a004c409001215a4030416f86760cfc19e88c2829f001c66987d2828b0ce443040fb896e0c5c14140f189720c5414140c5854e1c82055c4e10f461b943ab884f1ba634643b784ff0c1a16e409c80bf084d00be27784851c12188424d8a491aba108c20d8c25037e17040a7857d005e084a00ec4ef1991003641f801d001a02ac25c84b509661a543fb8345110102ae40a889d0692016e2af8125009316e4055401d907e007402d886f08a2031434a8049110d031600e886f00b612d4228889b00930cf427085010eaa2f1c0bb875d0d7a1d5c5e58e2f018a056c33283170ce6128c117871b0ba609dc02440ab817e102200ec83f10de094400e882a80b7003440a401d8d320072006c05b001a02aa02dc00d000e21bc12a8cd2801b20fc0068053836a21ba006c00d01f6051443780d30df2014c18b8665067613ec356889d10c2137c7278dc10a0208c411c87550eba277c35e859d054a0d8a029c0d302de227a006c0d306be03c4029818701f6143c31083b3005206ec02d848f08e6003202dc05b0ead04ce2f7874f0b3612441f640fb82fa13c443780fb000e04ca07dc0d3030e1be407d8842825f099c050812e81f7137c3f88839106612e418a85010eae1d7436d86bd01f6392c6a78657010e0b3c41885fb002902ae05587ae82fb05f4003886f0156334a0bec4f110de061c0be87fc836b0944415417d8972034c44e816f983e393a0a6c2510fdd05160c380e4826738a43d740fb903623ec3f840f186be028404b80fd094102ae0788007015503c60038e2881db28ac2ff851e81d71f7471480ab9042094c41a4033838200dc0198216813707c467681f680fb000c03e82f6812b2f2c6d585d0812719bc6794007800e1eea004cc4709de10243c1878b001101f62ca86ea80b3075c1ba40539856050c25083e10ad900ae24a8cf8801b13bc20484071aba0f7c2b48c98800f003404d8327005613ec0038cb6805f0f1c01783ce808303ec1fc402f805e398a014c88b113621446d387fc801b001c04d84fb001a01041a781ff090a0c9c0148c8700f634340d989da805339c4328870d036613cc0718e5500510106003800d1ce2026c006865509f6001c029801f00b213cc328829500822954211807c8083367402085a318fe35ea040c31d114d016e3fe879911350166006809b0d4e) (q (ReplayFast.packedGroup 6 0x100a101c1cf01aa338412441db8d320ccc334835f09f21adc0ed85a10406385407e8226841702a436641d381aa13bc0e941ef85ca07ba100c34f071d07b6021845a83a70f6466584b1084233820e4c0d3109906ee068884c835f0dfc1fd41a989ee057c1ec80d30f1612c20bac995037505ce269846f0f1e185a0b1c4f501aa34020a8c5190b92152a021c4ef014e05741ec804304b104e62d2852280670cd426b8dcd006503e6181826903cd013e34c804e81c30d646fd400b8d32002a06dc2011b89013e2e283330c3e074c06d82fb009e1acc62d867c809f125c2d0804f0cf2076c2f040918b7218ca046c35503960b944ca8de280ff0c8c03f401583622f7c00a828d0ef501f6128881c80d720b4128884080a32b243d182cf012900a60148896804b017413f400b866a0094005402980520144340806b00fa065c44e87fd107e054470988511116354436c8bc70322066440a89f30f7501f60e4894f0a7e1aa419484c90cd206641a781ff00fa0fd40278ce1039e1cca035c82b00d620fc12981990f7501ae340889d110a253c0e4853f0b62163c28e834f032e093436c8bc7032220543b780bf03cd0146014805110de01ac41584e900c101ae415886f110a227403587fd049a1b640308bc7011a095c3dd408d867e199c0c788151a321dbc09c80bf011a15e4430408d82a221444d682d104c222441058163111501ae4158257032a1eea030c251107d0146030802906661324437883f02a21a941ff8db10bf2214460380510bc6222c2d0857f011a01ac3fe408d9aa207b436e88610e922654172866108e6120c1d38419112101ae0ca82550f750186035802909921a94028857f039e0ccc6ff806109d60b6467080e1013613f4284406b80521a9401483330992301c2d0867f0a7e178c0c7819500d621bc44e87fd102a139c0a8802510a2222c6a881ed0db221845e3899506aa0b940ba40618666169c1da402f8fea21a408f88468053225c4428029005e018444d404b914a012a030c82b05a6065c3fe404b8f5202443d6402f910a066444d81970f761ff463d86d9178e00bc0c88814805f1eec017889d1ab227cc41f402f8f7603fc35188d7107e26dc31088908053226c44b88850052012c014886f01f2023407c81af10c203e40ca87fd097e0c5c01787910f361e745e386bb0d7a26b40b48d4f0cae224408b82cf10a201845158532805f03e40ca87fd097e06a457c85950bc600bc32b867710a100be34f8173097e0c5c38f8721178e1b6c15389ad02d622441f5821d090618845d08659005e0e020d7c82b05a606543fe40f98f7615dc24c40618c4210aa014c89d00522214437889700c221840ca87bb04ae20ac19880f90316205207cc89b10de095c4158317097e2aa412a80f9035220fc2ca81ff0906088c0d888510cae12ec38f8525111501860ca87bb04ae20ac0c5881504aa2d0c41f4029913a00a4442886f1136225c3fe833f05a620ac03087bb15aa09540d786d9107e0b3c6ad81bd01c62052030c061011b063c40a406191361ff4169882b097e21bc046806110a102365a1883f011a09ec38f408d867e1e9c6e985fd0dca3982030c061107e228c57c85e304ca0b7c2014029910a2274014886f0f76226c3fe8861067e095412b808d035e20fc415857b05a207fc2ca85b310a100a6014818f112d00a64428815005209e2115c22b113d09e640a8211113908ae27288628423218407cc4e5112100a601488611136227425f886f0ffa0c5c1698279155220ac04381a90b2a2b7a014c89d01f21ab44308029113503e607c87f310c6217c4228da70422217207cc22b10e21ffc44c885309820b4410880f9023e2232115c897005321bc3fe885100520b4411542a9896e382a144c2df04ca057c14483c504062ab42f982b480cf3454303858f052e019c60e42858cce0d244d2871b0c1e184414242a585be153a0f1c35103a505c6195815f06ae0b7c1328db51a5a0a5c5588aad03c626540b842a18582085a149ce2b13a50a3e1af805d06e10a260af83c505be06c451941d185260672032c32b0d3217ec35885c50b420192036c0a505ba06c45ef877b0402299403681d11b6d070e132835702be09fc100832b1562070a142c6b50e3108d6175823482e332244c8413789a20294198817081bf04dc15f81bc81b323a42b8817b01be036452a8c131b590a062fd841684271224109427d839618ac71041ef83ae01b40f74235836200542b9829a83870b7c2fd8aad1a5a265466c8d4482e323a40b88123028a304c64d8dc4828b033c0378102826707ac43a4061855a0c34030400980122212072c6a70ab9016e41287b71bde1fda004c0e503ca016c004827d00b605140c4813301ca1eec12b886e828b227409980e50f76137c6f787fc826708d4072c05b00120d6c06886f9193a06340c381430292070c2088281026621bc126889d028a039436c84df07c90a06068887b1b7209b20e1c05b00120d6c0688c9d0292050c09c8187031a1be425a81c31bba12d4140850109be2272140c7570db609320e1cdbb181e070c2dc88730d82215a0e1c1ff181e36e412285b917be070c72788550566219213ec5cd01c61022138c4f301c6103a137c1b703f109b603c810280b7205413684fb03460a5402d426d80b604ce099800884cf0b3c6ad881e849f) (ReplayFast.packedGroup 6 0x32740a4802d00aa197c2bf8585034d015607282e90c8a060404d81cf061203b2016c89104e600341ad8c9d029213ec02081a505d2191c3288055039e091c03d802d16ad091e4488273001a0d6c27d8041034a0ba451589a3034f147c03bc247061100ee27d8273001a224402081a505d20c941ad815f090a161c14780d701ba00ec03b8a2f1432069c67586311962149a147c1e111210a3614389fe836f06dc16e8d3e836f072c362814705ba050410281b7002501b6334806c845708ac14687fc84571b6c739822b0f890a363ab86db0eaa2f0c25c808b0c9a237427188ee80cf0cbc03385f483cb079435787b684bb0c0c132828e836f06dc692877a84b7073c2c081f680bb0c0c02e403b85ce0c9401d82268457193473287d08453170c4eb422781ba035c1ad815f03f207dc11f81b71c65083e192822883db03441ad815f03fe0cac3a980a913f603d20c0c24719e901b626981a88087081451c404186b6140c53f8a2f013a1282006c007107e010c0368227008200340c08193064a205444d889d041e1ff20c0c4dd03260a240c08815045609743fe847308ee07b4145823d01122f1c12cc9ad10c107b643f84e510b1003607284651c2600346d1818183da11d412e88148083089c17484fb03022054020834d04ca0a3436c8755008a222c2948593022e226c63687fc8083205426e845104b208ac5e384b70eaa0974022825b08ee07b411e829300821ff2149c97f10f50a365e38ac1136e1efa144c4b709721ffa142c4ff04ff12dc44d41ed83da204212ec3470269096e25a81e50a01074627d81d084b326b40c187b2835f13341ec80cf01961ddc0d78012849b19ac27a840c81ef215c272887281e30cb41c4406d8086137441f8007012a0934437833b00da20543fe889b01ee03c43dd847710f606c417580790b0e07e2036c86f067613ec14988151c8a222c12a84750f76379c09e806d10c1093604a8043107e001c27d819f09f60a4c26b8815111612cc0228475083238b43ab87bb0e8e042c0528507110a036c08b8a65086a0db40a2c14510f508f642d84e51111087e2598475026907b642e84e5111d04d66f3813d10c10256029883e8087010c4484083979602aa021c11b0106010c41f81ed043e0d1c004829505d211cc0c984e1064a078405f81790dca2f1c37387a5026a0fe441780951001087e0f684b700120a540898193027602fc66585b9077222720f6c00901ca226a09dc3471c2212e425988b4826b130c3fe4083808620fc14a8347026a020c239800909c21efc25e81e0810711cc1a384e115221b9c041889c826b13ec09a8009052a017c1a381ed096604ea0f6c009068e384405f81e0827713840f08c69017e16e40bc86e70f4a374c4a0411b800e2052078c0f1059e04ea089c05f061a0aaa021c00702262f4c08d8891014a0cb400484d508b61bbc021411b912207b4196800908b6135402183e70cd62fc408d41ed865a19a426b81ed0011083e152853082770cac12c821e81f70cf418b84e102b612dc3328475008a03ec6f387550eae04f409d8bcb05aa38dc154870f0bca083c3ac40c1896e1384119834b02b6199423a841900321b247088c530b32165c307861101820f5a11ac4d50cd20cd40f6422786a6070e350838a80df01bc081417188be068a089c49d000f001c41f40e589a60392003c00710a101560fb8055013500563ab8044800f001c00a832506be0ba435083688213093444240638ffa37c44154015802a21ba003c007002a21bc0c487fc8043138c42b4007800e00540c6886e800f001c44e834909be002425c88850f76224401084131bde1b1c415861303862182010c88500421eea003c015000e2274031810902260974415411389be12e44488065134a13fc309875710de0c9444d82a510c1042603181090c0e08f470988e0821310a41a484df097222440208e59134a13fc2dd85bd0c1e184c3ab8bcb02120c8c00c852b0ce5042647689270c0205c2031c4df00c60424269822709f603943b24109912206d4084806588ea222a031c4df00ca1ca40318df10469018e27b815f0cd2018c20f84730225019626f8891008204240324041912211cc23b889b003b0a2c43d400782be017c020889d09a6001c00e855d0d4e208200ec4df044e134c00e855d046b1a9c3da4041913a001c44d882b09be0104113cdf10f7501061a484df08e6007402087e4803b11cc1a484df003a37ca02fc25b0002017c15141098692199c0fe831f0972056439c8e59134a00643aa87570eba16ec30985990b3a1b6c142810902d106d644884dd1c8e01966f887bc802b214400a883e80a323ec4144015844e014400a8065036900560da8289030e291444d87fd05d636dc08082eb0029053633584cd035101461138051113a06d40c387fd097209740e185fb0012218444884e30f461b6c11a4051913a089c02881870ff901460a682271136034c18a84df06560cec20485b900a2086a0a6c227030e089c0a680d304a20cec0e48009105220b4412882f09ba02245e18c1f043509ee5e584ce84bf13744484259812a1d5a032c35f00c904a6300812907790926269855c844f12643dd422384be2b0210ece27038211ea10cc3d9099a31046598c0a80eb12241bb8c5d07b60ff467a821880df01d40378012825f2f7c17583bd025e)))) (q (q (ReplayFast.packedGroup 6 0x146004888300a21fea033c0cd03c1017610280c907ba0264042405b81aa078202ac5130a2a04e2021c4ef07b217da013c265044a005c14b4023804e09cc006802306b6057c19581ff13f6010c068875301ea028404b82eb03fe0d6c12286010806073450c40438a8a13ec09481a4805b12e425a87f6804f00b4139800d004e0024068804304ba0dc446b89d10daa377c17a82370c79010e1758273001a1ec40118027030e00b4004818d01a218041ad815f09f6010c0db805d00aa1ab41cf8ad110f501563348054808709cc00687b1005a009c01181870056137400480d10c020d6c0af8473091200040db805d008601561978067061d010e34a84ff0eae1b6c084402d84e60034013802d004501066a58756805b13340af84f7038206a404d84a9000212241be4027805a010400481e50d2a224426e85010eae1b6c084804103ca00b40c4886f05d6008c4e98d1d0012224426e86950c0209cc006835b14c22d246428e4104ba18143618026808309cc00680e3109900b60118273001a13ec70987b109ee29640d2844703e60a04150402b80122242013c02d105d008e139800d005603441ad815f004607fc195875313f603d40528ce10bfe04ba011c273001a00ac068802300120d6c0138743048a061c3d882eb036e27a41c880bb18be2b6467085f305360774081402784e6003401580d1004600241ad815f06060bd418581870f620bac0db853d0722317c56c877b0532009c2f98202805b22242f7889e80570bac011800904e600341ad815f01c61ec401581ff06560ab40d88bdf13d201746a0402b89f609cc006802300120bac071802b0f620d6c01689d10496091436281cd13d205540868ad919c2224433684dd00aa01c2016c4fb04e60034011800905d6038c01587b103ca0c0c17a820519b200b414c8243008100b6011800904be09cc00682070046178c2ff85fb0be60ae434a8c490a021d543ab8bc31796010c01681508087008c00488910d2a00ec0218e67031201b202ac02303ca0024139800d02be083c0c486a7038a224402d806500960152038ce3503490106139800d05d6057c1ad802300120794038816d008101c617580710bfe17ec2f988910a3e19bc01381f90c8a161c32580ed176101c60e7857f03ed010e004889109ba1a5428087571796399c3de825710e101060ff8205016e03cc3dd402b86b6057c3d88391055a09940158d2d065a0c940d2402b8bf6060418482b8804f17cc148828c804709cc006802311ae09cc00684fb06b6008c0138041037600aa020c26506b6057c196857519d60ae2015c2df00f5009e175802304e6003427d820f004e07fc0f689e517bd009e011824904e6003427d8043065a010426a8a7f004e00ac2c3857f0b0a12341c3865d0c5e09a42c48e23053100ae139800d008629fc01381a1145e027472081cd0046010427d8663091a01c40fb402784e60034021804109aa0cb41ad815f0bfe17cc01385870afe000428f89ff07b613dc15b40278be617fc011824904e600340218041030e22440328a7f065a0d6c0af802b01ae03740bd8a65143204540138ceb061e27fc1138cf5048208fc67d839500e62ed45db8ba917720fc45c440738c6a15ba015c5f304e600340208023005619843178ae919e100ae139800d06b6008c12481810be617fc26a804109f6123401581f103f2073c1e084c4805713ec139800d008212341ad8023049206042f985ff065a057c00b828713fe096c1e0802b1989010e139800d0046083c27d81a50086161c2bf8073091a028c32e862f00f203e40ef8d21053503e613480d106b6091417a87b118be0a6203cc273001a034403c40a38b0a09cc07c800c80f3028c0a740738b0a09cc0068a2b0135010e139800d09f6008c10781a501a2092445b835b02be01cc02181010cc6196c239848d0c1a01e4136825b03f207dc04380990c5e005c0e680130bb6050c0c2842509b6045c27f87570db6059c45483b71001050e0af817f1a920f2a080c073049217fc2f981810202073c624862f0a3e19842468079039a19bc13681f901320a44719410183ee07c40808079194d010e068835b193a05240a184a10eee010a039c07304dd05b618182f51a5903e62f9809b99c239aa03dc1a5064a0da2036c1b50ffd00b62ff85f30c6208a2011c273001a3424011818d09f601b4356402384e6003427d802d00f632ac18381a502f629fc011407b80f606242ba85fb0d5901ee16f826502be0d6c0d2832519d60ae41e18d2d1a4101de619856e8077207c271882e80430084439402d84e600346848273001a0d6c27d802d08a200ec24680770312135453f86ad0bf6396c2d2807b01f203b417581a1087205b43dd809b164503b623a847710ed026e5e287b0807709cc00684fb00ee062453f86ad0bf600ec03dc0d701ba0bac720403b89f606243568a7f04e6003404e803a80ef00b426e8273001a13ec0d28545064a0ba40728065050a1d5c03b80e308a20d6c02e87b080ef01dc3d488370f7901de3fe86db1be620dc416405589ba0a14115875680770bac2fd8e41039a01c46c6402d84e60034071803b005a18e43188273001a224402084fb034a0ba41ad8c9d029201545ae870c80ab09cc006835b037201dc293402d84e6003407184fb04e600344488041034a0ba451581bf06b6) (q (ReplayFast.packedGroup 6 0x199c1a384e102b6226c4308089069a0b8c5e38bc3044605e411d8dd2805b0024448804700460ca414f8193004a00b400d885110c21ff4691888a808f00940158055005b368c011c86f0036214401284e1062200ac0118861008e27240164047809e011c015404f80362142023c047004a00b441f888509c20c4401184f51136218405d80e501c2188c44584110b8e17042f8821310f5011e0048891003600b4012804710a213841888023107e09442a3881e808f013c016c89d10de011c00d802509c2002401680d7014a212c44180790622023c3aa84ff08ee04ca052c01b10a200b406b8047004a0c4401580c5014a02e404b8790818b139443040a596860092047c09d1ab60b3c05b402d910a011c00d88510012224418884b5004a1394016808f012e12d401284e10eaa1404430841103d621ea04bc4e5013a02dc0188266811f0094272810f10c100b606a802d004a13940478860808f006c0128009018a025c0238889112a210c4398855113e094405d80e5105e223c208813710fd011e04b80c510de2214015801b008e1344428889b014302ec4454097913a031426b886f110a011e015802509c2039c25a883f04a220ac0528507012e011c050888b08220514609407d803601f441f40c597b6009640a818d102a061c012406f90d202ec438402589f6067c00d806f10a221bc0048891004a031444287fd1056042416986db11361c8432b8d9310c1031601280d1005b137444e810900f61b644308bc304f9009650f87fd0ea616e4016802501e60314727889c804b0d6c068815f001200943d8406f82360254037886f005a00243fe889109ba03b40698885018b03ec32b80c5113503b600d81da81a720fc280833b01d901be015886f113a0cfc18887fd005a034c199806f067e137c28080ed81e2226a069c4dd012e034c03d80ed110a03ee04b80d308222184080887a81db0cfc333831102b2002428087550eae1d7436d86bd02d605a4161808704ea1c6c07681fb01f608841ab81b3089903ce444838d110d01be0ac84dd09ee034c333807b00de1e9c078838d1cae13fc2dc845308160f4438384930e4203cc1b1406f812e034c443886308220d5c037887c82030d5c037cc2b028e05046dc806e81f720f441a884300f620ca012c1ff020a009207cc34b178e2f0c0bc80f78092374a07ac4f50152133471380670f1e168c0d783bf19fa171c034821d060a1d2a079c6d90f2234e428240f186361d5c4dc875c81db0d24333821481cb12dc332833d09c2056c1888e2f0a0208bc3ab875d0e0a2f2c35e8af904ee380a06ec1e50051023628b808c81b7172c1384067899a019a067c0cf03c1035e34a8028801b09cc0064097812e036a066c4550261004608580108193104c6f68c7a80830c6c259811f09c2010427f40b789be02da063c335053d011e333833d02b6011420c84750eaa124c3a88de91cb20edc6f383d307aa011c2ab80c681830cfc18987550eba2f0c35e821b1cae138c12882c30b72183446388c1059e10da041c083097502ee1ce8044816f0cfc14140858826021204dc7a30dca1d5c04d84fe8147098417789ac814338bc11c8e4e813b2f1c5e1809b88b23462011c2d10045026604385ae810b1104280407b89c61b7c32b40738cae23dc12888da80db06bc67e406782c2107c126404399c22a1c1254031867a0c4c27084ff050600c43b0875480630c4c270824f09fd001668c80050edd008e09e817c8037006c139800d0086008c27d80670062067c1aa81ff02ba05da033c01b04e600340218dbb0046019c00d8273001a010c0ff80a917bd019e04d802a80ab01ec43040438036008c139800d09f615140d1401b804609cc02a801b008600ac44d8885102a21bc41580b905a603ec3c887fd11162f1c2c982588087015400d80230086221440a882b113613840c981e50bdd010e02a801b110a009e3fe882b05a6226a00dc073004613ec1398085008605c4033886f1116006c41580fb1121006e27d802300e6010c0b8808500aa019c44584b301e2048453f832d02ba224c723806d04e600341aa826505be33ac15c8027052e081400981d7003606e44ca406784e60034011807314fe010c27d80f10242127402e80670025010e042807300aa064c0218891013212dc3dd882b013a222c2c9897f10c221ec09e841505e50276190804501821d5444e8bc71476096204cc89104e600341a784e101321d541428e4708ee25fc43e409985d22f1c4d6886304ca28ec560889e808701cc0c9808509c229fc26a805504e600341168a2b052a32f43dd882b11362274722855306421054055887b179631a40f086750ce6338402185950bc6160c00b837880e7008c27d819f00aa008c139800d013220543fe889b113a14d4430889d102a139444884fb00e502661a781c280e7016c0ce405584e600340118055001201cc66b809904f1026e430807b102902662fd839902ba0cbc1aa826505be0a5c675854302e901e6004823d110501ce139800d004608045e940558bf60cbc0118273001a13ec21e80e500aa0eac2cf817500e605c40428099042201e419e8895043e223a04cc4fb004603c40908a7f04e6003451583d9150e13bc670840e810b008c40a407b89ca227203cc0f710d501ce072802317a501c60b7880e80db04d419e834310ad) (ReplayFast.packedGroup 6 0x1c0ff801101ae015426f802b01ce0374280875506aa21bc55c802c8063062403840118082001c01580e7002206b406940118056039c00488910082015400d80dd002200c425a884b00f6216a018c33f0d8e184c43040118056039c02080d3002201041b0803080830cd4003886f00671a9c6cb40118022001a018cb0f005500b60c488148057001c3dd802b005a008c26a80a702ba061c06a878f1026332c2c681d2805b0104016802b0f76008c01884b7001900c6018802d005601543dd801b004600cc003404180aa00c4016802b0f76008c00d80071c8a00ce1f380d50b2a2144448889b06220244665403180561eec0c9886b0046016c003402d8f76008c0158235112100ae3dd8025102a00ac3dd80550046135400d80a7000e00b401880c5014a055c03a887b08ee09fc020403180561eec02a801b0326008c4238871096e0c7403e8078805b00ac3dd80550046135400d8193000e391401680c506aa00c40ab8049111500c6104801700d500b600d806f108d00ae3dd802500aa006c01180a70326001c19a802b042e00b4403880b1006030403d8045101220441f385f9027e0bfc091859f02e600c2016c7bb0046029c02a8007005600b400d803309ca017410b8c1303de2182020c00700821e7a018cc4f0c2900b602a87bb0046029c10b8117000e00ac26a819300d2006c00380790e8e00b44458475009200c4188881c8093001c0228041812e1d52016c451004613ec434876508320dac605400d8226224a003c83f00a600b4020805509be0034003815f010a01dc709828911221ff444d8443110a024c3ab862d0091024e0d587390ab621ea042c0e70ffa222c00a81bf04a620aa041c7ff1aa22232029c02d01460032024c31d06921d543ab8bc317961a2c34486730cea16f42dd860f0bd21442020c00d031200b6016825510dd00b600680250f75009e00580270ce2002444884dd096e24f425780c91171005600a8d50801f00b400580270012200444487bf001e0212016c00b097212d4459400d902a20fc016804100aa014c011800d0aca1e8c3728dd300921dba006c00d10a202066d3888a80a70154020802d001a214402980810ffa008c0ae805f1121020618e84b7004601e43fe807d979636a41f34053896e0c7405080530ff2020c3fd4053804612dc0c983e70b2a19d45e588a3015624aa020c02d00a6020402a804100fa008c089889080fb226c00680230416024c03e8e13108d024e01184b900f21b6c2d7808716da024c23b887a8127138439c80f90ea901060068041012612e4449888d10a636fc055409380460f64269866909f6224406784ef03c210ec05f80cb0eee004c09d8c0b06f611e2020c8510082222a040c7fd00a700b401181931136042c029407989c2026a03bc05f001101ce00584b9096622e2016c02d102901b60058818805b006c41f802d096e226c016829d00d312cc445402d8f76060c37387a500aa374c2dc80c31b3e18340168e2d0b7e11cc20a806900da224427786fe80db1334239808110f6226c2fc83d906ee111424f840480d338b423981830dce1e945e38755068e138403483f9112101a6022888a80ab002c44e404780162002016c7bb107e0e4c442400b80362144023800b1b4e00b402a8023029a222a005c00b0ff9011e0238055801601e2020c475008100b6036800b801619c40348023014e015403b800b0ce201a401184d5014e00b40ae827302c613d41f380bd181616545058cb30552031c070879d0c421af40394077801619c40348023014e0154050800a80d70cc405c8506801701a401180a700ee01a4011802d0126058c005806a812701a401184d5014e057413980bd0a0d01a603480d3005901a606c8093005a03343dd8069037e12dc26e80dd0a021d7435e865704aa20fc06f886081b306fc05080cd8126142c44d40c789aa029c0ae83e7017a302c22d8cb30d2d01de063805589ea03d402a402d805a21ba034c1d51a1213e40ae81c107b213441af80b101b2100452285a90b4611ec1df806900ed02e60ff80b50199005636d8014815b02e405640d38f76034612b882a817b302c088824c81731fd41318866816720846f887f4815b132c3ed40a58a0e049c0f44093805a127203cc02d1c7101b65e9802d9ae600b2026c1ff064e2fec17b81f4805b01b402680bd005a1ff2026c079009a01b203cc1d100d900b6036802d031a078c03c87ba805b01b40168164809b01340114081896e21443dd831d01ce214440a80bb0b7e060c716888b01ba1054372847304f621ea036c06d064e3652036c06d031220fc03680071136006c040882b0ffa024c051c18d0f75024e0ac81fd0cca37cc36c83410d422c54430406d8d422a8414a801b107e21440a98815012620ac18e8665068e07f4448806d10c1024e1a3882d1126218c0fe8319027a289c036400f89ba003a047c0b319f5022e0458d5111d502260af84cd0126071c20d848107ee17c405640799056094c41f406d82b6028a033c1a9033d015610c806700d9011e44d802d8cf6008a015c0a90b560ccc5f340258392008e0048891110a009c0168023004a1384350889b154221844d68bc701123a02013c02b113a008c0238193004600b40128885004e226c6ac87fc808f006c428889d004620fc740802509ca00b4011831b110a))) (q (ReplayFast.packedGroup 6 0xf40c780190006002643082d110a1000e000889b0036001c0c587fd002e004c0ff80148003000435280068003000c004801b001a001c342886f032a062c3dd800101a1002600d800d000e0014008818f0862004a001c005000e12ac0018dcb003a003a001c003129a0014255882b003621bc004806101c6002a004c0050ef2001a001c01f000a16942ca84ab105619a4003802100060022010c01b10de175c6708060803f001420e80068033001400b80190025006e0108007032e007c008801b000d00860c88006803f001c44e8191000e06643dd86a3003e20ac1298537107d007e00086850019000644e8005095613ac376848b0002052c008c005102a226c01f87fc801b227400880070aee007c0cc8095003e13b434f8005041a11f4054800d0b4616a41df8b6705e20bf41108d610ba9007e276869f000a11f4335801f0dda052c0cd835301fe0c9c3218368803f00140758353032e13b434f84c702561e3c6498cc4802322740038011143e063c0c880138f7612644374011800e0d7c002818f08fa131c0c58013001e1e3c2c28541011e004200ec4eb12b603f4662401985ca06f400c81cb057e367415d857f08f5006e00286a51c260ca40c881970332365c1ae86a509a60b643bc8c930b15006628e808c802f034c43740118796004443d401597be06c404383f3177d003e00787788013131c1ec800880271a7c095401180220ea416b86f280230ea400883af072e2cd2008cb3107462e6a007c4c70c32256a006c0a907fa358473c400b81aa066a002c0050051002627584b0800f225c002c01b10a200dc00380110046001423980090516044c43d84771121002601b8081000f00dc008800f000a008c003800910fa11dc00640098046001c00684b9000e002c44f8023004a002440b40078046001c02d8e468023003c0028055002600dc44d87bb002a224425c84df00220204266852f01de1d5c2808415011202ac464401588ee11cc00e80648027015401b87bb08862212004c09d00122db2007c00f065200cc003400f8082008c2698669002213ec03340098db20262002c007045a0024073805509be00dc25c84ff0eaa1d5c36d85af1c2e047408c8005004a2052002cbc70009002600780270026002426f8015097213fc3aa875717861b6c00b8019008a007c448802b099a03ba00fc00b09c600ec6f987b28033137c25c84ff0eaa2f0c3de88631be2138c0df882c802f137c25c84ff0eae1d7435e875517860044005802f002e32bc39280b3004206fa00bc87110c60b4439240158012137c0078027002200c425b831d09fe1d5c36d8bcb0ce6178c00a88910056106c2668481194639f401c812d02c2017a00ac0270026002401884b709be13fc3aa8bc300220052004c00f004e0044020802d0972010c02280171122002420d8481099a01fc3ab84ff09c202240364013804e003c0088041006e12e418d804709be13fc3ab86db179616bc70b8087022e004c022801905961bd402585950bc61eec6f888251a22266c4918823082a03a2009c4b909be13fc3ab86db0b5e021c171800706aa004427d87bd088637c4443882d002607fc02685a90a36189c0ec81e7003e0b22023c00f004e010401b84b90086011400b88910012106c24084cd0e1601fc638806c808b001c0df83270aa21ce2021c00b113d00de00887fc806300443ff40138aaa004a017c7b50cae1eca013c00f1c26010200bc00b09ba1efc6f8882e8027004c0ce400f8022003c45b8007002e137c27f87570eba1b6c35e8027063616bc70b8d51010e020c1e48019195e267c2ca8745104e2fec01740278022003c00b80270ff1004e0af835503fe0c9c5fd830f015e027c1358a2f00b2004a013c011116e137c27f87570db6041c0414017801e00b400b80310dc21e740058691113d005627187f2801f009c26f800f008606fc00884b909fe1d5c36d8e171aa20f246f88826801f00dc01384df001e010c00a87b910d237c439b88268087010400787370022009c3d484df0022018a01bc3610081005e0058016804f0044039800f000e002c0138041006e1b6c3ab84ff09c20f641d6894501b6234a020c0111c7100de013802d006306fc00880730016022c3df402d8022011a013c0110016200400bc015111d003e0088009115e003c44884dd09fe1d5c36d801700122244008808301761fe43dc84431101005e008800b0a4202ec013400f802222bc00784df09fe1d543ab8bc30db6005c188833f076e02dc72c860d059e16e401584e310c210dc0034017802222bc00784df09fe1d5c36d8017005700440df8050802f0044457800f09be13fc3aa8bc309c6005c3f987b30886216a00bc00f1b46004445784df09fe1d5c36d80ac801f003c008c0550056039c00b8011009e218403d81bf01a50046027802b00aa137c008802d10de005c0ae889b10562184119888503122054272889100be08c41d8888a805b00ac07381bf002e0154437886109ca00b200bc02b01ce00c400b80d280630154437800703120b8440a40178062001c1aa833102ba07fc2da8a0b0162088402b8017006e02d402140318022015401580e7000e035c06e80311c9e16e46eb80d2806321bc020801101ae015426f802b01ce03742808757179600c406b84df01ce0374280875517860d2c07b81248083) (q (ReplayFast.packedGroup 1 0x65400680011136006c4378005000e000c40a80350e3e128c0088017002602c40ff8b4317be0022001c00d0036000444d886f067e001c002818b0ffa) (ReplayFast.packedGroup 0 0xe003400080030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23492 : (runProg 6 (evenMask 217) (s23492,get4 s23492 0) p23492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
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
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h56 h64 h76 h80 h88 h99 h103 h104 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u84 := (R (R (R (R (R Z4948 u12 12) u20 20) u56 56) u76 76) u120 120)
  have good : Claims4 f s23492 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4920 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z6216,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1975,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5022 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1328,Z6512,Z1328,Z1328⟩,(R u124 Z2271 124),Z3208⟩,⟨⟨(R u80 Z390 80),Z5533,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1492 93),Z6662,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2459 u16 16) u64 64),Z3545⟩,⟨⟨(R u80 Z759 80),Z6024,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1759 u97 97),(R Z7551 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u84 Z2664 84),Z3850⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4955 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z6280,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2121 109),(R u124 Z3031 124)⟩,⟨⟨Z285,(R (R Z5069 u56 56) u120 120),Z285,Z285⟩,⟨Z1360,Z6550,Z1360,Z1360⟩,(R u109 Z2319 109),(R u124 Z3297 124)⟩,⟨⟨Z491,(R (R Z5668 u56 56) u120 120),Z491,Z491⟩,⟨(R u29 Z1509 29),(R Z6723 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2522,Z3615⟩,⟨⟨(R u80 Z827 80),(R Z6068 u99 99),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1824,(R (R Z7747 u64 64) u104 104),Z1824,Z1824⟩,Z2769,Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4977 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,Z6378,Z1190,Z1190⟩,Z2180,(R u124 Z3087 124)⟩,⟨⟨Z302,(R (R Z5231 u56 56) u120 120),Z302,Z302⟩,⟨Z1406,(R Z6586 u99 99),Z1406,Z1406⟩,(R u45 Z2338 45),Z3351⟩,⟨⟨Z550,(R (R Z5849 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1564 29),(R Z6893 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2554 113),Z3668⟩,⟨⟨(R Z934 u81 81),Z6116,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1859,(R u103 Z2827 103),Z4757⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u29 Z1255 29),Z6426,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2225,(R u124 Z3103 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z5460 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1444 84),(R Z6620 u104 104),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2386 45),Z3458⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5992,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z7369 u64 64) u99 99),Z1606,Z1606⟩,(R u49 Z2591 49),Z3769⟩,⟨⟨(R u84 Z1023 84),(R Z6168 u64 64),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u109 (R u103 Z1912 103) 109),Z2942,(R (R Z4864 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4925 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z6240,Z1095,Z1095⟩,(R (R u103 (R Z2026 u99 99) 103) u104 104),Z2992⟩,⟨⟨Z255,(R (R Z5028 u12 12) u76 76),Z255,Z255⟩,⟨Z1343,Z6520,Z1343,Z1343⟩,(R u124 Z2282 124),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z414 1),Z5549,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1496 93),(R Z6672 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2482 u104 104),Z3566⟩,⟨⟨(R u80 Z806 80),Z6034,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1763 u97 97),(R Z7617 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2682 49),Z3857⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4960 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,(R Z6292 u64 64),Z1146,Z1146⟩,Z2136,(R u124 Z3035 124)⟩,⟨⟨Z289,(R (R Z5144 u56 56) u120 120),Z289,Z289⟩,⟨Z1368,Z6558,Z1368,Z1368⟩,(R u109 Z2323 109),Z3306⟩,⟨⟨Z504,(R (R Z5713 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1530 93),(R Z6798 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2526 49),Z3620⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6078,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1828,(R (R Z7781 u64 64) u99 99),Z1828,Z1828⟩,Z2779,(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4981 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),Z6386,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2185,(R u124 Z3091 124)⟩,⟨⟨Z329,(R (R Z5273 u56 56) u120 120),Z329,Z329⟩,⟨Z1410,(R Z6594 u99 99),Z1410,Z1410⟩,(R u109 Z2358 109),Z3357⟩,⟨⟨Z556,Z5954,Z556,Z556⟩,⟨(R u29 Z1568 29),(R Z7009 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2558 113),Z3710⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6130,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R (R Z1866 u99 99) u104 104),Z2831,(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5005 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1287 93),Z6434,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2237 u99 99),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z354,(R (R Z5477 u56 56) u120 120),Z354,Z354⟩,⟨(R u124 Z1452 124),Z6630,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2409 109),Z3488⟩,⟨⟨(R Z694 u16 16),(R Z6000 u104 104),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u88 88),(R Z7514 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2612 113),Z3794⟩,⟨⟨(R u84 Z1030 84),Z6182,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1940,Z2964,(R (R Z4890 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4930 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1107 24),Z6256,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2041,Z3016⟩,⟨⟨Z267,(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),Z267,Z267⟩,⟨Z1351,(R Z6534 u99 99),Z1351,Z1351⟩,(R u45 Z2303 45),Z3259⟩,⟨⟨(R u65 Z441 65),(R (R Z5594 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1501 29),(R Z6686 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3585⟩,⟨⟨(R u80 Z813 80),Z6046,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1789 u33 33),(R (R Z7711 u64 64) u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2719 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4966 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1152 24),Z6364,(R u24 Z1152 24),(R u24 Z1152 24)⟩,Z2152,(R u124 Z3079 124)⟩,⟨⟨Z293,Z5163,Z293,Z293⟩,⟨Z1380,(R (R Z6570 u99 99) u104 104),Z1380,Z1380⟩,(R u109 Z2328 109),Z3319⟩,⟨⟨(R Z508 u76 76),(R (R Z5770 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1534 93),Z6842,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2530 49),Z3639⟩,⟨⟨(R u84 Z920 84),Z6086,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1832,(R (R Z7802 u64 64) u104 104),Z1832,Z1832⟩,(R Z2783 u120 120),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1203 24),(R Z6400 u64 64),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2189,(R u124 Z3095 124)⟩,⟨⟨Z334,(R (R Z5308 u56 56) u120 120),Z334,Z334⟩,⟨Z1414,(R Z6602 u104 104),Z1414,Z1414⟩,(R u109 Z2362 109),Z3390⟩,⟨⟨(R Z560 u76 76),Z5966,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1582 93),(R Z7127 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2577 49),Z3735⟩,⟨⟨(R u84 Z970 84),(R Z6138 u104 104),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1871,(R u49 Z2895 49),Z4811⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5010 u12 12) u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1304 u81 81),Z6444,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2241 u99 99),Z3158⟩,⟨⟨(R u24 Z363 24),Z5510,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1484 93),Z6638,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2420 109),Z3495⟩,⟨⟨Z722,Z6008,Z722,Z722⟩,⟨(R Z1734 u33 33),(R (R Z7538 u64 64) u99 99),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2628,Z3813⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z6196,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z1957,(R u124 Z2975 124),(R (R Z4907 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4936 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z6270,Z1114,Z1114⟩,(R u45 Z2084 45),(R u124 Z3026 124)⟩,⟨⟨Z277,(R (R Z5049 u12 12) u76 76),Z277,Z277⟩,⟨Z1356,Z6542,Z1356,Z1356⟩,(R u109 Z2315 109),(R u124 Z3291 124)⟩,⟨⟨Z465,Z5616,Z465,Z465⟩,⟨(R u29 Z1505 29),Z6704,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2511 113),Z3595⟩,⟨⟨(R u80 Z823 80),Z6060,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1820,(R (R Z7733 u99 99) u104 104),Z1820,Z1820⟩,Z2752,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4970 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1158 24),(R Z6370 u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2171,(R u124 Z3083 124)⟩,⟨⟨Z297,Z5177,Z297,Z297⟩,⟨Z1396,(R Z6578 u99 99),Z1396,Z1396⟩,(R u45 Z2333 45),Z3331⟩,⟨⟨Z512,(R (R Z5798 u56 56) u120 120),Z512,Z512⟩,⟨(R u29 Z1554 29),(R Z6856 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2550 113),Z3645⟩,⟨⟨(R u84 Z924 84),(R Z6098 u64 64),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1836,(R Z7829 u64 64),Z1836,Z1836⟩,Z2787,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4992 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R Z6414 u99 99),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,Z2199,(R u124 Z3099 124)⟩,⟨⟨(R u103 Z341 103),Z5444,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z6610 u104 104),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,Z2381,Z3451⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5980,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1592 93),(R Z7247 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2587 49),Z3762⟩,⟨⟨Z980,Z6154,Z980,Z980⟩,(R u109 (R u103 Z1899 103) 109),(R u113 Z2928 113),Z4837⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5015 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1321,(R Z6500 u99 99),Z1321,Z1321⟩,Z2253,Z3201⟩,⟨⟨(R u24 Z372 24),Z5527,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1488 93),Z6654,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2424 109),Z3501⟩,⟨⟨(R Z748 u16 16),Z6016,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1750,(R Z7542 u104 104),Z1750,Z1750⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3830⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z6208,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,(R Z1971 u104 104),(R u124 Z2984 124),(R (R Z4914 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4922 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),Z6224,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z1976 u104 104),Z2989⟩,⟨⟨(R u65 Z233 65),(R (R Z5023 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z6514,Z1330,Z1330⟩,(R u124 Z2274 124),Z3209⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5535,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1493 93),Z6664,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2460 u16 16) u64 64),Z3547⟩,⟨⟨Z768,(R Z6026 u64 64),Z768,Z768⟩,⟨(R Z1760 u97 97),(R Z7587 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u124 Z2668 124),Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4956 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z6284,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2122 109),(R u124 Z3032 124)⟩,⟨⟨Z286,Z5092,Z286,Z286⟩,⟨Z1363,Z6552,Z1363,Z1363⟩,(R u109 Z2320 109),Z3300⟩,⟨⟨Z492,(R (R Z5694 u56 56) u120 120),Z492,Z492⟩,⟨(R u29 Z1510 29),Z6724,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2523 49),Z3616⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z6070 u104 104),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1825,(R Z7753 u64 64),Z1825,Z1825⟩,Z2770,Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4978 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,Z6380,Z1193,Z1193⟩,Z2182,(R u124 Z3088 124)⟩,⟨⟨Z308,Z5234,Z308,Z308⟩,⟨Z1407,(R Z6588 u99 99),Z1407,Z1407⟩,(R u45 Z2339 45),Z3352⟩,⟨⟨Z551,Z5852,Z551,Z551⟩,⟨(R u29 Z1565 29),(R Z6951 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2555 113),Z3675⟩,⟨⟨Z936,Z6118,Z936,Z936⟩,Z1860,Z2828,Z4758⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5000 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1278 u17 17),Z6428,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2231,(R u124 Z3104 124)⟩,⟨⟨(R u103 Z346 103),Z5464,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u124 Z1446 124),(R Z6624 u104 104),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2394 45),Z3460⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5994 u99 99),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7376 u64 64) u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2602 113),Z3771⟩,⟨⟨(R u84 Z1024 84),Z6172,(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z1924,Z2946,(R (R Z4872 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4926 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1096 24),Z6242,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R (R u103 Z2027 103) u104 104),Z2997⟩,⟨⟨Z261,(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),Z261,Z261⟩,⟨Z1347,Z6524,Z1347,Z1347⟩,(R u124 Z2285 124),(R Z3235 u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z5555 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1497 93),Z6678,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2490 49),Z3575⟩,⟨⟨(R u80 Z807 80),Z6036,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z7696 u64 64),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u113 Z2708 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),Z6350,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2147,Z3038⟩,⟨⟨Z290,Z5148,Z290,Z290⟩,⟨Z1369,Z6560,Z1369,Z1369⟩,(R u109 Z2324 109),(R u124 Z3309 124)⟩,⟨⟨Z505,(R (R Z5739 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1531 93),(R Z6838 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2527 49),Z3632⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6080,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1829,(R (R Z7790 u64 64) u99 99),Z1829,Z1829⟩,Z2780,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4982 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),Z6390,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2186,(R u124 Z3092 124)⟩,⟨⟨(R u103 Z330 103),(R (R Z5281 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1411,(R Z6596 u99 99),Z1411,Z1411⟩,(R u109 Z2359 109),Z3359⟩,⟨⟨Z557,Z5956,Z557,Z557⟩,⟨(R u29 Z1569 29),(R (R Z7015 u64 64) u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2574,Z3725⟩,⟨⟨(R u84 Z967 84),Z6132,(R u84 Z967 84),(R u84 Z967 84)⟩,(R (R Z1867 u99 99) u104 104),(R u103 Z2832 103),Z4799⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5006 u12 12) u76 76),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1292 93),Z6436,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2238,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u24 Z356 24),Z5493,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6632,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u109 (R u103 Z2410 103) 109),Z3489⟩,⟨⟨(R Z695 u16 16),Z6002,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,(R Z7521 u64 64),Z1712,Z1712⟩,(R u113 Z2614 113),Z3795⟩,⟨⟨(R u84 Z1031 84),Z6184,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1943,Z2965,(R (R Z4899 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4931 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z1108 24),(R Z6258 u99 99),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2045,Z3018⟩,⟨⟨Z270,(R (R Z5045 u12 12) u76 76),Z270,Z270⟩,⟨Z1353,(R Z6536 u99 99),Z1353,Z1353⟩,(R u45 Z2312 45),Z3260⟩,⟨⟨(R u65 Z446 65),Z5608,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),(R Z6688 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2506 113),Z3587⟩,⟨⟨(R u80 Z817 80),Z6048,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7717 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2731,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4967 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1154 24),(R Z6366 u99 99),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2156,(R u124 Z3080 124)⟩,⟨⟨Z294,Z5164,Z294,Z294⟩,⟨Z1381,(R (R Z6572 u99 99) u104 104),Z1381,Z1381⟩,(R u45 Z2330 45),Z3320⟩,⟨⟨(R Z509 u76 76),Z5777,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z6848 u99 99) u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2531 49),Z3641⟩,⟨⟨(R u84 Z921 84),Z6090,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1833,(R (R Z7816 u64 64) u104 104),Z1833,Z1833⟩,(R Z2784 u120 120),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4989 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1204 24),Z6408,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2192,(R u124 Z3096 124)⟩,⟨⟨(R u103 Z335 103),(R (R Z5309 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z6604 u104 104),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u109 Z2363 109),Z3424⟩,⟨⟨(R Z561 u76 76),Z5974,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z7144 u64 64) u99 99),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2578 49),Z3756⟩,⟨⟨(R u84 Z971 84),Z6146,(R u84 Z971 84),(R u84 Z971 84)⟩,(R u45 Z1879 45),(R u49 Z2902 49),(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5011 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1307,(R Z6448 u64 64),Z1307,Z1307⟩,Z2242,(R Z3181 u64 64)⟩,⟨⟨(R u24 Z365 24),Z5511,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1485 93),Z6644,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2421 109),Z3496⟩,⟨⟨Z724,Z6010,Z724,Z724⟩,⟨(R Z1735 u33 33),(R Z7539 u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3820⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z6198 u99 99),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z1967,(R u124 Z2976 124),(R (R Z4909 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4952 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,Z6272,Z1128,Z1128⟩,(R u109 Z2110 109),(R u124 Z3028 124)⟩,⟨⟨Z281,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),Z281,Z281⟩,⟨Z1357,Z6544,Z1357,Z1357⟩,(R u109 Z2316 109),Z3293⟩,⟨⟨Z466,(R (R Z5621 u56 56) u120 120),Z466,Z466⟩,⟨(R u29 Z1506 29),(R Z6708 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2512 113),Z3596⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z6062,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1821,(R Z7735 u99 99),Z1821,Z1821⟩,Z2754,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4972 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,(R Z6371 u104 104),Z1164,Z1164⟩,Z2176,(R u124 Z3084 124)⟩,⟨⟨Z298,(R (R Z5189 u56 56) u120 120),Z298,Z298⟩,⟨Z1400,(R Z6580 u99 99),Z1400,Z1400⟩,(R u45 Z2335 45),Z3337⟩,⟨⟨Z525,Z5800,Z525,Z525⟩,⟨(R u29 Z1555 29),(R Z6857 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2551 113),Z3647⟩,⟨⟨Z926,(R Z6100 u64 64),Z926,Z926⟩,⟨Z1837,(R Z7831 u64 64),Z1837,Z1837⟩,Z2802,(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4993 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R Z6416 u99 99),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,Z2209,(R u124 Z3100 124)⟩,⟨⟨(R u103 Z342 103),Z5448,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1440,(R Z6612 u104 104),Z1440,Z1440⟩,Z2382,Z3452⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5986,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z7271 u64 64) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2588 49),Z3763⟩,⟨⟨(R Z988 u81 81),Z6156,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u109 Z1905 109),(R u113 Z2933 113),Z4852⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1322,(R Z6504 u104 104),Z1322,Z1322⟩,(R (R Z2266 u12 12) u60 60),Z3205⟩,⟨⟨Z380,(R (R Z5528 u56 56) u120 120),Z380,Z380⟩,⟨(R u93 Z1489 93),Z6656,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2435,Z3503⟩,⟨⟨(R u80 Z755 80),Z6018,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1751,(R Z7543 u104 104),Z1751,Z1751⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3843⟩,⟨⟨Z1042,Z6210,Z1042,Z1042⟩,(R Z1972 u104 104),(R u124 Z2985 124),(R (R Z4915 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4923 u12 12) u76 76),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1082 93),Z6228,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R u103 (R Z2024 u99 99) 103) u104 104),Z2990⟩,⟨⟨Z244,(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),Z244,Z244⟩,⟨Z1341,Z6516,Z1341,Z1341⟩,(R u124 Z2276 124),Z3211⟩,⟨⟨Z406,Z5540,Z406,Z406⟩,⟨(R u93 Z1494 93),Z6666,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2461 u16 16) u64 64),Z3555⟩,⟨⟨Z776,(R Z6028 u64 64),Z776,Z776⟩,⟨(R Z1761 u97 97),(R (R Z7604 u64 64) u99 99),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u124 (R u84 Z2669 84) 124),Z3855⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4957 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),Z6288,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2128 109),(R u124 Z3033 124)⟩,⟨⟨Z287,(R (R Z5098 u56 56) u120 120),Z287,Z287⟩,⟨Z1364,Z6554,Z1364,Z1364⟩,(R u109 Z2321 109),(R u124 Z3302 124)⟩,⟨⟨Z502,Z5696,Z502,Z502⟩,⟨(R u93 Z1527 93),(R Z6730 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2524 49),Z3618⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z6074,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1826,(R (R Z7770 u99 99) u104 104),Z1826,Z1826⟩,Z2777,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4979 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),Z6382,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2183,(R u124 Z3089 124)⟩,⟨⟨Z317,(R (R Z5243 u56 56) u120 120),Z317,Z317⟩,⟨Z1408,(R Z6590 u99 99),Z1408,Z1408⟩,(R u109 Z2356 109),Z3353⟩,⟨⟨Z554,(R (R Z5859 u56 56) u120 120),Z554,Z554⟩,⟨(R u29 Z1566 29),(R Z6991 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2556 113),Z3691⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6120,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,Z1864,(R u103 Z2829 103),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5001 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1281 93),Z6430,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2234,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z347,Z5466,Z347,Z347⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6626 u64 64) u104 104),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u45 Z2395 45),Z3462⟩,⟨⟨Z671,(R Z5996 u99 99),Z671,Z671⟩,⟨(R u80 Z1642 80),(R Z7382 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2603 113),Z3773⟩,⟨⟨(R u84 Z1025 84),Z6178,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1936,Z2952,(R (R Z4885 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4927 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1098 24),Z6244,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R (R u103 (R Z2028 u99 99) 103) u104 104),Z2999⟩,⟨⟨Z262,(R (R Z5040 u12 12) u76 76),Z262,Z262⟩,⟨Z1348,Z6528,Z1348,Z1348⟩,(R Z2290 u76 76),Z3242⟩,⟨⟨(R u65 Z434 65),Z5588,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),Z6680,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2492 49),Z3581⟩,⟨⟨(R u80 Z811 80),Z6038,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7704 u64 64) u99 99),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 Z2713 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4964 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z6360,Z1148,Z1148⟩,Z2150,Z3043⟩,⟨⟨Z291,(R (R Z5153 u56 56) u120 120),Z291,Z291⟩,⟨Z1370,(R Z6566 u64 64),Z1370,Z1370⟩,(R u109 Z2325 109),(R Z3314 u120 120)⟩,⟨⟨(R Z506 u76 76),(R (R Z5757 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),(R Z6839 u99 99),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2528 49),Z3633⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6082,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1830,(R (R Z7795 u64 64) u99 99),Z1830,Z1830⟩,(R Z2781 u120 120),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4985 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),Z6392,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2187,(R u124 Z3093 124)⟩,⟨⟨Z332,(R (R Z5294 u56 56) u120 120),Z332,Z332⟩,⟨Z1412,(R (R Z6598 u64 64) u99 99),Z1412,Z1412⟩,(R u109 Z2360 109),Z3375⟩,⟨⟨Z558,Z5958,Z558,Z558⟩,⟨(R u93 Z1580 93),(R Z7021 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2575,Z3729⟩,⟨⟨(R u84 Z968 84),(R Z6134 u99 99),(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z1868 u99 99),(R u103 Z2833 103),Z4803⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5007 u12 12) u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1293 93),Z6440,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2239 u99 99),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u24 Z359 24),(R (R Z5504 u56 56) u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6634,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u109 Z2411 109),Z3491⟩,⟨⟨(R u80 Z708 80),Z6004,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1723,(R Z7523 u104 104),Z1723,Z1723⟩,(R u113 Z2616 113),Z3799⟩,⟨⟨(R u84 Z1035 84),Z6192,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1948,(R Z2970 u60 60),Z4903⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),Z35,Z35⟩,⟨(R u24 Z1109 24),(R Z6260 u99 99),(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z2048,(R Z3021 u60 60)⟩,⟨⟨Z275,(R (R Z5046 u12 12) u76 76),Z275,Z275⟩,⟨Z1354,(R Z6538 u104 104),Z1354,Z1354⟩,(R u109 Z2313 109),Z3261⟩,⟨⟨Z455,Z5611,Z455,Z455⟩,⟨(R u29 Z1503 29),Z6694,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2507 113),Z3589⟩,⟨⟨(R u80 Z818 80),Z6050,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1818,(R Z7726 u64 64),Z1818,Z1818⟩,Z2734,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4968 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1155 24),(R Z6368 u99 99),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2158,(R u124 Z3081 124)⟩,⟨⟨Z295,(R (R Z5174 u56 56) u120 120),Z295,Z295⟩,⟨Z1394,(R Z6574 u99 99),Z1394,Z1394⟩,(R u45 Z2331 45),Z3321⟩,⟨⟨Z510,(R (R Z5784 u56 56) u120 120),Z510,Z510⟩,⟨(R u93 Z1536 93),(R Z6850 u99 99),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2532 49),Z3642⟩,⟨⟨(R u84 Z922 84),Z6092,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1834,(R Z7822 u64 64),Z1834,Z1834⟩,Z2785,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4990 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1209 24),Z6410,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2197,(R u124 Z3097 124)⟩,⟨⟨(R u103 Z336 103),Z5433,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z6606 u104 104),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u109 Z2364 109),Z3427⟩,⟨⟨(R Z562 u76 76),Z5976,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z7151 u64 64) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2579 49),Z3758⟩,⟨⟨(R u84 Z972 84),Z6148,(R u84 Z972 84),(R u84 Z972 84)⟩,(R u45 Z1880 45),(R u113 Z2921 113),Z4824⟩⟩,⟨⟨⟨Z180,(R (R Z5012 u12 12) u76 76),Z180,Z180⟩,⟨Z1310,Z6496,Z1310,Z1310⟩,Z2243,(R Z3182 u64 64)⟩,⟨⟨Z366,Z5521,Z366,Z366⟩,⟨(R u93 Z1486 93),(R Z6650 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3498⟩,⟨⟨(R Z746 u16 16),Z6012,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1736 u33 33),(R Z7540 u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R (R Z2651 u20 20) u56 56),Z3823⟩,⟨⟨(R u84 Z1039 84),(R Z6200 u99 99),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1968,Z2979,(R (R Z4910 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4953 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,Z6276,Z1139,Z1139⟩,(R u109 Z2115 109),(R u124 Z3029 124)⟩,⟨⟨Z282,(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),Z282,Z282⟩,⟨Z1358,Z6546,Z1358,Z1358⟩,(R u109 Z2317 109),Z3294⟩,⟨⟨Z476,Z5652,Z476,Z476⟩,⟨(R u29 Z1507 29),(R Z6712 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2515 113),Z3613⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z6064,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1822,(R (R Z7740 u64 64) u99 99),Z1822,Z1822⟩,(R Z2757 u56 56),Z3879⟩⟩,⟨⟨⟨Z88,(R (R Z4973 u12 12) u76 76),Z88,Z88⟩,⟨Z1167,(R Z6372 u104 104),Z1167,Z1167⟩,Z2177,(R u124 Z3085 124)⟩,⟨⟨Z299,Z5192,Z299,Z299⟩,⟨Z1402,(R Z6582 u99 99),Z1402,Z1402⟩,(R u45 Z2336 45),Z3339⟩,⟨⟨Z531,Z5801,Z531,Z531⟩,⟨(R u29 Z1556 29),(R (R Z6862 u64 64) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2552 113),Z3649⟩,⟨⟨Z927,Z6104,Z927,Z927⟩,Z1838,Z2805,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4995 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R Z6418 u104 104),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,Z2219,(R u124 Z3101 124)⟩,⟨⟨Z343,Z5452,Z343,Z343⟩,⟨(R u84 Z1441 84),(R Z6616 u104 104),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2383 45),Z3454⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5988,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),(R Z7312 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2589 49),Z3764⟩,⟨⟨(R u84 Z1018 84),Z6164,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u109 Z1906 109),(R u113 Z2934 113),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5019 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1323,Z6508,Z1323,Z1323⟩,Z2269,Z3206⟩,⟨⟨(R u80 Z381 80),Z5530,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1490 93),Z6658,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2456 u64 64),Z3505⟩,⟨⟨(R u80 Z756 80),Z6020,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1755,(R Z7544 u104 104),Z1755,Z1755⟩,(R u124 Z2662 124),Z3847⟩,⟨⟨(R u29 Z1044 29),Z6212,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1973 u104 104),(R u124 Z2986 124),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4924 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z6232 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R u103 (R Z2025 u99 99) 103) u104 104),Z2991⟩,⟨⟨Z247,(R (R Z5027 u12 12) u76 76),Z247,Z247⟩,⟨Z1342,Z6518,Z1342,Z1342⟩,(R u124 Z2280 124),(R Z3232 u64 64)⟩,⟨⟨(R u1 Z408 1),Z5544,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z6668,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u80 Z2480 80),Z3559⟩,⟨⟨(R u80 Z805 80),Z6030,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1762 u97 97),(R (R Z7611 u64 64) u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u124 (R u84 Z2674 84) 124),Z3856⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4959 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),(R Z6291 u64 64),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R Z2133 u97 97),(R u124 Z3034 124)⟩,⟨⟨Z288,(R (R Z5123 u56 56) u120 120),Z288,Z288⟩,⟨Z1367,Z6556,Z1367,Z1367⟩,(R u109 Z2322 109),(R u124 Z3303 124)⟩,⟨⟨Z503,(R (R Z5703 u56 56) u120 120),Z503,Z503⟩,⟨(R u93 Z1528 93),(R Z6740 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2525 49),Z3619⟩,⟨⟨Z883,Z6076,Z883,Z883⟩,⟨Z1827,(R (R (R Z7775 u64 64) u99 99) u104 104),Z1827,Z1827⟩,Z2778,Z3886⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4980 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),Z6384,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2184,(R u124 Z3090 124)⟩,⟨⟨(R Z323 u39 39),(R (R Z5254 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1409,(R Z6592 u99 99),Z1409,Z1409⟩,(R u109 Z2357 109),Z3355⟩,⟨⟨Z555,(R (R Z5871 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1567 29),(R (R Z7008 u64 64) u99 99),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2557 113),Z3708⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6128,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R (R Z1865 u99 99) u104 104),(R u103 Z2830 103),Z4767⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5003 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1286 93),Z6432,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2236 u99 99),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z353,(R (R Z5469 u56 56) u120 120),Z353,Z353⟩,⟨(R u84 Z1450 84),(R (R Z6628 u64 64) u104 104),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2398 45),Z3465⟩,⟨⟨(R Z693 u16 16),(R Z5998 u104 104),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u80 Z1651 80),(R Z7493 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2605 113),Z3793⟩,⟨⟨(R u84 Z1029 84),Z6180,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1937,Z2953,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4928 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),Z6252,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u103 (R Z2029 u99 99) 103),Z3011⟩,⟨⟨Z263,(R (R Z5041 u12 12) u76 76),Z263,Z263⟩,⟨Z1350,(R Z6532 u64 64),Z1350,Z1350⟩,(R u45 Z2297 45),Z3258⟩,⟨⟨(R u65 Z440 65),Z5592,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z6682,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2496 49),Z3582⟩,⟨⟨(R u80 Z812 80),Z6040,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7705 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2714 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4965 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1151 24),Z6362,(R u24 Z1151 24),(R u24 Z1151 24)⟩,Z2151,Z3051⟩,⟨⟨Z292,Z5158,Z292,Z292⟩,⟨Z1376,(R Z6568 u64 64),Z1376,Z1376⟩,(R u109 Z2326 109),Z3317⟩,⟨⟨(R Z507 u76 76),Z5768,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1533 93),(R Z6840 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2529 49),Z3635⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6084,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1831,(R Z7800 u104 104),Z1831,Z1831⟩,(R Z2782 u120 120),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4986 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z6396,Z1200,Z1200⟩,Z2188,(R u124 Z3094 124)⟩,⟨⟨(R u103 Z333 103),Z5297,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1413,(R (R Z6600 u64 64) u99 99),Z1413,Z1413⟩,(R u109 Z2361 109),Z3385⟩,⟨⟨(R Z559 u76 76),Z5962,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1581 93),(R Z7087 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2576 49),Z3733⟩,⟨⟨(R u84 Z969 84),(R Z6136 u99 99),(R u84 Z969 84),(R u84 Z969 84)⟩,(R (R Z1869 u99 99) u104 104),(R Z2835 u120 120),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨Z174,(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),Z174,Z174⟩,⟨(R u93 Z1299 93),Z6442,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2240 u99 99),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z360,Z5508,Z360,Z360⟩,⟨(R u29 Z1483 29),Z6636,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3493⟩,⟨⟨(R u80 Z712 80),Z6006,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1733 u33 33),(R (R Z7531 u99 99) u104 104),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R Z2626 u99 99),Z3800⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z6194,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z1956,(R u124 Z2973 124),(R (R Z4906 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4935 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),(R Z6264 u104 104),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R Z2053 u39 39) u56 56),(R Z3023 u60 60)⟩,⟨⟨Z276,(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),Z276,Z276⟩,⟨Z1355,(R Z6540 u104 104),Z1355,Z1355⟩,(R u109 Z2314 109),Z3263⟩,⟨⟨Z459,(R (R Z5613 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1504 29),(R Z6700 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2508 113),Z3591⟩,⟨⟨(R u80 Z819 80),Z6058,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1819,(R Z7731 u64 64),Z1819,Z1819⟩,Z2743,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4969 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1156 24),(R Z6369 u104 104),(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z2159,(R u124 Z3082 124)⟩,⟨⟨Z296,Z5176,Z296,Z296⟩,⟨Z1395,(R Z6576 u99 99),Z1395,Z1395⟩,(R u45 Z2332 45),Z3328⟩,⟨⟨(R Z511 u76 76),(R (R Z5785 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1553,(R (R Z6855 u64 64) u99 99),Z1553,Z1553⟩,(R u113 Z2549 113),Z3644⟩,⟨⟨(R u84 Z923 84),Z6094,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1835,(R Z7826 u64 64),Z1835,Z1835⟩,(R Z2786 u120 120),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4991 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1215 24),Z6412,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2198,(R u124 Z3098 124)⟩,⟨⟨Z340,Z5441,Z340,Z340⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z6608 u104 104),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u109 Z2365 109),Z3430⟩,⟨⟨(R Z563 u76 76),Z5978,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1591 93),(R Z7207 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2586 49),Z3759⟩,⟨⟨Z979,Z6150,Z979,Z979⟩,(R (R Z1894 u33 33) u39 39),(R u113 Z2927 113),Z4827⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5014 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1311,(R Z6498 u99 99),Z1311,Z1311⟩,Z2247,Z3195⟩,⟨⟨(R u24 Z369 24),Z5526,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1487 93),(R Z6652 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3500⟩,⟨⟨(R Z747 u16 16),Z6014,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,(R Z7541 u104 104),Z1749,Z1749⟩,(R (R Z2652 u20 20) u60 60),Z3825⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z6204 u104 104),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,Z1969,(R u124 Z2983 124),(R (R Z4912 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4954 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z6278,Z1140,Z1140⟩,(R u109 Z2116 109),(R u124 Z3030 124)⟩,⟨⟨Z283,(R (R Z5056 u12 12) u76 76),Z283,Z283⟩,⟨Z1359,Z6548,Z1359,Z1359⟩,(R u109 Z2318 109),(R u124 Z3296 124)⟩,⟨⟨Z478,Z5666,Z478,Z478⟩,⟨(R u29 Z1508 29),Z6713,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3614⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z6066 u99 99),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1823,(R Z7742 u104 104),Z1823,Z1823⟩,Z2768,Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1186,Z6376,Z1186,Z1186⟩,Z2178,(R u124 Z3086 124)⟩,⟨⟨Z300,Z5223,Z300,Z300⟩,⟨Z1403,(R Z6584 u99 99),Z1403,Z1403⟩,(R u45 Z2337 45),Z3341⟩,⟨⟨(R Z536 u12 12),(R (R Z5812 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1557 29),(R Z6868 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2553 113),Z3651⟩,⟨⟨Z928,Z6108,Z928,Z928⟩,Z1858,(R (R Z2810 u39 39) u56 56),(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4997 u12 12) u76 76),Z141,Z141⟩,⟨Z1254,(R Z6420 u104 104),Z1254,Z1254⟩,Z2222,(R u124 Z3102 124)⟩,⟨⟨(R u103 Z344 103),Z5454,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u124 Z1443 124),(R Z6618 u104 104),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 Z2385 45),Z3456⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5990,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),(R Z7352 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2590 49),Z3767⟩,⟨⟨(R u84 Z1019 84),(R Z6165 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u109 (R u103 Z1911 103) 109),(R u113 Z2939 113),Z4859⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5020 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z6510,Z1327,Z1327⟩,Z2270,Z3207⟩,⟨⟨(R u80 Z384 80),Z5531,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1491 93),Z6660,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2458 u16 16) u64 64),Z3506⟩,⟨⟨(R u80 Z757 80),Z6022,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1756,(R (R Z7545 u64 64) u104 104),Z1756,Z1756⟩,(R u124 (R u84 Z2663 84) 124),Z3849⟩,⟨⟨(R u93 Z1070 93),Z6214,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1974 u104 104),(R u124 Z2987 124),(R (R Z4919 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23492 ok23492)
