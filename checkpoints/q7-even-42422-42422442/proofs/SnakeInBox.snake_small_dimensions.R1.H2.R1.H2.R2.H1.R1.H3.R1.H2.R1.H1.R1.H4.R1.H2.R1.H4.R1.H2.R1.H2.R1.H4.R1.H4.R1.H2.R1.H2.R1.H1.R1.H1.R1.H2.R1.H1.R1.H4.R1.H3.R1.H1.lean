import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s34998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 738668407435853838) (lf 57349)) (node (lf 10847144912193109418018) (lf 1135023662652096579) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4899528773) (lf 7822338320538517733428) (lf 4899528773) (lf 4899528773)) (node (lf 15906676901) (lf 1130522264732368932) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 9076536757075279380502) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 7822320286348798918672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510207049) (lf 9298167929425630068808) (lf 6510207049) (lf 6510207049)) (node (lf 139104127639757) (lf 1071957876786708536) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731948684) (lf 109964249595932) (lf 9445777892120896274470) (lf 9731948684)) (node (lf 105015777091735) (lf 13690830876) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 91269867290632) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990184) (lf 1153052356893474926) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 729145) (lf 12080144436) (lf 9445777919608686968920) (lf 729145)) (node (lf 12819292319) (lf 9371756731943835041836) (lf 12819292319) (lf 12819292319)) (node (lf 1135030266232471756) (lf 1130512367651176462) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9445872513900345000124) (lf 108856349163528) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3457327) (lf 9002686729286012026900) (lf 1335435)) (node (lf 12349391012) (lf 1135039060579942512) (lf 12349391012) (lf 12349391012)) (node (lf 7047159881) (lf 139650057355316) (lf 7047159881) (lf 7047159881)) (node (lf 16040927463) (lf 882796796832153638) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 3162479) (lf 9002839852772854530070) (lf 774698310208405636)) (node (lf 12282405043) (lf 8855446040869469945872) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 139651667968076) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 1130537660042870852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3557007381) (lf 138551552344092) (lf 1071986461069115440) (lf 3557007381)) (node (lf 12953526453) (lf 16912449564) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 129752774836232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415221) (lf 891790796242665480) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 122606218043535) (lf 963877535526600768) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750441922748) (lf 1080958476085739564) (lf 140750441922748) (lf 140750441922748)) (node (lf 8657838169) (lf 85222083657748) (lf 8657838169) (lf 8657838169)) (node (lf 2105473) (lf 972885277557686280) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3244349) (lf 7231952420594004721684) (lf 11074117765)) (node (lf 33538393350157) (lf 954842291477118992) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 139650191573046) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551800392) (lf 1153012774474874918) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 87420906365063) (lf 3416479) (lf 9003056025554968707094) (lf 87420906365063)) (node (lf 101716973740181) (lf 783720896249823260) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 138552693194836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192058031) (lf 1130538759688732742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832446984211) (lf 783720904101576748) (lf 9076897063737167347768) (lf 47832446984211)) (node (lf 2056371) (lf 7527136360068471586846) (lf 2056371) (lf 2056371)) (node (lf 123159866671304) (lf 1130494775330652172) (lf 123159866671304) (lf 123159866671304)) (node (lf 69826975031351) (lf 1107966880112607240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 532509) (lf 1144024267454660680) (lf 532509) (lf 532509)) (node (lf 97926681079912863791333380) (lf 864786791201767470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1153002877057458196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358904001) (lf 1071975465952673800) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134610055) (lf 3178833) (lf 8707836061681529323540) (lf 10134610055)) (node (lf 1062952877763625100) (lf 8855211853688846254096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990904631520952460) (lf 9298239982621621616704) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943819) (lf 138004682096688) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973577) (lf 783715955024183312) (lf 1098968476816900132) (lf 1140973577)) (node (lf 9002857884217955877012) (lf 954863182198259740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 10402881544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084202545) (lf 1108013062084804712) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 3825393685) (lf 1135001675037114412) (lf 8560262136579375169606) (lf 3825393685)) (node (lf 12685058221) (lf 123155906297886) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 1130537656284774412) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 882795691481792520) (lf 1040507) (lf 1040507))) (node (node (lf 10773348927599370608674) (lf 1144026466477916236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 11677581358) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1062934734277804054) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8707502790911056789516) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 9002839848374808018958) (lf 548871)) (node (lf 12282355879) (lf 14362001475) (lf 12282355879) (lf 12282355879)) (node (lf 5973286983) (lf 9298077846437966217268) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041038983332) (lf 1130533259848810532) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 3309923) (lf 9076545764274534137878) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 9298059812248247402512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583948817) (lf 9372026963314640552008) (lf 7583948817) (lf 7583948817)) (node (lf 132507057823949) (lf 1153059505665212472) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1187980) (lf 13086867484) (lf 972878680487821360) (lf 1187980)) (node (lf 135801968320663) (lf 639004) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 8254783496) (lf 135804250415303) (lf 135804250415303)) (node (lf 1990771) (lf 1153059509691744372) (lf 1990771) (lf 1990771))) (node (node (lf 253979) (lf 900819991971561526) (lf 9076861061328427384936) (lf 253979)) (node (lf 17114325151) (lf 105564659515436) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 1062934733740933134) (lf 8523604055) (lf 8523604055)) (node (lf 70927023792239) (lf 130849266073608) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 9002749779680795328532) (lf 7158066364012550996100)) (node (lf 15570763940) (lf 17046986878) (lf 15570763940) (lf 15570763940)) (node (lf 119310502125765) (lf 8265042165009354391606) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 972868789379727398) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 3482023) (lf 8707745990788493377558) (lf 918828891447050372)) (node (lf 16308953267) (lf 9298239956233342550032) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1080987063388209230) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574799) (lf 1153059506470518852) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283283) (lf 918821190502998046) (lf 1108019656671526960) (lf 117110136283283)) (node (lf 94905178124558540946620442) (lf 8855211861385427648542) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401685) (lf 134150821412872) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576213) (lf 675621309442588680) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999903581552459918) (lf 12885450816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 141302345474265) (lf 1130511268542185492) (lf 141302345474265) (lf 141302345474265)) (node (lf 70927023743073) (lf 1098986069003108360) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 9076626827968315326484) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 6715326490739862650896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7315497029) (lf 112163071557696) (lf 7315497029) (lf 7315497029)) (node (lf 15638257865) (lf 107762541953072) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 3539325) (lf 9445795897723312766998) (lf 96217938911367)) (node (lf 134702322573461) (lf 11543085084) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 138552827412566) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144046262788374758) (lf 1130531064315183192) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118209782145171) (lf 918828892922937388) (lf 8781541999571487998020) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 105563719991326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 1130504670935449612) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 82466593488904) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6510092317) (lf 112163272900684) (lf 6510092317) (lf 6510092317)) (node (lf 125907840344261) (lf 7527172397661583638574) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 1130493676490096662) (lf 1876163) (lf 1876163)) (node (lf 141304224555201) (lf 1099005860212703240) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 9445777882225291624468) (lf 13355901063)) (node (lf 26941189316623) (lf 7527055287578597376016) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 9372081002112122585152) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941613) (lf 138005219033136) (lf 1941613) (lf 1941613))) (node (node (lf 3288473615) (lf 107212048023568) (lf 8707755005684329529380) (lf 3288473615)) (node (lf 65424767508519) (lf 900825483422728220) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 130852286586990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8657969261) (lf 1071986464089030764) (lf 8657969261) (lf 8657969261))) (node (node (lf 729111) (lf 918829992434565166) (lf 9445705852119044259910) (lf 729111)) (node (lf 1564735) (lf 9372026940224896368670) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 698139315632504846) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 1062939679260966920) (lf 2056427) (lf 2056427))) (node (node (lf 12148121765) (lf 123158389325902) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 117659421818926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258149) (lf 1130538756467507222) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 7305649320498383061004) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 9445831922122285285390) (lf 1204357)) (node (lf 15503646887) (lf 15033172035) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964745) (lf 116560312827956) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 1130537657895387172) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 3260777) (lf 972859988790083606) (lf 81000834017446539126980612)) (node (lf 62126769446959) (lf 112159850332176) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583932433) (lf 13690847308) (lf 7583932433) (lf 7583932433)) (node (lf 132507057627309) (lf 1130522266879852612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 123156241842204) (lf 1071964470836232240) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1080980466318344220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 107762541953032) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 76969035268104) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 12214362166) (lf 9445840978799563292776) (lf 1269899)) (node (lf 4362543153) (lf 8855337969871575646252) (lf 4362543153) (lf 4362543153)) (node (lf 8523603999) (lf 1107970730014720014) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 882806686598234120) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 882786895388868628) (lf 2483101701)) (node (lf 15772000427) (lf 711647907975233552) (lf 15772000427) (lf 15772000427)) (node (lf 118760746303684) (lf 1008906378532208694) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781927) (lf 1062940781927301158) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 3252619) (lf 7969885235038023893014) (lf 43432789811215)) (node (lf 64324987412517) (lf 810734797835190300) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 16107044942) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826438291503) (lf 1130531063107223622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087049461892) (lf 963877533244899358) (lf 7969885253729721565240) (lf 954862087049461892)) (node (lf 1548443) (lf 8855220868584682405918) (lf 1548443) (lf 1548443)) (node (lf 6510288969) (lf 140747891277832) (lf 6510288969) (lf 6510288969)) (node (lf 139104664330421) (lf 828743699054886920) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4362330141) (lf 109962102161480) (lf 4362330141) (lf 4362330141)) (node (lf 1614019) (lf 139649520484396) (lf 1614019) (lf 1614019)) (node (lf 140752589668572) (lf 1044920335634071572) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889525313) (lf 1044943972181000200) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 9002893894868871446548) (lf 1543577607)) (node (lf 103915460010125) (lf 8264852992934283558928) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 116561118134336) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 118757658394672) (lf 16175145161) (lf 16175145161))) (node (node (lf 783713206245908618) (lf 3441023) (lf 747687701318516772) (lf 783713206245908618)) (node (lf 134702591025317) (lf 1080959575597105180) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007239381) (lf 9372026976508780085344) (lf 134705007239381) (lf 134705007239381)) (node (lf 1144046262788341934) (lf 1130534362850115672) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 819742003734659206) (lf 954857689941966892) (lf 8560262135479863541828) (lf 819742003734659206)) (node (lf 8389107765) (lf 112160789856286) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365782) (lf 972859988789870600) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 303139) (lf 1080976071694614604) (lf 303139) (lf 303139)) (node (lf 125907571875973) (lf 9371846805035894243374) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 137998776008726) (lf 1892547) (lf 1892547)) (node (lf 1157564759124213952) (lf 1099008059235991560) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 9740205138888510980100) (lf 3408215) (lf 9445795896623801139220) (lf 9740205138888510980100)) (node (lf 34637770711055) (lf 7379508356586416799760) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302181903) (lf 1080973869248528456) (lf 5302181903) (lf 5302181903)) (node (lf 68727060930605) (lf 1130511270958104632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3288473613) (lf 94568939094044) (lf 8781695104366632828964) (lf 3288473613)) (node (lf 65424633159703) (lf 1008911876090232860) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 85221680726024) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084153393) (lf 1108015261108060268) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 172041) (lf 1144021519413788718) (lf 9445777909713082318918) (lf 172041)) (node (lf 4228243487) (lf 7379481350381815316524) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 747682759824424974) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419772) (lf 91262686642184) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15369412773) (lf 1597518) (lf 15369412773) (lf 15369412773)) (node (lf 127008023060679) (lf 131953073193006) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 90170355744804) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 9445615748240659480588) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 7231799298206673846292) (lf 1204359)) (node (lf 12416508069) (lf 16107044931) (lf 12416508069) (lf 12416508069)) (node (lf 4899512329) (lf 9371954894725486215220) (lf 4899512329) (lf 4899512329)) (node (lf 7449927719) (lf 91269867372582) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 3195245) (lf 1153003976569258006) (lf 95117487743109)) (node (lf 11216124835161333678096) (lf 1134986279256702992) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716473472877428752) (lf 117661435084876) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 9298240007368016167116) (lf 1130533261996294212) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 1335324) (lf 1153030364848504880) (lf 1220629)) (node (lf 4362543157) (lf 1144037459110920220) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 118757658394632) (lf 135804116066455) (lf 135804116066455)) (node (lf 16309182643) (lf 675618010907656200) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302559) (lf 918839882200670272) (lf 9445831973799331790956) (lf 1302559)) (node (lf 141300197728441) (lf 7822338316140471222316) (lf 141300197728441) (lf 141300197728441)) (node (lf 17114587351) (lf 738675560972320788) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 1071957873766367240) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 1062930883168043028) (lf 2483200005)) (node (lf 1417261) (lf 819734300642738192) (lf 1417261) (lf 1417261)) (node (lf 127557845983428) (lf 9371909859828724056118) (lf 127557845983428) (lf 127557845983428)) (node (lf 13282160193960349040712) (lf 1098969578946330662) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81605370651179753903570950) (lf 3187075) (lf 9445624760937472376854) (lf 81605370651179753903570950)) (node (lf 64324987297813) (lf 1008893184392282140) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 117661971955796) (lf 64327403610133) (lf 64327403610133)) (node (lf 110621361578709332299202606) (lf 1130534361642156102) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3691241495) (lf 10940039198) (lf 8781695115361749106744) (lf 3691241495)) (node (lf 1564827) (lf 98966650126366) (lf 1564827) (lf 1564827)) (node (lf 123709622493385) (lf 698140415009931276) (lf 123709622493385) (lf 123709622493385)) (node (lf 1103514964915290292) (lf 1044916484389896200) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 794655) (lf 1080973874818842696) (lf 794655) (lf 794655)) (node (lf 1613893) (lf 7896026214343152943150) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1071941933398343700) (lf 876645) (lf 876645)) (node (lf 141304359002353) (lf 1107994367903711240) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 9002902902068126203924) (lf 4764852231)) (node (lf 846771849111306380) (lf 7527046280379342618640) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 123158187999296) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133265261412394) (lf 129752774836272) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9346855575561) (lf 3277185) (lf 972867685371478052) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 864790088797028380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 138554572243056) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946225) (lf 1071984265065775208) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963870386419851398) (lf 1008913530458210348) (lf 9076843027138708570180) (lf 963870386419851398)) (node (lf 95509714830349899516968988) (lf 1134993975838097438) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 1144050110474928310) (lf 1098960780235292680) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 954858784151945262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 891797948437413910) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 1153052355081388040) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11476770955) (lf 3391835) (lf 9445840932620074926100) (lf 11476770955)) (node (lf 131403384971407) (lf 100065222246416) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231113) (lf 8265105225299742343240) (lf 5302231113) (lf 5302231113)) (node (lf 110016382146554406048989228) (lf 1044936279022436408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 139273) (lf 100066497314844) (lf 7305793449980110340134) (lf 139273)) (node (lf 93696104730989123407757334) (lf 1008916274136809500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 85222217662472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419363565) (lf 1099009161364930670) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5972860937) (lf 963869287243235380) (lf 9445831952908610863174) (lf 5972860937)) (node (lf 12953575599) (lf 7527082324569524437036) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 1130504671069667342) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 1062940778772611080) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113556504708) (lf 1080980466318344259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 7822284277342989189172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 1130511269615927332) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 9076861010750892507148) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 828740400520232974) (lf 90117)) (node (lf 10847144907794593103878) (lf 1135023667417153620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 8265060178308352278580) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3162467) (lf 9445471638550141501462) (lf 1155085)) (node (lf 1071952929991475342) (lf 8265042144118633463824) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583948873) (lf 9371954905720602493000) (lf 7583948873) (lf 7583948873)) (node (lf 139104127639725) (lf 1130534360702631992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731948684) (lf 112155286855708) (lf 9076861025044543668262) (lf 9731948684)) (node (lf 101717107859607) (lf 1135019264605519900) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 137999849668616) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753663541484) (lf 1153059509289091182) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5973155849) (lf 13087703092) (lf 8781713147352444665944) (lf 5973155849)) (node (lf 17114325175) (lf 9297978762848117375020) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 972862741193359374) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 118753161773064) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3178801) (lf 9076473705580984451092) (lf 1597579)) (node (lf 127555698213028) (lf 16912769148) (lf 127555698213028) (lf 127555698213028)) (node (lf 5973286921) (lf 864791189248278582) (lf 5973286921) (lf 5973286921)) (node (lf 16577798375) (lf 1130511269750145062) (lf 16577798375) (lf 16577798375))) (node (node (lf 918813498284261508) (lf 3244399) (lf 9445561710542689075222) (lf 918813498284261508)) (node (lf 12148170899) (lf 123154966773776) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 14227767374) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007367613317292) (lf 1107993270875504708) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704491029) (lf 139648916504604) (lf 1108015258624950320) (lf 5704491029)) (node (lf 105565532897460) (lf 17046683676) (lf 105565532897460) (lf 105565532897460)) (node (lf 1777753) (lf 138004547862536) (lf 1777753) (lf 1777753)) (node (lf 64329148440629) (lf 972855590743293960) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 855771350710796430) (lf 1008913531800387648) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922744) (lf 11543363628) (lf 140750441922744) (lf 140750441922744)) (node (lf 794713) (lf 137998641790996) (lf 794713) (lf 794713)) (node (lf 70927023841393) (lf 1044942872669356040) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 7969822183543728963604) (lf 13221601413)) (node (lf 59926672416781) (lf 1008885487810871312) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 900825483825446976) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1621357445551784008) (lf 1153059504457252902) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 96216999387271) (lf 3441021) (lf 9445777883324803252246) (lf 96216999387271)) (node (lf 134702591025331) (lf 900814488306286620) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 139652204838996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735727) (lf 1153030366660919366) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 7969885260326791331908) (lf 47832447049751)) (node (lf 1400987) (lf 864777995108745246) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 85221546786828) (lf 761883) (lf 761883)) (node (lf 13798700558169410289718) (lf 1153002877057400840) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 794653) (lf 1144024269602144328) (lf 794653) (lf 794653)) (node (lf 97926681115941660810297348) (lf 8855301942174068244526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1153002877058244628) (lf 1892581) (lf 1892581)) (node (lf 141304358772929) (lf 1108004263508508680) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 9002983966861419020308) (lf 11208351879)) (node (lf 1433647) (lf 94567664025616) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 9372026958916594040896) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943787) (lf 134150821412912) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 900827137522073616) (lf 1107975676205858852) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 1008906378532012060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 137998641618964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584210993) (lf 1130538761970434152) (lf 7584210993) (lf 7584210993))) (node (node (lf 5972877333) (lf 1135014320024813612) (lf 8707836089169320017990) (lf 5972877333)) (node (lf 16980091061) (lf 9298167906335885885470) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 1107970729880502284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 891802890870751240) (lf 2072827) (lf 2072827))) (node (node (lf 10773348923200854310916) (lf 1144026463994478659) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 1135002771931119662) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 1130533258909286422) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 9002677717688710758412) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 7305793436785970806798) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 14362894422) (lf 11745419399) (lf 11745419399)) (node (lf 7047028807) (lf 1008905279020580916) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 1071946881670430756) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3178857) (lf 9445480645749396258838) (lf 42334217707533)) (node (lf 35737416622125) (lf 918813494055895056) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583932489) (lf 138551887888456) (lf 7583932489) (lf 7583932489)) (node (lf 132507057823917) (lf 891820488761327684) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 116559171977244) (lf 891820483057057840) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 138546787237916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 16844718088) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 1153056754939986038) (lf 7986913395) (lf 7986913395))) (node (node (lf 221195) (lf 900827140072210486) (lf 9445795942803289505896) (lf 221195)) (node (lf 9371810785588483047582) (lf 7527172396562072010796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6376054815) (lf 1071941932995690510) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634747998) (lf 134148203610120) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1089541) (lf 3391797) (lf 9445471637450629873684) (lf 1089541)) (node (lf 3154485291) (lf 17046683715) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 109963377180726) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1130522264866586662) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 3424627) (lf 9002893895968383074326) (lf 918828891648401540)) (node (lf 16308920467) (lf 138548129792016) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 15033172046) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574767) (lf 972886381565771846) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 98966046916740) (lf 89620801503262) (lf 7305793459875714990136) (lf 98966046916740)) (node (lf 1564861) (lf 94568603549726) (lf 1564861) (lf 1564861)) (node (lf 5973401673) (lf 138005084798984) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 738671705165299720) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140077751713934) (lf 13087801408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 9371954890327439704108) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 891797948303196180) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023743041) (lf 1107993268392067080) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 882795696851353733) (lf 3227973) (lf 9445561709443177447444) (lf 882795696851353733)) (node (lf 95119232770189) (lf 7084261372214724771856) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167947789) (lf 1080969471202017344) (lf 5167947789) (lf 5167947789)) (node (lf 132506789388489) (lf 138001863180336) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 6420178585566483398790) (lf 3359103) (lf 9076870023447705403414) (lf 6420178585566483398790)) (node (lf 103916265447589) (lf 864786790262095900) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 139652339056726) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372026984762366017710) (lf 1062968269717995608) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488007) (lf 918841537910636588) (lf 9002902928456405270596) (lf 100615985488007)) (node (lf 1548349) (lf 109961766567966) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 882790748511567884) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 828744798566531080) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 532497) (lf 954875276826345539) (lf 532497) (lf 532497)) (node (lf 112713432342661) (lf 900815588220796974) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 747682760361295894) (lf 1876131) (lf 1876131)) (node (lf 141303419248833) (lf 1108013059601661960) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 8781713109969049321492) (lf 13356032135)) (node (lf 61026184060967) (lf 783705505234534416) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302214727) (lf 7822338331533634011208) (lf 5302214727) (lf 5302214727)) (node (lf 68726792478797) (lf 140747891277872) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1140957193) (lf 10939924496) (lf 9076689887159191650340) (lf 1140957193)) (node (lf 65424767508503) (lf 918839882200645660) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 138005084799003) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70926084186161) (lf 1130534364192292972) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3825393673) (lf 107214061289518) (lf 8707908146763358076998) (lf 3825393673)) (node (lf 4228309039) (lf 138549069316126) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 698140415144149006) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 1098968476816801800) (lf 2072701) (lf 2072701))) (node (node (lf 11611185285) (lf 131954482479182) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 8855446057362144362542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1153059503383511062) (lf 7315693637) (lf 7315693637)) (node (lf 3391755) (lf 891789696731316236) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 9445840929321540042766) (lf 1335429)) (node (lf 15503515783) (lf 15033983072) (lf 15503515783) (lf 15503515783)) (node (lf 57729259986953) (lf 8265105214304626065460) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1107975678689460260) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 3309929) (lf 1062931982679670806) (lf 81000834017453136398098436)) (node (lf 62126769446957) (lf 9298077826646756917264) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583899665) (lf 1135019264605536332) (lf 7583899665) (lf 7583899665)) (node (lf 139104127590573) (lf 1044942876092203076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 123158389325852) (lf 972886377069330480) (lf 14161207443)) (node (lf 1515577) (lf 14227767324) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 138001863180296) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 1062926485121237000) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329101) (lf 13087719478) (lf 9076870070726705397868) (lf 1946329101)) (node (lf 70922862534705) (lf 109962706092076) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101321431) (lf 1130538755930636302) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953199) (lf 891813885987192840) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 891794094777827348) (lf 4630585349)) (node (lf 11745452171) (lf 774698303697944592) (lf 11745452171) (lf 11745452171)) (node (lf 127556839325892) (lf 12214452278) (lf 127556839325892) (lf 127556839325892)) (node (lf 15503777959) (lf 1130533259983028262) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 3277175) (lf 8560181045397803286550) (lf 43433863553039)) (node (lf 31339638464533) (lf 864777994168942620) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 1135039055815114830) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438094895) (lf 1062958374113345606) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087049461892) (lf 1008895937332641822) (lf 8707836081472738623544) (lf 954862087049461892)) (node (lf 2056381) (lf 95668115193886) (lf 2056381) (lf 2056381)) (node (lf 123709622509781) (lf 140754333728776) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513980628) (lf 882786895388639240) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6509813789) (lf 109956397858883) (lf 6509813789) (lf 6509813789)) (node (lf 1630403) (lf 98967723868206) (lf 1630403) (lf 1630403)) (node (lf 140752589668568) (lf 1130531059751780372) (lf 140752589668568) (lf 140752589668568)) (node (lf 70926889394241) (lf 1062958370958917640) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 9445615752638705991700) (lf 2617319431)) (node (lf 130304812884133) (lf 86871082516496) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 117660629778496) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 138003205521456) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206245908614) (lf 3473791) (lf 828752495148138532) (lf 783713206245908614)) (node (lf 134702591025301) (lf 11677319196) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 138553498501216) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144045712696983726) (lf 1153059507812696152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963857191810515078) (lf 954870334929666092) (lf 8781623064364780814404) (lf 963857191810515078)) (node (lf 4094009373) (lf 963857187447881758) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 972862741059141644) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365750) (lf 1044917583901540360) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 319523) (lf 1080976073842098252) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 8855355985369596788782) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1130504671606538262) (lf 1892515) (lf 1892515)) (node (lf 9482770506746634698944) (lf 1108015258624950280) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1006739467) (lf 3424599) (lf 9076870022348193775636) (lf 1006739467)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 13422411848) (lf 7449731087) (lf 7449731087)) (node (lf 62129722466349) (lf 891813891691561016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 139277) (lf 107213926793244) (lf 9445777891021384646692) (lf 139277)) (node (lf 93694038668630720082395158) (lf 1080969471201902620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 137998238859272) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161841) (lf 1108015258960576620) (lf 7584161841) (lf 7584161841))) (node (node (lf 466965) (lf 819754099167117364) (lf 9076861042636729712710) (lf 466965)) (node (lf 8523341871) (lf 7527055302971760164908) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 85221681004558) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 882796790993436680) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15369281669) (lf 138546787237955) (lf 15369281669) (lf 15369281669)) (node (lf 118210990497927) (lf 138550143057966) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 137999715532836) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 8707754992490189996044) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 7969669061156398088212) (lf 1335431)) (node (lf 15637733541) (lf 16107724912) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745221) (lf 131953475846196) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 137999849750566) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787525) (lf 3244397) (lf 7305739397988488773654) (lf 112709673787525)) (node (lf 11216124835161333661712) (lf 116557896908816) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12396716473472877395984) (lf 123158993305676) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 9298240007368016167084) (lf 1071964473856475204) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946329107) (lf 548892) (lf 1062977062656868400) (lf 1946329107)) (node (lf 106115288719541) (lf 16107044892) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571270) (lf 138003205521416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056519836713138) (lf 747675606019325960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563215) (lf 105564055650368) (lf 9445831974898843418734) (lf 2080563215)) (node (lf 106115624304824) (lf 8855355984270085161004) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967038111) (lf 1130493676355878932) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 1098979471933243400) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 1071938082557001748) (lf 4630683653)) (node (lf 26941055131685) (lf 864770297587531792) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 123157516910646) (lf 5302231115) (lf 5302231115)) (node (lf 1621357445551800420) (lf 1130537658029604902) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 8781623039076013375510) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 1080950779503951900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 8855446078252865290324) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735787) (lf 1098987171132375110) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838725143) (lf 10603749406) (lf 8781713129760258621496) (lf 5838725143)) (node (lf 2056383) (lf 9371756724247253647390) (lf 2056383) (lf 2056383)) (node (lf 123159866687700) (lf 738675560435449868) (lf 123159866687700) (lf 123159866687700)) (node (lf 9298262528114529304756) (lf 1062930883167813640) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 4362330129) (lf 13423108168) (lf 4362330129) (lf 4362330129)) (node (lf 46734412161093) (lf 8264961095818015064110) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 1130534358286712852) (lf 942181) (lf 942181)) (node (lf 141304359002337) (lf 1153030364848504840) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 9076689878363098628116) (lf 2617434119)) (node (lf 1062952877763674276) (lf 774698305979777040) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 9298167925027583557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 138004547862576) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973581) (lf 107212047613968) (lf 1044925280483147812) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 918833285130780700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 139654083887216) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211049) (lf 1130534363923857512) (lf 7584211049) (lf 7584211049))) (node (node (lf 7896026205551422750854) (lf 1080958479508570156) (lf 9445777908613570691140) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 1144001175227056158) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 9372058511608756486326) (lf 1107967979624251400) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 1135019267223158860) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 963865983540903982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 1130512368188047382) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 1153055653616320520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 3440987) (lf 738672805482364950) (lf 13624254603)) (node (lf 105015105872015) (lf 7379562399781945344016) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510207053) (lf 117661166649416) (lf 6510207053) (lf 6510207053)) (node (lf 139104396091627) (lf 1130531062167699512) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3288473609) (lf 105557613084700) (lf 7969885243834116915238) (lf 3288473609)) (node (lf 101717107957927) (lf 13422362652) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 137998775795720) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363561) (lf 1130537662861443182) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5973155861) (lf 1008905279020367907) (lf 9445840960107865620550) (lf 5973155861)) (node (lf 12953575583) (lf 8855247897879028072492) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 882790748645785614) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653533) (lf 1153012772662198280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368103) (lf 14228414548) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 105565196386356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 891802896575283236) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 9445795892225754628108) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 972855590743572494) (lf 548869)) (node (lf 10847144912192639614982) (lf 1144030862041055299) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 8855355988668131672116) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1130531060825522212) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888523) (lf 3195235) (lf 7305658333195195957270) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 8855337954478412857360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5302198289) (lf 131954818023496) (lf 5302198289) (lf 5302198289)) (node (lf 130307900154029) (lf 1130537659237564472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731948684) (lf 112163272884252) (lf 9445831935316424818726) (lf 9731948684)) (node (lf 135802102669479) (lf 123151745400860) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 3221446664) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663541480) (lf 1108019659154571380) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 9076861052532334362712) (lf 1269787)) (node (lf 12819226783) (lf 7527136367765052981292) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 1044920335231418382) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 127550328537096) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3211569) (lf 9445408587055846572052) (lf 1335443)) (node (lf 15570616484) (lf 16912449603) (lf 15570616484) (lf 15570616484)) (node (lf 7047028745) (lf 8855301946572114755638) (lf 7047028745) (lf 7047028745)) (node (lf 15638257863) (lf 891803996086911014) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 7305793441184017317910) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 9298167898639304491024) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1008923970718318670) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 1130538759554515012) (lf 1957999) (lf 1957999))) (node (node (lf 5704687637) (lf 774708756708950046) (lf 1108016358136594480) (lf 5704687637)) (node (lf 516147) (lf 6641602572536254922782) (lf 516147) (lf 516147)) (node (lf 53332287348821) (lf 130852286480392) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 1062927584632881160) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999886538786652302) (lf 1080971125838446656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441906360) (lf 116559775957036) (lf 140750441906360) (lf 140750441906360)) (node (lf 1056865) (lf 828747553519894548) (lf 1056865) (lf 1056865)) (node (lf 70927023841377) (lf 1062957271447273480) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 8707691946493453205524) (lf 11074183301)) (node (lf 59926403915789) (lf 9663905808) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 101165472088112) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938927759) (lf 3473789) (lf 8781713111068560949270) (lf 96217938927759)) (node (lf 99517816152213) (lf 918828887084204060) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 123159664394326) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485231) (lf 1153059506604736582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 810742495423397932) (lf 8560181070686570725444) (lf 100615985488019)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 104576584825608356753915930) (lf 137998104920076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 738672804676943880) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 4362313745) (lf 112161125417036) (lf 4362313745) (lf 4362313745)) (node (lf 97926681115943859833552900) (lf 105564793733166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 1153059503249293332) (lf 1925349) (lf 1925349)) (node (lf 141304224686305) (lf 1153040260453302280) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 8707908119275567382548) (lf 13355835527)) (node (lf 26941189349415) (lf 9297933711458680799248) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 138551351017536) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15772246187) (lf 138005084799024) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973577) (lf 918813493921341456) (lf 7305793448880598712356) (lf 1140973577)) (node (lf 1499191) (lf 12214255644) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 10402881584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194665) (lf 1153049058358591592) (lf 7584194665) (lf 7584194665))) (node (node (lf 188425) (lf 900815593925050414) (lf 8781623065464292442182) (lf 188425)) (node (lf 16980091053) (lf 131951999451166) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1130538755796418572) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 972867685371379720) (lf 2089211) (lf 2089211))) (node (node (lf 10773348927598900822020) (lf 116553870327875) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687948871) (lf 116559910174766) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852597349) (lf 1071941933532561430) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 9445399575458545303564) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 9003056021156922195982) (lf 1106053)) (node (lf 15503581351) (lf 1135024762163740739) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 12080234548) (lf 4899528713) (lf 4899528713)) (node (lf 7449944167) (lf 1130534359360454692) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 3211625) (lf 828744798566744086) (lf 42334217805837)) (node (lf 26941189365777) (lf 8265060158517142978576) (lf 26941189365777) (lf 26941189365777)) (node (lf 5167980561) (lf 139651399532616) (lf 5167980561) (lf 5167980561)) (node (lf 139104396091597) (lf 1130512371275055172) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013707411) (lf 116561319460892) (lf 972885277557686320) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 139646433083420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 101165472088072) (lf 135804250415255) (lf 135804250415255)) (node (lf 111830139851395719213236274) (lf 1153059509825962102) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302683) (lf 1080971125167358006) (lf 9076870068527682142312) (lf 1302683)) (node (lf 1581121) (lf 900814488709169196) (lf 1581121) (lf 1581121)) (node (lf 8523604047) (lf 1130534357884059662) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186634616894) (lf 135247849455624) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 872488965) (lf 3424565) (lf 8707610881700160389140) (lf 872488965)) (node (lf 11745468587) (lf 17047249022) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 7896125297933001785398) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 1044926383417786406) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3195253) (lf 9076680872263355498518) (lf 1171471)) (node (lf 8929043885775664726162) (lf 139647641436176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 1135030259721961550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856700463) (lf 1130522267014070342) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116558232961156) (lf 107212987547678) (lf 7969876246530466807864) (lf 116558232961156)) (node (lf 1548467) (lf 7084333437505344225310) (lf 1548467) (lf 1548467)) (node (lf 6510288981) (lf 135250333057032) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 747678904554258440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253981) (lf 918844280247222307) (lf 253981) (lf 253981)) (node (lf 614467) (lf 131952938975276) (lf 614467) (lf 614467)) (node (lf 123709958095064) (lf 1130512368053829652) (lf 123709958095064) (lf 123709958095064)) (node (lf 70927023611969) (lf 1153029265336860680) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3260741) (lf 7305793440084505690132) (lf 1105927)) (node (lf 130303739125925) (lf 7526983229984559317008) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315496973) (lf 12885540928) (lf 7315496973) (lf 7315496973)) (node (lf 16175145189) (lf 108862053597232) (lf 16175145189) (lf 16175145189))) (node (node (lf 711647915559436422) (lf 3383707) (lf 9445804904922567524374) (lf 711647915559436422)) (node (lf 134702859493557) (lf 95662746484764) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 131956428636256) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317913796782) (lf 1130533263338471512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532423) (lf 94568939372588) (lf 9076689904751377694788) (lf 118208171532423)) (node (lf 4094074925) (lf 7896125284738862252062) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1130511268005314572) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 882787994900283400) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 794641) (lf 954875284275494988) (lf 794641) (lf 794641)) (node (lf 125908377215173) (lf 8855337970971087274030) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 1130494776001740822) (lf 1925351) (lf 1925351)) (node (lf 1157564759124345056) (lf 1153049056546455560) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 891803995751956615) (lf 3424597) (lf 9003074038853966594068) (lf 891803995751956615)) (node (lf 61026184060943) (lf 7895990169053459496976) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 8855355999663247949896) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478765) (lf 140754333728816) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 26939175837705) (lf 13087408144) (lf 9076770951952484466724) (lf 26939175837705)) (node (lf 30239992635415) (lf 105558351282204) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 85221546491912) (lf 1761367) (lf 1761367)) (node (lf 7584194609) (lf 1130537662727225452) (lf 7584194609) (lf 7584194609))) (node (node (lf 5972877321) (lf 1080971124630487086) (lf 9003056051943247773766) (lf 5972877321)) (node (lf 4228309023) (lf 139648580960286) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 738675560569667598) (lf 6241820701) (lf 6241820701)) (node (lf 70926889558125) (lf 1107975676205760520) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15369347237) (lf 1335374) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 747687708499165220) (lf 7315693605) (lf 7315693605)) (node (lf 3440907) (lf 1062926485121531916) (lf 3440907) (lf 3440907))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 675621311187435540) (lf 1597573)) (node (lf 100617059360903) (lf 1135030264486920288) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973286981) (lf 117659824472116) (lf 5973286981) (lf 5973286981)) (node (lf 7986864231) (lf 1130538757407031332) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743115) (lf 3342697) (lf 1098960780235505686) (lf 95117487743115)) (node (lf 11215908654132681342992) (lf 1080943082922950672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644405983100600336) (lf 8855392030659290234956) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 130307497500845) (lf 1130531062973005892) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161436819) (lf 131948912074780) (lf 1044943972181000240) (lf 14161436819)) (node (lf 3825655861) (lf 14362001436) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 108862053597192) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 1152998479010824200) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537050976269) (lf 1135007172595253302) (lf 9445804952201567518828) (lf 33537050976269)) (node (lf 8657575993) (lf 9371846803936382615596) (lf 8657575993) (lf 8657575993)) (node (lf 17114603743) (lf 698140415546802196) (lf 17114603743) (lf 17114603743)) (node (lf 140204310388927) (lf 972878680487821320) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 972858889278455828) (lf 2483134469)) (node (lf 15772016811) (lf 783705503086903312) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 8855401025763917086774) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870068535266164902) (lf 1071947981182058534) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 3342711) (lf 8781541974282720559126) (lf 43433863667727)) (node (lf 64325255864357) (lf 918821190502694940) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 16912449614) (lf 64327403610181) (lf 64327403610181)) (node (lf 110620845065368920025317422) (lf 1130533262130511942) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 116560313360516) (lf 1008913529518686238) (lf 8781623057767711047736) (lf 116560313360516)) (node (lf 1564851) (lf 9371729702649489375262) (lf 1564851) (lf 1564851)) (node (lf 119311441764553) (lf 698136016963354636) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980596) (lf 891794094777597960) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 253969) (lf 963880284506996808) (lf 253969) (lf 253969)) (node (lf 1663171) (lf 7379517380278345973806) (lf 1663171) (lf 1663171)) (node (lf 140752589652184) (lf 1062934734143586324) (lf 140752589652184) (lf 140752589652184)) (node (lf 70926084087873) (lf 1071965570347876360) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 8560181044298291658772) (lf 4764803079)) (node (lf 130303739076749) (lf 6641602564839673528336) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 9371909865326282195008) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 127553751547952) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 3506559) (lf 882795691481890852) (lf 783713206178758790)) (node (lf 103915996881045) (lf 1144009971319816220) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 139653010145376) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 1062977065811017832) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851410) (lf 963864889196724268) (lf 9445705851019532632132) (lf 963870386419851410)) (node (lf 8389107757) (lf 1080950779504345118) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 1044920335097200652) (lf 2056415) (lf 2056415)) (node (lf 1144050111280234678) (lf 1062931982679457800) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351843) (lf 13691543628) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 112161863598126) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 882790749182656534) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1153051255569743880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 80396297311661228071944203) (lf 3490135) (lf 9445804903823055896596) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169870) (lf 98965710602256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 1144024264971239496) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 1130512370469748792) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3288473613) (lf 98966985670684) (lf 9076861023945032040484) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 12885426204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 85222083428360) (lf 47834326425623) (lf 47834326425623)) (node (lf 8657969201) (lf 1130538762238869612) (lf 8657969201) (lf 8657969201))) (node (node (lf 729109) (lf 98966985883700) (lf 9445795924111591833670) (lf 729109)) (node (lf 8523341855) (lf 8264925065921484406828) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 137998239137806) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672121417788) (lf 891803990382395400) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413499013) (lf 963886874261880899) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789314) (lf 139649654702126) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 828752501791981604) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 8707908114877520871436) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 8707538824106122330132) (lf 1597575)) (node (lf 15637880999) (lf 1135039058432458864) (lf 15637880999) (lf 15637880999)) (node (lf 48933166948361) (lf 9298239976024551850036) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 828753601303609382) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552868493) (lf 3309933) (lf 7969822184643240591382) (lf 112711552868493)) (node (lf 1466419) (lf 8855401004873196158992) (lf 1466419) (lf 1466419)) (node (lf 12396716473472743178256) (lf 131955086458956) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 8855504637150434525356) (lf 1130534361507938372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46731190509587) (lf 1597468) (lf 1071984262045827120) (lf 46731190509587)) (node (lf 12416639157) (lf 1135039055815114780) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 127553751547912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 828740400519954440) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 107215269249088) (lf 9445840982098098176110) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 112161729380396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587295) (lf 747682760227078164) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099197104318) (lf 1153022668266995720) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1098959680723877908) (lf 4630814725)) (node (lf 26941055082509) (lf 900799095143366672) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 131953610063926) (lf 5302214667) (lf 5302214667)) (node (lf 13282160193960349040712) (lf 1107976778201088038) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365067) (lf 3375485) (lf 9076770944255903072278) (lf 87420906365067)) (node (lf 93091568025198314593222676) (lf 10603446300) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 123159530176596) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192090799) (lf 1130537660177088582) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838921751) (lf 13087522846) (lf 9076861034940148318264) (lf 5838921751)) (node (lf 1466539) (lf 7527091324072197799966) (lf 1466539) (lf 1466539)) (node (lf 119311374647496) (lf 1130493675819008012) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041811574325428) (lf 1071938082556772360) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6510092319) (lf 13422362691) (lf 6510092319) (lf 6510092319)) (node (lf 97926681115943860034904130) (lf 8855256906177794457646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 1130537656821645332) (lf 876647) (lf 876647)) (node (lf 141304359002305) (lf 1044953867785797640) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 9445624759837960749076) (lf 4764917767)) (node (lf 1062944631225090188) (lf 7822194185559232315408) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 9371954901322555981888) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 130849266073627) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 878288798419763216) (lf 1062939679261065252) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 1008905279020367900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 9372081028500401651824) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913457) (lf 1099005862830047336) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 188437) (lf 1080971124496269356) (lf 9076861041537218084932) (lf 188437)) (node (lf 12953559213) (lf 116558836432926) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1071941932861472780) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 1153003976569045000) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 1135019264605519939) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1008901980485697582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1044920335768289302) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1153056753127964680) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476787339) (lf 3490139) (lf 7305649325995941199894) (lf 11476787339)) (node (lf 131403384938639) (lf 8265006115321614434320) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583948877) (lf 8855446071655795523656) (lf 7583948877) (lf 7583948877)) (node (lf 132507057873101) (lf 1062950677531951160) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 401425) (lf 107215269134364) (lf 9076770953051996094502) (lf 401425)) (node (lf 101717107957911) (lf 954875276826345500) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 90170355646472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 1108016360619688046) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 466953) (lf 1008905283517022260) (lf 8707908156658962727000) (lf 466953)) (node (lf 17114341567) (lf 98967589650476) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 1130511268139532302) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 101158828245000) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30239724199943) (lf 14227767363) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575395639430) (lf 7527172400960118521908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 1130512369127571492) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 666610813397794830) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 1152999578522746894) (lf 90119)) (node (lf 88859811120685952352403462) (lf 14362632278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 112162266251316) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1062939682415673380) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 3228003) (lf 7969741119849947774998) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 109960827043856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096335) (lf 9298239987019668127816) (lf 7584096335) (lf 7584096335)) (node (lf 139104396091621) (lf 1130538758749208632) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187982) (lf 5235040284) (lf 9445840942515679576102) (lf 1187982)) (node (lf 135802102669463) (lf 131948912164892) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 10402267144) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753663525096) (lf 1153055655428358260) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 237595) (lf 878307492667850806) (lf 8781713156148537688168) (lf 237595)) (node (lf 17114325167) (lf 8855301941074556616748) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 1130531059349127182) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 129749620228104) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3244337) (lf 738671705970737172) (lf 1597587)) (node (lf 15570763942) (lf 16913031292) (lf 15570763942) (lf 15570763942)) (node (lf 57730333745161) (lf 105565330604086) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 1130512369261789222) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401546) (lf 3342703) (lf 8560172038198548529174) (lf 918828891648401546)) (node (lf 12282388627) (lf 131951059927056) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 14362001486) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574823) (lf 1153029267149291588) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801187861) (lf 878307491057238046) (lf 1153052355081388080) (lf 46732801187861)) (node (lf 417835) (lf 7084324430306089467934) (lf 417835) (lf 417835)) (node (lf 48934106603593) (lf 138004682096648) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724904574675183108148) (lf 1152999578522468360) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999903581552459926) (lf 12886237248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1597507) (lf 117659287601196) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 882790749048438804) (lf 141302345490649) (lf 141302345490649)) (node (lf 70927023841345) (lf 1071964470836232200) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 9002839851673342902292) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 6420178585559972954128) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996997) (lf 109964048269376) (lf 5167996997) (lf 5167996997)) (node (lf 16175145191) (lf 138001057775664) (lf 16175145191) (lf 16175145191))) (node (node (lf 96217938911371) (lf 3506557) (lf 9076861016248450646038) (lf 96217938911371)) (node (lf 134702322573477) (lf 1080958476085461020) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 131955757547606) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773452463) (lf 1044953871208480856) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532435) (lf 900814494413422636) (lf 8707755023276515573828) (lf 118208171532435)) (node (lf 2056347) (lf 8855301933377975222302) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 828747552983023628) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 747680004065902600) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6509797393) (lf 112155421147203) (lf 6509797393) (lf 6509797393)) (node (lf 117111747322053) (lf 9371810776238875213870) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 738675561106538518) (lf 1990885) (lf 1990885)) (node (lf 141304224686273) (lf 1062977062656868360) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208417415) (lf 3293521) (lf 9003056024455457079316) (lf 11208417415)) (node (lf 34637904994343) (lf 7379481334988652527632) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 139650862661696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 135250333057072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 139279) (lf 918841536031588368) (lf 7969885242734605287460) (lf 139279)) (node (lf 31339772698647) (lf 1135007169977434140) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 129752774959212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695729) (lf 1153059508886437992) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 466967) (lf 900827139535339566) (lf 9076770970644182138950) (lf 466967)) (node (lf 1135012671898681516) (lf 9298239963929923944478) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389402717) (lf 1153006726154289164) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 1044925280483049480) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414894044026257412) (lf 123156241842254) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768226848834) (lf 8265105211006091182126) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 1130534358420930582) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 738667307924226060) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 9076861011850404134926) (lf 1138821)) (node (lf 12282290311) (lf 15033720928) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745223) (lf 8265096207105371308084) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 1098968479434702884) (lf 7986815079) (lf 7986815079))) (node (node (lf 80999653353768227677749252) (lf 3228009) (lf 891795194289455126) (lf 80999653353768227677749252)) (node (lf 62125695688749) (lf 8855355968876922372112) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096333) (lf 9372081006510169096264) (lf 7584096333) (lf 7584096333)) (node (lf 139104396091565) (lf 972885282054144068) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 117660831105052) (lf 1044942872669356080) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1008922871206674460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 138001057775624) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 738667307118723080) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 12215148598) (lf 9445804950002544263272) (lf 1269907)) (node (lf 70922862567473) (lf 7822320301741961707564) (lf 70922862567473) (lf 70922862567473)) (node (lf 6375989279) (lf 1098963530759962638) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186097745982) (lf 140746078683144) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 828743699055116308) (lf 1409359877)) (node (lf 11611234443) (lf 1144052852273938499) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 112162400469046) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 1130531060959739942) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 3277173) (lf 9445615753738217619478) (lf 25840603766799)) (node (lf 1482805) (lf 783713199668314140) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1144037459110920270) (lf 1744981) (lf 1744981)) (node (lf 61030076637231) (lf 1044943975603830854) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 116560313360530) (lf 954870333990141982) (lf 9445615772429915291704) (lf 116560313360530)) (node (lf 1548459) (lf 783713201815928862) (lf 1548459) (lf 1548459)) (node (lf 5973385289) (lf 138005219033096) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461493) (lf 81367081844744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080612369) (lf 918844288233209928) (lf 2080612369) (lf 2080612369)) (node (lf 680003) (lf 138550008840236) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 972862741596012564) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889525345) (lf 972886377069330440) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 8560172037099036901396) (lf 1006706695)) (node (lf 130303739125901) (lf 711647911196475408) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 1144019866924728384) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 138001997414448) (lf 15638241481) (lf 15638241481))) (node (node (lf 783705509597364358) (lf 3408255) (lf 9445840933719586553878) (lf 783705509597364358)) (node (lf 101716973625493) (lf 1008901980485435420) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 9298240000213807661152) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144046262788374702) (lf 1071975468972752984) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118209782210711) (lf 107213927071788) (lf 9445624786226239815748) (lf 118209782210711)) (node (lf 4094074909) (lf 8855355976573503766558) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 891797947766325260) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 891795194289242120) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 794689) (lf 1008918479804039244) (lf 794689) (lf 794689)) (node (lf 117111478853765) (lf 109962840309806) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 85222217875478) (lf 1990887) (lf 1990887)) (node (lf 1157564759124345024) (lf 1071986461069115400) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4899086345) (lf 3359063) (lf 9076861015148939018260) (lf 4899086345)) (node (lf 25841409253391) (lf 95667175669776) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449731143) (lf 112163608428616) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930637) (lf 882806692436803640) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140957193) (lf 107212987154460) (lf 8707908128071660404772) (lf 1140957193)) (node (lf 34638307581975) (lf 954868679756480540) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254343) (lf 137998104625160) (lf 65426915254343) (lf 65426915254343)) (node (lf 8657969257) (lf 1108015258624950299) (lf 8657969257) (lf 8657969257))) (node (node (lf 5973155863) (lf 11678277678) (lf 9076843028238220197958) (lf 5973155863)) (node (lf 8523341879) (lf 6641611587432091074604) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1130493675953225742) (lf 8389369933) (lf 8389369933)) (node (lf 70926889558077) (lf 1153011673150554120) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12148056197) (lf 639043) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 9371954891426951331886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 1130494776941264932) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 1152998479011119116) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 6789077440436839301140) (lf 1138823)) (node (lf 8486322024707295297670) (lf 16107462768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 123157382692916) (lf 7047028805) (lf 7047028805)) (node (lf 7449927751) (lf 1153059504323035172) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 3539307) (lf 1107967979624464406) (lf 112709673787531)) (node (lf 11216124826914795126800) (lf 9664315408) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716463577138528272) (lf 116561923440716) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 139104127393965) (lf 1062957274601717828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 131954482479132) (lf 1062958370958917680) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 15033171996) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 138001997414408) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880243) (lf 666610811518697480) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 900827140743299136) (lf 9076897092324469669996) (lf 85837127663780156267462668)) (node (lf 8657575985) (lf 918828887218683948) (lf 8657575985) (lf 8657575985)) (node (lf 15101321375) (lf 1130485979774369812) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099734106334) (lf 1062950674377408520) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 1044916484390125588) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 810727101253779472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557845983430) (lf 117659958689846) (lf 127557845983430) (lf 127557845983430)) (node (lf 1908841) (lf 1130534359494672422) (lf 1908841) (lf 1908841))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 9076689879462610255894) (lf 81604190059559036492267526)) (node (lf 64325524299797) (lf 86866653331484) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972254741) (lf 17046683726) (lf 48933972254741) (lf 48933972254741)) (node (lf 110621361578709332567638062) (lf 1071965573368102982) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 1080971123556745246) (lf 8707908139066776682552) (lf 1237015)) (node (lf 1564843) (lf 7822230222052832739358) (lf 1564843) (lf 1564843)) (node (lf 123709622509769) (lf 698139315498287116) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513849524) (lf 972858889278226440) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 532511) (lf 1080973869248479299) (lf 532511) (lf 532511)) (node (lf 1728707) (lf 819750794927980590) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1130533258775068692) (lf 843877) (lf 843877)) (node (lf 14167680482237615964224) (lf 1098987168514752520) (lf 14167680482237615964224) (lf 14167680482237615964224)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 8707754996888236507156) (lf 2617368583)) (node (lf 130304812884109) (lf 7379472327789397770256) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 8855446067257749012544) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 138004279394352) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3539327) (lf 891802890870849572) (lf 1187857)) (node (lf 134702322458773) (lf 819754091852234780) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 9372081019704308629600) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211053) (lf 1130533264412213352) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870385950048390) (lf 1008900885470511148) (lf 8707908145663846449220) (lf 963870385950048390)) (node (lf 8389107741) (lf 10603839518) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971)) (node (lf 1112522164304265398) (lf 1071939182068416520) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 13690830915) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 9298077843139431333934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1130511268676403222) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1108016358136594440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597722763) (lf 3359067) (lf 9076897043945958047764) (lf 9597722763)) (node (lf 96218744414351) (lf 7527091316375616405520) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 116561655005256) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630630988) (lf 972878684984377400) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3288473609) (lf 107214463729692) (lf 1098969576328527910) (lf 3288473609)) (node (lf 93696104703966975552176150) (lf 918844280247222300) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 137998641561608) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1153059509154873452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825377289) (lf 954862087988478004) (lf 9445804931310846591046) (lf 3825377289)) (node (lf 12953575607) (lf 8855220876281263800364) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 828747553117241358) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 972868784883023880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692565637) (lf 1008922877850550356) (lf 125905692565637) (lf 125905692565637)) (node (lf 963880284776317062) (lf 100067638165556) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 882795697320525860) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 9445777877827245113356) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 8781325800401094754324) (lf 1204363)) (node (lf 15637880997) (lf 1135039055815114819) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 138550545711156) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1130504672680280102) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 3342701) (lf 8781478923887937257494) (lf 112711552835717)) (node (lf 3691421747) (lf 117657408552976) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 138552156323916) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 1098986071620747332) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1946329093) (lf 138546787147804) (lf 1153049056546455600) (lf 1946329093)) (node (lf 12953526455) (lf 1144046255204073500) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 138004279394312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415253) (lf 882783596853706760) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 105014031999119) (lf 954870336271843392) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 1008900880974069804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 891820483057057800) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 1153002877057630228) (lf 10000375941)) (node (lf 59926672416805) (lf 79170071920656) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 138550679928886) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 1130538757541249062) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387275) (lf 3391869) (lf 8707908120375079010326) (lf 96216999387275)) (node (lf 101716973740197) (lf 1134993975837704220) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 131955623329876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735783) (lf 1107994370387132486) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 30238650327059) (lf 1134993975838007326) (lf 9076870042139403075640) (lf 30238650327059)) (node (lf 1466523) (lf 100066161770526) (lf 1466523) (lf 1466523)) (node (lf 123159866687688) (lf 747682759690207244) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 1098959680723648520) (lf 2023543) (lf 2023543))) (node (node (lf 237585) (lf 13423370312) (lf 237585) (lf 237585)) (node (lf 97926090784102505085681668) (lf 100067235512366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843843) (lf 1130538756333289492) (lf 843843) (lf 843843)) (node (lf 141304358904033) (lf 1062968266563715080) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 8560262109091584475156) (lf 4765048839)) (node (lf 1062952877763674252) (lf 8264916043329066860560) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 131954281152576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726059) (lf 130852286480432) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973581) (lf 774708755769425936) (lf 1071946878650023972) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 12080021532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 139654889193596) (lf 134704470204565) (lf 134704470204565)) (node (lf 8657969263) (lf 1130537662458789992) (lf 8657969263) (lf 8657969263))) (node (node (lf 1543675913) (lf 11544059948) (lf 9445795923012080205892) (lf 1543675913)) (node (lf 16980123837) (lf 117658348077086) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 1130534357749841932) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 90163174998024) (lf 1024123) (lf 1024123))) (node (node (lf 10773132750418740527108) (lf 1135019269370642508) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 1080959575597367342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 1130531059885998102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 639588116121894924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 3318163) (lf 7969732112650693017622) (lf 13624270987)) (node (lf 855780147877691534) (lf 105562780467216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5302231057) (lf 123158724870216) (lf 5302231057) (lf 5302231057)) (node (lf 132507057873069) (lf 1130533261190987832) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731948684) (lf 109955995164700) (lf 8707908129171172032550) (lf 9731948684)) (node (lf 105015777091751) (lf 1080976068271767580) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 137999715434504) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153054011731837160) (lf 1130538762373087342) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 729097) (lf 12080930868) (lf 8781695132953935151192) (lf 729097)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 891797947900542990) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 107756703318024) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10846928735012479320070) (lf 14228676692) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 109963242962996) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 972867689868099620) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 9445408583757311688718) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p34998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9626b812ca647003400c84d905a604c2990c87f10294c7e2a9845ea63b1754365531b8c7e4c66939888aa62f09ac10153158d364c4e2ea8732a6230ea42f784b507854c3e0359202a61b128428f530b8e1e180c2ef5309896e0f0a441c3b111054c1e17892f8a60b186c27b83eca60721fc3f3525b83a2496a97cc1d325f14c0640987f591621fd297fc50b07f54bf6008800d02a14bee0068152a5f3184c02d820487eb0ecc1fa42e380ca0fe216fc2e3065a0b7a97bc57525eb164c2d652f38a120fd20acc54d0a8e0e0c3cd415582b200640aa52f1821604aa977c72516251cf62ba87378a7216b2351c73d0b8e1cda34fc6a30b8a1a7a976c5790f8a16c2454c8c5103b22a440e52eb8b5a16543e785b2a5d3184431f52e7845609d2972c60703f14b8e2668562917f09d445f88c1103d4b863878734a5bf0b84191421787020e1410b52dd8bba00a296dc5ff08b61a8a8d7c2750ec246ba967c8431129206e967881a83c7074401a824503c54b660858130a5af196c35052d580ee032a969c07701494b46085807700511d6638787388eab1d542e78758a59f230446751bd831a46f42b152cd83ae4b2e3188216a59306d40df8abc8b6b0ec42ba857707bd16ce2da85470b654b1e46b883f8652211441f52c585ea4b0e4688833916e20ca960c6290f261d4a95fc1bf03962bd295ec5970b594aee0e581b5037e2aca95cc1cd037e2c5a927c1cd249d4ade03b80a2a56b064405152b389461c6a456c8bb11594ac603b80cc9fbf039c07980fd1fbd0b06160812aa55f1e4c36452ad83b208bc014528580aa4a12955d1a502554aa61748204a54f0de41cd52a584c61b32951c01b0bbd4a8630f929f87560faa94ac03125294a761d5805f07d9202640488af914a22ba94dc3310686096294cc1d70c5a177a94bc6cf0fc11416089850509594a560e8840d00a6078c949c071100b2014948c8bb0fc54a3e44788279162209a946c63d04064a2e367888a90cf21fc43352899172208a943d27310c14a161d583eb250701c442988b90fc14a0600c801f019949fe212840b1a2d12fe25f927d918621b645b886ca4f7177c3b387150ac549e62178652a4ef0ea41e043e787560f9a93ac80324e722e442952718a9e1584230526f83a2078a3b8c75f0ee149b60b8816502fa405a935c27f0d9949a610586cca4cf498c67c926582ba33d2931c17102ca3652930c6210ca549763b3925ca4bf0ea42f38417078149763888562a4b70acc2f4803903c949662f3841b0c7d495e3988780a4ab042c09640ab8b3a0e243ce40a7814e003c05552538af60f1c23052518eca16643a7879a8e5b1cb439485de99af0d5433a8774834f06340d347838eca0df42ca87c30f3618a41af85790f06196c09a4ccf8b2a1d943e18c5d86fa1e7262dc7a319a9315e6678c5d18ae1e8c62d4ccf99ae33443d38cce99af1eac3d88cd6a49f06fc0e58af0874b15fc3c141358ec61e043c1870f0bfa177a097c12f002204d21d1c3a506560e8a926c04707b11f6e00f80190b3603323ecc00b0fb61f62925c66108850ff603483b30a3218bc1fe5249870e1e7a923c5f907ad491636e92438c1a1902920c5e903c548fe1c18798a47b14241fd44db8996136c2b1523b8612486a2ddc7430b7618fa91cc70f060e1d5a91bc2a9069148d62bd8464a467011c0985231803e054a045c0891602022c564522f8216055a3cfc7650f3d48b61d881d5009200a2915c4a10ac548a62159216a44f17fc22b83dea44b08b412c48a191722282911cd8d1b16158a910d21d1119487e303804907b5213e43f884ea43b22ec402521b8e1e1d5a90cc2af0645485e3129210a42b04341a452138216203602282d702611f763ee880c8103064404043f787660fda908c3b307f1483e31586330501480e1d99202a41b47746b9520b83d600a2904c2770691481e32d86c8a3c3183c8f052058eca085c31686310f3d480e31983f8a403075c10b51ff822205428fec10b02a147ee2ea8734a3f308b414251f787660ff28fac3b30c660ff28f9c1d70c66085a8f8c35d07391fc645887f0a3df0d7c1d0489b9162226a8f6c70f0e6547ae2bc836323d31d8c3c151e791762122004c009000217ac33c83c1113622c4425486f919a21ba8f2c8c1103521d64408874a3c7213c43f880a905b0d748e247f9905a22dc3fc47998eca1e628f0c0090002179c1e0863f23bf212445d888ca3bb06340c880cca3b7196c34d51d9845a0a028ebc6230ca547562fb87350b9e194a8e9c5cf0baa1b228e8c5c30b8a1b228e7c6290ea546d61a991b4a39b232c45e51cb8ec21634354878aa3930d741cd428986220cf414451c783b2076c1a451c5845a097a8e1c4410ac547063b183650d2e1e128dfc1e906c209628dec113034d20ae460882aa3770ed41db8562a373127c27e51b78ce209228dac5730ce21dd28d9c22d06c20d2251ec1c1039628f28d8c5f70ca5220e30183dc8da3200c367c8b9101d034e36785cd0da10346068801701a51f5e3eb88830b8146be3c788d3104322a441051ad821600a20d4c18d035146ae25084e4a353230445f480191aa220440048cb919a232a8d3c39b065a0c328d2c32123470d6c1cd47fb86c2096a3efc7df0ff502268d18b9d0112298a8d1c087011a2a428d0c43f08bd467e33383430ac5) (ReplayFast.packedGroup 6 0xf6a982c6f30dda43ba980d3df0c3e09a49025279a3a61d4292bc7cb074549062cb81a8817702ec9808202a40b217440b8202a36f0b940aa51b58c660fea8cfc62507f5335e02f933891b346ec9e644b38c2612ca28ac5e30a292336314931c9183185c99a48bb80be4e0a45cc1d7240922de3b4919e91670d548db48b1809e4ee2455c6d9273d2296029933c912f0ec4985488980be4dc2443c3ab2609220602f936285830434160487f83a2490243ec75f19ad21ee3b192568f071e0c66748458bf249e23bbc75f0eed07860e881e083cf07440f341df83a2077a0f2c1d103c9065e0c38196877b0ea41de43bf87520efa1e2c3a9078906760c4819c840f074c10341ff83a607fa1f6c3ab07d9080e0e982028403074c10047918ec21e423c6c7610f191e2e3b0878a90871d7c8da47738ebe1dca1f4c3ab07d10fbe1d583ee8eeb1d7c3ba478f8ec21e3a20dc41b261120d642288348ffb21143fe4839910220e23f4c8430fd1216e43f885a8e1b22dc38647ed91821fb23eac8c10fa91fae46087ea9077233441d482f919a20ba43cc8a511b121de45288b286b322c41ac4865916221923f7c8bb0fdd002e45c800a8e1b22ac3864659912e19622e0c8890b81210644385c08a8b21ec2a2483b90ee151241cc87d0a891fb643c854486b321041ac432990760ca23eac839065101d63f6807480171f5400553158ef217f498a53df8c3e017c9eec471253d4f6e31583f4a71301649c452f78a664bda9a0c05f26814da6208936885c70ecc171421783ae085a972c1d525c94ace3b392b283c717b40f14505876e1412950c05f2541492e1da924a874b1d8c1d2524d876249329ecc379239131763b28c5ca44f0ec491352478762491a08bc18f022d1c6e3b3871a846f076411b47978eca1e5a3cdc7650f351e763b2879c88870ed422141f983aa07e21ecc3b107b10f7e1d883de8ccf1da433347818ec61e023bfc7630efd1df63b1877c87f70ecc1fd42ad83b60ab2256c3b7095906960c681a4835706340d541a3831a068a3c2c7630f090f6e1d883da87af0ec41eb53a38c5e4e8a928c38324a102ae3b280aaa3e701ac8f9521f8762487a8e0c57f23814f5e19e833706194f4e0c98a448787106c1e142618b721ad2102c61303a64f4c102425d84ba0cbc130483d8a8a0ca441e887ca7ab095c1a4530980764c229b6c62b24214d2632d8698a5bf0cd419592dea51b17fc9b6483d910220f292cc62d0df21b22439c2af0261205e421881690a71e4c3aa48498882119225dc629269112ce0e9826b0dba4a321f5c07f019d0f0e01d925923be4c221e0c03b0756223444588bb1172212442983c107860fb41f584bb0966161c21d854510e613f29e9d28b0c7d4f4698c863ca79f179c97452f38c5e4bca435c8c110d54c261d485e726114efe1d593bea43718c4182921aa3eb01a48fa53cda4ba158c08984aca79701ac8fa53c9821e158a98ed31d0ea14b8e26e92e28b77183c2dd53c787520f0a9e2c5e50c7d4f0e0e98204a66b074c9c4827326694d263c98750a597036403848b580ce075c18492ca912b17f49a445bb912a22d42dd53c1808e00a29dfc4f107d94c5e0e99316a77b135c29e53bb8c664eda439c873116e21ea9dcc61326794ede03291f6a76b179c30686dd0c794ece2f292e8a763196c95753af878e14ea9d6c0f700e14eae32d87790d314b3e3f492cf0c794ea696787e88a2b1b9c31e450f8a2a143a3f3c7e7052e21fc41453a78c4a4e961ff9210a5ff01a497f44c98992158a9d1c3b300d214641fd53a18af6139244cc8bb11311fce45c87f2914722c4451539f848617ac2279378a73b203c14b539b81aa098c14b5399803e0352944c1d325114e5e26a853c914f1ad440b8843114d4cfe2fc933ea72b1efc9c9c5950b614e461c88298a67f135c99f4837919a20dc19453598c4a4d629c7c37d0f820e829c6c36105c14cf60e9933ca70713c49c1538b8bea196c37b869ca713185c23a929ea70f175436653838756187c9c1936385ce4d023a1c74326c6205a275c4d90a81139e273854909d54e161ae825887bb0ec41ee5383a6420fb29c0c0bb0fea215a9bfc5c50d994a261018299101f4a24407536d8762010c9b6537d8a1a0c1c0aa537b85a6136439c52a983a64aa29bcc6570cf14dde2768754a5ff18941d9842d25fd4dd62e885d300514dce13180cea6e30eac178930526824c86990885aa6df0ecc2fa804308564db622d83daa6d711642298562a6b317e49ac450f8a1e158a91ec3b30c4610b491e536980aa4cc29b3c71306914d9637b9354a6c7210c45a4885917622142e053618d5a336a9afc78919b54d7600f80a8a6b7074c02992a98c3a4aa29acc42b0ca54d5e1d4803307854d5632d86cca6a71bdc31086cca6a31bdc903534f84721a729a6c08302114cfe1d8933ea6971bdc3665313a6261a629a4c70f0ef21cca9a3c23506914a469488848a68b00cc988534383a61874178820487f318941d9842d07f14cfe023933ea683074c30f82048fd71fac03a533f885e0f7299ec26904054cee10480d2a6730eac0e9861f040a0fb417284ed0ead4cde13180d4a66b216c9908202a66700fc92a53318756186c27783eca65f0e24996c59d034d4b7e1c092dea65713dc3858742a653224c31f5327801a007430184d507b9)) (q (ReplayFast.packedGroup 6 0x209c449829726e218f411c915d0bca4b9416b9196a8db09cc9c14a958b7a46248c986db28da524454a949381f23f4aa48d46d078245cc7e9803322ba00c487a802f20de464c239900f00ee0194067922d04c6042c86394911fa600bc837803322ba00c487a83c122e6181c8c98473201e01dc032922d021a51b406792b1070a16f48c486db0056183477a8ef10c7a17948cb84df05ae1a8c0fc836504960d22a48cfd30066457400085bd2312222c3679383220605b4319918508524842a36d193078245cc7e9803322ba00c487a802f20de5244239900f00ee0194916816528d952462de918900563f4c01890f500664574017906f282a465c2f280d7078245cc8c9860d0db618f44478865092e126c222921f0852168c8c254158c0e137c16b83df013a07e21e0cfd300aa464c2de91890c1a3bbc7799415008600fc8ae906f0bce524431e93e1096e057c1e054918b7a46248c994898dba448a54ac7011529520e26b924ca8d701c407b9122a82b3f4c02a91930b7a462430686db08de4f44a0a80f9253e17842f385e5005e215c8ae919720de219426f8497088a0f7aa0acfd3232616f48c4860d08de03e494253d18c1a1b6c23793d08b7b3f4c89180f70b7a45cca3291930b7a45cc8919415287e440aa0ad1930b7a45cc30b8fd3043643d40189482a723011c9f745bd9fa616f40288053218e51bc88145bd8b7a51c483745bd8b7a01947e99415272200cc914915ca82b50547e95391a246464c2de806507663f4c03887e30fc21f948f386cf104e219498b910303ae51ac7fc8077007e4e44014946d8216431aa35d21708564574a43821b21e94e4609b919322464c5c88181d70b7a019431283b300ee00fc9c8920100520a9c10e830f042e035298bc619262d4e4601f9123232616f43718263052e08e403b80650152111424e92170b4610b48c245bda246464c7e9900f0b7a44f4a3586cf27220874881546b8b7a44f435b8fd32246038c02787e100e23f4ca32917328e241bca0ad41522ba4cfc2119184a82b51948b98fd3083a46148d8d2ff28d11ade7e98031043e43d22decfd30b7a00cc017915d20de1a9e99f946c8b7b3f4c89180e3232609b402794910fc61f8490e86cf24e622849c891030c4e50548b994930d6e1a9c2de86d5043643d48d886b9232d5056a329388a723186445246b9856a5222353d123232609b47e980e3009e52443f087e5104e4e4435b86cf0d4e4cf4a3591028d6f3f4c027912301c652448c994930fca21941ff842d230a1b8ca0a45bd8d6e16f435c549388e6464aa48cfd300e2060c0b58177230a431c83792ff267e45cc203915ca91f01a490b548d888a522e2f99276a8ef186401680d928ed52262f881e4a90f17cc9f354858c2e00b4077948388de4a12a40c2a1061d51fe31282e2a8fb05fc8c2547b82fa3f4aa3cc61900a60394a3bc27328eb01c4a39d297040551c67e9815f02f2431c97f9184a8df3f4c10e92ff227a51b60c19184a8d701ac90b546982ca431aa33c42b07b551962068fd2a8c705947e954618de6102c31e53d1a7a24a7aa15d42b24ed517e01a823d24dd517601d82b303c915164368544a51f0a5c9478640a8b70274231545986f24692a2bd21d111a18f2a2ac8930c81514e27194518aa216b2a27c03d0be6511c159944d90a21f740f2544b832628caa24c05f0c3e4c5aa23c4b7278d5116159913ca88713c420483eca7f718849fd541581ce5052a20c1e521e94f8e379912290e700f49e381e5095e21ca234c61327c5118e231854b08d150fe30f805f04d611bc90254238076508a9b9c61f00be1b3c9b982028a4b2a7c551852515354c66308840b253e215c939886511164c6283fc27d0c5a4802277c4ef09e241fa9f2d3e5261550f61c0830e89a71844446888b23ce49cc92f847f253d132626984c8a77f01749df523b8c6248eaa1dc6f30c7150e6127865f00f150de1bb839ca70301649c4826d270150d637986db21bd50ce11a85dea3bf477c320540ba8164a7aa0bd273282d50c6943929ea85f137c1ef542d84da29aa83ec5cd0d3101e603c823689e713cc83e542ba3be18e2a14c37b074149e63149278a84f112492f5425a5424a1c24a5423896e0efaa10c5770b55507e2bc877ca83b17fc1ef42fd85fa055aa0dc2d309c1506631591f6a603015c980541791164dc29f1d39f0de64f8aa0ac5a30935190e9cf86f30d9e190a98dc611253e179c98d5413871250462ce81a8a81f15dc22f540d8cb6225aa05d287092d50260948116a61700dc98554078bde4f1aa02d3c326420fb2a01c13d07d9500626b83dca633125c31e844526314ffe2fc83daa7fb154c2d853198bc20f6a876d3190c8141fe27b90ec89df41fc2779080a7f71bec32953f997b6050c5db53f7854e045a9fac5b724ed4fce2a985ac89e713c427990eaa7e3219442546439116190632185b70c8106962cb81a4a7df137c44153ed88e22a5a0d5c59d03554fae2208080a7d337ec6fe856285130dfc14453e7889649da9f2d1df26e14f8e9459370a49701ec229924aa7c34dc42f3803b111a479c9e353cda6724a829dcc611253d4e7e02b93b8a707184c101486790ce224a9b8c5e70c794d8e31583faa6734a1c24d50f18de61b8c8785335a6424d0298ec5f50ca54c2e225925ea40b481495053098bfe) (ReplayFast.packedGroup 6 0x4f8c320544185fe43d402283c1017201949f783b303aa3f4c03b80290216431ca35915d08525102a35c2ff21ea01140ea83b30172019403b80290216431c1e09123231218ac9d28fd3006652b4a3554cda3123f4c3088413299e00cc017915d20de534c8c486111fa6104ca67803322ba00bc83794d507da222c36794cca9ab3f4c8c484130c22216c44994d385fe43d48c493c5232e0b5c26f812ea9a3018c83f54cfa3123f4c20994992606224c8918fd3082652aa9ccc0612732056aa66c4ed05fe43d47e994cd299e431ca6882190fe95346881934105ca48bca4b54cf9fa605ac09e913d2682086488154cd8172018c0309103218e04f49a054c9821e04aa17fc0b903ba0bfc0318224a96f17a401887e30fc24874367887f03ca4e0c1a6822b28e10bfe8c482ff22e652dc7fc8fd300aa104c89194c7806203b494994a8a96f3f4c17f917300aa07748c480b9078201dc891822504fa033c06b86f329350bfe0ee80b9078218ac03291f7296e3fe403b8229044a41fc13e94c105fe0354a61c59b034d464e05c8065078218ac8fb946b218e142c8c954c1a0fe09f40a780d4a8d73f4c028946aa96f46241e0862b017201949d28fd30062077489180ed295208a4112880b20fe4c0c181807100a2431aa3dc0b900ca0f0431591f71fa6060c0b591850a16431aa38c61300a64e0c9e1829f28770dac194c27510420ca2a12c6130bd250eaa05c42f2327464c8c254078b2a1e6aa02c0b907820ffc9f7946522e54fbe032936ca3630104084500f897a501a40cc4ed05ca50123fac17d22790366309863e8173502c8818fd3201e013c06c80b922ba00cca6080710fc21b3ca6187f501b23f4c807804f0172457401994c100e21f8c90e91e728e2502c88185b70c2649dc8c48445043e43d493782392246517c7fc803f10e6007c08380a48feb51ec89e4271827e1f6206cc0b922ba3f4c2039173083a461420f91b1231102e6a38940b22063f4c807804f1dde3bcc06c9193230a4cfc8c480b921ea00c413794b7297509be2f480310c26013c3f187e1243a1b3c43f81e511624e0c9e1829f069a09bc13888371032092205cd40b220651c40239193230a4cfc8c4861309ae3f4c807804f0c0e529ca0083dd088a45cc1ff93df08e2039442b9285284a1fd400181b90171464e0bf8fd281b351c4023940b2206403c7e980d92312184ca6493ef232e1794a639185084e464aa63c0d9231251c402394c927de465c2f2940b2206184c7e9900f09ae0f7430390f5299a2044a6354cd9fa600b490e94cb83ca0abc09754c987fe53229c3c5cf270d5326a0591031fa6403c06c91890c2616f43f086cf298f229489140d9a01e3f4c06c802d28e2502c881933f230a531c8b9861f082251f2a63c5f928e24cfc1e08621008e10ac1ee84cd298e154c90b83f500d2147aa63d4710bf2011c21583dd09ba519c0418464a98b00bc20e9446a9874cf489154bd8566077aa38d06f28e24624a5e9122a98352dc807549f8c0e527aa5fc50b23ed52f6a0591031fa600bc807804f01c64e7c40a93032977109403854719fa600bca059103201e013ca3891730c3e448c071933d102a4c0c2068070a973168424e54b781c23f4aa5ac81507fe4c0c038540ba8164624a3d821d227952ce8ae88738be621caa58c59b0351525638982aca88305b48c2540b9fa652548ae8033078218b4a05917300d64e942f3900f009e448c07180710fc6479c9e384af243a18dc8fb92110872142c8638fd302be05ac837913d025e0864157944089f321c427c5495a81645cc7e9900f2246038c0279494a95f010c1ec5495878218b403593a51fa6525403894ada606224ca55c6f30c8152561e0862d00d64e947e9802b006200bc87a906f0c0e1bcca55940188525002a05cfd32246403c0719495230a52b48ae86f3281552b63088fd30826448c80780e3006651f2a4acfd32246403c02780e30826525430893dd8fc249cc9ee540b9fa6013ca4d90f50c22104ca56844508e2502aa56cfd3294e135c8378471005e4a12a55d18528aa52567e980710062060ca4a90f4a95317a4a2f54a78c0e01241ef54a382ee41baa2ad30328a9526e3088413006252262f492cea8fb11c494254638cc608da965c5d50b8a1ce2921c5e90c1a1b74a2b945ea3274ca42dec02d009e4b2a1e0c5bd2312464ca4483c12606224ca4d91930b7a490c8c443c1a8c6431ca4d83c11ff2464c2de91890c1a3f4ca51804d00a6015488191730db64f948ae947d294b142c21491b4a947526c7e983c11ff200b4a50c0eb00e1527e02483dca93b00b430680ef0db64b3e9678070a9373f4c2de84252311505628385010ac50f062de91891fa610941e04a95888a49da1e0c5bd2312505487a85e9232618341e08a9526534c0c99443c1878245cc7e9805100a6431c881817f230a142c8fa4a95952a5266a358fd2a82b5054a4bd06f292305c47e954158082075454a83c122e60ecc8c985bd231218347e99491201e01dc03280290216431c028949300e24c0c44994970db64dc431e915d0bca50548cb54979fa601041e0917307660754a48900f00ca01dc014810b218e014454a949300e21f8436785bd2312033c131938302d6440ca4ac219227952460208a9522463f4c02791930b7a462430686dd04da038c03887e52606))) (q (q (ReplayFast.packedGroup 6 0x86c6908ed501da107c02a86110bce4ca4038550f87623a5c11e844b1295543602a8070aa13153c2b083b108ce5434a845457a8ae21faa86c54f0ac20ec4233823f1296542e22684491a9554261d983b12a12090c226894aaa13063c6a58d4f1a7617ac10c821b1a8e33b46aa8033083e1b9c308863d111a479c9e384af02ee04b469b5507847e34eaa82c0d723b9540e0228ced1a6e05dc10c8d46a5934b2452981ad148921ee2be836310f55406328822503aa00a40f985de8cfb19f434485dea9ff17fc2fe84e0a9fb1da43308562829b051c0a68028a9f7128429a84e2a9f30844112428785ae0a1aa7bc3b1076a117aa7ac6870cf6177aa79c72b0e5e177aa78c3810b36053c0d354ef8b9e170c39c54ed887210c431291f6a9d70e040a581a2a9d3100420c8f92a9cb170c2e686a10e0149f62b587250eee49f4a7254e78cba110aa72c49f0a52130aa02c32f0656082ca0242878c0a07e2141c287066e0a0a080c0830201538e346845ea9c3127c41d54df8f7e536636194d8a9bb12d463b53d786fe08249eb8280a9b717ec0fc54d9870e1e72a6bc5790b2a1eec2d854d58af25352a51c7a107453d1e254811691870d7c3e483a0900316441ba8741100121b643688c286a70d4c7a387250ffa2324a5154d58f9247a2a69c56f0ee9533e38a84aca99b0c0c03391fc873f0d6c1cf480182861e44400819ca9931f0c9c953958aee4e5245dc575117553061048280a9670cbc195832d04120a043c9830ca95b1f7c0cb424984560a3c12454a38cea15bc3bb487d8ade21f2a4cc5930b6121b643684c28d171a2c33f85dea74b17f434c513d8b1a4e923b9c3510e4a1dca5a5d13d1695525e43984fca9270c7c1cd515d86ca4572a48c5770b5951be04c946ea8f7189c329478f8d561e3aa37c095005151ae0f48220a8d3154c23254658bfe0f72a2fc55908c9511e04e8108a88b1efc2d954418b2a1eec2d7515d8af24572a05c4a5022d5016061827ea2bb1f148ae53e38f8a16ca9d2c6a90f1d163e2c780b503394e461ae8b1ca4970df41ae87bd074146b60f49189232f1de412d518983d20b6a8c2c35d20dd45ce0318028a2bb1a3c8f4513d835a2bea891c35f20dd3bce1c28ef2a20718bc1fa50f58d661e3a863c741198d4216170833d04b52c761be87c30741235633a8b1c907320e446a506f86f20e82263c4c70ac53fe63a0878c9fa715442704837853e20da45dc59311753d1e1a68569011a3bd609381969de703149204eef8aea16ba45dc5330b5d21d6062828490e721d446a483d8886158a3fccb1b0feb06b45b2472384b208c434c471189ca1384386c047261113d602294c8888f0ddc18d91a2857b1fe415e43c1841209fa17fc6751ff50bbe03483f6847708ec177805f00ba3d1a177c23b1eea016c7a7423b80a2014c02a9084834317cca2f40b9807e04ca03acfd328d2448c1e080b900ea4fbc8b9870d0fc21b3c11d87e3243a479ca48906f02160184388940509ea111c8c482ff1fa63bd477891931ff201dc01f80d5034252cc01f85f924960bba388d49120de13d403a85f30be245749c891968e1b5014891844710e51ade36685c50ca513d617f90f5043e44f47e994a3078202e403a93ef22e60bfc10d91030c3e087c89e844723123f4c27a915d080e52643f086cf24e64d0444083ed05ca431c27686a780c248ba27ac2ff043e44f43538fd2888f0f0405c807527de45cc17f8fd3005600c4019802f005a1adc87a915d20de3fe489e81d504360ec499f807728ca440c8c288bb218e10f603091ac85df4b8c1ee407585fe502c03a428d821648b211dd18901720f04131827d2206050630f820280eb448c7e9915d00660ea417f865107fe46241e08621017202b47778ef30e2245cc11d806300c2440c86381d30c3e4e943f187e123ce4874367927311024d0410192a107da44f40a082ed04c6099427a821f0fb21b3487a843d0caa17cc4429487278e0794391870d00e908ee8ae871122e63f4c01982ff0ca20ffc8c480b907823bbc77987f521ea17cc8c98ff900ee0a3486393a50fc61f848f3921d0d9e49cc93b93c724de07942b4834d0476111c9f191030c3e4d0495083ed05de0a7c2c3849f10794f8e13e94d101a603541c1932ca74b0ffc439d189275a3f4a146c0b91fa646241ff915d00661fd487a85f323263fe403b871122e60f0443994c109da440c30f83ed10aa217490e88170fd249bc101828d00e1464ea2f80ed252521ce3fa90f522ba17cc38891731fa600cc1ff918905fe03ec03887e30fc2487436781e52326055c1728873268200fc881906f043a5112439cfd300660ffc8c480710fc648748f38873292d464e7e980330be60ffc8f3921d03ca4f1c085812520dd1fd67e982ff043e1fd2388cfd300660bfc1ff83c10c4202e41d98065085a464c8fb87e323ce487438890f5043e4e92388cfd3006646141ff9311232e0bfc328864f01720f042f9948703ca511c9e38ff9055e41bc25780770e7200fc2ee871123a600a42cc810b0a3d462617f8fd300a2014c02a90c7220651bc8b942ff9fa60bfc87a918900a60154881917304324e96a3d913ca31353348b99189078218ac05c8065274a3f4ca20906f005e4f8c8c954419fa653348b994411ff200b48c483c10c5602e403293a5292601c49f1d3031126) (ReplayFast.packedGroup 6 0x5412519c4011a29002600493290056548c5c08d4f0c5628cc6aa86e70bc63254a95921d242222346b3c3ff0c813256373862b0056063c0c8922d008a34dc6a5841f0bc6509c8f3888d0c7a05e430791f71aa614246b14a338012548c5c08d4f0c564ca40158561031e153c0c884650dda03ec519922d008a352ca858d370bd6106493b884b10ca127490891f7085a53ec6a985a1096e359c37d8c949467548c07d86ed265200ac198834304be541c69d85ed2a56201c413829b052e098ca878103038228ca5c0d52300124ca4a968d35081a00ac071805500e21f8c8f3921d170234ec2f6952a970300ac0c78191245a2e02a96c02b081a54a2a95d50724de34eaa94c0550322063406a827d1a7e549e30f9474aa4b3a4ca908e20aa4711342b0854f08ca03b412183310686097ca82552180a6184ca3a550582122962967c40d08463aaa6fad27716e74a4403848ab8322063430ac27d01a900261a183390c2a0a141319329032206340048b731a4a22ac6764b6fa43a2092455c6d904860a5c4128899243a22ac0f18d11009233f2004c343067218541408263265200ac004950716de17b49378807104e37d437682969beb0d0c19c9505050900261a183390c2a0a041429329032206340048b7381ae0332004c0450322063c9168263005606340048b730db24b3c6fa8243052e209444c88ab1b4e057c0bb951f9baa39bca81c30325f937d66a584071be94b3e36c8191031e48b403887e30fca479c41392ce96e7098c6ae8e9b0486086c76c86e7083e4a3a004c191031e48b45b98008a59f0a5c1218b819a9617aca8592768013014402a8191031e48b40c68b810012054c0a892cf0606512e6d581771ce54b3e028800904324b3c2858177030636ba004c6d90cae34e40048dd4a59f1b6432b8d471cde0026121844f00112e066dc817704323a025b9c05507fe37d45c08b731d6d37d61ff8b731a9d2e0636c8243052e209444c88ab1d162dce31982e296df541c69d8e0b01da1b6414b8825113222ac6fb80471b3222de0c7818d02ee057c6fa8dc70606054230ad32916e6541ca8186d90c2a22dc67e80ed16de203c6f64b6f96e622dc30a8cfd01da4ca4a8186d92a0e00ac5b79201170208746fa92cf0fca209c1c8829aa59f03b401585610aae153c2ae92cf00e20154028818327d2371c97f8dfea59f05dc0c1816b1b3237fc6e3804725fe37dc2038dfa970300ac36c8cfd01da2dbc1148e030606371c0288b8100e2107c0af8df7008e36625c0c60d0bc61b642b085570a9e15743f29303104e224ca8d863d1ada0ffc20982e327d12dbe30586330c4e37ec70180550bc6104c9674945a75201c245bc61526522dcca8186d92a0e06440c681e3100e209ca8d88b701aa33c245bc61526522dcca8195070db2078c403889b104e546c4558191031a22dc06a8d7a916f03b4a839329008e06440c680d506620d0c12f8d6901fe512a30ac3310686097c9948b732a06541c2a785570ac2157445b802b1a7633b42f6926f10061b3c30a8d3f0d63014c98b46158cae1b6469d85ed005649bc403889b0cf2487444688032a3e3554313821d2402542c6a38d3b03a2004c00a8331067e011c2fc8d3705b2177c1598709128a2dbc3eb86150d62358c3a38b80aa3f183431e841f0826109c6a58d4f1aa6011ca52951d9a6e057c69c551b84da037414b55039c1617b46ae81e31016213ca8180471a4a54660b88db8aa2f035491155039aba00ac74d844f24ee10646924b73a6520cc41a1825f0ac2063c2a78191245a01142338b731d3635746dc844f0486064c5624b738a9e15840c8818f245a119c99483310686097c36c80450322063c916802b03de540c1218b731a22369c07695171c42203e135861900a60a5c4078202aa2f06440c7922d043205dc7374b738486113c2f588ab16e62b145bc889d04d6213c93b83c5024e367467a821b083e36c2a81c6d90cae33b4a8b95031a7d545e0c8818d04d6186402982031026228c35a80d508e634d2a83d5172a0e3562a8bc23d0486381aa8ad51504da09a471a55158ac2155c2a7855d1ae209ac911550f8322063406a550d81aa35ca994c3310686097c2b0854f265239646a1950d08ca37c4122844d2a0154366a18e5906620d0c12f8561031e153c0c881d5245a00a42338e490766113c2f580371c9a252c48280872a1e49dc4288d070fd25432a87c4071a0d4ca6a878561031e153c0c89329047e090c69d81d5245a00a42338d4b0766353ca8586ed0802274c4d795118ca210caa3ac191031a03548ee826301ae51d2994d50f06620d0c12f85610a9e4ca4233950b2a03063c0c88949129600a2994c3310686097c9948561031e153c0c883b100522534a808191031e0ec401485cb0ac2153ca8b49578366255aa87c3310686097c9948561031e153c0c88d592a1e00a40ea85cb1c0e08f4a888e97129a5454a8bc46507b55456198834304be15842a79501aa0211944a455018bb2174c2ee818f0322540423e895aaa2710ac112551186620d0c12f81d51c0e356411e85610a9e0ee4233844b1291543e198834304be4ca46ac8e3107663acc02f861f07623a5c01b8191031a3484076840700e21f84367933d2a13080c99b8d88a65315840c7854f0322075c01483b10766119ca848d591d2e3acc01b950f1c0e)) (q (ReplayFast.packedGroup 6 0x4cc0bf8ced1a223c069168cfd2952487444694aa93c34884a89480d9ac6384ca63924300a6013c77e8e3d11563642099c04b02660022378c6f10c5a18a471e46f19dfa18c471a420580aa0fb2099c17f0de233b468681330c16183430786131a4a34b468083052402534410c826319e233f406e823d29524a3c405884f040904ce01b85e7031e18fc1e1888d19ea479c90e93c7262206842578d2919fa0b4c02281328de3179c0c786f10c7e0f0c44691e7243a060c6768cf5006e06849e3931119fa12bc4068d288de3182c306860f1e0222344f081830c82196c69686d50de24abc6984f018c2618440c7819123ce487420d818319da34546808cf50342075c67e8045076600a24f0c1831a490816309860f0c1a182c2f386370daa1bc410289e11a4a34b49d88d3093c300cc9a29277278e111425789e11df23c149d88f0693c317f44f08efd27563c2a4f0c5fd0e1e22547808e410b77196c94c44359d7e3b0c44a8eba840b148c0f1c205137d012e02581e303023912102c3b1076610d20f1c04b03c639540c7818d13c2054c0a882e506060c1c70c85bb23c21d6410280531a0d16ee2ae85230aae146c1d98e670c2613b40c78191031a108401481d51be217a410285bb00ae205c6b9933704014ca60c7854f0aba04b4a0d812a93c3278402551e1884e341a4f0cdcf02da341a025c1e31caa012c2128d06938b063c0c6850b02a5012e0f18e55138a1d64994802b1ca2350c68391e129424dd40258e448eb3179c2f48e49009237c2025c7e3243a479c015952b1cce27843ac8e49009601146d0900f1cc61c3c1688738809700ac6f894cb00951d660158049008e37c46d081e5055e0ae43ac8e6293c348748f3802b095e4f1c72480491be227840f2552ba606224ca89c60f0c7d4efe0fa8258a6eb1f8c90e91e726ea4c2c72453758092011c6f8925b1b4147860c7818d00aa014c0288e4d1c32373ca52850b02b60c247248e6708964782994c9c50056078c72a8d43001206342f085ff0c0217f47248df11cc6341c025841f26ea12bc9e388510fd21f7435c8e4501d601c4029805126514dd672a8d07083e37c49ba880b29954dd64279486a5bb063c0c885db25b9278626b84d51b420ae473149c583c606440c789c5005207540eb8224938b350c2b0854f138925a622589d883c7350c2b0818f0a9e06440f18969005227161d88e4908c2112c68380ef0212239a4b4d3751ca20cc41a181d504b217640eb81e3001217d46a185610aae0ce42a793bf1c921184225869d0dfa1bdc72f82810f3a25a44f086b313894efe0ea8df106620cfc99f842f1b420f7426a8e6305c20ae40c988f4a6eb350c0ea8df1006a0cc41a182590bb2075c0f187d7001217d49df83ff0ca21a7493895131c9a341c02a937501de1f8403853bf8bea194c29185570a9e1bf473585ab0b42283a9bac1d71c32017c30f818f031a1b3c93993bf07da373c276815b05ca4d023ebc18f03224dd232ac6550fad533614080d4889f173435041e3889e39440f18e491a86341ca66952382f23682a66c0ef083a00ac0c680451be2521c42887e900e2060c0b680531c8a4ca66e794cd1c31113e0f18e49005600246a183430662113c0228d0704b237c49948e5f01de1064a4294871c9a214497f87e91b9e54860288070aa1b0ffc21694851c994ca62fa85610a9e1bdc32d885b88c21a72227c1e3001217d422786f70cb649c4025846783d61a72227cda103c639246a18e5f1a0e1064a42844f1c99078e01580090bea350c198855706720cfc02480471be2341c6d08467085e078c077885b1c323ba432986fd0f3a087472282d9073a0acc99484d50d461a3492353299cd60cc42a7878117f6307c3d38c209dd317d437b865290b7014c2278e4d0c3e1034942847128ea35ca227d2ff02be373a0f1cda11a0e0d0c19c8191031a182c31086270c4a397c70c82811c9a014c0af8dcf012213b497e82e52682205442d83ef08ea5432048c18f031a054a004d329001239646a1844f1c92119c0248df1048a341c01581e3100e202c3f893031dd2395422680ef084a024400380709dd30124023842f1a8639646f882451b420cc41a1825f0ac2153c19f8465248e113426a8e6305c20ae45bc44679a0e011c7748da0889f00246a18e592652113c12284671be13ba60bc8e5088cf01146d081711a0d113e2a785610772119c0048d431cb2113c198834304be2e72004c0091dd23482a84c18d16953ba600493292a463a5c6ac802b2a56381c02295091daa107ca9795212a623ba2a90d50f04fa548471855318dba18349f2552f80124ca4a918e9700563564a958e07008a542476a841f1b1216f43f1952da3ce4c2aa84ce972a120ffc20392171d65542674b952b1c0e36d4a9687e30fc2479c36795312a663acca978191031a187c4529508aa6754cc91e80750436087c71892a91cf954ce6da8e971d96112ca11553180a654be10d8e30aa5b03b40bc815f00e23b2c6f0805525fe3acaa95c0ed0342202c981952d1daa54ac7598055080e01c2a96c1a110164c0c076841f0b7a01c49218d8900a63ba4a87827d1c6154ae0d0880b109e4e9ca435523808e3484a85c1711b69541e413829aa9f72e640918ac4992b01cc06e809080130cc41a1825f001233b45c0c2430ac2153c232844d01ea) (q (ReplayFast.packedGroup 6 0x7d46d8812117f93b1e5e98055081a00b40c8818d290a01c48c98ed90fc616dc3f78c951b0a51d406a827d1c592f4e02a840d005a063c0c8818d08963a4c9168e03047a01c48c987e50b6e209c942847108fa4e6c6c2485b8266216c5e98d1d252e06440c783b303ae00a40238db102be3774a5281791d8d4a5e025813317a6347442d8e930322063c1d981d7005200ac6aa92451c0601146d8821902ee39e2922c419290d2f4e42d800906860cc42fa8bd30cb61bdc10d82590d3a4d649384bd390b608745e95229884610647474bd3a42e19449229217085a2f4c6a9cd470306354a5e9d245242e10b42b0854f2452118442d8bd300960d0c198844b252e3b3c371821b04b237fc11e8b9aa52f112c0258c9d0dc6060c74052458ac2153c91484610012012c6768d251a221b8c2258c9d1a1a0cc419c86fd1a620e741c98c4897a739bc0c18e8e979336bc0c18da4856733d4198833f043a343416c94bd0566201c5bd88270dfa0a6c1c98d3090b749149d39245076615840c7854f03222f2442d922d08c2532a42dc009248a2f2437b865b0bea15841a183310a9e0964a50885a97934a5c6808ced248a012c1a1818f06620ce40c882811a4a09ac3718bc9245a10ac12c8cfd047a2dc25e4cced0ac2153c2308d1108962f243288bd2a52f012c07d9245001217d41d985610686063c198854f0322508c69f80532a3a4a5c230937500e21f8436793172a5a357294bd51d284634fc029804b01f6063c0c8922d2a664d3c6ae8071252e4c5aa8ed423248a10642118d4b1aa64cfc97f951ca84749149d39422aa674914a508008aa631064710552f88323a6aa65c0090bea0d0c0c78331032254b2a11c04b01f6491400485f5076615841a1818f0662153c0c894cb08c2508ca96c65b0dee1a7412c81d52415508e01683b3031e0644a9281d500520114a96805300e21f8c3f091e70d9e4c5c74d8db90896508c1fc8eceaa5b54940c8818f0766075401480452a5736740af81791b964bfc7145525805a54947108ded290f06848f19486aa4b00b402980710fc61f8490e86cf262e382c0d08e9aa99748a492254a18dee4d62922c1330096063c0c88d551a3a38b49228e93245a0892922c05301da00b4225841900e21f8c3f091e70d9e49dc2db88a5040649146c2549b831e0114167812aa837540c6ee53ab9a7e38d471280dd1ae14e06140950ea6eb00b40198d4aa3f747ec34d53638c2e4a129a7c031005a34ea957c6cf114a3612941c05525064da2921c6210d913c0648e81b312791fc668a84051a2104ce0048f010cb604cc1ff804b0686063c198833f0aba064478583b10bfe48b412c924319da33f411e80352952102c21080f5100e345468c87f10c564fbc9b18cf10206142464a88df088a177c1eb86a10e521c6a921c42502653c06099818f03223c049168f0b884a105c6884f018266012c0c8818d084a33b46928cfd0dba08f4a5480f5100e209ca8d829719e2098c08480ca98d7035407f49459d9e4ed4747480d8d9e22c2233c445269d04ce0258f01026603ec2338d530de625149ba8d3b0bd200c49579303112618f4305860f1e162032233c637031e06440c68c6b245a119c30ac4331695119e2b0854f0322063c635922d08c2002430081d50c2a0ecc01492430cb6119a922c2632a1d490e2b0854f0322063c635922d08c2012c30a81330c6e1bcc9218e8f0872112c636524380963c0463586f32489360e0af89c51ba931ae0258f0101f604cc63592432702360c37993aaa703012c78080fb18d6490c0998dff0de64e04705860d27ca37dc2149508a703012c37981331bfe3c0407d8c6b24861854a0d87e323ce4c2c6fb8429150a4fbc0814c6b805a06440c6861100aa4a14a639485293518560258f01026606440c686d501f64e040168c6b0c2a490c308805524364a14237949b88e2382c6b6947501aa09f46f652438c6e15842ab854f0aba4fa4a63924300a6013c0288eb71c4a35fc6ec907f060608a2a2ace8b243637da30ac02d01f618dc2b0818f0a9e06440c6922d08c210cca2a8e8b0c224a14a4284711d3635ec30a9524a8ab07540c7819108964f944d78af70c2200a40f7804517fa04846d54c6b9e02012c09993810c6e15840c7854f0aba06441d994551b0637fc0ea922d00523a3c2308439008a112c2718daf15ee048c6354d83a98e490c029804f1d9e38a44558d82a8ab012c0998f01270203ec36a818d27565154a4d8e0b0c1a4f946fb84291695526e0258f0102664e04a2a86d5248b03ec9d583b3031e06440ea922d00520114a508e9b1b4e491444691e702be2714a4d54a1a94254b444654a1a76a4dc4305860f1e163bf2a2ac6d501f65154a0d549b831e06446e3922d26163752a0dc02d0b7a01c40298051138a372c4558d6aa75708f4a5494c7100e013c0288827052e098c4e2950f1ad54e0607d86d51aa625149ba8d3b00624abc98188930daa1902957c07100a24aba9bac9450766063c0c881d50052011469b815f255f271469c4945831e06446a792af0c2201549168d4b006625149b852af9a76353c90dc0552935037603980dd23c311d49c04f019e0234440998d1919da012c37985e72616479c44686390c16183c3088d2d1a2a3c2e28491f69e0333b4025818f03223c02782c509243504ce025818f0322) (ReplayFast.packedGroup 6 0x2b468383430672340413f826912d7256c0c680ff146a06b4523495b92b6350c0758d0692b703dc0788cec92a3236c0d688dc90b700f42f9885b0341253e2e485cb005123a61c9899691bf12d44ff485ba3c649da414c40b082e3a2a3f7ce8b08de3a6a3f3c1b3134512e6092927c891f15842ab854f0aba353c11e93e8856736141348e2c84c3196c9a941df88e235b2099c4011d25024e1a1833927010216238826912d5012e48981ad126900de1c88927035a23f2003c093056600dc025813310b60214004826108f2001c047844b1a9e2bdc247408f9d16015423784711d3635ec32d86f70c421b3413e95271c41001e01b80930566098423e8479009603ec222813310b6021400485610686063c19885570672153c2ae8191031a0ec491682592716123c25c93e91d6e08f45618473104a20a46bf87ef243a4c0c06a81df00e20a0400381d7011e00a409080471b5512e62b085570a9e15740c8818d00aa11bc2388e0b244608f406a807104c61f9a247cb8f1a9d0ace0c78191269e48b49ba42618126216c1308d4f081a012c07d8037088a002409980850bea0cc42a792850c16185c30f861b1aba34fc6b1865b0dee54a40eb93b10d32040c474813484c3024c01b8445009604cc42d80850012112c1308e8b081a295c025813310b6021401b844b04c20acc0498e8b081a002424786f711bd123e198834304b207540c7819113d6482a159c445001217d40258343031e0cc40c886d50dc61bd42478e9b1d4e196c310938b0d921a6412c87bb03aa27a490542618126012c099885b010a00241a1818f0662064491682590322063c91685610aae153c2ae826127d208f45d142618322063c916840d174608f45e94093806e1114025813310b602140048343031e0cc40c88ced1a2a112c68883b1245a096467e938b047a3494237894d0052011c1598cf4806f0024025813310b602142b0818f0a9e06440498ced097233f491684611a2200dc9c586210dee07542fa818f032209844a789d32415253e32d86c90d320cfc2ae86f5090e34c43bc93b10f761c6c4e785de84c34e2c0c8818f03aa272490540379a2a100401b80f50322063469286e308de185c06e8bfd19e2218c43080d523ce2284131826124ed12e6198834303ba09640498ced009608f4004813310b602142fa8561031e0acc67a84b90dee18849c59271008e194c929812c897334540c781911a4a11bc5cb894d129e4f0493842b386620d0c0ee825919da012c11e803501ea216c68a8133010a002419c8191031a046425c8d250dc611bc52d82b3299a040a25cc3310686077412c8ced009608f4004813310b602142fa8561031e064432d86f70c424e2c34d92710762194c929842f07963464014895b12a21bd425c8d310ef234a2093c5f51731024e004804b0266216c04285f50ac2063c2ab854f0aba064407d812707fe103420c92cf1a9e3a2c99f922d1b564fa411e809315863adc5ccc6f724c12b0e0c8818d0dc6546c14b93371afd024e01688250fde4874049812103bd049e02580fb0266216c04281271586353a5c7c46f1ab92b0e02a804b031e06445618d3b245a4dd46a580710fc61f948f3886524ee2ff42db8d5d250a2bde23895291a692b0e02a80090bea012c1a1833103ba00c412c80710fc61f843f291e724e62194a458d4b17fa357437b938b252e34fc9ef861f28ea34d2093c04b0266216c04280090ac20d0c198854f005a32540ee924504b2049c2308e8b14af4e2c46fd4851d35049e57b804b192a0cc41a181dd04b203ec42d88df158a2964a808b8b0206011c1e78b9929f6049c6d548df87620cc41a181dd04b2012c07d818f0322295c014810911bd295e198834303ba096402580fb10b6011c1e583d514ae2b0c5c78103024e048c6d54127805a06440c68055290a464c03885b70fc648740ef80d528ea049c6ce8db9041241fa64ac04b0266216c04280090ac20d0c19885570a9e157464a825927d22f4e02a802d01f617d4a4280711c161f8437b938b24e649c494b8bd2992b2bdc016804b01f60024099885b010a15840c7854f032248b423093a70436389402980710fc61f843f786cf192a4c5c9cd53a780aa15842a78191031e48b42308af7005a012c07d813310b602140048071290a1f8c3f78c952737086c0ea818f03223b1c9c581eb13b200a2763c5610686155c19c854f0aba06440c682812a2d2ff6371846f092d2f4e02a939a95ef2bdc3f092730d9e1f8c025823d047200b407d80090266216c04285f517a62ff4a428ec71c161bdc9c59271252e4e6e6f693df0c3e51d46b65297876218840c7819103ae00a41e586529d8f52148f38239005a15840c785570a9e15740c8922d08c24e2c74d92770b6e4a14238922328ea086c71a4bfd847a08e42b0818f0a9e06446fd922d08c24e2c75b9317043638925e9c04b0266216c5e9808495ef012c11e813310b6021457b8bd380aa014c712821b1bf52bde02589ad805a4eb23eccdd902be36aa08ece0b043e3a02042c561031e153c0c88d551a3a3abc01680fb081a0eac02a8bd317fa08f470181d5245a11842198e9315ee26b44d78085005201146d8811d0fc601c208ed1e70fb204741df4bfd9aaa347475780fb17a610342b0818f0a9e06447638e0303aa48b4230843315ee2e2c4d78029008a))))) (q (q (q (ReplayFast.packedGroup 6 0xfc05442658be600f40cad29324dd04fe72c8085001235642b08343031e0cc42a7819104b604fc690826500ca16fc054802908be075c718819500a602147038031001235641a1833104b607fc06b818d169601c421593031daa224ca1245bf80123564690803f2a15099604280091ab20d0c198825b1a4204fc0c78191031a3acc2068b4b04ca38c40eb80630052010c01f84331b6a05dc10e8e7c84cb00246ac8343010a0cc412d81ff1a4210340c68b4b1c0e00c406b85610a9e064402f861f28ea01c400687e1260602a436792731126117c5cb94251da907fe2b0854f0322029c050804308bd04fe2a78191002a53dc0544085801235640c7819103aa010409f8e3104ca07fc91680291d2e0ecc759805f0c3e0214690803328e902160048d59032201040c781ff1cb2075401483b31d6604fc71883430672362413f808483ff16fc6f081ff1cb116fe0b28d2083ff07fc7598265027e38c403093011b1107fe0268265027e38c403280691a4236246f080e50b7e3a5c0198e5904d211a40388ed50fc21b3c0ff82e7043e39f22dfc06900ca34840268d8901ca3784132813f1c6200246ac80410b7e3b540b58e7d1cb209a445886f3102620544139303052e01c411c802f25ca0b3c6da45bf9bc23624718834306720cfc215821f1cb209fc73e830b04d20b9c5da42659a4206562128419084616fc76a8e971d96378499f8264827f348409f818f0322103420c8eb31d2e01ac916413f827e019c69081951bc109960af8db4832b08640ca413f801235640c88041031e48b40ea8029076606345a5821b08650026041813f1b121fcc5cc8b8f1a4204fc6c48083177a3b540048061043e09925decd2101de00b402980710fc249cc36787e323ce2e3c09f8d89031e0644309930b27863a5c916806500c23acca018de0971f348401680ef027e339c0c28e07171e3b5421285e9177a38c4029949d00e2531ca5b4bbd827e3624041806300112e3e09f8d8901062e3c5ccce3100c6001a5c7ce07171e3a5c5cc87f39a42020c3f94b999a42014c01680ef027e36240c680710fc21b3c9398b4b172f0634215842f1d663b2c30f934128860fb410182e51bc213b41319398971f348401692451cb11c2620b93e4827f348406f80ad0ac2153c041846506860cc409f800704be040c03587091d6504fe041813f0fe715842a78465081a109420c8eb31daa3a5c2fc9467001a002209fc07301be013c718813f1bc200b42de87e1016e09a472c413f9c6200b402785bf0b7a1f8c3f091e724e64f7c75987f30d9e4f0c172813e8fe716dc309861d1daa3bc49d1842b27ce3a5a2dfc40d084a108c7598ed525fe3b2a09fc7e124e6063c0c693df1d6601a40a840bb84e6186423980ba816f074c3f986cf040607fc05b85bf027e002a5c0c4250c2652225a1caf715db2bb40db8ab695ef07040d68b4294d309a4534470988e21c22561c0652a1d2a7600680d495174fc493b4a5b8bc618f252bc06301a9293e52881ad148529262b983570ee928e62378e4c946b11bc9e649e7831a272608480d0933739542098e4c9257196423984711d6d2206495899b037a279a429c4731ab91c2651f8a5b011a2a2a044c089148919662b085570a9e1574911846f1afd11360c79324871f2dbc14b42ed881a5212132cde1032b05ac73e40ff9a0e0cc41a180ff04be33b45c08d2081ff341c13280ff0dc6349207fc65b032a188413286d50bea001c07f8cf100c233e40318d0100ca34544ad801b003a0d0c198854f05da087c12c869b0ca60ffc4448d2d06b34ec409a42ed8cb618842fa80631a0e4d2c11082b70472018467c80651a2a018c6808d0d1102204c41382e7067e0ce4185818d04c6030c14a8a390362292215bc01d0036196c2ef800d0662153c19f855d0d3607e4a79878127621c6a132c195000e03fc67880651a2a018c680861f00c233e46768d0712b601342ab8339067e157415b823d19fa087c686830b05ce0bb437b82651a3214742788c3485db3404683834306723494140826b25122ef41c986fd1a610ade0ca800701fe33c40308cf900c634040328d151a0e256c02685570aba099c69286210dee196c1328d190a3a13c454e80c3269509960ca812707fe0992133c26b273a4c5a132c195000e03fc678806119f2018c68080651a2a33b4683895b0ac2153c444943f1a5a349431186f70cb62114688846108962a3c120c0c30d99065600380ff19e2019468a80631a02187c0e983ab00c233e46708ced1a0e256c026801b003a061468e89c904ce09ac1328d250de6102c44493e51a5a3444314844d0cd2196c2ff88970bbe34a438485e528c22234445888f243a22143679273295222049a092a107da33f468682e505da11ac276949b0cb2214c67a883f1a6209040ca82b7071e1dbc1ac444d9a0e33b44ad856106860cc42a7825f1a421194121844d2a09272667880631a0e34741138cf100c6340402680651a2a187c1018813104e28d46908811243a52a467e860100c233e400689c9047207e41679264939333c40318d01009a019468a861f0406204c41386f3052d03fe00389c91a2a01a467c8d0700d634041348339015a0d0c13f80fe946b090c37382969393001c4e4806719f202b44ad818d020611c44f4c19b149d03fe056895b031a03fc0cd8a469393) (ReplayFast.packedGroup 6 0x1c402a8053009e01446bf8e251bb253441818d3f82fa39ca30ad21d050e03ec00485610aae153c2ae81910bfe116c94683df015210dc26a823904aa21fc9f48e0f00aa18442f2807127525182143c18d0c29032e004865b001a010c02082871a7e111404d80cb23ce291c7458df701f63556379921a850f0104021800d0ac2155c2a7855d04720264065921d10fe4fa46fb80f7050d032e06587e32759032e0c8818d00aa014c0278e251afe09f40654d3f808200fc021818d014e035c69f87e300e2015402980511b5638946ec81772a0639ca69fc009243a34fc6d394551bee1b542f481e50d3a0ae42fe8e9e9a7f48748f385e7278e0a1c6d58dfb0eb304940f2428780aa01c49818893050d134e00481911c9a015430884d3192a01c43f1930323ce48744498ce719da02a4021803f0eb239246d0863d278e403c36a84af1cc64c545de4ced888a116c92f8e4899cf002411c825510fe37c264ac19119d9134e02a80090322035c269802b0066028c22d8e4889a7035c004819109a6028c050844508b608e412a8e4924be37c442887dd10fd134e06b8611008601043ac8e491be2134c053823910fe200c4059273109e4a7c23f927689a7010c72487590c22111493b884709a649cc9b88489253d000e05b80090006035c07d8e4d1cbe01546738e5f0322028c050845b147210cc3488c9499cf1d649e8480d801a4772259c87f24ea4a7a001c0b7031e063425981d7101a000c6738eb70c1a1b7469f93b50bce223444991e726064f1c03884af009a01446ec8151060639cc0bb93331b5534fe004818f03223a2c1d8804300523484026948899cf00240c880550c224a1403887e326064874449846f19ce0a1c74d8d3f08b621fc6a5c23901510a1e308828699cf18440218e9b050f179ca30400383ae00240c78191000200ac0018033006200bc69f86dd1a42478469d806300520ec4a2a8da704aa0a1c6738e9e9a4315842ab854f0aba06449f48d211d1534fe0c88e9b1a42382a69dc1911af634846b6480d896602dc00481911c9a397c30889e7101a33b60158d3a93cf39340eb806313ce063c0c8802b006600a41d88e48896702dc004819119da014c30984b31c9a397c4608d73114628e49428d3b806600c47248df11a43116c674c2550151228e029800d005651d2259cced00a602dc0418185096633a4451800d005601040388e0b04de3b1a451c4b31d6e00240c8818d0de6486c705825501521fbe5a5845b086512ce30980530012064413586dd262e12cc1338813102a16e42f3823911464c0c35a8071005602a422d87ee99db02dc0048e191c4a38d402a86dd243637b430082550082089c0fc82d11c72339e2f293d093cf28e4942448f800e0d0c19c80630502279a06ecdcf110e399a05bc007016e018c1128007016e018403182272936499a05bc0b701ba3abc2478d7e926b16f40ef81348b7b155c19c833f0aba1c6c3bc879a891f353c21285bd2606224ca558e4c81bb037405b8007009a256c24784130c22339c0338935005a01c494287e1260649cc44984710cb201340338d6b110e36446b986110012180400e865b253234eca3049358c22104c69a93dd1269339e2098ce7005a350c69a93011a7d339e003806d0c22104c026895b031a01c43f086cf24e60fb42768ce71ae246dc9a04ce7882618444ad947c948f179c93b448f9b0a256c08193ec83bf196c3c986f90d9506861ac869881bb02dc003804d12b60d0c19c934f148e01c43f1921d03420374105827e83433abc726848f10fe37ea06ec007044a084c4ad804d269e02dc52380710fc249cc06e8611250a06844cd921b101a531c36e8d5c8343002432d86cd0daa486c0ef40dd800e0894109806712b601349a78009016e291c03887e124e61f8c90e801b1caa380c6aa8d851bba06848c980dd110e3a4c2f88ed91dc229b6a068edc948f10342128eae933735b49c48e0a901b266c7268d731caa397c306847588ea4a1205bc00700d602dc11242b39c5a38d49da8e20816f001c0358227067201941a1827f00d2256c0818ced016e10946ee949b19cd02de032806900d601344068d551bba361471682b3016d2036035806900ca06346909515148e299c53583f314da203409d8d6a901b24d423987e1101a38d2690c01b0012196c300801d0c56177c032806900d601343798d211ae235ac69a8613005a01c43f093030d9e224c983863d1b2234ee2f2870f1b1d3486034806b126a1f84367939f02ca372a49ac5bd126933b619c800700ca0d0c035827f00d2006c0048e191ae639546a18dcf0c2600b421294790b7a397c3f187e12606196c31591e70d9e224c98593071c92399c44b8e630bca18f436a86ef0d961e4c7354ce782be36c2670d3ab1c3122be457872693d3039c23989e8889b011c2264c958db631c249ac1651a711f9e31693548393480c68041bd83921f9c0d881bd12251f9e3f388fc8393063449388ef039224d25e9c27308ea4fe4597413382663aba4a7c18f0322253a5dec3310a9e1a7c34e85fd0f012ed60c781910bae17640144b998c521b3205bc02d0b7a01cc05b87e08da31b449374b9786860cc40c880a3014e010412d413f880e4a7a042c0d72509002609f8085001235641a1833104b6041c0ff4b8f831e06440eb806b00511fce21593fa8b7f)) (q (ReplayFast.packedGroup 6 0x368400180b7043a05dc72240b7813e02dc726800d000e010c72480411be217cc01f8da10056000c004818d1c32014c0658e5f28f235cc8ee80d700e21f8c5a591e7085a531472840cb8c4a00340038013002a17d432d86f70fdd02de0068007007e027c6d08013002a002400185f500aa05dc722821d1162386472f8093118235ca04fc00d000e00fc0158003016e0fe404f8287126a0874a2588b702ee0034003803f005636e40658d690c2e11d245bce811aee185c45b4a6d8fc61f8490e9273253e16dc30b926f1c1528de2188b4a926b0fe40068007007e06440c6893501a925162379362926b08240c7818d02a2498a04fc00307f2189c0068007002a00242fa865b0dee027c94c43f987f202dc00680070026005400480030bea22c40068007008638847128407005638d404986171ae222de071847487f302dc00680070026005400480030bea0a1c1fc88b18cb61bdc31087ef8bbe027e3f7809e914b187c90247ef8cb6004c00a83598662153c36483590b790fe60fd802b001a024c1fc8d7f287e362a1fcc05301c601c43f086cf24e64c5c9ef8eb6850f00340038043030b10642068e8a816f00340038003030a0fe40298625008200fc021802b001a002491480b7050e366407d807104ca1f8c3f0823923ce1b3ca459317088a4e2c6dc4287808648a40298041005600249d687e30fc2479c367931701f60a1ca6292771bfe3b3c222826504724e2a143c041001216dc2f982031c16098c143441b8bea0cc42ab8339067e1c3c44a879d0e721d4c18e82d8850f004c00a85f50662153c32d86f70bbe1b2c49a809f8d32027c34d40b7816e369a0c2c003030a0a1c20d821d02f21fba451c6fd26291fbe0bb8e768eb317cca2e4643824a048c51b441b800600340038185007e0a1c6d78183043a3692143c00d07f10616001800d000e00fca9540b782f2360c7474003801202dc00183ff251a3c2c00180b700120ffc94684191d25000e05b80031caa06147498033050e38b43218eaf083603dc30f805300e2228c95787e08837000c1438e2d00a602dc72a81851d2600cc00480fb083601c470187e30c0209540fc91e7044e0b3c1688db1201e3b72321c003050e38b402980b71caa0614749803300120644321800d00ca03ec20d8d8500e2380c3f187e104aa479c36780a9267a11149fa46438766000c05b818f0322190c70186f183aa01040144643816e0a1c0018e2d1caa014c0c28e9300661bc403887e3243a479c2f9841b278e079401f81251b610a1e00180b71caa063414383b3171e01ac01f8db10de205dc3218e7900a2506a378c0d701c647746c24643800602dc72a81851d260a1c1d98b8f0082380c2f9803f1b6200cc004807104ca1f8c11c91e7243a49dc9e3900f03ca11142578edd055e029c2fe87390d4617543bc869d00d61c1430ac8ab020d0a1e0c282868837061474985f30066064407d807104ca1f8c11c91e7152a02a20c2c009031e06441d885ff0086116c94683df01524ad411c825501ae380c01881851c5a075c5c780291d5e0134031806700e236146ee87e30fc24874939926f2712221c2f88ed91dc21bc453641858062035c02980710fc61f8490e86cf24de16dc2f888a504063b746c2826309aa2b0c21b40cb9b42038c6b44003800602dc0658615001a010c01f8041030a190c3f786f3116222ac5c085e70eb24ed49b88e0b1b72183c0bb8efd1d020c1496682630836212c42888270fba0a640f2838d2431106e9da900f08363be478289448eb300340c6888d1126479c90e9303278e01c402887591b2a540c4e28bc88eb31d6445b4b81831a37dc6d385e91d36183431e888d243a496c0af951e91631bcc00680430c86010401f83b300122e046fb8da71af617a402780710fc64c0c90e889303ca18f415c860f0c1a3a7c75188b11d352e06379800d0c86010401f83b30012339492f8445020e029c11c8ce70fc64c0c90e889310fe4ed49b88d990c1e403c5c04ce780e2013c0b88d6899cb063442891e70fd222340389371009e01443078d6b1b220c2497e4b819c16384c70788b18cb61c3c2fe92988fdf185405b803f02e23682321c18d01ae03ec159c0e5256235ca0c2c615001a061406b80fb04df03949064185816e185401f800d0196000c0c2807100a601446ce8dcb138a05e47144185816e1854020803f0086004c065800301064c0c449864304de014c0c2426fa606224c3f191e70766002470c8e2105663674379865b0c56403c9b88e390c1e17f471e870f0bbd06162f487e3243a079443f834d2606224c3f086cf030a50945c0938319ca1b6c115826f28e1190e6fb8df11bda179c37986130c7918560658003076602dc004818f03222e3c30a844508b6190c3f78ce700e21f8c3f091e70d9e33b492f8df71c420754458802900ca34ea673c18f03220134029802903aa37b23f7c00307662e3c0ee82248c8700240c880d701f6028467391e319d9185600183b3171e02dc004819109a702a412a82248197000c1d980b7001206440158033006200bc64a8b8f01f61bcc065845b015208e412a8ded0c864a3c69d82631585032e6fb8da70c0209540fc82cf044d000e05b8009031a000c32d84d3019600ac0198031005e1fbc0c880a904aa37dc6cc85ff251a0f7c26b84368197032c07d86150fc6) (q (ReplayFast.packedGroup 6 0x3adc49582852859047604f8085000e256c048804d003a002400185f506860ce45c7806900ca519c13f810326ea01c43f1821f023a34e40b58d46823b0cfc19c830b031a04747108dcb1ae20ea4225807311ca29341388a76823b06840b58dd5023a35aa0d0ce6f1aee04762258a68812349c42228007003a256c042809f0012000c1a18339023a02445c7806504fe040c53394a12a290246003804d12b6023c04280030012353c093802d00e21f843f286cf10ca024208ed271088a001c026895b011e02140018009085610bc6a78eab005a01c43f087e50d9e219404886f70c42037403180611c4a376408e8ec327624d0c75f411d8dea52e2048c04d1d6e1b8c98b84971c4a018c495408f8006023c016802f01224dd49a78d37267e087c6a940918012000c0478031006602446fb928d085e05fc6ff40b78d921a640d085de81230024001809f011e00cc0c88255043e02a422d817d1cdd023e047809100aa0f84042809f000602dc10d811d01f601c43f09273133624ac02a80710fc6479c0048191250a29b430b82390152111422d948b1d35047602a8191031a018c96e92b101aa035c03887e124e606f494283e90c2e13b408e41bd80aa035c03887e124e606440c781d700520ec496e83e1031a11bc5a58431023a14d40969518823b063c0c6811d1dfa221c6f2820902b5047631382090ead02de1a18339031a0a0405b811d0126034403080d7250a11bc0b28de4823b02dc1f080fb12564a12047c091010a002400185f50cb61bdc310811d0d321a6c222845b047209540de800908b6188437b865b0d9a098c13780fb0416023a137c00908b603ec02a807104ca1f8471086cf028106f602a8df701f601c43f187e123ce1b3c93b85b7250a11c43668d6d04c609f40a08dec823b000c31080090dee196c0488055013e0a1c06b80710fc61f843f291e7243a1b3c41383590d9a098c0a0811d0012027c0488107050d023e02a80710fc648741f0800924de09942db808f250904761318009013e0a1c06b8085000609f4a6b811d0472095414a8ded072e49bc72085f10ef238e208ec5f50cb6188408e826f031e0ce40c880a9088a116c710948b1bda07540fc8029234a06f21acd20700110a1e0c880a30d2e0282137c01d2545047631086f70cb6176c2ee83588123002400185f5000e007400d80910cb61bdc31085df06b204720d0c65b0662153c2de87930269047600380090006024406e806100c617d4310865b0dee01544ad80710fca209c3f092730d9e02141a183310d3608e412c86cd0d92098c14a81411b96221c71e87931c82087c1c98e1c81bb188432d86f706860ce493586210dee196c9348006812301544ad80710fc21b3c00380850006123c048806701ba16dc30b8d5d1bca464c0b5811c81bb15842ab854f0aba4a142378471244502de30b861f1c6902461f08ce12a2a0502042c287013e02dc726840d000611d42178e490066021431180dd0fad0216292800308ea10bc7248033016e3934206834306720634048826f034235cc0318e190c3e1fbc72f82811472021406847ef8036007400485f50662153c32d86f72762177c09a870f0d321a6c7318445047209542f78df1056749dc8f1926e8343006c00e8033001202dc726840d00aa000c2fa83310a9e03942388071250a1f8c2db861723ce49dc72f84450cb61bdc0d0426f800611d40488525085e39240198009013e02dc726840d00aa0d0c19c92dd176a09bc03887e10d9e49cc66b8e19056635cc9c484711cbe0fa437b86cd09da0f043ab42b3816e3934206826f1156397c30b89e684df063406b82b28123000c23a842f1c9200cc05b8e4d081a399c30d80dd0122397c51c928501ae09ba048c0b71c9a0154004840d08ea000c2178e49006603740488e670c36149432d86f70fde4a1423886cd04fa35ca3f7c18d01ae03946b9827d25a90246733861b031e063470c88891b9e024427683ed02a2217417288172681037673380dd01ca35cc03180611c3222246e740dd9cce186c02a8071250a1f8423892731ae6018406e4525800611d42178e490066002405b8e4d081a01542fa856106860cc42a7800712b6350c230801d003601c4a86844b0fc61f8472f91e70d9e196c310938b24ee177c12c85ef043e086c7318e451c321c3c9548e6688eb002405b8e4d081a015400185f50662155c2a78e5108620ec423a800712b6350c00d802d290a01c49418e5f0fca399c32d86f70c4221942ef93b11cd604d42d585a10d3211141e3849508e21b343648d730e8a030c29244758762002404f80b71c9a103402a80030bea064464a845b01524ad411c825501ae37c403892830fc61f84733921d24e6188c93785b70be2510c94283ed1cc6373c51c84ed0e1e397c91c865b25320882143c0b71c9a1034a8440b7850e0ffc05b80651ae60ecc04f8b8f1c32014c0018009024e397c23a895b1a8601cc05d4475a6de10647244287816e01946b983b3013e2e3c70c8053000600241438e51085a049c72f94771a863254a3c4287816e01a423a40b78766027c5c780030012063c0c8800700524dbc7248419016e0a1a23ac16d1b9d0fe62228d4a850f07541108e512652548a05bce1906720cfc91e92ff085a399c1888dcf05e2262204fc00d000e010c04f8e4908320034003803f013e) (ReplayFast.packedGroup 6 0x2e3c015803f008233d467e809f1a5217f404980a7111a4ed431e8d250c1e196c94c870f1a59029e8f3921d24be03742228239014d024e0048003010a0ffc01b84291a2210b468e85e7076602445c7802b01fe00fc67a804119fa027c69485fd00d6075c68386f3031e51bc04d80931a4a18349da93e1111a12bc90e81e5055e1a8c39c87790baa1c145de4093800600dc042809100d61852048c4291a2210b468e8d070de60ffc680861308d24dc4678888b00ca1b3c048862b158647dc131850b0406016c67c409180ca024a042c0370006021468e947f0006002401b80851a3a4bfc67c8d0707660d0c19c833f19e2049c692828508e609b490b92f300d634b418880911a010216a84800301fe00249468f0a806f000c004818d010a00dc07f928d0fe22d2a01bc0370006347208ec05f114902de01e82b2813f403c15c944c810b0214001803701fe00240c884330086116c2694085806e000c07f8d1d1a2a18440eb83ff0012063c0c88433076217fc021845b00520f7c054804d00c6135c11c825519e233d467e8471007212ca01bc0850ca2000c042842f1a22345468383ff001217d405b8d01013e196c3108037043e33f401e80b91006211c06e8467291502e630f805f0d9e4a9410140378c42002432d8003085e344468380ff07fe17d40c78331067206440c68d0d023a02e40ea825500820adc014839b006d047607f85f50442075412a804103f21a6ca798779023902de0018085085e344468a8d0701fe0ffc00485f50322075c313821b043a343405b80b90e1e068469286e308de27ac2ef81bd0e66106c34086830b7d06f629a84d9247633d40b08cf883431c3c32d9299023a12ec29a8894823b3434683833106720e7469886f50726269205ccd0d19fa00f42f9818f06620cfc16d8d290d72202c42793c7201e12bc05c8cf4816f08741d580031a5a186c001842f1a22002410d8cfd007a17cc31381d707fe17d468680b7023a1de40d088510fba03743ac823919ea136445141a1807a17cca4593c7088a12bc989411d9a1a341c1988339073a34c437a839318bd02de6868d2d19fa0744198833f0aba0b6c694871b0e160ad435c8983100619542ef4085801217d4042947b010a00242fa92610006341c0018009016e03fa06ec03d0be649ba05bd28d013d021600486f70dfa000c0428007251a02dc049809f1c9a397c70c8e491ae6017c20088c0816f341c19883391a2a34c46928d1108de100410e8d0d073a0e4c621408580121bdc00183430672021494680b700c6341c68a8d251a2233c4142892b080209b45e540b79a0e027e68a8d251a223404200943e811f1a44051408581fe000e0048343031e0ce40c88003013e021404783ff016e06840eb8627037a03740c283b1251a00a44ad8063050a040c08e826d0cb22a5a0dec3ff1dd106860048003011e0ffc093808f016e4b3c0de808501ba09ac0d041bd881a38920d0c009011e02dc1a1833905020ffc0018185251a4cfc003895b023a040c030840d0fb104760c680d1125629aa06ec40d1d6d02de042809f000600241a1833907662e3c05b800700ca09fc0d0951506720d0c13f896a816f023c1ff8009251a0ecc04f8b8f010a0d0c0c78339032202dc03293ef2a6254bc014828104d625ba05bc0090766027c5c7800306860ce413f81a1011e0ffc001948f0766027c5c780852a2a0ce41a1827f011e0ffc004928d067e54c4914952f25e60c4420c8d7b1baa3a8c239809185e22eda047c0b7011e000c048821d1a7d0246042808f016e03ec048809f0012000c2fa833106720644712805301ba07540ee82551a42087c05480331ce6111403887e30fc2479c36783bf24ee4c5c95484af0bde3adc75f8ebb086a196c37b86210e1e225437a83930bbe0e744d240dd816e023c7128053010a03ec048809f001237ec08e8e8b01ba4a3208ec03100e21f8c8f3819104ca0fe4a4540dd800610bc0bf8eaa816f0244042809f000600240c683b3171e4dbc0de80b723ba035c13780dd169610b40bf8e8e81bb0ecc5c78191031e00a40ea80dd0aae153c0c6803300e21f8c3f087e523ce1b3c4139317023a4fbca3a8ac3085a16dc13185ad24ee11140548239052a0a5c1c6847d1101037606e8e2084df014c0288dcb25fe05fc71440b78766027c5c780b700a6013c6b840b786720ecc04f8b8f068609fc0428191031e06f401481d5176a0244001800926de18949a580b681bb06446f680dd07f209920dec091000600249b783b3013e2e3c042834306720644026806900ca03ec13f81a12a2a02dc12a821f01521114137803300e21f8c3f091e70d9e22841df9277037a12bc2db88a3040639046b88e350b721bd423986b484df37540b58e6e837b00cc93b85b70bde080c71c41a18c4a4d9205bc0fb016e04760c88e0b1d3600c4132807104721f8c05491e7291902de0c886e3016e08e4054844501ba4c5c409881510ca4c0c24b807108e600cc6bd40dd9bda38840188b73291502de1338ded04ca3882048c085013e002400185f506860ce4003895b003a024405b8b8f00ca519c08e827f02064a6c9c595152a4a29ac4298d34816f0214047800712b60244026801b003a002400185f51a9e00b403887e10d9e03740318e25262e3adc32d86f70c4202da06ec95b06860ce46bf810301ba)))) (q (q (ReplayFast.packedGroup 6 0x44f26b9c111055935c600c812a9adb17dc39a4d6b86f20e726b4c0210026028a6b1c041007e0b626aecc3b19aa35663a08cc49aa70de41ac4d4f8ca208a26a5c6ef1f09351e006812c9a87011c16c4063850a0a0403192b09a7f008c00a80a09a770d8c398857d0f0934e61ff855c9a6f0fc421b4d358bf617dc16f4d2d8baa17343ab4d298bfa1a6a692c1d903ae0a023c8c7410f2134863b493469a33173434d414b8296051401448958ece225268ac03f00820b7a3f3c7e718b134362bd922a8e9f0d6c9c7407d80fa518a0a7c389029e1d3a683c4a109d2139429a928c9a0312a42b14cfd8b8a1cca67cc5890e820fe4294849f027a525a67ac2d90c0a0b723c7c2a10f1d2306460834899e301840a84ced8c4e4802673c4490ab909d61b986ab04e933961bd81a899c30dec8d14cd78c5e1d4a65dc59d23752f6e3108bda8c8b19143804caf8ba2175c3644ca98c5a1b2a047c08f04b132560d380610351310e32385de97b7188c3cf4bd9867a0962470d2c311c12f263118752977b12b42b14bb78d6632a25dac6ad195d0b161628348971f12b4a7e4b81906609b25b9c37b23492d4e1ff863e8d8b0e1c3624ac38b12195254ac529237129de63f852f1979238609e874104d922e6118825a8fcf1f9c669480990121c9a363c59d071222e231cc3ff0c711b1636386c511c129b6348825c94d30d8c8d643a58d1a0e92533c69104b5296e2c690f4949b076c4724a398d8602aa51bc54728d1279e3b48231069103260c782a32365031e06480c68e9f1d3c18749c5835201dc42949a58e660b724cdc57b101526260a681a692d7196c12d48b99172018ca0849358b864dfa452c33d065e0d0c4524933867a0cbc16d40c7818e00a2495c1a7237a055a488c2a50e352396151802891c30d848d991c7054a177a3ecc74d0fb1230621f8441046d22de21993af086d22c62a7856103fe1192455c043087122968e394330691228e0f48224912b0a941a448878b8e170c3ab47ef86c21fba440c0671171214e0d381a900c2033a414c04307bd205e00f815690271c542ef480b878e117a3f9c07d046d1fc617b8b9901551fbe12d87eb857e0d223f3c7b119991f962ce83890f3d1f663a385de8f27128c270478f87020d223b9c55908bd1d6633794d28d8307c411446bd854250f2137c6bd0d82177a05dc40504dd015e02b80ba8de3184c52d46b988164f42340c61128c11966202931a8cab0dcc3c7421780d6085a05bc1b5016d18562f29512814f17c405345bd8bf21fca099c829026504fe02a813e89730d4425c45b98186041a2d1c36123111686029946c85fb044417e418b83161faa20dc59108350fe61b783f88abb00f4a45414180be0502292c069138913c62b5877289a710749a244bb8076403a25bc579288112ce0239400892f0ecc979405d80ba221a164c37b24810a1e300828683bf0b240ef41bd8c0606f2247c3b3171d11d61af94d488d301ac8da446780924b9221ad21f251a096220dc3750f190fe62c48ff887d316541c1879a87831f0462e43bf866e0cac12d43598f8e47ba192c5970f9616c217cc37f07810bde2ce83890f350ade0d48b4a856707a412d429785020a1403b9172852b018c96641ab871206aa143c04104aa07e2138c45108ae158a137c6110bce4ba4019888d1116479c93993c70a520812136c2f9064a0bda10bc63323ee166c101c217034d077e08694948393014c9c141bd808e50ba0d0c13b027a2cfa093c18f03221bc207fc5090ea9032e2fe9312816f06b40dc8a42814f0ae40f2409f855e1a8a049c00d242100de03080d4800700241a18339000600dc07f8d071a32024c67880a7013e3454312936f1a22105405b8d0104fe09a409380cb1795049e23993651a49032e0018037013e345405380090672024c1a180b704fe341c6788d0104d2032c1d980e9031a049c03483f319f22cbc09d8bda824f0ce41a1827f031e0644014810711c1032e6838cf11a0209a419c834304fe03fc9b78d111a32153c2ae803f19ea138c25b8bd8816f00dc0018d19014e03fc004809f1a2a4dbc688841507662e3c10d803f19fa33d4a27821d1a19027e0538003012633c401b8d191a0e03fc004818f0aae15740c8818d07c211c420493011a02075c05b8d110762010c946802900ce33e428e84f116a61944107820b013e4fe205bcd1908120f840c683b9146d029e001809319e200dc68c8d0701fe002468e86f30842029c68a843708e20164308928d253e505c68840a7806e000c68c8d1d0842341c379809319e203a407f800903220ecc0538b8f1a0209a4234939f1a22204c22d8827015208e414b40a79a3234742108d0701fe00340218d11087211a40e4409f84c609b41348d250fce3402049c0030126019468a80371a32018467c84f100c6340430f85570aba14740268d070012153c204943f28862224692885d1a5a205c314814104c6077c2d58d310b423312049c0370006346407f80090aae153c0c685ad0b46027c6888415169610c421c83b3031a346468884151696168c0c781910ca2024c6888d191a0e03fc2a7855d007e032c67a84e31a4a12dc3718cba813f063c0c8818d0762010c049c029122206b449940918be602da042c09d0d3100de01b83b30006002407f8d07010a0ffc21684291a3a344437985e70122) (ReplayFast.packedGroup 6 0x1aa43288a1a986b1da43b381d507662ee473d85fb1b392ee631b8226936b135439949879d5a3a44768862b23710bae26b8db285cf0d0419d830b068a15542ad82271772261c32386210c4a0a0429082eb1d0e38fc7348de91dfe0b9c90142eb86760d0418589b505d629461a2833b0502393c71392051d710bae1a2833b05021d945288dcd1c6e0bac27b8bbf18721aac61a4a5185d229446f38bbf04d63742528c2e909ee30da4dac34506760a041a0830b1c8e387c6e98e751d060bc427b8a50931b3aa42038d3293171e9c620498783aa0d0419d830b044e17ec5dc87690ece46e42ef822707660d0419d830b130e262c4c689b51a5e3b042038ea4936b264c17482f11ba526366818e27080e388a4c3c3b306820cec185833307fe19444da8e21073a26347218e1b1b9a38fc1c982eb130d26364c6921985d2264a4c6ce691bd23c3417386f513193886199833b0ec61d944e1c39b0f9d26d670f8dd31cea2224743498b8aaa156c1d9852106820cec1858765131626d44e187411d0e38fc1738de897932f2468d8ead080e3a425e4cbc91a2610447464bc98806107468b4bb98ece1d945e44a5184d62ee2525c607096506ee52581bb14a229f40d88a4295672acc5b0ce2116c1483628582eea40b0ba4901c26b177d47ee20584171d19479631586d2a3c71b6c73051e18db6393c3158e60a3bb170c3a851cd8c521b4a8dcc7690ece07541d886070bbd46de13186d28a2b14549e28eeca36b1bcc9b851b38c821b54069411d84d604728d6ceb11d2a101c68f51ab8bce17947504a8b889217ac545849c9deb0d7c77a4b6f847e49ba554d26f16de0a6a549c6031de1080e1818202951f2a4c5548675151d2a4e3398671152510162f3840525d1469e310862d0449468e20084490bd64a7c00092768d8b1d943625193834e2d2a8c4c59722e70dec0d350f58dc6099a842d085084610348b450859f8a10247dd507f806201c2807c05300e13fe630f929c9e0b00f47824fef9f2a05a47a54f239de61b3278acf7f08063e026a3c0191a8d3c2e04e825c9e0b478c1e24efd8aee4c7c2d54ef98aa216ba4c4c37b13113bd63e487809de315d429991aa9b170a7c6c54ee98d1a1ee43be4d8f86be1f1c1d24ca58c4a0fd232ac76104564b1c32a486d89e21c94436437586ea06722c5c31f1b1d0db61b6858a8b0b16146524a5b86e6296a053c039014d372e1558dca9a4b0d0c00186690662097a14bcd25052d3b861e78e49005136d60c78db49dbb142c1fd4ecf9d9e02a276ccfa1082e3ef276ac1c315793b3e00f812c9d970cac1874ec7802e00340544e938bf23a4a761c60307bd0fee03483fa9d7f005c00680a09d7718cc2ef4eb780860f6a414c45b10513ace07480fb1e453abe285853e9d0339f47d08e811f793aae2ac854b09c93a9e1b187849d47007c00880a49d3f043c0964e8b83aa3a2a74dd1f3044d28c62cf8a309c9312947244e978386236a3c7c18d0f1d39ce1358e729d27010c1ee4e8f876e176c2e887530a4139f673e9151080e4582745c1d904b53a062028fae9cfb104c20f91429cf3527c2314e778cd2000a739c619251139be2fc83dc9cd71d046294e67a94e0b6a731c37706f247ca518c0b70b3e4ae40e18a309cb30d8ca7987849cab03e407980fd1e212ef61518341054a2ef2728c631116a080a71ec1d51c79358e6b180a89c9b026c0144e4985465022722c5cb0bb21a82227c5c3089d13460aa8116898f13442634e41866a045a71ec1d7044138e605481089c6b0d848424ab38372073c0e18ab29c6317fc1eb48298bfe20a23f5c33506560b82165c2cb0fd528ee2cf81cf249e070c51d4531867a0cbc170452d8a5a14c463b48e5a38e23941a44cf58b9e170c3994a4ba57606e40e78a4a934b38b47c1817720690b7616e870f19ea2692716d1091efa05e48174817802e205a714c5db0ba21d5a2c5c58b02860672712c5db0b921ce240dc24910361952710c1ad162d387632a91cd0eb1386614f87709c2713dc83d4e0f8c0a1cd2705c3db09cd381e18f832105591cee302873a9c0718040fc4dff88ce07e4300845e9bf70c1c1914b45801e00340664813a376204c2b14af18e2e0ab20e2c34f0ada3bd20ddcaf1038a06ec55c4af195e206bc5a2439f86420e7a4c4c59b13111e461b78790961f0484587482b889231b23eac62f24f51dc6115834d0fa90aee300822885631ffc41582ba848f46a43b891e50faa0ac412345438a861dd26d7d1db0cb636ba6fbc3650691310e3268c429bdb096432d86010d31379600f8019019d378618a82f49bbb15ec2b1845309d120de1b588368e271c4c39a4dd98e3212a41564dd584120dfc8ec4dcb89561c6a6dcc36f0f221d0409e92c481eb03d47c780ef1fdd03d607a80fb1e2935666ac8c3a9b6b1d9c15583489b63007c00880a299a3007c0514ca58b1216346524beb86ee524a3c8c5890f212c3e0928b0e8e431c844424bb7976e33445f74bb7976e2fac5eec6a917b92ede3558bb69b5f170c3654d8b827a362a6d5c37b06ba0e826d3c6510e0d369638787529b3b18942ef4cd1976a33421acc37b06b1365625284a3055901f613c807c9b230c7c1d14d8f84120dec8d34d8b86de1d0496283f89b130c5461d4d858f8228e26c1c5fd23f535fe15383489af7170c39a4d7786de)) (q (ReplayFast.packedGroup 6 0x1d42002c2eb01b2104c00286cf11160b9c14685a1276639922d0c2eb000a1b3c44580d9082652ac17540d9800a1b3c445881123ce0bac30982e70ece1d8c2d080d9179246e431a85e51cca1094a5540d9851a03647258e5309a6399206cd1ab0c26036431d8427083e1b744c346798bce107c9ab45a1800a1b3c445881526060bac30982e7051a16848dc863500a6178c2f28e651d7a3bb421289ad08524a346b04635884a18f437991e08b430b9c14680050d9e222c40a93031022479c17591ab084a184c31e85a10de6392a2d0c6130c7a014c0198a47092201c2168c4450c02072612a86a0800b0bac21282e70ece1d8c5e482e705d6001416885a111264c0c370805305ce0bac00282d111264c0c4d6888b24e64c5c9cf861327860b940e482631d3a35f46a680770c6a4c1c6eb80610c7e3a347fc937309da035c9178071005e36a231fc7690eca479231ace9d0ed21d948e68ea48b4346ac06c42d18c26392c2f3828d1cca18fc2f3888d23ce4d5c25d84af1b4601141678131021605946e8428d8ece1d8c5e4400585d60b9c3b4855f0ece0d1c2aa854d0ec607541d88607051a00142d087d51cd2185416845a1800a1d9c3b18e4f27660b465e48e64800b46e4309805327860b944459273000a398431586291c9e39a49dc93071ba20b442388d7485a349cc7fc84ed00c248bc0b88da2800b072413185a11aea1b6c4499303111a226430383b100a6184c0e987690abe0d1c2aa854d03aa0b4423382390c6a01c4002802d005e35146d182871cb6178c32b86b90cf2221472784450faa06f4734870b1cc918d606b80ef1a8a0a1c03b8e5b0bc61ae47278065019d0b461678da3005e03e4038428d80a60bac30982e7043e4c5c14686f301f618d416882cf1df636ec2f2802f0d4f18f49d4900e8c6b014c98b939f1b1a181c1d8861327860b943b4855f068e15542a6876503aa18d477f87d51d7220644d68d5f050e3bac378888b24e63fe409e8de700c21a9a40cc7e124e64ddc7fc463580a64c5c9cf8d8d23721d9c3b1873f260e18d46f380650d4e357c4d69303112618544b846a780a60a1c03b8eeb245a1bc408588931b764c0c0178070851b0bac9cf91b90392098c309805327860b9c3b387630c520a3461a89ad0d4e2ec440c8615186e30e41438e0f1ac130e63b387631c1e3bb261bc6070ed21d8c16881e91dda358422d86a097630bac173861300a64f0c9cf91b90c520a340e48263186a1a9c17287651116223c93988271ff21d040698c3703d20c845d8828b18cd30de173846704721b5407d829b071a0c8a353c053135a0b946c98d650de603ec038802f1b7e0b3c14380750de2222c9398ff909da04f43538de8986b1d94981889323650a368dc86290c564e7c3b387631b023b0498380fb1bb60a3498188930c2a3af45e4c2d11c1d0a360308053135a01c46a8802f00ee0a346d649719c1e3bea40cc6e70de11b8601986e085d70bac173821f1a3e38bc0298e5701f6206476d93170dc620541339303047201c4019802f1d2a36cc167846690330b9c10f8d1f05d638bc5e4881900ca18ac9f791f7237210e428581651bbd206610f8e571d6225c48dc8819186a3b8a4b8c21f1d62187c72b8d1f01f6014c0ea85d10c523b8c4448ddf186a012461b900f0fc21b3c9398ff9278613b403082e5245e25c261bc061005a00bc6ab92d11b6530d6758861f1a3e03ec02987651d2a10cc019900f0fc23234367927327861d047fc4bc99c5e395c3b4834506761d9413f8d870da64c045dcc62b1d610bae173821f1a3e0bac20c8e9485d70b9c10f8d1f05d610347584a518db2099a175c2e7043e38bc68f82eb08ce0b3c4b8c1711b651b8607b900e85d708e48dc80531cae18ac76d82eb1aae095476b839d8db203ec13342eba37218ac76d823900a6395c07690f485d33ac403883ff235a10440bb949f05d63b22173c22717721b84199833b06820b9c32386230c92188418682e91c420e746158317188d0ba61a0833b061a07542fd8967081a294476042e783aa17ec4b38bb90dc20b9c3b4876706760d048dc85df05d23a34713803312e22f2461a830d24323b0261ac7670eca36724b8ce4f0ece1d944b887510a1a060c75648e9873a23a476249719c4e014c760935b102a25b698193ac85d30ba42038c3512da0d0419d830d243230e43b28a2d0ec6289c50d87a31c42390a4b6c34506761d947348e3f137e194461b82811dfe09ac08e89710d5225b261ac2e9080e1d9c3b287510ea613b428682e5186a060c7154c35a66a3fe2174c7670eca388c30f82e91d4a1d443a984ed0a1a0b945e4934126420812174c2e91c452ee65dc86e105ce075468f85fb1ba646e461a4dd39a06342c1a2833b0682188c310830d1a5e0a049028d26986b259c68b8d030ed21d9c3b285df186a34bc40c8bc91b3b14343a848198c3e017c3b387650ea220643a94c359a060ba619d83410e7e0ba4186899292cf1da43b383b31b391b864b38e7123721d945dc8e7b0c8e188c3108e471d0e3a0c7108e890dc24d7a4b3c2271a1e30d473a84071c3e0d1419d876503aa17ec72389670c8e192431082811d0609ac08e8c4197a21aa45e649679c8e387c3b483450ece0cec3b285df18820a04741826b12ce0472620cc37187319444df4c378eca32ba4b3c97112ce) (q (ReplayFast.packedGroup 6 0x60c0bb8ead1b5a135490940e38176001410c821b03aa038c07681c90c6603fc8dc85e103de07cc372863d111a479c0f68e7102d6375a0f9ce571d2a377c07d8033089201446fa41ef80d618cca5f863300d610e490841c9817600bc0028219039107b6019942681db02ec017800504320754076860701fe07260be8e7481db03b407180bb000a08640e4860103e607c473f8e991cb63bb428a888d23ce19e425d816b095e36dc96c8de2839303b407180bb005e00143b4876303aa03fc7278ebd1d1a1bcc9e280330e1222346a891e724be11140e48eb481ff1da43b383b31d7503b6017800504361da43b381d51d623b5c1d9863301fd038e05d802f000a086410d87690ece075430591b901c603b47588ed7076603fe30085de81db001410d8219005e02ec30591b903aa038c07f80ed0ed21d9c199833b0c1e18340f681ef0c02177c1d98e7508663ae44dc86f911d107be73f80751dda190444691e709a605ac76683f11bc507b601787690abe0d1c2aa854d03aa07b207fc02f0ed2157c1a385550a9a075407f86f30c1e07b67278e691cb60ecc30087d481ff00bc002821b0ece395c7588ed70dc60ecc30085bb1db5038e07186ed0dca395a071c0e301db39c474a8e8d0c1e3a940b58dd70a320a32071c60b0b6e00cc224927723ce22343208e7b1d6201ac0c1816b1d9252fc6ef40bb805e001410d87690abe1d9c2a681d51a3e342c68b83b30c6646e42ef8d130bc2180430281ed03e2348c69586e70c82223444c91e708be11241de80bb0cee1c9460340bb8ec6327c392866d16f100be01780e31a26001410d802f1a3e179c05d86111a161bcc3408709111a222c67791e724e603fc693810b234603b43008d22821718b43b4876508e21b4c13e8cf281db18443b487632772468c0008d2301da291a07fc005043600bc68f85e71a161a044459273111a479c37986110e1233bc05d87690ec611bc35c91a30002348c1688a4681db095407640e38176001410d802f1a3e184468582191a1e1da43b3833306761d941d8860723721bcc94c82110c62349c6978641111649cc23783e707360e446118741189d02ee002821b005e347c1f0927e805f1034002821b0176395c10c8e7b00aa0f843b4876701fe0ec430392991db6038c42b885d10ca1fa4085802f1b6607bc0c18ec883df135ca5380fb088a2ff2071c0bb000a086c07f91b90ed21d9c1d8860725323b6c305805501c503fe002821b017601541f08e95006603fc085c0050436395c10c8e7b01ee0ba207fc0550fc249cc07f8ee30c364a7c085846f1db5042e3b487650c5a1b4c13e84711b0d03fe3b487670eca18c407f875309da082410286170da63b6a076c4450d4102ee0be800501761da43b3860707624a64209861100aa08647238e830dba1904445927301c711bc94f40bb8826184402a80050432042c05d8e471ce23a1417581ef03d246d4019888d1126479c9818a4700e2111406b80ed01c635249698d788177042c209861100aa1d74173803301760f0c675817706110fc628680fe87870bac16b80bb0066104c30880550eba05dc6718309880a1964446888b23ce49cc33c8a47040a15a424f84c30876161c2a242eb8ece1d8c70742e782163a840c1817702d63a446d48dd709b2484a146c7670eca18c4184875a8217001410c810b02fa39c2085c0050432104c02a80332766224c981807102fa03dc72340ff8ece1d943188750800b0b9c17580051c36340c07f8e23083e0f0c71393cf111a479c00282eb1a0603fc711841f05ce0a3471d84bb1b3e011433c84af059e04c408581651b990f0e20f8033078638ac1468e3b01b238fc30a888d1126479c9818679097612bc6cf8045059e04c408580fb2a42373206cc7670eca03621e1c3b3083e1da42af83470aaa15340ea83c31c7e1f5430086051c6638ec37391df09a50f0e20f85e700661d9c3b1860f2a260f0c4468d9f23ce0b3c33c9311095e1cec71d40ff800a340c1738e1b05d60fc4713855507620754303854d0ed2157c1a387d51c7e109407d817f1c560a342148a4b1c76367c30a802f11264c0c0af80711b9a013407f43f1a37201240028d0305ce386c175821f07c2015420983f11c5610dc37980fb263211bc71b86291c7e43b49b443f1851a38ec2f2841300aa46e402486b90d0203ec71b888b112618a493993031c7e01740388dcd005e367c16784d725b10806143810881ff142c1fb400585d6184c00282e71a16168444586cf04020b94939888d051a34ac2f280ff1a3618fc68b84211a560b943708d2f0e160ecc68d91e703a61da43b3854d0ec6156c0ea83f12372177c68984e10c020ea425a8d23110a330433583bc87e30b943708d2f1a160d1419d862b0502349c31a826b07e22f3a370c7670eca335a31fc76500be103c9988ff926ee34ba07fc2eb000a0b9c3098d0b0b42222c367939f19e60804939888d115a03fc697930719f618fc68b805f0dc213b493f83ec8dc3345c030828d1a561c2c2f282e50eca48bc67b927f1ff21d04591812102461c9a31fc0610a16506431acd0b068a0cec3b282811a4e09ac5fa874117d10806100934104c609ac68b863f1a4d03fe07f82e5060e4be467d40ff8ece1d9407f91cf1a2e512469345a1800a0b9c68582eb0c261bcc31d85e5051a34aa06cc62f0a12) (ReplayFast.packedGroup 6 0x19aa2e0c1c300961bdc1d983b1121212042198900826704cc2a2404b995e175c2e8804b29ae170432c88551e46216c0df88ec90b7216c4824855923a06b449e484d922e06b449b45c18bae172433486990aee000c2a2404b809619b4509404b8b82012a3adc75b1442258c33989de90070cc483740b98172200c3534101815a04022e0ccaf0bae17442e048199032289a38fc00504b519de33b8a268d8747ec8d646af800a0d14199825a8cdb073474b463586fa1ef48f7461b82ee406a2e0c6cd09fb0314a09446b839e11ac2cf84fd0b6e150227ec6350b6e26fa235c9ab09fa3c043e08015004606342358dab0af638e227ec9ab0f82364400e84fd0d86008c0679413146113f63e0837d07821e642cc8e28876f0ec41db84bd8af613a2258c3830b3a069c17b8307074511b60e1891c88d71d9465d43a786ca1a3c3bf42ff8afe23a2175c32107450ad67a784011e99081e18d943681e700bc02e85750afa15ec2a6854f076a13242eb85c9002a008c10380f3056a064c17f80a90d423fec0e18a150cea256215ac91308f62422079c2070bae172415a892101e61a84479867520e10ad617f81c305d5081e4e781c3120903ce02582ff1b560e9c489405d805e15942e883b3004e007400a85db076204b402e905d20a60ad410384b1123a0bfc2bb840101e62d2c29b8153204a11ac1ae8b1d07421d441bb907909ee264c09c893088d7229c0e0892681e703cc17f8dc1076641746e185230bae17446d58ef30faa11ac236846f0fda41d443886d305ee0e2439f81a7026e143427e88af134103ce1d89053002a008c0518fe5089603cc47342ff8096070c0e08dab13450ad602e891d004e005409682b50386284a175c959002a008c4e780a9011a3f9215ac3b120a6175c2e485790aee1a84175907080bb175c2e4801500460ad42e0819300ba12f44a981c313ee15e42bb86a11406273405482fe80bb17040c980150762008c7f880a90aee070c02e45c18bae17241d8890d11e612f40b98125225e23dc19088fd039e244c2bc857712421a84482867522bd0ad615a891c874f073c47e42b58246081e48681c1035a267c6d5892e80bb048c4fb402f805e01748dd4205921e04ec477405d831a16c4025402f91be00bc257805d0b6214ea02ec4ed066600141a0802f095e009c00a83b11d5212f46e2813105b625c446f85ef07663b143b1898707fe14dc5098a270e3e0174786861b040e21541028d32840f0ec475480051c2e00f40e887630bae17241d391e7243a22142ae81e70cda111411c86a11ded01763b285d10bb61d4c18d81cf135500be46f89ff07623aa40028e170bde1d942e885db00ba0abc4c383ff0a6a0fc43a8884d005e3c3202ec983000a385c0e883b11d5217bc1d98ec50eca175c2e883a7004e00742ed82b51d12261c1ff853507e21d44423884f1e1a1b3c939861b0e1601742e08deb02ae0c0c1728e4300be081c95082630d5e1b4c7814987937e0ecc76283b1131925c60028e17004e005415782b90262371246fc3b11d520edc27088df1da525761da83b71e0e3c242b1494b86b623da496ca2d0f4e289a474c3b50762538a0f1c1e30b661f2c4d581c1123922be0e0890e915b229c49381c111dd229e0db89aa90b7245c24888da90331ec44d541e383c617442e483b3076210c432946798af21d8c1da83b70cf106be0d7890881c33e1c0788f1281b7036c0708f1281d73c940758fe0835f06bc49648159fbe23b23eac1c1133919e60c686788ebb1e8c51646778cee286a3adc75b13a619d44ae475b8cde19c44a541e38c6a078a39dc37b29611c9e88b90d7048a3faa378d10b072244aa370c5ed16dd1b7623786570c7d1a9e11f80dc8cf3165c2b1463f8c2e18fa213c8070382541a025cf010095101e88684072225103e73e8411084e10748a244038806103c7d146358c6a0ecc1d886791f4210047d7467987660ec42068419228519de33789d88cd70e140d446598aee53da320c5a70b52158a31fc05f04d6229c98b463588460ecc1d8841508123e7a2dbc3b3076254422d0c5a90b4e46ea2b4c9d908f627c22a2c7650b2a46ea142c65b0cbe0a1228ac5c30b9a1a72275c04f01ca52ea0cac05500620652269c5e90c79130e759900501c23e0a25dc44b10b5107e2ba85ac880b0e8c1cd835f0f990fc601e93c687cf15e477a43c38c2603ec37986a6873b1b5c9bc43478cde19c45ce43098ed218843b286c885d711244ec42e98ed21d8c37b869880b3016423893b885cf1384168d4dd1dbd0a363b387650c620c143a9421184221ab43598c88842331d43558c7083e710342008d1283df345c20c8e8c83db345c75c8e4f1d6a0726029839c81db4ae45188a4e81c7493c51d8a7d0382290a05dc6e304d611bc5ef402f8e1622ba002c00501760ffc98780bb005e001410d8d17084a3ac205dc0bb005e001410c81d501c6181407f8e75039203b474641c983aa0014071860501fe00bc0e48eb504363ac472786f3017603ec10c8e750ed21d8c1dc843303da111422586a104aa35420f6c5e7006649dc4258865093a167c0c181771d5a13ac6d641c9800a086c01781d501c6181407f8eb11c9e1bcc3b4855f0ece153433481c908be10cc7468449135e31b494c8700839302ec002802f03aa038c30280ff043239d4076c16b1bb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2a0f7c0051c1a08fc77541ed8dfa16b43e6411d9c4e1da43b18d171c9e014c07c811d0bea1bf49fd869b1d7208e487a411d9c9e00146fe87690eca3ad411f81ed0df6490a05cc0b9040a3b142068d328173099c77381ef0172087472140b9802a081476282671dce1da43b3811d1e06188473680b91376177a05cc621000a385c3b485f90bea193475480b91ded047600a86a503f6099c77382051d8a1da41a2876706761d94736828104d604744b28bd10d52310c5e642d9807a479c90e83f10e4a0792133cd33040a3b147368413000a385c2f492e90826001470b8055006225b4449420585b23b4c13382051dce4bfc99f8deb1b8a057c6994205840a109469942058aaa0cec8c982d91da6099c1028f0d000a385c76e850b0b864e5c2598f091b8a185491080a684cf34cc17f80051c2e3aa42f9803d05b23b4c73680fb07623b9c97f8deb00a201c413287e3047e479c77b9277088a07bc31287690ec617d4329821d05d21a8436a8e431e0608e413343b19a6639b407d82ff000a385c75485f3007a0b6476982051e1a183c1e186f326e2390c44984692606142c03880511bd50bfe75484191a650b660bf8d32840b34cc9d18deb01b205b476941ef9a6605f474441e3894214cc27041cb802a097c12d80772415061619e832f05b104ce3b187650f9d049e00a80971c9903ce9368f3102ba3d2a02ec0150c0216ea025c015024e001a013c01125f5005600a88ed004e072c4d5402f870a21d2011c59b0cd500762ca8796802b03cc4df846d1426009c33c8015004e007440c8a1a803b00542e880f30b92194c2368a13005e078c2ed801d0a7a1ccc2c98022805f078c01383b3076216a409987ce804700bc2bb80230906012a00ec46d142603cc00a80270aea19642a287cf0cee0072025c47913a5007632c8575130e46ea00ac20501e6078c00a804b003a06142d0404b804e265c0e089008047009c3ea8908803b0ecc1d881ee802b11ac36a80150046042400e82ff22ba02a200ec04b03c6167c07980d7004e17442e483b3003a176c4568ef30b2e16c42ba853d0e6653c402e92011fb6466c8bc9105081a28d2235c015004616dc2ca846b05fe457471c45b7820e012c00e80230b6215e423594d901560352079c5b7040a03cc0f180270b521b0c3e786590a891b0e01386798cf222b2079c1e3004e03cc45646778b2e22b2336c54d0aaa16c232cc027031a22b232ac3830f3903ce02580ab004e17241d985db0a72165c33c8733123a1f5423580f3233611bc8bc446b804e11aa2ebc357032d0c6e1bb831a896b0de48ec43b78f7a317218dc31b29010bae1b98654804f009c102c46d142507ce8f3855c835f00147008df9096a3842013c04b0bae17241d981e303e61f2c3e485a90b4e009c34d86590eb600248dd8eb51dd611bc4f586e31cb5009e102835d00960ecc0f181f30b4e16a43e58027003a0ec401183b70cd2000c8dd833b1c4206bc8c4885323b2087418181570a6e1b0c1758900835f06bc50d43b790b619645cb83b5237508161ae81e303e6169c2d487c90f96175c2e4885b013a1a641da85a1031a0ce4102839a876b0d1438f420580960ecc0f181f30b4e333c013801d040a0c7c453420583c607cc02585a70f961f242d4885b013a333c102831f10d908162e885db0ea2175c2e486990cee01d20f9c01d004608140f991851b5615a20f9c1f30af217240258577199e175c00a83b100461a8405487030eba1d6c7fd896922bd08160f985770046005405185790aea17242ed87330096078c2a38ccf040a00740119185019e2052102c04b0bae172435087030eba1d6c079919883e7078c2d88593009607cc1f38679199e17442e48027003a176c3a8820502b621b41db83a30cda213429c8653076a448c44243b783e619e400e80150046354c6c7915d01aa02a47ef810712a10ed637786df2319081610281f28697102c2128f9e840b0ddc46141f3840a0c941a5810703e6236c0da88ee8697012c10283250bae1724013801d002a0ed41d8802301aa461483787030d420d2c1ad866908c204ac1db8083115e24744ff856d032e1ff44648a270ada1ddc3928982915f22bc4868125129522be09189fe83e706b40df88dc830b0ecc1d88185146634420f7c1f303dd0bae0df88e2840b012c667875d05d6175c2e48027003a005401185b10b26165c0a988af0d32237c054875b1ff641c486481930409237e2e885db0ea20d748c283a106ee21b444248af909a175c2e483b507621964230869b013a06be4768489035d1d763ae8a1a85d7009c00a82eb02551d763ae8a26910b00742e892010046035402583b3233a45ec867901317a6441a436c993145a1d0450548558ad6127c092886c805f00bc4ae446b925a26aa025c8af009621542358a130cb21a441d883b50aee118469f86690006151444248af88d6284c42a804b05fe196437c85770ba2175c33480030a8a1b4c837835b004e005409583b70b62164c0f185b70a790ede2e485db0e6a0eda453c1511d1d2216456846b1426175c2e88ef30da5216e00e800723760ccc1a2800504b1215642a89d913e211e44df48558b6e012a2b4c0d5020d11ae2358568840f0d6c103466d864238922e0c5e7007a50aa235c04b08d6175c2e883b50762170422f85470cda1b4c780866b818a) (ReplayFast.packedGroup 6 0x3fe072947c817728f453d81bf15d102e605c80bb16f219bc5bd40bb8cea19c460240b998122dfc3398c1c807702ec3b180b900760ccc19d876501fe19344e140ff802a00143b487671c7a177c313822081bb17d406e409f800a027c6f98d45048a396a06ec6fd0d3502ee01d8005045100ee01d80bb023901463b387630c0626d201dc03b017603742aa833b1cae014415b84251a1501462aa833b27de534402883032325037601d80bb01ba478c72b40dd817600ec06e8e6101fe393c2378c7281ff00146f981d11cc2395c30685e901ba075c3b180ff09a6342c446921d021600c40f28e4b0c0617fc7328e5b0e02195c64389b70e41042e0028df309a622342f48763007a50ac2248e5b0bfa07b473240dda61e014672b840b1c9d00ee01d8051017602e400280dd035e07bc08593051c0a382467f8dfd084a2e442f186810e02222c112927300b207cc6b7410b800a065493f85e9044a52ac446888b243a49cc43f80010062345c35c93b90216349a0caced71a3e3ac407d85ed081a06520f7c1af00a21da43b185ff251a1a6c35086f903de347c6ab8eb105da3b6a0f7c01503de1b5400287670eca49fc4a38b95171a19f4112860b041a134c5b8888d0d664874a548d5e83df001410241af80a200143b48763035e17fc946869b0daa1be40f7820599fe37f469e82ed1c1907be11e8d5719de354407d921a835f00140d780fb03de382476b8d551d6907be0d780fb013e010c002823f0dda38146fe85e300aa1ae498c81ef08e235bc11281f38ed21d94316827d0da506be0028cff047e348a06ec0bb261e047206cd3ef020d027e002809f01b2382204fc23f047a356a028c005068a0ccc12c928d076900ee05d800500a2381474a85f3007608e468f841901f609940ca80531d624c3c717403b8176014474a803b0832347a01dc0bb00a23a540028e050be600f401d80b90ed21d9c2a687630ab6027c76480dd0d4211142ae88510fba0794157873505cd037605d8ec90a9a156c2fe94ff05a1027e3b487630eca027c36a86e30d36474476d409f867615548c98b4b01fa0014702803d0ec61d940d78edb013e037422281f310c506be37c8daf0cd62a1206ec09f088a12745fe859f1d5e3ac204fc763089e3b7468f89451d61014605c803b013e105c2f386f3000a0d142af83330a9a1d8c028846104b21a7c37c80dd006603ec1e181af0c1a25143848d51261e35020d7c0051c1a12ec6af40dd81ba349a028c0b9017600ec04f84170de61da43b2811d00a2037492c8d2681bb001467f85e70ed21d8c30693b50b822234222921d01ba08e435085fd03da34aa028c0b9017600ec04f811d03ae105c2f386f3000a157c2aa854d0ab600cc07d8211040a1be470693b5128a223444993e923ce4c0c31980ff26ae01c42fe81af00a23b746e44205882e00143b485550eca2a145a5866b19520814706421181f602e405d811d082e1bcc3b4876524360844542828d195209f4083428d8eca4c3c6388eb908e608146c080c51695084600a86f301f6486c01981d7082e179c37c8211276a223444991e7243a4c0c1f881e509d601c40928051261e36046ed8dad00ee00fc21e4211a61e3ae208ec0050449027e0028df90bd21bcc689842501f600c41e1921b023a388a01dc0bb000a0d14199825b007637e474c823f17263a542128d12807715342af845f0176001404f803b0c120844224841718dd084600a8005068a0ccc12d87690ece381411f84490dda2e2c5cd894908021c045dc85de807702ec04f854d0abe117c00283450666096c108803b0c1e184c20b8449171608fc70a828d1bdd084600283450666096c05d82e91c0900ee20b86e70bd6084422480050ec618f4a15888d0076479c6cd83bd05a612bc35142118dce17ac01e823f28ad027e00287631c123b5c379803d0be6105c10882d926e222348f3921d07e20794257809e85b3183c3098075051a38ca108c0151dae00143b487670c123bb4108860b0c26177c0eb8e328423001470485f30ec64dc444681ed85b2322a05dc21d017504769878e8c81b3090c69e40bb81721da41a2833b0eca02ec06c862527de1bec13f86ca81b3036400283450666155419d854d0ec61d940f6828104b60c2408e8d271da23bac0f784230dda251c17f8b90823b00141088e011c56346c08e8ecc8423001437182111a0633fc691826b047e2ddc4a082fe8423001421180fb042238cc704826b0c32014ca39907e84231b8c2af854d0622259c2fc864d08be20ac1084311800a251c4b2823f04d637ba184ce531cc2342c72d84230dae26ec17f8c8481b30d1419d80d925fe0a041848dd102ca342a184c34106764bfc18883091b9a0594681430987620c240b28d2e87634bfc2aa833b19f6464c20c8dd702e217e42598d9686130c240b28d2686130bc490142ff8c9a259a174c23f08922e72133c23f14a108460028e231d32344c6fc8e9d023b08fc0e440bb8172005408e80050ed20d143b3833306761d9405d86d50df61bf4323864d0502096c2ef8211081a26c44e0894712ca1acc0f78e608423340c6858d270dba348a05dc11d068a1d9c19d87630eca1f3c1908d6d06120a04108840d1a06342c05d8d2684230d1419d8281000a1d941028e0d1cc2349c71b8efb01f217c494a8bcf051e3212102c2111882)) (q (ReplayFast.packedGroup 6 0x2ef215dc5f505750b2e00282ca85b30d1416c43b78b3216843cd42a985521c6a09ac7bd026a0eda32cc7b9074916de99685b7282512ee3dd84ba852f004c012896f20de0de414b86588cfb027453645d98ec637da042c5d90b9607640ea8259010a3a2a0a1c1430ccf0dd44d345918d16021a0a1c591028519661bc868a8ba70b4c1914591831a1d8c33e445f8f7e0bda20fc22b0d5a22fc421405988e201621bac1c112310db62cb81a685e715dc95e42eb8b2a537a134c7e50f9d076e29b85b28367107c2ba8fd2833b15fc77441898ba6172c0eb81d50ca60892075c66701d625da0adc50d0a7d050e49c81ad1231021e32c808681ef1bdc86f4087810e0ddc4c7808706f225bc0ad81b30b22050c07b875f010e0da44bf895f053e06243b887ff106204e418a82f304d206720d9c08706fa28a207bc1430ed603dc043837706fa0dec2e985cb0bba1d4c39a912903ae43dc00d802505e2054484a415b82b6021a0a1c0870286056e1bd89388287050c043837d035a248a0a1c08702860de44b7414382b61ffc0a1415b8ec20624043837706d206cc175815b0bba172c1f387c90e7222ec4c7876103120a7c3b8894d03b62552175c5cb0bba26144b983e70f921ce445d897512f2076e35980b5100106ce0d981b912f906ce0c4808706ee0da44c78761053e1dc44af415b92c238644ca4143810e0ddc0a181ad11f1050e2c8813906ea02d44f640f78e3a050c1f3808706f603da0a1c08712be0bac7228a2305d60df41bb837906f624e40c4898f06aa1d7c06685dd0ba61d4c38e836903ae006c012897f145225bc14f822b0ee206cc3ff81db141e117c0ad8a0702861d041b6908904d2425a22fc57b06760ce425081e30b2609c2175c37d06ee0de41bd845f142e288c1aa8939131e06244bf8a2912de0a7c3d1859105d5117e1bd837d06ee0de451189390d36283c4c7845f14511a6e2ec85d30f961b4c38145c1898a4daa22fc37d03b60d541bc818912fe25bc11581b38ebe0da414f883f11ae296c4f640f7941e24e40d98918810f021c3b191a50b96177439a895f06660e843b280f70f9a1b5422f80cd0f4200ec2af854d0ab6004c01285c11c8a494c22d92ab09d117060438763234a172c2ee873512be0ccc1d0876501ee1f3436a845f019a283c3d0803b0abe153440589d508f627b222fc7a100760ffc3b185d903ae07547088e3b1cca08f411f8d611dda391406e844508b63b7c75086130b81076e3d28a2881ef021c19983a112be46942e585dd010e1d8c39a855f0a9a17643d087cb00761a6c36180f703b6287422f83c70dda033473246c38b9617743b187350aaa153477687370199076e3388a16810f021c1af81db06420e6a32cc3211c79076e04381d903b60d7c1a480030cd211d40c6865911e2255c492465986be0e6c32c81d50006006c0c68025063e0544361823f1b3205746e346c39b4205746e746598026009409540f781ee287433989da81ef19d433889d0810f021c36186c506b6172c00980250bba0754955873501ee257c32c902b047e40fa32cc659047e05c47b7465982e23e3a07bc38d03aa1b4407b865903aa1b740b88f6a8dbb08fc0b88f8a81ef40a481e8f3f0bda1bac11f80f700622aa2368c76d14451b161d086c383b2076c36283490d8a0e6c0c680130036009418f92ab02a2499a066ca23019a25fa043c003238e021c36186c5873238f2361c919002600844758e39035a070c49c85db141d071e20b942a819b1c944fd4087810e283c0e38918810f004c01080d70142033407e8086819b035c2ec85cb0036008434d8e450aee0c940668fde810f004c01080d70142021c7f6468b83b2076c1ae8e8b1cee0d2233ec37b06be471a33dc1731e5119e633c817502fe060479846798cf23e540b98f368cf305f40b890428cef19dc33c816502e2406a33cc6771e6e05747a8467782ea05fc0b48f28811f0d7400981d903aa00840478e8a81d7048448540db81b603aa31ec7410c79199e091812511e913ce279840d08324132279cf3508023cca277c4ef09e6439a32cc943024223c2043c919010e257a31ec29f1bc1185633d86150f3a151c2a991e9065e199a30ac32b066e47a42a586668c130b4491f44eb8e9613aa207c625276d100e5478a5914c219bc53243b5881e3a0420a84031f3d0a5e0028345076a096437c82968be7005c00680a28bbf0dec46145db8b2e0ef22e8c385248117261c280c5034516ee2fb91ec826b04d43cd45b7817a00522d0c74b0e8a06522aed189087a0b2202ec22d23f209fc8e2805d04b115162ca87c306fa1e6a275c5990f2d134e1b18780897716542bc879b026a1e72236c03100a61b449e1424d849a094c1a4446b8b2a034a21ec077007e005209ac62923d2196c09a441380ca0fda1f8c765071246f21dec5770b610ece021882907be180c3c2407b8cba01ec2214015802a10f21d8c01513110c4600a8ee08613005472c42ff802a2932174c01511c9052e00a814a818f005406342e7802a1b1216cc01511490b4600a87d8852f005414b428d802a1a2a137c01504dd053600a814c84230054a7a420d802a19f2102c01529e507ce00a946e83df005495641ed802a1cb20d7c0150f0504d600a8134832b00542ef4029802a00a208ec41919cd042e90885cd08850166205933900b1) (ReplayFast.packedGroup 6 0x15be0e08b14811f226c2b7400b811e002a2b7c08f108115a6361821d0969159654f81bf1629149e1e3853f1d5513fe1c0837500ee490227dc57706490ff631783fc89f3180c1eb408f9236070c04744eb8c961c1a260c57d01221df21fed1f707fa12fe03281aa89770da40d4438387061d1c3cf43ad894e24421d5c6bb0c290c261c4830887531afc2754369818202f4014431b818253aa15bc0c1020d023e50887bd075a023c2b584bb0f922892047c7bd09761f0c51587bd0f961f243d082b714120eb415b808f0636149c4de431b8b121d843de83ad011e26f45128a19097e120c4c0836907520eac2e981370e7e0c6c4c844bb8b660eb425782b70eb90eb627f89a9075a27f451583af8f8615d49c943ab875e0eac27c43ad92361ef40c38761056e023c4de8a090cce16240d6893b2312177c09b8a250ae613ea1d4c7610b1213ea15bc2b70a6627f43de82b70ad2462428685450aca12ec2b8852307520ebc09184c110d228ac0c383af075a1d84304883a8ad315a449d44bb8aca061c3de82b70a66148c2c983a9075e0eb425d83bd139615b409184c110d215a449491890a1a271c2a289e30ec21e0a2b4c1ad0ac912ee15b853313fa159415b85330f7a1f242ee87c3030e148c1d783ad0ad212ec51788690ec220ec2c689f28ad3061c1d783ad0ebe15fc434883b0c1228aa2b2c7bd0b26023c2b2890311fe0ef43e589150906241a2b2c08f11fe11e448344bb8ada0adc2918568856f13fc4d482b7145611de3e185b2856f13fc4d482b70b661f2c50c42b78b261f5415b87d5011e271c24589b286d3061c48342b786d2172c04785b7056d0da62b2856f0b5d0ade354858d0ec20eac1d684bb0b22217c1b48477015a120c15b456f89fe15bc3e488fb0ae226622b7c56f123e15c44ee47d58b2652423dec4ff13511e0e2c6883a89f70ebc1d584fa8eef2f6c329471f8b261c7a3b8c73123811d76047853c8eb70fd41fb85c3001a0f6a396c3db03c5199e2958a08897f0ea41d784f10e4a12fa293c527141113e625d84f88ba71d841d783ad0b1220e41fc45918ec20ebc1d6858d0b21172e0c3847d120516862bc87ce811f023c27fc1c11235023e0478609123626a42e985df0b2e023c27f8523292216cc3d087cb0cce0d5c39e85dd0b4113fe04785d30b2e26a48c481370bbe246c27f853703b652443e585cb0ccf27cc4ee847d143d172e48d89a90ba6177c8c48137011e13fc2e586098b1a27ba2e5c91b06ae26a40ed87cb0f42174c2cb85372922177c39e85dd011e16863b08187075e0eb441d85cb117a16822eec5730ada280227fc761030e0ebc1d58a2513de28242b9858d09f712ec43884fa811f26a42e99189026e246c1d783ab011e182451587c30a8a16cc0ed873f0a4628242bf85dd09fd182648d808f0ae61d7c2e9859713521cf48c48137030e0ebc1d58a0513ca1f0c2a285b303b61cfc29189f509fe161c304408f9352174c2ef891b011e28ba2bfc5730ad30ea41d7857e811f151439f87c3011e16542b483a9075e0eac49f918929921cf42d981370aca28042918537141a13fc091887110d61302304c4bb10e1177643788688ba715a449d45a18b421d644fc45cb9396240c1ab85a08b6f1e842d945a18ebe0ebc1d6856b107622f450c875913ad164641c913c8adf15cc2b789028aff048c2604569835a246a2aec38304dd11b6178846c89cf092c16544bb875a0ebc3f6445d862a0c5c5fd443d8af21e121dbcc17197a1c9466943b1807e334409643758b2e052c0d3413586fa0d7c2bf813485730ae464187af191d0ae63d487a31901017615c880903c9004e009805c842b004c10a4135802604d2188c013076d0c2600985b685a3004c21e429780261822146c0130b4109be00984ba8423004c2ae41cb8026072a093c013024d00560098014841b004c1d842058026259a0f9c013062107b6009830883b3004c409414b8026052a063c013018d075e00982d083ab004c14641af802609ba0a6c0130299065600982108313004c106414380260812075c01303e5033600988968123004c0f6408f802606ba043c013032900a6009802880b7016c9a14085a6ce1e02012c373235d008632882248037174c110401382860dd42e5801303b2006c01285dd03aa00844d380870e5a0d74047823904b635a422e844508b638f418f8321031204ac39a83ff010a139c2748d070a7215440ab917301d902162e585dd0e6a004c012812b03aa03ac066902901224142010c375134e021c1ae8085052e098c0eb801b004215a20ebc1d703aa199c043837b0b220d746d586af010a1bf411247538aea14f239bc59725d91cb60ec81d5270a021a13ac22b04e91c862ba85390b551c7e25085330a3d02d605a8a968e3b0e142ec47138afe1e12384c7050cb61c1a377c53725e907d60fa82fe8dd718b413e935485870b0c38940cb8ef2032a373c2a71e8d1a762ea869c871f1b8411f838e81ff103407f46df89ae20a236ec011001a055a17dc30305f6045a10ac18f03e6349202ec37f045a09fc10a876306ca01740f9818f1afd01761b2876306fe08b4692923700b91b46821815f1f290936002824c87e316741f846c5862a362a30ac7b90c291b0e1ae8d6a83c715d40f142d9866e0b6203dc45500f51a6e0028cfe8d1732544954345867e))) (q (q (ReplayFast.packedGroup 6 0x3e5c0b890448b93105421084231f450f560309231006d0ea602383da852f3f1c0bf917c8357003c0068c6a805f003c54e402387aa3312009cb610026008c14b802f1b5506160d588730f2100be1b281e906421c540c2809907520a8c01743a9864229a419b91a4805f00bc09642138c52021a017cd3b0e621c542d180eb054a174c109946a8027008c14b83a91aa62d84116818d005e031438e84fd0b92474c0098d7287530a5c1d48c170e9a008c14b8d890dfe2d841bd859b034e32540a388ea8dff1bfc3a68bed1876333466a8cc5053e1aac6dc474d80460a5c1b28bea8e5f003409546ff8046492c14b463d845e158a2c2c09b021106ae2c488f082b31ee40ac83630156050c35f81aa89831a343dc83ab0cb2130419586bf0f32188c37f40cda9de0cac06645839026049a066ca3708c603343cd402380460a5c1d4c35916c10dbe09383a885eb0e0418d85850345008e666829700462dcc5b04025804a05f40b38f56804b3e640b2909e80472d8414b802522461e841af92a7062618d433580230b92160c09b863d19aa356461d836f0f1a235c41a82f5053e305a31ec0250b9203143a6831b0b0b05140938104804b2ea414b835f10362d841bd863501a60e843d08c170e5e33542c2873b015a2fb43b0834d051e08ac1b98e5d004a0ca42c6829f1861161639787551ab21614892878b051e23445f38bbb106618f240dc29706be2faa3a6c81b19350406115828f02011cbe3978bb517dd1cbe3558bdc852f0a5c62c43d58a5631fa1c1d38707050ea6231846507aa1104014429783822c5a0a1c7b90752050a0acc3ab0f720a5c0ac874d0e5d206e23e8caa8203206c0808024875b0a341d649058af21f242d847579de6333c2a287c30c524e1c2588756902b117c40a944492070d5c2c4856892031ffc3f245878b0e538216dc31d05b522162cd888491ff1f2c6d548fd863e495a0ebc1d707d10656395819491e723cc1fa48fb9c62491c38348f98f92448a349c3650d2617dc3c248f79d3e158a47ac2e3020d23ce20988f28efb08b41bf877c91e718ac9878282912f10e4312843090d71c8c19e886a835706ac17b405d8be2017209ec13d02762cf214bc7b90756225c2e182968e5f1d1c0eb81950e5d239e4738adb024a2bf2473c1210246300214bc6bf052d20be1fc813d11cd1fce417863c874f00fc76741ab8eae02ac35d8a3905ee0e240c687650e1e1c5c1d38349046e1fcc0d548f1827a1d0454a48ef8d6636e2476c291158d06ae40b81aa91d703ac08448e985ee16de2db80aa91cf1d04a4b47d18fa22b4a472c4471765238e7358c2691bf031408347d194b62c22347c7050e021a3c3e848dd8ce6318246ac7ff11aa110a46dcb290cea2d9a46ac2350501232605f80c3005122fe60f887d16f922d610e870488f7070c23d8b00839b073452248b387320d2223dc1c308f62c22457c1b91da922b633988d484bf19bc3398b8283ef03ac2e9825f04ba08c40f781f7010d147628e851a91532c1c56886b3163d215659786a9166915a63d18e1c86231bf42b442d58f820c42162c2d5058909d6147827486eb0e041ba47e78a52215231ec36f0c791ea63d487e68f4b1e9462b48a786421a8a20fc28f083d071e2f381c68fdf1abc3f7463d827a18f21e1c4250785229620689448eff026408441438f720eac1b18897028615243bf8687032a0a34488489786c6050c3c0422f845e08c4221482b81320254415472f86c61cbc3bf489382462fe2442c14d034d21d63558c4a907b20f436940b594a602d4537487186ba2faa400c0870ba6200221ad21f086a096a236c61d08d90c4635d831090df15ec1e984e28c2b185485140b199622fc43598cda815f02bc5f080b1166521b6326808690d717f417043ef8c3e0fba188c37d062120f6118896a9033206407d80e91e4d1dee3bd8683107921a603091fe8a8f151c98f4863894e09c242fd4d1044d1d263a480868553129c154451d916a147242dc1e90309214e2168e9a909b10c421b80430c9e0f7a373c1490dcd0aa63a482a8839707bc0e54841844a469c900483fa5fa17cc41f40b3869202cc578851e907f33440a8483b934a38b40c1817b1e5d1ed62e1907c8f673e0c0b78f488f5b063c90a47238e4609722adcdb50d0902ce2ad8dd9069102be05980af16ad1ea63d487b50f6633623d2c7a50f6a1eb43d98cdc8f53317c3d78c648f4b20ec3d287a918c120ee63187af18d11dce2a487729073128428d8069261920ae0a6932e8ebb1d745b5471d845a1c7240cd00701ca3e3a40ac50d265d204e0c78d009017129c34246438c8629040908a72901310dc21885f907bd2006118825e8fff19843fdc07f088511763fd845d184d1ff65cc879c8ff7117418c8bf68fdb0c5c61f47d997f631943928c508d2b2a6c555872514e91a1634a8685010d0b1600282c486170a9c185471b894e1c6a3dec01f095220f23c1c6930e711df615385d88353166c1c281a9034e051c063475d96ba1c9459c458b8e7e162a0c2c185232e0b7a38ac1e9237e09743bc89328d3b01ec2b146678b8e1a72325c019001a04c230ac15f2095182635692e68bbb1c5408984ac8ba71a4c34180868b972e0446845b79a5a2e622bfc57f182916be1e58462811f023c9bc4591908622a4459457f8e4a32e22bec1e90ff5) (ReplayFast.packedGroup 6 0x1bbc4d1452992b63bcc2ef85290f421e8c2ed8be308fa2f5a294c97f093e14a4417895b0bbe3bcc5f98bbf0fce23924d1c483179d266e2cb873c92ff3bcc5f2495b92b63bcc4bf49839de62f824bfc1c115a5259e23e8bd492b73bcc5e249578b261f2c1de45539336154c39e467b8b86346230dc0f324da19ea0bdc9570c36060c0bd8f2892af3d2c84e8179202d24265b28b6b0cde2d4246dd207121122c656286711605203646d8b4e90072b1c4568afe8ceb100c23a897f12ce19cc4c140ed831a000c33489a1101a256c69288030cea268c201847501d919d633487c70f9622c44bf89670cea255a4d1cd25000619a4458480d868606440c789a1101a00a403080030cd20cc475f825b03d204ac93349a1831e0cc40c688c90186001c5f5803f19e2499a0ffc00700960d0c19880030cd2096c0ff499fa07205c47c3499d9f1a059484b49999fae05f489f45d38ba605f40b98f3a932f0d74533499594b625324c9c1cf0382246a4c8c651044d263e23884948ccb17e42ff870683eb0d841a482e903ea02643324987808e0f7a46cc6ed0dc61bcc8c34751843e1c02332c32d17b1197e20c89868abb1d8c1b1878f0702165c0c6855d0af20a842ea85cd0cbe19943a88ea71a76236418e830e837306e4587498d83722d82011c1b9004526260dc8bb6802706e400943b783720eda02cc1b900b1261e0dc8a8a930b06e45ba4495837212524c1c1b9154126060dc8c9a92ff06e4546449d8372127224dc1b909351ede0dc87b692fb06e45dd497b83722b8a4bcc1b9185125de0dc8c7892eb06e455c4973837231124b8c1b912f525be0dc8c0292db06e4607496b8372304a4b4c1b91831259e0dc8a5e92cb06e45cf496383722c624b0c1b915f1257e0dc8adc893306e424c495d837232b24acc1b91609255e0dc8aa492ab06e45674953837233324a8c1b9181525360dc8caa929706e45b1494983722fba4a3c1b9175525160dc8c7c928706e4641494183722a0a49fc069086524f621b8931086524ee0e081ad15ee2d0423e8b4692732bcc0db8aba926f07045224929926e0704494493795ea06dc55e4933a57624ba498c539294d24be53f81b714a51d4e2ca85b30ea616c2496c1bf14fd24ae57a8929835a2d22493cc65036e070455f4925845a37b48e249238f7e4942460c00f001a230406a47d58a6e1f52490c5f526911fc677987f0923f01dc05447678ece1da4043491d870e501a48dc1b9162d0f0e01985e70785246603294188c5319cc5a045c98c521724212841922a1245e07480fb1e3924560dc8c7e81cf039c8014913837230ea488c91112261ec43d38cda9227317c3d18c669223336466f87ab18c923460dc8ba8915f06e460b46678cce12b2439c1b917d91e660dc8d5c8f1b19c43378b8488f706e455141cf837231620e6c1b919a5070e66a81b9839e070c57a88af039a11ec0dc82b7162a1e643e845a58f1a21ca0dcc5a503722c22449c09d105921ce5e186a91781215618f94b317d502d605780b48e9b1d3458a47d186f6530a3bac7ff0ac51d860e08b1a8e3b0cb476546978ace224a2cfc91118cd068e1fb82ef00ca068a2b3c121024a2bba2afc1890e05121e35f87048373121c0dc44818d2e516a0dcc1c3163612042b381b90386157c55845678ec2120623d848110e61f9c45781c309da167c42a871d162512060dc8ed5038611ec3ba8481018a0bd4572448190e6070c3ba88550fce1204572856716251dd63628b228acf11ec1e3837b03860d442b382f5017a042404d814b034e151c3348775117a232c3e88b2289032c242408afa90e7070c23d887310ab070c0e78af48e3b1f041d182b7265e12c405582f711a21afc91c46b38d662154598457b8f1a1c721fcc74107f10dbe2bd836e905f1624417491189da238a036c0c300d91ebe3d78c5a89d71a2427543ad8b8e0eb2188c6f7062114b62968a7691830264460477d831e1df2487c11505591dee3b1877a90b70d8442d47bd831e1ef2042c7670109017601c805c90ab1acc42a41018d560402486cc510776311a46ec67511b9242e3928c9e811710647db408981160222439cd8f164120d602181088e9b1d3459145cb883e2e92145c28b10690fe62e583f88abf0abc43944418ac2157a04bc669000609c2040c233017e110404b808092134684364420b8276294a036c20b00d9241e90793b691e310348b048ed9f863d4427b8fae8f371524a2f417782ee1e6a46bc6490c9e021a16cd3cb05b20a0a468d22f0a4d0b6613f91d323a218ac16c48c1845a0d849df48bf80d20ff243ac23327d521ce3b088ae8c37186c7a846b390e61acc3568b6890e72d6c3558b548a3b47cc28e485f90be1c12369c6d30c421c1a41acac105262b42419c3630749182614786089037173c6bd45278b3a0e243b2857b0a4e1a2a409c8bf180d1d863b081c315bd1ee63a08bf6855b1c64156461586aa2df20bbc61502ee05ac812479b9eba3e740b08f4287fb0ff4a0c87e48f33051c37f45278ab215ec29384e88f1b1acc43a4761839e070c5b98af48e9b1d04572471d8d5a313a2afc55f118119f604e86911cf219f2145c28b11d916be0608369024e16ba38ac3890b3a325437fc1270211163e9b08cb6811f195c047437186e2163a258c7c10961091e1a8875f048d18a62e48ed88ba7)) (q (ReplayFast.packedGroup 6 0x241c05f832d061a1d5495983a3230a230c77984d70a7222d43fc89450e9a2d2c202841d0212151c2df494586f20e7c097830d1de6230c4a281ad16da1e8c5b54945917606b4362cb3f16be1b145b648b5920e1d5418988b50d4a06bc3268b4b080a1d340d68b5f167e0a7c6dc8b6c916b22d4140430d861a1e846c8492d90fa24263ae81ad11274bbc590487da042059479f47cd86962d2a20dd01d02ca3cea1a8c12f09923bba186c7cd061a1f0c6c8430d861a1f341a88ef30e7e106c43e889291d3171c8ee487d835a0d423acd43521b5106e3e683511de61fd447e87cc86a31f341a888fd16350d463e6887d06f2230c590830d0e7e3bcc55e8b230836233c8d483510daa1d644968b0091272db447483790f9a230c7798b6b0daa210c5248b2b0cd2224c48448e99de622f446588e8925b1f342bb830d06f2082418f8d9117d60cbca60927923a2089c37793fa91d3472c5ab487d888e2b7c3e68ef3088e185242ac8cf2352260443e88d08f9b364442a831f0412004c1bc839b065e530411386fb0f9923160d68b2090db446c36b911c90d715e4009481f835a2db2406c1ad0eb91c6e4d081068c2b06b459c437f86a21852186c31f0619054e38d8dcb02a50c361bf92a7065a08241864347868e20340d68802868f0d1c5d78673193d2076080894a8897112c98593f109391ebe31294e48e5b1d8c4a241e383c61cb23c1c17102ca409234bcf4302ba3d722b3c6970ace2b6238acf2f02fe40d2389c121024a2c4a0f1c1e3008e3bc22c7cc1b0242163a304c1c11259150e38986d70db6462a14ac22504520c1414a44f18c8e21b220fd05b02e23ee2202c405081610048ac4405a29a105c8b7436b86d642c4898816b1f5d0dae1b5909b02da3e4a1b5c16f03063d3a042c78123d202143c14355824625b214ec01308f509265388a8109e22a22123c36104ba21ac12c4101932601f600981cd048e1b5403e837b063e101203ec24711be01f40804247853a0924123944711a10926a0980bd265e09240a5429d929a11f44c0424980221c52123c4fd10e60ca4a0980ad0f5e0a744a6867106aa091c1b5897b1086231440e934d0491091e338835504560a3c20f860912be207c8d48543048d1ebe15789b082031b543b587cd1b561ebc4b18959159225542c683550ce204023d7cdab0daa034c4c487af12ca251c4c28a5b119e46a452486ed224d1ebe36a80d31312253442188bd11961ebc14791268f5f25f46bb894880fb1e8436a87af00fa23a24d8cb73115d26be3d88c9e935b430c7e6815f20d126ae4d5913b0dca44e24d5c6d70db644da4d4c98f08163ef2481c04f08e250c4481498f91e210842048fb091e3109421188f0928b1d94488803a927316244a24903881a263a0dbc90312722bb43568aaf036e2b2a481c903035a070457b86ad165924ee49d890309062bda49dc93909062bb2441c883156a07045a045a5927624e4576847d156a06dc575457b8af61694631496793521acc0db857b12cd26a64d4818102ce42ea4d4d13502d2427a4d3c1bd021a392473349a589ca507421e49a38a92514243fcf391e823cac2f489e110fd261e97b86ef07b91d5e87d90fd09ee421a1a5c757082e0d2a292c52524cd260ea5382e10bfe261a4bfc1b703822af24b3c90315e524c649c8903838206b45a348d391a6167a472c931243d220e0db888291c704f409c8b4c91a707043a64883835a2baa410c5c323ed1ff65f086a917e91ea658a8c5303622d7a33dd49f1a8619ea3abc757083210047d847579f4610348a24713a32a1b948c7457b8b4a15ec5e3463d868618f233dd46507b2220c389454b8a964ff22e5c54b27e516de2ca8337045a08c43fe94068b1f306c0928b1082631284254813089a715e426943298026073214ec7a105ee01f436a84fd0b6d01f63af859d07121e843ce86a50eca004c0c686d524a21ea448d891309fa36ac39d818706ae21cc46880ad00fa0a3c115836b06520a7414f834906b622ba20ec67b26391046355858e880f101c78a8f82880f101c20e84112215167e471859f18a916262c485a183822bea2c4c915030a311a2b4c5b30b4216b21b9c6ed2249061616480c10bbe0dec8c48529030a051c2b486ef133615dc36a91a5021204bc075869f06e60a3c4cf86730ce2327a2b4c2c9030a46240a380c10dfe09d613a8483091632421b9cba308fa2e7213acc7308fa31ba0c2c6d50eae0b2405685df06f614a42b4899b030a176c3d08589288e0dcc41082751626328c2e58cc09043239458a42759586233c46991a9104209d45d791a509e22df2472ccc9194e107c5d3458999be332c66187e7234a30820c2c5891b561e840c28967196d0616355890311ca2b0c23e88cf193e325c8d484f1180e111c0c28c2e9207329c23e8c988b1325fc4818ca68ad30b2405685df0a5215a42ed8dab0b1225fe47289039206259e23e8ca092070dcc23e8c9f16022e743d1841e91cb32d465b8b09120632422b4c5690b1331ec2418ca68ad31e842ef852911ca32d465b8b090b122b0c1ab88cf0ad246a46488843288e2e8a472c7a1059202b42ef85290906322c6468afb06e6107c23e8b93288e31ba294cef30a52266c4d18be08a5314a42ed8ef311c914a6779852911cb259c4c145299de62f842bb895b0f863bcc5fa852917d2) (q (ReplayFast.packedGroup 6 0x9e69e5821d060607ec09b831304fe10dc13c8281050a25dc4bc894307f20ae495c801312810a161408279043a10dc13f830300ce0a140c685890b664af42a682ab05920dec1cc815705fa48246f242ab8b2e1b542b44285843a10dc13f8b4a850309e410e843704fe24545a5858908ee02ea13cc303043a10dc13f81fb026e24542d9831304f109fe10e822284f31e84642891518f630ac3df83f9191901f6258807d12a5097e115828f287508d60468235037e2c4a11ac725037e2c82046cc11046a30346088adf0246061c60f825f0ede1e8413c856b0ebe0edc2d981ad0eba13ec47f8c0716fa10ec04681970fee161c2bf84790a6e2ffa12fcadf101a097c13c8c1f182215ac1db84fb11fe301c5be837f10262b7c4638123011a52b213cc25f04fe09e43ae425f84be2b7a13fcc1b076e061456f81bf14e909e60d68ade84bf07043ec42358fb2097c392823484bf070456f423583822c82119cc1b19b21c9465f41f5842a07d20e7c1c1039d077e99780612825073627e86c6816f073414e80b7249d03160848651020e1c1438380c501820a1c42040b792a6077c0e680b7002611ec1af81bf285225d205bc329016d077e3e381cc8367052c1858028835f3dd42098f1a822b40dc372903881bb02043e5837911860d7411693d901ba096410c9447124a0a0206ec06d28b204bc116835d01021f2c3d0837911860c3404e80dd105206bc2fa8115007610e42198537120e041a08ac379061a230c04087cb06ba51649ec806d025e027406e81af0b8e19a4001822d0692243c70381110cd2000c04086770b4e16a434e40dda7b2027404c806d28b204bc116835d01023bcc186837904b61abc10c828104fe1ffc4d080c311920d248ff811501b906be77986690d32000c3b482850cba3484434890f01bb190433b406d80da14cc04085a70f4206cc1ff803b01ba4f64116835d0aea0c341bc94590b72041c10a80bf120e0d24a238d95086a158c1a5821d11a901b60d983ff01ba4f64116835d0aea02043e1837911863bcc186806d0b261284a48843509c61384169881b1b4a1c7c41c91fc80db15d404087a103660ffc01d80dd045a0d743e187cb06f2230c779830d035e0554a2c806d042a0d246ca944703be10d48ea84e083bf0ffca238435076906ce06e93d9045a0d741bc88c31de60c345a585750a721cf44d185550aae0d2411984e303be06ca119c3cd079e0b0416184e4835f241c16c40dd9de608cc29c8b4b046614e497b830d1de605540d78235067a0204083810904f223cc06e834b09ae010ca0588c881bb1f0c3e587a106f2230c06e945904bd08ce1bc81af046608d404087c30f96230c779830d020e04240618279055a2d2ca2c82aa855b4bdca7683cf078e02a2155d2f70f420ffc479822301ba097e97b8755097a11843fc4223931e23c44d48fae835f088c0d7801f002238e20d7d2f7061a3bcc0aa8223035e1c6c1bc88c301021f2c2ba87a128b2097c1cc8107120e23240848677008614e401d87cd23aa0d2415684e884bf3bcc0aa869f0ba603cc05c8315187a097c617429999b6431c61e4223a8b2042426892f7061a3bcc0aa81af01021f2c1bc88c3031e1294a0583410556088c20285530b4e23cc14c44d18b721bfa25ed2f709a110169d0886f0e690a666ee936b23aa1f32111cd83274212f42d38270835f06bc97b83791de6041c08480c3120e00fc0938129080a135c29c822303f217ec3e64223835e042404084050b4e041c4d087a10a7200ec26484550186049c1bc87ad073204a401f92f7120e0b4418687c30eaa11143e58ef304c6035c1c682230742178414c846109a31d340d68b5f0d8a1ee459d42998eaa0a643fa874c853301d44ce899916960a64412889926f208fc875840d1ed9118603a83738dae0dca202c1af020e030c0848127021e04a401f83790aea02043e588c32922172c2aa8dff0f5a0e6420292db1b061382202c5470aa60f4c1d0c22928f608820d7c1af0211088ea6891d127f607e411141af807e02a400f9459025502061bc83a1065a3bcc18681af280a02042028577077a52642a5855102aa118408b8126880b02041868379035e0e84197839f230a230c77984d103b616cc083810902aa14e405f89070d4602a421980410ca21a7c202892d0172306c81c86f520e11346040837907420c34a0281af065e0e7c1d191851de6041c05f810901524bf402084d1043a485c140938b169613cc202c15d02e210147aa8f49047e3d12268c109020e02fc05480411de6089498787cc883b048409181ad166d10165648121035a2c921d7c71316f902061bc83a1061a50140d7832d230a020477981db020e04240aa80bf008600a405481170aa20ef2040c37907420c34a0281af065a3bcc41a83af010215dc1de80292932154426843af906a0c341bc81af07420cb477983d911760554a0588c9020d04f6471813d185906be1bc839f025e22ec2ba83a1065e0cb41d1918511863bcc18683af0eaa22d4959841d0b6616c426b853911e6251445681af0c9a1d545a584050c2a1d32456cc1b23a2476c2a3861511592516140821d06962ffa45ac379073e04bc26c85b2875f0de41cf83af025d10761bc839f025e15d42d88107083a16ca456c6d50eaa1d345648075115a22c220ec379073e04bc45d83a1065e) (ReplayFast.packedGroup 6 0xa34a6742d780961204009915d07ce16920dec97f0acd043e00f801901a901a60258481002621ac1b28763031a177c2cb80bd018204242d880eb01320dd403481bd066a067c16b878504aa1dec08782e107670c8c079c45d01e50b5e43583650ef2096c30281eb24ba07a439c41eb8ab2110c08b82d7259506f60c680130bb204441b64069866e08bc8de404b809601a426a81ea8097012c12781bd020d0bee7cb904502f244ca160c8d70451093e00987c9074506f60de81eb821221ac1b2809d076506f6009886b257a06f446081bd0026012c3b8886b257a12dc8ae8365021219e416889a71192034c4b341bd802621ac95e8365037a026409441bd802621ac95e804b06ca042404a809d0b5a19e42ab81bd02561e1400c810d04aa093c06a85d904f60882025c04b021104a60f59225005d012e435804b23820d941d9809900d2004c1f381071346269416088c90efa04a419142c1820e012c1b28069238202644358013134626943c2824f012a4af433480030f020f9c06a801900261eec160812b0bb20c741c5406990d60d943c2866900061e048e080130b4e042404a83b3098a1dea025c86b06ca012c26a944707660422025c60310d60d94084809d01320ecc0de83db09961cc4394824b06460f1c11182fb0432012c07580690ced012e9fb82a70602012a17dc365044a53e403582fb03ed092e00987c90b65012e1e38223044a01a4125804b0bb10f1e1b2821f11ae1a0c45c43bb8b9210e406443b596921eac5b643a5891603221a5c431019214ac27788ed0eae17c494a834a824732fc0918b1a82c305840b7816b1e6d0dfe60d831918bd0d7e4cf86d71f1205c481d43599636070462f4355894a13a21a5c34b0dc645940b690b48697444c0b6908e8683004c140433d90d615e4140430b83822c4a16cd2b908f604044c642c387c6032215cd04702e23e6a156c3f7283219148fb423d8e4e08f47f4823f1fe508f611e824321d10aae43181888117022c200840d1f51022e045914a852f244c18a88ae850b14b42a086a3025e0edc051906284ff53a47c8840d225509e61b187c50749088e21b822301910176385805c84db19941ee425788660d2c0644247877603220ddc36b081210347ca41b9898a1dca0d4c67f0d761c0a064c0c90b42311a064c1a9150e03245a58c85122a1f2c1bd83590bb623fc192839f15f6322c6378b930aea2ffc1a98c76835306fc57d40c78b2a031a064c5891695031e3e183bc8177152477c40a383720d544af40a19e6a3ca479688891e81027e13c821d0606019c0649201043202ec21c80a106821d8c19987670bfe0f241e683d10c061abc05181a923fa054494082e11d463f7c04f864314ba299452a87251b79028e10e80bb08720324050876707a209e41818067240206a410e80bb08720324050876707920f442ff830300ce054400f86af1c7102860508279043a02ec21b851703760c0c03380c702a2007c97e80a30872032490086ef2922042497b8107244e02a413d82770fde037419141bb8606019c063815123fa4bf40508279043a02ec21b85170872086494086ef292216cc97b8579244e3b0c41f825d1fbe06ec19087cb0cea190c34a906c8377087405d843704f2031c181806702a24a040508517292220fc7ef892e818f0c0c10e80bb04f203240339201018e22ac0d440c784f202ec10e8439086e145c28883030146028406380670192480428c821903763bcc21c83ff0dde16cc0d492f71caa15e40158047048e1f2c124c6091489091e72a8aa70d3e091c11c86430e2a21fc0bf86f320bd06ee13c80bb043a10e421b85170a220c0c05180a1018e019c06492011de6086412e81bb008e1bbc2e88e550af253443808aa7080623644cf41bb8606019c064827903524802063c3cb0aee4dac138884902990286181821d017610dc05182790a22145c21c80670192480405083cb26d606ec0a3814d018e21d20ddc30300ce054408492811fbe11ea051c18d25fa123a050c30300ce02840dd92fd02a2007c05141bb88f6087405d827901920c0c0339201035222ac72a40a1821209e410e80bb086e145c064830300ce480405088ab0cd6004c10e830300ce47fc0a8801f015208b408394d104f60d241ae82570e02254c3e987a50a8502ee10e80bb261e088a051c47b0146395209bc3db15260f6205dd30f122a09e45a5859b0176268c28d40bb8606019c064920116963bcc13c859b15f607ec09b83130e7e06ec1368831235206fc05d85b328b24bdc48287a1049106ee1818c2a819309e410e830300ce34dc31986310c5a088c064859b028e146c2a481bb04fe06fc2d6896084ff33944d1847b06d2042400989390132026ca7241bb8b3616b44b981c112c103260a881130a36164c48a40a184f20c0c050859900ce1b1c28e811302a1028613f830300ce0e1c1908765043a0a1497e91fd02a2007c06482ab020e06ec05082eb096e4bac72a8577154e1a7c201899f0de60a5a155c303050a09e42cc821d29a2492428c8223086e2d2a142c27f060609e4190821d282653443f28519044610dc2cc866b017509fe13c8599060609fc1be888108ee0a143358280850b0c0c1be88810eca019c8ff8151031e0a14a68827711661e72142c10705034ae423d427f86060c8a071c0e302022aca0ddc1070375))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c18a8139024a0ac41b840cf805e043c09640b38a5e0322043c2d912a501be116835d06f20d22024c06f0191005600a80e7009201ae083847a802b086c043827d002a1c0405089530093181c024806b0c6601fc8fb40a191b205b4436407f8b6a261a00ac633276e0054a538457010e09dc13d80e7000a0124247930f085208643038633014202cc2a8807f019e07e4129855a819f0a8c1628f468167115c22880050ac6129c3428467058a022a043c015294e039c10c80050092123c319860723e6021c05980cf08a24eec287810d0b361af42b1880b03f1043600a80cf01a220a408440cf8c0e4c3c0738015294e021c05984290c664edc8f98633019e1e6c51b84650a3e10fc3a440cf80d601dc10b80d4816715dc22c81ba810f47cc319808702924eda043c049091e0054a5380e7000a18cc035802900ee021c42493b70143144428b8270810f15dc0dd401581ce0014024848f02de060c2668087037a0052043c183099a05bc0028049091e4c3c07384290432181c10d808704fa09ec13b8209058a07e4050807f891e01ac01488c900fe11ec094856281430b14002810d0f5a0934128835d0e0202844d58109154d028605080b302f6306a043c63300d60014024848f02de060c26691f709be4c3c07384290432181c10d91f30552021c0de8029019e03540f982a70fa24af42cd814f03f20404a7e868f12a506f603b807f0ac604a40ddc10908f5060e10c930f085219e20bdc319062a30920b7d30f0852086426e867882db1b6c3729120825318cc035859323ed039e987842904323954094816d02d6245c073416d82524c3c21482191fde03ec884816d211905ae168867882c303a478c412981f24c3c214818101fa3e0a091c25727de1c12082cf2f01d23c5a075ca7f063229d2045c08b02c2186a061c6ab161902c600f812a810b01ec0428442812302440bf81691ead024685d81651f81021603f810480d353bc908404b816210443fe401b802621ac025801b00d20214a29408b82f61b440b1816d1e61021600d80131346012c435801b00d213841dd801322ba021404583c701924af404884751275024600d80130ef216ca045c7290f250216025801300360214061808b00d221ac1dd869322ba0d9407580910baa1734329880129da02646b840918776048c27087290122235c31281bb0191048e25184f511ae0e82075c01322ba21ac69d873103d2168c34184e107421c6416040c3802621ac00d92bd009612048ae8313049e1692059c6ed0dc643140b7918281431ecc0c1816b21210216042808b80d24bdc009408580d2004c435801b257a0d94013815525e21cc415081e905b501a6025801b077601a4042840f020d021600d886b00960eec349801322ba01a4312865304964af425b848106ca1d8c2c983f30b56021404580a10f7a175434183c7087a216c96540a1842a03ac0a88103025223240f7838b237e02ca045c01b002621ac2c985ab00960eec349915d00d2189432983f3257a12041b2812f011603ac09681290205022e009859310d61d8c3de810d0baa08c404540858036004c43585930b56012c1dd869322ba01a4312865307e612043b180850f7a1b9c15385d5046204bc045c3c714d1021600d801310d6164c2d592bd06ca03ac0fb810302520aa43bc81ca80d321ac042804b003610c4064801307ce4af4034812f037a13ca034c86b010a012c00d84310192022c00983e707761a4c8ae86530c4201a48eb92bd01ae08e40f4946b063a16b42c9815512620d2c3d440858096006c1dd886b0d26004c8ae84310ca601a40648407257a1204a7781e928d60b4c18e84f3010a02843bc90850dea048a050c86b00260d943b1825b0c7a164c0aa8676810b006c4d180128037006c08340698c66189c12b401b8efe021403480c3017e004c06e88df009600a43be801b0646117407981550a6e142c04ac27f0191006e03480c3017e00a400d8095042a0d94116804b090221ac3b182e904f602843de84430a7a158c25588d711450286034822d06ca1a0c15940858036025403480c3042a02fc11688df00961204009886b06ca1d8c09788c105fe00a400a8e9f0ac6110c32e843d03d6096a00dc09500d2030c10a801306ca037411688df10d615442c985a723d21e0408480eb04aa1df404285d904f6055400d8116810b0d9419a82a30109025603480c3017e004c06e88df009612048ae886b06ca14cc29c88f304ae1a4c32985cd0c42110c6ea8155012a169c3c0887b09b20eca04ac215009621ac3b184c709920d54475406980961204009915d10d61d8c03485330a72104c12b86930ca6173404a806107aa165c05e819f0212110c8de80ea812b004c03485390192012c04a83e709b213cc0ae817105690256435804b04ae1a4c00980690a72457432985cd09021d8c04a82150b4a165c05e81a70212110c19a80eb0992502a04ac04b0026457424080c10b4901a60258069012a004c8ae84811186169204ac0a1012a0422050c33900d2043c02584810026457443580d7047200dc06a8a57009a019412b82d706ea24a423a824f06ee042499182550f92526429e83ff06421d5406980a104ca1d3420e81ad0d66407a050c16502ba0282132d081215a09947ad437590d61a4c00983650ec616543dd91e90d06098422187970ac6) (ReplayFast.packedGroup 6 0x2572212c64f05b6108e626842183822c2220ec4190dda1b5c88882c51f11021e2fc85f50bee193432785c30f42021ca0f8421074a0b6c211841d1925108e16d82d7084a2a5a210c64d010e17d42fb87a10bf2193c2e18423084a2a9c0648420884b23d40ca876d0831108e04387a1283e32cc16c8421993a10762a383bc8837163c119906c8833106415082b31f4910668a382c51f65105e38283d39232095a1d4c3a925c6170c1e9801724211056a3980708807220c3398ac9038206b420144119e720ac479a440d858a429a205c165217d0eae7e0827f058a0acc8bf915326b245920f5c1eb1f7d0bbe85882b31ea107ae1599162833b3f648c782b3194a45da066c1eb098219640ce868d07560332144d10327b60bbc144440988120a841598fac88133eec162914e880f0b147e341b183622b22202c7790e21100e5938629168d06560ca914b05663ea20cac2c5032906c659581b1171110062b3812f0fb2411a1f9c31d05bd0dbe1f9859729220e0418d81a70a7a05141b743ff902e1b7405443fd83822c8a1f9c597070249040d381450b5d0fb67eb816502e2432c8398d47245d0f8e7e7817d02ca05c489d90c520d6351c097831d245d0f4e2e283d308850f664018ac90ce622c21e8cc650f1a0f445c343d5883605c40ae8f5487a319c446e8c9c879f09fc8c043c9879245541628fc48793043415a8fac82df05bc62443c78c4a23d21dbd4af021103c611180150775028e35180a3025e0edc7f180f120790f0645f84bf07f90d2e9b58108869316743e083c1050a13ac16a431587aa041a176c22b051e1642173cd670f6e21e4448429581f61bb412640598c2e11bc371805880f3175403c889484f31d740da8694849f199475b41e98b8239ba0ebcfab05423ee20cac2a11f6d04fe0ca81e881ff075c35d865481ef010c12b40ef854e0ad47c0405980b20bfa027c04f1ebd01ae2c98d0c809f013c0bf90d880b34a1c1a5404f9ebe0b9c035853901ee436c02786e521ba016412b88291fce00b486b861104f21b5407f90010dd6089202ccf5f00d603dc027827905ce14dc214816520f624fca0c404f9ebe0b9c035853701ee436c077900101ca013c02c90d7085243542f3803327963d7c17380f721b64344309813180e24ea431c40ef9ebe0b9c0358537027e434407790d723ea059483d40ef81de3f9c09f90d11ebe04c4173806b0a7203dc86d83e10c22015412b882921ba178c31c86b911160a5486f40ef827e43447af813105ce03dc86d80ef005a093c86a842921ae184402a82ed00e2437c3f0829584fa5344939829506060c5470990e2827f03dc0fd82248263434c0be8f5e80d704c486a82e7027e435c7af803301ee436c2f3806b111a479c1a484af1ebe059483d850b0a7501ae035813f21ae03dc86d813121aa179c17383c721c6142448c943521be183431c43c781ee436c09890d50bce0b9c3078b5280d73d7c80080e500d504fe09880f707c2095a098cf5f027e0b9c7af842921ae015407b90db0c220f1c2768535062a216443b83c9079e089413e94d1052a0b94181831d21c641ec995815f21c2409c3518047246604c400987db0a410f3e7af900101ca11ec02c81030dca20a486e43c985ce3d7c21490d700aa03dc86d861109da0c5442b88650a6a50d486f895308de1c041a5882901de3f9a1e3cf5f0a76135c0b8902685cf03dc86d827f1ebd084e02d82f10e8503de7af83c921ae03dc30f90d1043a04fe0be90d281ef0f2486b82b3079e192432780f7085e43540198055027e084c17f83c710b9084e01982b300aa11bc86f82e704260d0442883c78fd203e403842138bd617bc86e90e10cb60984903821312390b9e23f83c6827f0f2486b82b3079e14e4324864f01ee10bc86a803300aa03e403888a50fc61f8486f91e724e604fc1738341078f11f41e38aa685cf37c42f585ef21ba438432d8261240e1de469482e70d450f3e07b8086879b4a1c1b240f78792435c159842f21aa03e436a824d079a437430b80f6879b1b54159824d21ba1bdc86f846f06964a1c09f43cb801a0f721e4d2ff20f610b47af82c502be435499f9026878f3d7c083810902e2059481382d120f50d362098106853f3f24159916c84bf0a7c1a6825e82d305a485e81651f8505a60bf81691eb50ece5558a91148a2a6c1a98a62875b2d7c0d68b14816f004c40e80b6874318ac1fd438b8446135412b43778bf24fea109c70f04250dd60598c5086e34cbc05582f7282607bc3ba407187fe01c21b2c3ff09290d561ff849c86970ffc24d434987fe4f1a1a0c3ff24ed0c561ff83ec85ff0ffc94f40c9891a0322174c48501910b6e24180c885b311e406442d789260322162c41901910b0620b80c8856b108c06442b3881a0322158c40b01910a9e20480c885431004064427f884a032213dc421019109e6878875883670e040d942778f061a5a132c55d0681094e206890284a30d8c33d424f882e112a126c0330cbd092e48280128463256c08042158dee24820fbc5d5075907b619e81ec83e74f8c00941ef8a2617720f5c279068106160c2810083d3134c1a041d98a5204020e5c8f9002506f639b801283770cf475341838ece07620bdc7bf003905be65087a7193d05b665283ba80330064397414f804e4bc20a4ce030449043620a80c881cf)) (q (ReplayFast.packedGroup 6 0x1fc400542f385e6002a27dc8fd001513d640a800a89e723fc00544ef89f6002a275c4ff0015007600e800a887b10f400544e98dde002a272c7210015138ea03800a85d70bac005445f88be002a270c545001511ae235800a84df09bc00542118422002a26fc5db00150ef61de800a89bb19b400544d9a722002a269cefd001513468c4800a85930b2400544cda842002a1f4c3e900150c96192800a88eb11d400544cba992002a263d3950015130645d800a897f511400544b7896e002a25ed2eb001512c658e800a834b069400544aba4ae002a253d2f70015128e2da800a89434af4005449da5da002a24dc73d00151256667800a8927164c005448f8b4e002a246c5330015122e29c800a890f14dc00544858aea002a240c7c5001511ee3df800a8877165400543f98f76002a1e6c59700150ece3e5800a87371f24005438d8f86002a1abc5b300150d262d8800a865316b400543278b56002a156c5a900150a762bb800a852f145400d87b4810b197404242839232041a120d3b727960a0a115cd3925220b5a106c46f0c2e0bfa105c00b03fa11ac21794908403002c2c981090136041c36a825700fe116c22985c30b8a0284120844a829b00a4442814d1c8107f600585770c4209848d086cc83df002c2bb862111b506ce7eb86e31f19068ea6b800a82eb05d40b88fbe8317224c0464187801600ec3d0866c82b71a8c0aa869504164282064c0c906522a42005c00b1319052e9e58256829323843c841478402089208fc1070212046e03b8d6282031b4c38140c58c8e121a05bc0ef1f060acc889407d9f1e09fc159911f194a4462011d19f001a4ffa009cfd5056645d2005c993257211ec03e8199016e1d7c46f891b10e6061c1ab857312260424041800b045626c409088370fee175a005d2b908f6002c39d87d1028e0da43bf88d08017246c4c9807d00261d543cc92b908f604044a98199016e237c1c6837b234a21cc14b8913004604240628149020e020c3d080ad03de06cc11c81710242057408f811b1f1a25c44b4895112d625bc0a5829b11de0fe421d88cf10460c9c0fe818b0015008e03e837b00261d543cc853f0346008c8b382b31f85052695c847b0202254c1bd91a5288e0adc1a4807d11be194445b91f302920ab2009c993265e077c03e92b908f6237c363810112a6004c14e874f0f8208341d98887018a48bc36e815b25c20e6a1d9c7c105ed0e9641a8e6e8737149c705420da82602f43e080ab05aa083432691b104490e1e1508f4e808b0884113804529b50dc60bc80e501f63ff20b0c1611e910bfe1e682fe86530e940648aa685eb0ad4153810d1f3d039e04391d68113022423d87cb15222ab453c8595152e039c39082d881cf02245568a9708f60bac537837d0f960d5c073839f14e9039e54d847b07661c9407388ff14a5022619482f5154e0d5c0d6847b0f962a442b88a5314f20dec47f839f011229d409083b3032e22ec3fb87f3153d0ca623d82f511fa2a9a17aca9108fa2a5a142c6db0c1a0d5443386388503090c043838723ae12043cb4243810e1dda0e1c2431e1d052e4a88a5b12d101f60a5899300fa0a020a5c28113260c7c0a541b38ae6175c0e187f6829704044a994f1088e237c439838123920e8c3d0832903de0bd405e839b06360a144748349029606cc0fc82171a9e008c29f82ee8387232c4ca81c285df0dac17782b302ce3e521a4c0110dfd0a1618d871d028a1bfa0f7c1c310aa26520e7c7c503e61a342a5940f085e1c1a09ac9190f5e4eda07bc1071052105a051c0f70211004e48d81cf07121f04051839f0025028e0de828080271f0417b859d031a1d940518135265e004c0f7834a814736142ce838908f6271405141358b3a004c09a8349050a0f0429d843080271f042ce818d0eca4ae423d80130b020dc2241c08727f5120631086b688f311f455344658eca16742b1446388c605f40b98f2e88c73df40b8902e88c3095c36f822288b3188422bc0870ca5112e22c85828887014ca5a86b085af00c403840c985ae032464e44399e0a1a9a21bc3a3122110d661f8c270f6230f2109c61d0e16084a1f7c6d90cae09ac30c86b480bf017c1f744278a0e0fd2212c2451e210f9e7a4815d1e5d0bb62e188f4838b19bc49341198f76507a071c2330329021e043864d0c9e038c64e82d91961038e32680870c9e038c55382e91961038e3268087088a17ec32785c301ae038c47a81190542071216fc23f0d4e09d62138ac8838b09342f08f811ec608fc01e86a7071e201c131889b126a0e747da41198c9e19342fc85fb010e11142fa80d71e16038c2e188f50bc20464159910b21ca08fc018838f0dc2098c403893511360e748a4411992a615dc2e285c31efe3d847cf823f174211bc7d388db1e46532449840e38bea17e432785c311ea1062043c64f010e00ec2fd85f90bea17dc1f3876b084a09d42a3877308c63c2c04181c5123615cc17680091492231c3ef85d70232377414282df0642038a176c2db0ce225920e2c0870c9e0b6c1f384250bea17e413a85fb1e16118c0418b091746210c17688c703b22f843ef8b4300da0de48d28ca3038a303213ac64f04e9109632782d705b62a5a1f3c64f05b60b5c2fb8425086a11ec1f38a98886b10940c2864f05b617dc21a83e7161606b45ac44358026) (q (ReplayFast.packedGroup 6 0x2d74123802d820e2a42007c00f006a01a402b806b00e64c3c87f80090126483424b90bf00ea016c408921d01be124c280848d02be4daca4f90651fea43bc259802d0bc2170c0f29211055e192a06fc093241a42fc19484d702be4192049c2b522f901ce0358ca5242e00342538e6e80d700d4035400f806a01a4004800f00d7455ca4782ee801f1d6c249832b026e003c00692110216170c1eb84db03c501a676b8e990bf2081202bc0351f4a3f1c2fc862500ae024c1ed4057853a18942fc8d230012329490b930f05c6124c0068f791e4a0f74246806b08a60c9c78980df0b7a01cc02b8fce806b09fc7d2803504f63efa01ac2890a1600d4a4183d4806b0a24246949f1ed217a42858f550a1201d4280849309da348c004936b1e264c3c01a8f7900b6204490e81e5055e084c7e8932700d10a262348f7908263c94906849727b63d5403a8fcf05e209cc2398c3305122f82195c3a924990ca61fb83f50b860f2a177d0a902ca3e9216ec1bf15c9099e13382b105824132133d0550542413a11dc23b056209fc7dc423ba2de0acc7e541f7891e04ea0ebc1d7058a0acc8a641c98b86115c09d800104ae05b428d853c83633e047d9823f1ec506be8b8827f1f7506061d983568003000408340ef81de0ad41538fba81df3f141599168816f063c252936a81671b8c40740018166035c1ab8835021201dc946816d094207dc11193ff088a000436a86fb016e03bc159911322c645940c090fb0436295c873826300620e3a0c0c0b3251a458c88980d70392014c739823f0722439c10f913081df035c7c18fbf1f823ebc32b861708de126443088a107de1ad47bb826314ad02de059810902da07dc077835700020ecc41a822327fe0274250928d056a0a9c7d981b1047e3d8c10f81811f250006059810902da0ca424981f7044612849468077015a035c22c84570c4e0b7410f823b006e098c05b80ef035e000415a82a71f6a3d8c7d986e3071d02de059810902da07dc11184570c4e11641d58109016620d40b681f704464ffc04e928d01ae02dc0f586e305de08fc1c7800104cd08ee059810902da07dc11184570c4e116441a93ff013a0ca4249928d01ae08ec0d783ab016e07ac133823f05df3d9415990e684cf1b8c5d08a5108de43ea0d7c0d701de0ad415381af1f6a3d8c1338fb285bb02cc084816d03ee05ac1b582a705dd05b6242829d295d02ce05983bb06860bd2059c3bb0a260d5c37e852b016605b417a40b386ae0ecc05983c70a8907de1948493069905ee24981f709e21aec0bd879d066a0cac3f5821f05b90a3e1478b8884070f341128229040648021d6c02701150d0e312845685030a0448841c591060714498425b86620d0c4a7825b1d8d04ee2608357091612ec1d684c106ae122c25d813b16ae04ec0d68b08827713041ab848b0976152c2928507069a0b0c2a8813b035a0e8c18f87550e9a42da2a8c35709160b0c26084bb0a961494283834d16da15443aa81a1167e1d0485b45519b22152e26083570916152c25d892a8a9712ec4bf453b8cca0f6a29cc2c30f5114966c8815489770f34203c3570692121429e438584fe26b2185c2c1080d046608c848d0212041c03b801b01523b1c1fb80a2823304240838077076e095c185853d0a4a0462185c077003616fa08cc33d0ec60194085941481e7129429e401782321bf400b80f3091a38c412b40f3802e1bf40798256828b0e040a284ba81e7046429e86690006123c15687a100760c2c9844017802e483408c4017870a005c3d08119055a1bf407985390a76095a2a1d10f0562442a29dc669000600ec04294148a730e1407980170dfa0d3412b44bda14a0ac48534385802e1bf407981190f4200ec156848f07660e12202cf4d05823d4a1c2c933070a095a1f5c17102ba3d62079c0170766046424794830a4e38c41ba84d51266069c1f583810fd603ca1f5d2df034d005e00b80c886171314007853a802f005c1ba830b04ad005e29c8119091e0ab43d0803b070a005c1f583f4802f1e8401d8119055a123c1c2848d080a005ca7394151a8e499a202d21107d71ed41cd8932870b06340d281a700ca104c1c283eb2829046608c8543019104662a18405052e0c2c47a8118880b487c2ff928d0a96150c202839b07321c8c34f44058a8638c424284bd0a2a10122a1c6fd0a85152e38686788a87088c1dd816d1c610dd641a930886171bf414b84568233150c08c40b381660c2c1ba42f585ea15162a28fa105423eba0b6c4a70eb605b22a2c2b3058a450a2a1c27b054e04348a2454186aa4fc469c407f8bf201fa16dc2db05d22a9a0c8c29d0322470a29fc5fd23d900561138015045114eea7385628a730a5c47a41198232450c158915082330a84160916080170464005436f86de002a29bd1eb001514d6a0f800a8a67248c00541cf839e002a07fc0ff001501ae035800a825304a4005452f8faa002a296c957001514aea07800a82f705ec00540c7818e002a05dc0bb0015037606e800a826f04dc00541e383c6002a1a8c351001501b6036800a8103020400545298bbe002a293c8e50015146ea4c800a80ff01fc00541db83b6002a28cc54b0015145e2db800a8a2b268c00545138b96002a288c99b0015143e2b4800a86db0db400545078ea6002a23bc477001513fe49e800a89fb) (ReplayFast.packedGroup 6 0xe3436441d98926121c19341d385623d4a0e7c411039e0acc82a41cf84fe10420dcc901282506c602183dd0b8e1414a5781b1020e061c030894f26d6123c0dc41c988a6124c083818700c2112a0dcc04304da07220d8c50b07f6170c06c41af880a09fc20641a5870e3d320cdc1af03360acc7e6419b856206ba0cbc3cd0691054e0309266823b122c08ac48d069903862a182a10582445206fcf73056643e206cc83507b9029e053874117ea237c5b640a7977e237c59f403d8012003c29e803d01b253c405384090a360cf435181950eda23143ae40d9801200f405380b30812003c06c832308ea229c0ca876d193e0b6465a40d98746117404a40b38a8e0ef2053c03d0012189422b80d90e0500f6004810728fe00241d28483001e029c056803d05420acc7d3865708de120c7d3863f1ee6189c10e84571f2212041d983910d461f640ca403d874a02b4241800f01ae00f48a48f9f006243948d8821b29b643e411c80b28063035c018823f0dc2203c40390f9104e0a6c10e86f0807b0e940568483001e17ac16284491f6a037c24083b30d4606543ec83911f261d440d88f63073a00f444e889f109e1f741e281e70e4a242ca2d8bae81bf0e94084800f01ce115c64e81d70c16189ca77945b01363dd40ca94db03a61c2c0d8808e815b02b415082c51f0102b67bf82b32215029e00486d5001e1bb437486d70076029c22c84571cbe449c31280750839029e00786e900761b9437680a11f0a0b14159910f222a4f6c08383b727de0802041c0090a7900ae35182331e7d0026245812f0916121c00481a50056020c0538107015a121c37686d70dca013c7978d091a0a0d7c7c284630bda00e410e8919085e3dc47c08f7f089234e442388510d9e1f749a0814124de097c0f240a78916035c2c78f2f1e5617b411f80e11e6610a42178f351e721a0444788270ec20a6a041c10701ae04bc04180a70dda163c79c85e301be327414294471e7a119c1e940df888a1124a538f32814f3cbc7c286e50b1d020e8d8821f29b6006c35180df04661bb4231402b834a00242458083236204bc053802b085e536c00d86ed022900ae2458083236204bc0538107034a04740158256823b0024243848b0852019448c80a1022a006c41081f8822b163c3518233052a4142053c0830012035c0b88463043e04541269031085200aa041c1a50012122c0538083009e066c0a9858f207a047435141538bda00c4083848701ae0d7c48c81b900aa01c43f191e7243a49bc339834102e240c42178114826b05940b890148107029c0cd810901060694004848b02e21bb460d813508ea006c58d8cbf06fe15b41a78bad032e08fc15e41358916035c3518135049a054c828805508524162053c1a50012122c09780a70dda073a053c1a50012122c02780a7039f08cc08ec47506b1029e0188107090e035c1af89190372015403887e323ce48740538115023a10bc81841b982e240ca0d2c109020e01dc0998429085e1c1c38083b30056353c01091a70646083c13e820301a9054e01886e1100a0b5a09ac171205104ce24386510e02042e141825681c311242a040df857205cc79f402b89fe511c23340098916002408581088013122c097810901be038409a848b00561a8c0048487020e174c1ea8077064637ec03082fd00520c0427581530226043415687cf091e04cc2b1879f0cc250643ff88d726d6095a086c4e312223f540b8907081c304d4243848b021a03841ea8081062904d60d28487020e174c1ea83230606194401087011232095c27f809d08cd037e01584870086026404d80df020e04d4a8841a58766369a06fc099090e122c0d280e101bd0696245802b0d46121c0c9906d04661f6414881d901bf009c1ea402b890e122c06b8475003604240d1810b0336174c1ea83230606037c0158041004e008446f80d303260f8c79d84432059037e083819b08ea174c191848b0212042c03b81a3003602a427581cf03263cec49886f30dc6037c835842f03dd066e245812e82173e1c0b2899f0216424a0c9c5670b1e0a4c1d7410d8916121c08480e1025e174c1ea839917d60552085c03f25b1038623a86a30422061420d40df88160b440b8906480d7331c65f8cd919b6127c3f3882f1836111c61e400f801e0acc035400f80d601cc0078419056a07ac99f817120ad01ae039800f083200247d98d23054e07ac035807501b704ec1d2409380864ffc73781b926d501d624783a5021220d4262936b27fd01ae007841900e63ecc15381eb267e348c00480750126037c7ea848f06ee3f3c23780db1e7601ac78940df8126003c7d982a703d601cc20c80df008639bc246856505862a5a06fc7a100ea0a7451b834881b7010c0f4409385d201d4007841900e63ecc15381eb1a46002407080431cde06e49b583cd036a06fc55b4075801e10640398fb3054e07ac99f93ff00863c4c79d80e127a501ce00780731f660ac47e3407384fe0acc8b5406b832628fa01ac17f20c1003e01a830b001d00d60078625291e0b8c01a806b0906069408382c51eaa27a47e7406b858a3c92034c48d03f21a8c11082a9064500d601a80d7194a124c31282e3242e036c1a4829d0be500d665284c10926003c1a4829d058a003c0868fbf25fe3d5431280351e4a4fbc02bc70308ad00d6056819b034a)))) (q (q (ReplayFast.packedGroup 6 0x2c040d68b5080931e8402684c1023e0294190812f11ce02fc0838a910092041205fc11f009a1e8426080a50642239c09780bf0c8e23ec0c080e9027a4bfc1628165203104f616282b3209903a60978f3305420b8c79a40bf823e1e8402684c111f607ac12b83bb024618ac76e82c9035e0e8c08f831f16a204e4617404d823e1e8409e804d03d6095c90f88fb044a08a405f831f29a101363d0804d0a7a0d5a052d4a3023d01363d0811f02762a442428325017e395403b8b45009a029205fc13b152204f47ef824f015a03a405f413d8eb6329423481eb0742134411381af063e04f20adc11f0f421254057815b152205bc9f7936d0be63f7a0b7c0af0a0e1d3c057849505aa13043328087025e239c133415b815e0df4270849508761d940c0813b0996125c29e88fb0a320e7c2a782d506a2239c043826682b302bc0ac411f82de047c3d080af1106056627a84ba829f32843d18c9e823f32744d78c4882370dc4261410b865a0cd413740ff81ce116400e40c3906a0da202cc8a900b2030c56640f7867a146a079c421189a03cc58481bf035a2a5c5ab81bd285204ec26f8dab196a0d6c6518c9117460d4c60640f38766108a05fc0bf05660b1480540bf9e420a8478f40b182fe418a045c4a901e5011629e8000807f1bec09d401980321bec09d803f00364e2c00c86fb0c4204fc04181f2807f0cf400c86fb0a35006600d938b067a188422b8019007e121c2458009037607b429b82d3063a1cac2478109020e01dc05483ff0022499c5c7403f8c42115c19e84e9096e006c9c580190c42115c36480d30cc600fc2dc94ec807f20d4043847500360f7c69d832305f202fc71c40198c42115c19e84e90031009e76392fd26ba054200cc62108ae006c9c58475003206ec0f685370e6219841fc8027044200fc28781090252213201fc36300360cf42478109020e0d1408d402786c606ec00d82c7023d0066310845700364e2c19e8009094200642fd821b03f201141d6401980364e2c3108457001203dc19e84a108ea006409782fb011620ec013819310123cc4215829502f1006600d938b0c42115c004867900364e2c3108457067a002425084b7029e006401f8103044209f407f403f807e02c405440ff867a1d8c310846b0d9633b446686610e3a10f42678563067e0ce418740f7801212dc23a845d26760882075c3d103820f62068c16502ba3d02066cf5b02e2408a033c82909164a32028c487091a0332021c0cd090e0024033804307be128c2299255000a055418e822704120c52002c3cd06de0d14083819f0d160ccc002805105c1019e2e181f10d82089418e806702aa237c90040cd8a7a142c12b81c9295d02ee4148256816b0ecc0ed870701ee0422057c159040a11ec05783230ca2056c21d80ff03de0c143008224815f194411382eb08f610ec05784870a6602ec28e40af8ca211ec08581d502b208140ad843b09ca0bac2b293cb016a08a414384ff019a02ba05ac10b03aa0bac328847b01a20564102815b087613943c386d501fe1a1c2fe818301d602d40c487d920220b9c8064189863206d459c418381a202d4101410b8ca211ec0ac8205041e042c1f483230499042e23d87050d7e1c240ad8669000610ec0ac820505d61e54085829d0d121a44346818903060d9c38b8440821711ec0ea815b08761394175810b0bfe20a40d583de8217083c23d8705090e042a107c47b087607540ad84e505d60c9c10783ba83ab0564102843b05d6117c1c4836d192a39446fd899082b3056c23d843b097e121c12380ab07821bdc0ac80ff0bfe095a0acc15908f6056c123845f01561aec25f8487110e08b20acc47b087613940ad824702b2117c29f80ab0dee1afc25f848707821a441b081d5054a260c12b424d8ca2056c23d843b09ca0bac429885f04ae20a40814247840a24a2116c4c703461a82107d227105206aa102c47b0876056c2708635092a0d5c1de84d9090e4b5c6c8888682b719440ad4179a25a3e440bc904082b711ec38340af81a21a8c22e815b015e080e13c9008840320d4a7641ef88f60fa20f5c3b30e09079e14f82b104fe3eda0f2d17b05663f7209fc13f0a6d06860f181e5034232c20f2c1a109222a5a0f1ca91193a122464841a188fa11fc5534145839e05740a2405b8c1e18ec945805a828b05140d041d39f5a09fc8ad41a79e6a0a8479941a58582430a037c06f097906860e98f4e828b0acc13f90b2825718849a8410f870205140d340e3834a0acc16290a480df0b0415090b280c7345408440598d521ab456a404d83c601dc03180d1005e043c01b80d514ae136400d809d009a019443881e700de088412a812b0956034c11086770a4e002402c91d5083a01fe24680e280df018c06881e300ee295c0f3887101aa0194026809d0036136401b810f005e0d7410f806f025619dc02c8487091a01fc3518195011b242404640598eaa01640f2874d035a2d7c0d081e99eae05c480f41e5a0e6432c0af8fd680b31d5406b81e5083e267402c93ff03ad07963a681e5035a09dc1d986b283cf0c84a3541e58e9a1e2440f40ed82ba3cf2037c6211079018ea2c80ed01ba0de40f1822d00c61884043876700de4a045a292b727b2087c18f8e07132e2bc427091d283c70d744e4882d045a0c4412c821b043e12d436186210cb6) (ReplayFast.packedGroup 6 0x95c02880e1050100760008107027614f424983bd1d8e146c0b6833d0a161424006801d1222485c0914013811a008c0ae80128047430416090aa8027419c1609050801b014c019800d002609fc011404789aa13e2011c2c11f5a18dc0cd80230a7a13b42848fdd261e48447bd932704263f6a011c4c107e9004e0068053006609fc31b819b0c5e18cc315803b1a623f647bd8fdd05821b6c7d680131fb6179402d40138b86173c26a94ef0e6614f41eb833d0a6e1144a0a400d8066011c7e68055008e3f34006845700263eec17180471f9a115c01186f71fb201bc793402d808233a2011c0471f9a003422b80131f76008c7d6800f0892015c9f788190059015e02380571f99004e1f0805d08121304923400d808e3f3402984570daa34c401d829d00e210247dd933f0bf2003402e81771e86087c281849305563dbc2b1936b00263e3c38180f5007210fc1c7828d236d01c6029829d00e1015631386210c4a188c7bd8fd91f760794178846f09ee0522006c00d108a017424984c10556041429040478066011c02a8409058a485c65284c102be351c8294071884e0d22037c47301e50156029933f04ed011e162805303a6011ca418384808f0b140e980530066011c9de8384808f3b940cd803b09261304284850126d6527c8c882711fee43cc987804700e5014e07783c900a6015413d82b51f99015607783c900a60f3c7e24053994a124c2608327053a491a023d1010bda09142364033808e00cc85c82b31eb900ce0298047006642bc006d217194a00342608e6e80a7011c861827f1eb9011e01990af008e0d5a019c3b900de014c22280c50106035c7ae80330ca20d5c21690b900aa02ac1158071219a420c3f0821b0d9e422c0a0826303f903161628f5c81073d740378083085a42e405590cd00aa00cc0298151018a11c47ff9099052a03ec8648a9f0dee098437583e504c6105484540c580a6111406290831a72212c43280f906c9031602a8053088a01bc10d908b0c3e03e417f40ab80aa014c22280f90419020e7ae805302a201bc1dc84cd014a134c44b843b0252103c095908b1ffe433413980e508e60904535406f80de430c379909880df01bc0d290c31eba014c019844524be4fc41aa406f834a430c1dc8053088a05447ae8257006603947ff8919219a18340e340539eba0b14019805321320a548648357090e020c7ae83b92186095c1e1806e8107035c21690b9114a433400c821480a73d7407c8f5d00660b141dc8a91089243241ab8487034203cc36a80832186095c2f393cb2116184c0298130810710b437b90b908de4332011d2470982008a023c42f218610a485c861109163d7407c827702fa011c8518083088a0a7412983491ffe0f34055846102124a0409640aba1921b9490d9083059e04ba041c52707be420c2ff921b0dca4322037d3cb211500563d0813b010601bc02283130f4219444c8814b0ca200546a78da70a4e116c0844083862601bc06287a107462444494843b05ee02ac46f84fd270e171432d8d2d021e0d5c399806301050316189833d0f420e8c1ca81a3032e047c0d68af480df1e8407b87a1018a01bc1898436818b0c4c3d083a3018a033ea788928818b0c4c062848701e100561dd80150445031606780c5037a012602480e185b203ca062c3130f420e8c22e8001019e031409f86470231031603787a106260e8c06240cf86261e841d1845d00de137c41980c592561fb418b898a80df1e8403780e1015e031447d80cf0cca056a070c3130f4249441d1845d00de03fc07084df03b60eda07fc33d02160764128406f8f420d5c03780ce81c31e849288313074610d418b892a819f1e8417b831307460e54495406f890e1e849288313074611743a587450a121434997806f05d6050c070808709e216ec0ad81a902f60e9c067810281c31c2438382bb051901be99783130f420e8c07f80e100de0e4c61381391691056e3a2828d0d76157a0a8c493090e13320a7c9310806006c0e24135889210e208fc3b516c9017601f81350ac900fe022800107c200fc12b84c503ee0acc02e82b10d36347408f8f6680bb0acc1f0803f008a000412b84d7039e0e2c0f384af03ba08a411282b1029e0c1402e8fca829f095c000814f0e0a1c1ca6880670205053e1d9847b0eaa234c7e5411f8696487a01fc2b3023e00fc06880f2807f00fc0224149a6824c8402f411f810e047c41a83da823f011400080870c8e1d9c0fb81090b82063408f404f801e0acc027823f0849013e0e1804e826b0b0c079411f82760ecc29c80f2823704ec02240f18ca226440788d4e820b3a4c3cd40e9879a043a068c46f05423e9a066c13507cd016635981ad00b103260508930800f063c003812703fd02fe04683eb10f902d606880cc814b10c417a4051809202d406480b5009232743d0813b00020edc084853d029e03fc02880a502ca06ba05ac049193a047c3d080b515220d5c09d814f090e1364258869f06b6020a05ac0d70092078a052c6f51a95013609d80b48093047c05f81eb0d4a1e84383804902b6328402681fb01d208a4189831f29a230bc164810702922a440528564809b089430092d709e60132074c4ff0c02086473191f125ad02fe3288048814b3f7c06b848709820ec42f98db10986046c082816311ce05841038150809b)) (q (ReplayFast.packedGroup 6 0x51aa009c0190026504c00080af00220cf4006810907820b44415869f003603ac0b880348037004419e869f01d605d479d401980020c6c07494f10401004e1e6850f0022152446f80010026147400a8990802f041c0b58108802b000419186510212228c08388ab123d004e1e6850f0002144436e92550cf2205c36e80010646027c3288109114602a2008c4a10002005c00480150942000400b8009010a14440cb84e900220fc4074875500260ecc240832308ba1a8c20088d30382062c8a0401389420004274801101d2005c004808507e21d54288812f032e032c00c801b0736004c191845d0326234c82440198eaa0004288812f0f9e06142c78233053241da00bc197079a063400b801f00220a8c08480a900360d8400c83f1003a1f3c1bd8ce1042246f44f384e7271a4e94357401d8032005c008801f021202a40cb800109d2144400e8829005a1bf412b93cb004100761e686af237a0cdc2be4019802e004400f810901520214117857c802f005c00080150942041c0618132802f00042748019002a065c2888017003a1f3c0ef932f282606e40ab83690ff60c1c3a385c50e66018a00ec00109d2006400a80170a22006c08383690ff6099408486dd074e0f5406686ed06b1005e00084e90032065c28883cd031a005c3e787630376158c39584ac802f000427484a111be14441e6818d03be4cbc23285050706055a00ac017002900662688447056e055a00bc107018223aa00ac085032e00042748511079a063400a84810dfa113c08393b701460da200ac69f0ec6199c2b14013831a0f343b185630002144409781130199003e14e800109d20c541868154801b0294000851105e620d4404400b8ca20002003c2570212019c021400380ce088a000c003000e0004084810700ee0194005834d241a23d4987848d0a02173c2e18225044e46c4014800d025e07e439c814d0036004a006c2bf059e045a005c3c70007002c006845700060a5c00a8475001e053c003800b001a116422b8003052e1074056801508ea006c46f8c5f03820a2a00ac0010016003422b8003052e11640738007002a003c20e8017003209a40e2401981ce075c22b85cf071a0c7c19082991ada01fa00bc0070002002c006845908ae000c14b8015083a04ec00b8358802b001c00c81088007042400e800b001a115c3138221005e001c001813d034d000e0038001002a0074005800d0046074407381d7020e116401887a10076027422284570b9e182c04380d705a24dec071819502ca1c2c2f88003083a003c11f82df011e3e9a001c09b053a013c000866908aa000c26488f68063001c056402f800e02b40008015003a1e8401d809b013a0a74006800b08ae189c22c8007009e035c083802302e2057401c80e300c21f5c093808b0ac6115420e800f05be0e3c06f826b1f4d007600680070039005602783bc8017002c006c00704ad002e084800d008a12bc01f800b0dfa1bec36a8015000e02b400785ed026a3e7c0189148802b001c0838023043e005200ec21f00330054083400d80160ecc37e8007015a0424083800f00ee03840068095043e006400e8b9d047e008e01182b305423d8200ec3bf0efe22144414019800e00040058109020e003404a821f00321bf400780ad0766120437d82ad010e1b5406b94472342026c07984f100d20abc00e823f0bda09d40f04019820e04240038018803b014c0114019843a005604a800d82fa059c0b980e305a2069a005c0070812046c006800b0a5a0122005c00d0002046c24684ed00161bdc0038409002a025410e80ad0daa015411c867d00a20e5c00380ad01ae0a6c48688230d9e49cc16c80df00be45243588f9e801b002c37b804f0036092c02a400b8e0600340054017864200f2006c00701660062005c0070812013c1de8048800f005c00e800b0002001ca41800d106a0edc09b83db11d2047411d4017802e002c003800d106a0dd41ed91d101410076003921f001a08a400b800b0002520c41a83b7023204dc09d87cf063e0a6200bc007243e00340278001003a1e841568017007620d41db8109020e1c041ed84c50ffe096c2b1401d800e487c00688fb049e14ec38284850206089413e8197005d002e003800b08f60bac127853b02b206aa005c00b000e0dd2005c007243e00040239483001a08a40058e3509b209741918929013203a2005c001003a123400380470016487ca41800d044a08a4007846907b2073c09080b906420c740e68928803b0edc003c109009e061c00e800d106a000400385c126d606c474f8144800f041c2268153000d013e000849303ee011200ec001022a0bb406c400d820e036c000883527fe17e400683a50c8e1d9c0fb933f021201d405b8153024d00361d28001267e12340fb84c5001a01b40c3883527fe04249b5818d062a499a006c00d106a4ffa006c00108ae07dc262872d00ae13540068535087a0cc403a400d8002115c0fb84c50e5a015c22c800d0672158412192350f9e027400e400d800207dc9ac805b0e5a13140c8845700ae024c00680010e5a01d2006c00108b21234073863709be0674006810300fa1b8c01b815527ae37545d6821f009e08f202dc7a10501015e04b829680ab0074084405385660342011cf63058a439200ec001027614f4249851b077a0cf40b6801d0812) (q (ReplayFast.packedGroup 5 0x41c0848077001a0354032800b00061c0400a8013092a016200ac107021201dc002800d01aa019400582230002000c004803714ae009400b82cf0449002e0838005001a042403b803701aa000400a80070016024400b848b0642192a005c00b000e1254006804a802f07a40b280ec802b041c0848077000a003401b80010ca200940db8107021201dc002800d006e0004328802507460e3402c4013800a1c04064400d801a001a008c0050e9a06b40538b5e801f0d1c1d383d4801b020406e830d00da0e6c084800528b204bc35180bf001e009a001c1090006095a003c929000b00342c280e909be0004297829d11be0f340c6800506121d9405781df071a4cbc1c483c102ae044c345800718be08c4084809d26d610cc0fe828f0025001e006829d0b0a03a40028765079a000429783890d16137c1c680af06120d6400880070212004e03d835e800f003417980010a5e00141e0932f015e237c288820b000d00461488230800b001400680010b0a03a426f87a10a2200440e083fd15ca33e45894011801a0014000852f0add001600680010a5e1614074875509be237c00880d30df61be414183b30b3e00342c280010a5e0a741e6818d020e0424219836908a600141b680b506764f22002c2f30002002414e851124aa0012008c00d09be0bcc29187a1000214bc2888011073613bc0c2806a8023004400682f3000214bc2c280e90eaa237c0c6857b0b3e041c08486510e02116ca1c843323e6214c0108147059e0b2c0cf80b480230034000852f0b0a03a43aa85110022167c1f64011801a0004297858501d21d5428884ef030a0a641f6400d801a06142688011067a000428881090422004c0c08017114e0c842c78233016200aa009c00d09a200440008487055a0e8c6d5831f07fd0036008833d0002003424382ad020e042400a80e9106a0264009869f0ca2105a009c00d021200540748041020e004c168800100120fcc006800100120054008854d031a144446f833d055a042408380bd0026067c16880e90082026400c878f106a121c67a82cd276e174c12b8d350b761ccc1f485d5020203aa00cc32f046e14c403c8cfc802b004400682ad020e042400982d1033e030405e8001090e0cf42a688df031a0ffc0ab8111002a00240fa80190a2e034c3aa810d11a60dcc1ac4019800202bc381866302010056a1c93d48027004400682ad0212041c0008511002a369c0098651017500561b68381265e000400684870eaa0044156833d11be034c488803311a60d640b281b2802700042438429085a105a006c0010a220f3400c8013265e143c00681090cee085c09783a7002a) (ReplayFast.packedGroup 4 0x206fc004800116361224584400180022a5c0048001000611e45484003800224dc000800514fe031c0008a97001200045568aa70b1a1aa40018a5329e214a454f8007155629144388a63108622f44658ac30f16162c53740038332000a002c005001e000414e84cb1559001e0048001000e2a9a002c00900022a9c001800f0a520014003c7a3155500160008a79000e000414e800509d2126c54f8cf915350016002800900020b6a004c001000e003400580090026159400a84ab076613ec19083490022369c0df84850cd22b9c56b84b915c1005695f800c8027004c27d80ce8027003400582dc8023001c203400d8002002c0068a78801f000453f400d800213ec124400b800e002c1d983490956002424288a709ba153c190851906a2003411a81bf16262b7c09280fd20790036003800100160ecc1a4829d05ca002455580891489002e00092bf0491002624e800780020f34964400580022a5a001d2c90003000400180070766194402640038212001c00180010016034c186808123a64b0406e8263000a002428a800d092614bc013851e801b00140aa801102d10026001800b23a2034c0e580dd23b60004a2c800880170014000843b03460e3423b84e109b2031c24d869f07464df40074003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34998 : (runProg 6 (evenMask 217) (s34998,get4 s34998 0) p34998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h68 h76 h78 h80 h84 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7083 u88 88),(R u1 Z3 1)⟩,⟨(R Z958 u20 20),Z4667,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u40 Z1819 40),Z5618,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2555 113),Z6376,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3763,Z7318,Z244⟩,⟨(R Z1196 u88 88),Z4861,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2035 40),Z5781,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2768,Z6518,Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z4152 u78 78),Z7622,(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1392,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1392,Z1392⟩,⟨Z2217,(R Z5978 u68 68),Z2217,Z2217⟩,⟨(R (R Z2889 u88 88) u104 104),Z6698,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R (R Z4459 u60 60) u124 124),Z7822,(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1591 93),Z5442,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2381 u78 78),Z6136,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3207,(R (R Z6820 u68 68) u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7185,(R u65 Z29 65)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4716,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R u40 Z1835 40),(R (R Z5651 u60 60) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2602 113),Z6410,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3818,Z7350,(R Z294 u78 78)⟩,⟨(R u93 Z1281 93),Z4894,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z6560,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z471 12),(R Z4184 u78 78),(R Z7678 u88 88),(R u12 Z471 12)⟩,⟨(R u84 Z1450 84),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2241,(R Z6010 u68 68),Z2241,Z2241⟩,⟨Z2953,(R Z6739 u68 68),Z2953,Z2953⟩⟩,⟨⟨Z768,Z4532,Z768,Z768⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5484 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u40 Z2452 40),(R Z6186 u88 88),(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3264,(R Z6841 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3601,Z7238,(R u65 Z67 65)⟩,⟨Z1109,(R Z4761 u78 78),Z1109,Z1109⟩,⟨(R u109 Z1906 109),(R (R Z5706 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6446,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z331,Z3875,Z7385,Z331⟩,⟨Z1336,(R Z5088 u78 78),Z1336,Z1336⟩,⟨Z2158,(R (R Z5850 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2820,Z6596,Z2820,Z2820⟩⟩,⟨⟨Z528,Z4314,Z7730,Z528⟩,⟨(R u93 Z1495 93),Z5259,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6052,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3018,(R Z6762 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4586,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1735,(R Z5534 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6229,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3299,(R Z6865 u68 68),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,Z7273,(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),Z4809,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1972 u104 104),Z5748,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2719 113),(R Z6480 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3994,(R Z7509 u88 88),(R u16 Z358 16)⟩,⟨Z1358,(R Z5131 u78 78),Z1358,Z1358⟩,⟨Z2183,(R Z5875 u68 68),Z2183,Z2183⟩,⟨Z2849,Z6666,Z2849,Z2849⟩⟩,⟨⟨(R u12 Z568 12),Z4362,Z7776,(R u12 Z568 12)⟩,⟨(R u93 Z1531 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6796 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z905 u20 20),Z4618,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1765,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1765,Z1765⟩,⟨Z2522,Z6274,Z2522,Z2522⟩,⟨Z3351,Z6896,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,Z7125,(R u1 Z11 1)⟩,⟨(R u84 Z967 84),(R (R Z4683 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u40 Z1823 40),Z5623,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2574,Z6384,Z2574,Z2574⟩⟩,⟨⟨Z262,Z3773,Z7330,Z262⟩,⟨Z1200,Z4866,Z1200,Z1200⟩,⟨(R u40 Z2040 40),Z5785,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2772,Z6532,Z2772,Z2772⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z4160 u78 78) u103 103),(R Z7636 u88 88),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1406,(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),Z1406,Z1406⟩,⟨Z2223,(R (R Z5983 u68 68) u88 88),Z2223,Z2223⟩,⟨Z2893,Z6708,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4474,Z7835,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2394 45),Z6150,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3216,(R (R Z6825 u68 68) u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,Z7212,(R u65 Z34 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z4726 u60 60) u124 124),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1846,Z5667,Z1846,Z1846⟩,⟨(R u113 Z2612 113),Z6422,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3830,Z7357,(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),Z4899,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5828 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2795,Z6568,Z2795,Z2795⟩⟩,⟨⟨Z495,Z4219,(R Z7685 u88 88),Z495⟩,⟨(R u29 Z1483 29),Z5218,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2246 12),(R Z6018 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2978,(R Z6748 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4543 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5500 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2473,Z6196,Z2473,Z2473⟩,⟨Z3272,(R Z6845 u68 68),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,Z7246,(R u65 Z71 65)⟩,⟨Z1119,Z4772,Z1119,Z1119⟩,⟨(R u40 Z1936 40),(R (R Z5722 u60 60) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u84 Z2664 84),(R Z6454 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z343,Z3879,Z7391,Z343⟩,⟨Z1343,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1343,Z1343⟩,⟨Z2166,(R (R Z5860 u60 60) u124 124),Z2166,Z2166⟩,⟨(R Z2834 u103 103),Z6632,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z554,Z4334,Z7737,Z554⟩,⟨(R u93 Z1499 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),Z6060,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,(R (R Z6767 u68 68) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z793 16),(R Z4592 u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1750,Z5542,Z1750,Z1750⟩,⟨(R u113 Z2509 113),Z6240,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3306,(R Z6871 u68 68),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,Z7282,(R u65 Z129 65)⟩,⟨Z1154,Z4817,Z1154,Z1154⟩,⟨(R Z1976 u104 104),Z5752,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2734,(R Z6488 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u40 Z363 40),(R Z4020 u103 103),Z7534,(R u40 Z363 40)⟩,⟨Z1369,(R Z5138 u78 78),Z1369,Z1369⟩,⟨Z2187,Z5939,Z2187,Z2187⟩,⟨(R u40 Z2854 40),Z6674,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4386,Z7781,(R u16 (R u12 Z572 12) 16)⟩,⟨Z1553,Z5309,Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z6102,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6801 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4632 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1787,(R (R Z5574 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u49 Z2526 49),Z6288,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7171,(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R (R Z4699 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1827,(R (R Z5635 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2578 49),Z6392,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,Z3797,(R Z7336 u88 88),Z270⟩,⟨Z1210,(R (R Z4873 u60 60) u124 124),Z1210,Z1210⟩,⟨(R u40 Z2046 40),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2776,Z6544,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),(R Z4170 u78 78),(R Z7648 u88 88),(R u65 Z446 65)⟩,⟨Z1412,(R Z5174 u78 78),Z1412,Z1412⟩,⟨Z2230,(R Z5990 u68 68),Z2230,Z2230⟩,⟨(R u113 Z2927 113),(R (R Z6719 u68 68) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4503 u60 60) u124 124),Z7842,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u16 Z1623 16),Z5469,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2398 45),Z6162,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,(R Z6829 u68 68),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R Z7228 u88 88),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z4751 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5682 u103 103),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2616 113),Z6430,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z3854,Z7363,Z309⟩,⟨Z1316,(R Z5060 u78 78),Z1316,Z1316⟩,⟨Z2144,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2144,Z2144⟩,⟨Z2805,Z6580,Z2805,Z2805⟩⟩,⟨⟨(R Z509 u76 76),Z4232,Z7698,(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),Z5231,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2260 12),(R Z6026 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2991,(R Z6753 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z780 16),(R Z4558 u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5507 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6210,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3279,(R Z6850 u68 68),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,Z7254,(R u1 Z90 1)⟩,⟨Z1138,Z4779,Z1138,Z1138⟩,⟨Z1956,(R (R Z5735 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u84 Z2673 84),(R Z6466 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z350 u103 103),Z3883,(R Z7489 u88 88),(R Z350 u103 103)⟩,⟨Z1348,(R Z5111 u78 78),Z1348,Z1348⟩,⟨Z2174,Z5865,Z2174,Z2174⟩,⟨(R Z2838 u103 103),Z6640,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4342,Z7748,(R Z559 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3046 u124 124),(R Z6772 u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4606,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z5550,Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z6248 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3313 u124 124),(R Z6875 u68 68),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3718,Z7286,(R Z164 u20 20)⟩,⟨Z1165,Z4828,Z1165,Z1165⟩,⟨(R u40 Z1984 40),(R Z5764 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2749,Z6496,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z367 16),(R Z4130 u78 78),Z7553,(R u16 Z367 16)⟩,⟨Z1380,(R Z5143 u78 78),Z1380,Z1380⟩,⟨Z2198,(R Z5958 u68 68),Z2198,Z2198⟩,⟨Z2858,Z6682,Z2858,Z2858⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4420,Z7786,(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1567 29),Z5421,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6118,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3180,(R (R Z6806 u68 68) u88 88),Z3180,Z3180⟩⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1799,(R (R Z5581 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R Z6354 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,Z7000,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,Z7178,(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R (R Z4711 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z1831 40),Z5646,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2588 49),(R Z6402 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z3811,(R Z7342 u88 88),Z285⟩,⟨(R Z1226 u20 20),(R Z4881 u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2054 40),(R (R Z5804 u60 60) u124 124),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2781,Z6552,Z2781,Z2781⟩⟩,⟨⟨Z459,(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z7659 u88 88),Z459⟩,⟨(R u12 Z1425 12),(R Z5186 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2235,(R Z6002 u68 68),Z2235,Z2235⟩,⟨(R u113 Z2939 113),(R Z6732 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z724,Z4519,Z7847,Z724⟩,⟨Z1645,Z5474,Z1645,Z1645⟩,⟨(R u109 Z2420 109),Z6178,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3259,(R Z6835 u68 68),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R Z7233 u88 88),(R u1 Z43 1)⟩,⟨Z1095,(R Z4756 u78 78),Z1095,Z1095⟩,⟨(R (R Z1870 u68 68) u104 104),Z5697,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2649 u60 60),Z6438,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z322,Z3866,Z7369,Z322⟩,⟨Z1327,(R Z5068 u78 78),Z1327,Z1327⟩,⟨Z2152,(R (R Z5840 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2812,Z6588,Z2812,Z2812⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4242 u60 60) u124 124),Z7719,(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2279,Z6038,Z2279,Z2279⟩,⟨(R Z2996 u124 124),(R Z6758 u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4576,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u49 Z2491 49),Z6218,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3292,(R Z6854 u68 68),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,Z7262,(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),Z4804,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,(R (R Z5744 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2705,(R Z6474 u88 88),Z2705,Z2705⟩⟩,⟨⟨Z354,Z3890,(R Z7505 u88 88),Z354⟩,⟨Z1354,(R Z5116 u78 78),Z1354,Z1354⟩,⟨Z2178,(R (R Z5869 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2844,Z6658,Z2844,Z2844⟩⟩,⟨⟨(R Z563 u76 76),Z4352,Z7757,(R Z563 u76 76)⟩,⟨Z1526,(R Z5290 u103 103),Z1526,Z1526⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3050 u124 124),(R Z6776 u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4612 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,(R Z5559 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2517 113),Z6258,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R Z6880 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3735,Z7292,(R u65 Z226 65)⟩,⟨Z1190,(R (R Z4846 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u40 Z2031 40),Z5774,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2757,Z6510,Z2757,Z2757⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R Z4142 u78 78),Z7588,(R u40 (R u16 Z371 16) 40)⟩,⟨Z1385,(R Z5152 u78 78),Z1385,Z1385⟩,⟨Z2210,(R Z5966 u68 68),Z2210,Z2210⟩,⟨Z2868,Z6690,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z580 12),Z4446,Z7795,(R u12 Z580 12)⟩,⟨(R u93 Z1581 93),Z5434,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6128,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3195,(R Z6813 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z934,Z4659,Z934,Z934⟩,⟨(R Z1814 u103 103),Z5601,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),Z6364,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,Z7029,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R Z7107 u88 88),(R u1 Z4 1)⟩,⟨(R Z959 u20 20),Z4668,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1820,Z5620,Z1820,Z1820⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3765,Z7319,Z247⟩,⟨(R Z1197 u88 88),Z4863,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2036 40),Z5782,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2769,Z6520,Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4155 u78 78),Z7625,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1394,(R Z5163 u78 78),Z1394,Z1394⟩,⟨Z2218,(R Z5980 u68 68),Z2218,Z2218⟩,⟨(R (R Z2890 u88 88) u104 104),Z6700,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4460 u60 60) u124 124),Z7823,(R u12 Z585 12)⟩,⟨(R u93 Z1592 93),Z5452,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2382,Z6142,Z2382,Z2382⟩,⟨Z3208,(R (R Z6822 u68 68) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7186,(R u65 Z30 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4722 u60 60) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1836 40),(R Z5655 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2603 113),Z6412,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3821,Z7352,(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),(R (R Z4895 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2786,Z6562,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z472 12),(R Z4186 u78 78),(R Z7680 u88 88),(R u12 Z472 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5191 u60 60) u78 78) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2242,(R Z6012 u68 68),Z2242,Z2242⟩,⟨Z2956,(R Z6741 u68 68),Z2956,Z2956⟩⟩,⟨⟨(R Z771 u80 80),Z4536,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5485 u60 60) u103 103) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R Z6188 u88 88),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3266,(R Z6842 u68 68),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7241,(R u65 Z68 65)⟩,⟨Z1111,(R Z4763 u78 78),Z1111,Z1111⟩,⟨(R Z1920 u103 103),(R Z5709 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6448,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z332,Z3876,Z7387,Z332⟩,⟨Z1337,(R Z5092 u78 78),Z1337,Z1337⟩,⟨Z2159,(R (R Z5851 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2822,Z6598,Z2822,Z2822⟩⟩,⟨⟨Z531,Z4318,Z7734,Z531⟩,⟨(R u93 Z1496 93),(R Z5260 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),(R Z6054 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3023 u60 60),(R Z6763 u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4588,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1736,Z5538,Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z6231,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3300,(R Z6867 u68 68),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,Z7275,(R u65 Z126 65)⟩,⟨Z1148,(R (R Z4810 u60 60) u124 124),Z1148,Z1148⟩,⟨(R Z1973 u104 104),Z5749,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2720 113),(R Z6482 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,Z4012,(R Z7510 u88 88),Z359⟩,⟨Z1359,(R Z5133 u78 78),Z1359,Z1359⟩,⟨Z2184,Z5886,Z2184,Z2184⟩,⟨(R u40 Z2850 40),Z6668,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u12 Z569 12),Z4364,Z7777,(R u12 Z569 12)⟩,⟨(R u93 Z1533 93),Z5305,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),Z6094,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6797 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z906 u20 20),Z4619,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1770,(R Z5564 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z6276,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,Z6914,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7128,(R u1 Z18 1)⟩,⟨(R u84 Z968 84),(R (R Z4684 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u40 Z1824 40),(R Z5627 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2575,Z6386,Z2575,Z2575⟩⟩,⟨⟨Z263,Z3793,Z7331,Z263⟩,⟨Z1203,(R Z4868 u103 103),Z1203,Z1203⟩,⟨(R u40 Z2042 40),(R (R Z5786 u60 60) u124 124),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2773,Z6534,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),(R Z4162 u78 78),(R Z7643 u88 88),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z5170 u78 78) u103 103),Z1407,Z1407⟩,⟨Z2224,(R (R Z5984 u68 68) u88 88),Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6710,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4476,Z7836,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1604,Z5464,Z1604,Z1604⟩,⟨(R u45 Z2395 45),Z6154,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3232,(R (R Z6826 u68 68) u88 88),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z7214,Z35⟩,⟨(R u29 Z1044 29),(R (R Z4727 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R (R Z5669 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6424,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3837,Z7359,(R Z299 u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z4901 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2796,Z6574,Z2796,Z2796⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4222 u103 103),Z7688,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1484 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2251 12),(R Z6020 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2979,(R Z6750 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z776,(R (R Z4544 u60 60) u124 124),Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5502,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u104 104),Z6198,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3273,(R Z6846 u68 68),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3635,Z7247,(R Z87 u68 68)⟩,⟨Z1127,Z4773,Z1127,Z1127⟩,⟨(R u40 Z1937 40),(R Z5728 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2666,(R Z6456 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z347,Z3880,Z7393,Z347⟩,⟨Z1344,(R Z5104 u78 78),Z1344,Z1344⟩,⟨Z2170,(R (R Z5861 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2835,Z6634,Z2835,Z2835⟩⟩,⟨⟨Z555,Z4336,Z7738,Z555⟩,⟨Z1500,(R (R Z5274 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6062,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R Z6768 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4595,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1751,(R Z5543 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z6242,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3310,(R Z6872 u68 68),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,Z7283,(R u65 Z130 65)⟩,⟨Z1155,(R Z4818 u103 103),Z1155,Z1155⟩,⟨(R u40 Z1978 40),Z5754,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2742,(R Z6490 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4038 u60 60) u124 124),Z7537,(R u16 Z364 16)⟩,⟨Z1370,(R Z5139 u78 78),Z1370,Z1370⟩,⟨Z2188,Z5942,Z2188,Z2188⟩,⟨Z2855,Z6676,Z2855,Z2855⟩⟩,⟨⟨(R u12 Z573 12),(R Z4392 u103 103),Z7782,(R u12 Z573 12)⟩,⟨(R u29 Z1564 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6106,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R Z6803 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z921 84),(R Z4636 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1788,Z5577,Z1788,Z1788⟩,⟨(R u49 Z2528 49),Z6292,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3363,(R Z6973 u88 88),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7172,(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R (R Z4700 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1828,Z5638,Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6394,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z273,Z3799,(R Z7338 u88 88),Z273⟩,⟨Z1216,Z4874,Z1216,Z1216⟩,⟨(R u40 Z2049 40),(R Z5794 u103 103),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2778,Z6546,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),(R Z4172 u78 78),(R Z7653 u88 88),(R u65 Z447 65)⟩,⟨Z1413,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1413,Z1413⟩,⟨Z2231,(R Z5992 u68 68),Z2231,Z2231⟩,⟨(R u113 Z2928 113),(R Z6726 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4504 u60 60) u124 124),Z7844,(R u16 Z682 16)⟩,⟨Z1624,(R (R Z5470 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u109 Z2409 109),Z6164,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3242,(R Z6830 u68 68),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7229 u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R Z4753 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R (R Z5684 u60 60) u103 103) u124 124),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z3855,Z7364,Z310⟩,⟨Z1321,(R Z5062 u78 78),Z1321,Z1321⟩,⟨Z2145,(R Z5833 u103 103),Z2145,Z2145⟩,⟨Z2807,Z6582,Z2807,Z2807⟩⟩,⟨⟨(R Z510 u78 78),Z4234,Z7713,(R Z510 u78 78)⟩,⟨(R u93 Z1488 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2269,(R Z6028 u68 68),Z2269,Z2269⟩,⟨(R Z2993 u124 124),(R Z6754 u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4559 u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5518 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6212,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3280,(R Z6851 u68 68),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,Z7256,(R u1 Z91 1)⟩,⟨Z1139,(R (R Z4781 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1957,(R (R Z5740 u60 60) u124 124),Z1957,Z1957⟩,⟨(R Z2675 u124 124),(R Z6468 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z351 u103 103),Z3884,(R Z7501 u88 88),(R Z351 u103 103)⟩,⟨Z1349,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1349,Z1349⟩,⟨Z2175,(R (R Z5866 u60 60) u124 124),Z2175,Z2175⟩,⟨(R Z2839 u103 103),Z6652,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4344,Z7750,(R Z560 u76 76)⟩,⟨(R u29 Z1508 29),(R Z5286 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6074,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u124 124),(R Z6773 u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4608,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5555,Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6252,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3314,(R Z6876 u68 68),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3719,Z7288,(R u1 Z195 1)⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨(R u40 Z1987 40),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2750,Z6498,Z2750,Z2750⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z4132 u78 78),Z7556,(R u40 (R u16 Z368 16) 40)⟩,⟨Z1381,(R Z5144 u78 78),Z1381,Z1381⟩,⟨Z2199,(R Z5960 u68 68),Z2199,Z2199⟩,⟨(R u40 Z2859 40),Z6683,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4422,Z7789,(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1568 29),Z5422,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),(R Z6122 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3181,(R Z6808 u68 68),Z3181,Z3181⟩⟩,⟨⟨(R u84 Z925 84),(R Z4643 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1800,(R (R Z5584 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R Z6356 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,Z7004,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,Z7181,(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),(R (R Z4712 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1832,(R (R Z5647 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2589 49),(R Z6404 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z286,Z3813,Z7344,Z286⟩,⟨(R Z1227 u20 20),(R (R Z4886 u60 60) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2055 40),(R (R Z5808 u60 60) u124 124),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2782,Z6554,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z7673 u88 88),(R u12 Z460 12)⟩,⟨Z1440,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1440,Z1440⟩,⟨Z2236,(R Z6004 u68 68),Z2236,Z2236⟩,⟨Z2942,(R Z6735 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z729 16),(R Z4522 u103 103),Z7850,(R u16 Z729 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5477,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),Z6180,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3260,(R Z6836 u68 68),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R Z7234 u88 88),(R u1 Z44 1)⟩,⟨Z1096,(R Z4757 u78 78),Z1096,Z1096⟩,⟨(R u45 Z1873 45),(R (R Z5699 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6440,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z323,Z3868,Z7379,Z323⟩,⟨Z1330,(R Z5069 u78 78),Z1330,Z1330⟩,⟨Z2154,Z5843,Z2154,Z2154⟩,⟨Z2815,Z6590,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4243 u60 60) u124 124),Z7723,(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),Z5246,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6046,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2997,(R Z6759 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4578 u60 60) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1723,Z5527,Z1723,Z1723⟩,⟨(R u49 Z2492 49),Z6220,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3293,(R Z6855 u68 68),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,Z7263,(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),(R Z4805 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z6476 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z355 16),(R Z3980 u78 78),(R Z7506 u88 88),(R u16 Z355 16)⟩,⟨Z1355,(R Z5118 u78 78),Z1355,Z1355⟩,⟨Z2179,(R (R Z5870 u60 60) u124 124),Z2179,Z2179⟩,⟨(R u40 Z2846 40),Z6660,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z564,Z4354,Z7758,Z564⟩,⟨(R u93 Z1527 93),(R Z5291 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3051,(R Z6777 u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4614,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R Z5560 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z6260,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,(R Z6882 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3737,(R Z7308 u88 88),(R u65 Z227 65)⟩,⟨Z1191,Z4849,Z1191,Z1191⟩,⟨(R u40 Z2032 40),(R (R Z5776 u60 60) u124 124),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2762,Z6512,Z2762,Z2762⟩⟩,⟨⟨(R u40 Z372 40),(R Z4147 u78 78),Z7598,(R u40 Z372 40)⟩,⟨Z1388,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1388,Z1388⟩,⟨Z2211,(R Z5968 u68 68),Z2211,Z2211⟩,⟨Z2871,Z6692,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z581 12),Z4449,Z7796,(R u12 Z581 12)⟩,⟨(R u93 Z1582 93),Z5439,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z6130,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3198,(R Z6817 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z936,(R (R Z4662 u60 60) u124 124),Z936,Z936⟩,⟨Z1815,(R (R Z5605 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6366,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,Z7030,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7111 u88 88),(R u1 Z7 1)⟩,⟨(R Z960 u20 20),Z4671,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1821,Z5621,Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6380,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z255,Z3767,Z7323,Z255⟩,⟨(R Z1198 u88 88),Z4864,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2037 40),(R (R Z5783 u60 60) u124 124),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2770,Z6524,Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4156 u78 78),Z7631,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1395,(R (R Z5167 u78 78) u103 103),Z1395,Z1395⟩,⟨Z2219,(R (R Z5981 u68 68) u88 88),Z2219,Z2219⟩,⟨(R (R Z2891 u88 88) u104 104),Z6702,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z618,Z4462,Z7825,Z618⟩,⟨(R u93 Z1593 93),Z5455,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6146,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,(R (R Z6823 u68 68) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7187,(R u65 Z31 65)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R Z4723 u60 60) u124 124),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u40 Z1837 40),Z5659,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2604 113),Z6414,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,Z3823,Z7353,Z296⟩,⟨(R u93 Z1287 93),Z4896,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z5823 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z6564,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z475 12),Z4194,(R Z7683 u88 88),(R u12 Z475 12)⟩,⟨(R u29 Z1473 29),Z5209,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2243,(R Z6014 u68 68),Z2243,Z2243⟩,⟨Z2965,(R Z6743 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z772 u80 80),Z4540,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5491 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6190,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3267,(R Z6843 u68 68),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7243,(R u65 Z69 65)⟩,⟨Z1114,(R (R (R Z4765 u60 60) u78 78) u124 124),Z1114,Z1114⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨Z2660,(R Z6450 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z334,Z3877,Z7388,Z334⟩,⟨Z1341,(R Z5093 u78 78),Z1341,Z1341⟩,⟨Z2164,(R (R Z5854 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2828,Z6600,Z2828,Z2828⟩⟩,⟨⟨Z550,Z4319,Z7735,Z550⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2312 45),(R Z6056 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,(R Z6765 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R u16 Z791 16),(R Z4590 u103 103),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1737,(R (R Z5539 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z6232,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3304,(R Z6868 u68 68),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,Z7278,(R u65 Z127 65)⟩,⟨Z1149,Z4811,Z1149,Z1149⟩,⟨(R Z1974 u104 104),(R (R Z5750 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2726 113),(R Z6484 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4013,Z7522,(R u40 Z360 40)⟩,⟨Z1360,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1360,Z1360⟩,⟨Z2185,(R Z5907 u88 88),Z2185,Z2185⟩,⟨(R u40 Z2852 40),Z6670,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4382,Z7778,(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1535 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z6096,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6799 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4623 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1782,(R (R Z5569 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6278,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z6916,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7160,(R u65 Z19 65)⟩,⟨(R u84 Z969 84),Z4687,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u40 Z1825 40),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2576 49),Z6388,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,Z3794,(R Z7332 u88 88),Z267⟩,⟨Z1204,Z4871,Z1204,Z1204⟩,⟨(R u40 Z2043 40),(R (R Z5787 u60 60) u124 124),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2774,Z6536,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z440 65),(R Z4164 u78 78),(R Z7645 u88 88),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z5171 u78 78) u103 103),Z1408,Z1408⟩,⟨Z2225,(R Z5986 u68 68),Z2225,Z2225⟩,⟨Z2916,Z6712,Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4500,Z7838,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,(R Z5465 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2396 45),Z6156,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3234,(R (R Z6827 u68 68) u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7222,(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z4728 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z5674,Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z6426,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3843,Z7360,Z300⟩,⟨Z1304,(R (R Z4902 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2133,(R Z5830 u103 103),Z2133,Z2133⟩,⟨Z2797,Z6576,Z2797,Z2797⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4224 u103 103),Z7690,(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1485 93),Z5224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2255 12),(R Z6022 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2989,(R Z6751 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4553,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5503 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6200,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3274,(R Z6847 u68 68),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7248,Z88⟩,⟨Z1128,Z4775,Z1128,Z1128⟩,⟨(R u40 Z1940 40),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u84 Z2667 84),(R Z6458 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z348 u103 103),Z3881,Z7394,(R Z348 u103 103)⟩,⟨Z1346,(R (R Z5107 u78 78) u103 103),Z1346,Z1346⟩,⟨Z2171,(R (R Z5863 u60 60) u124 124),Z2171,Z2171⟩,⟨(R Z2836 u103 103),Z6636,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z556,(R Z4338 u103 103),Z7739,Z556⟩,⟨(R u29 Z1505 29),Z5279,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6064,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R Z6769 u68 68),Z3043,Z3043⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4596,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1752,Z5547,Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z6244,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3311 u124 124),(R Z6873 u68 68),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3710,Z7284,(R Z139 u68 68)⟩,⟨Z1158,Z4820,Z1158,Z1158⟩,⟨(R u40 Z1982 40),Z5757,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2743,(R Z6492 u88 88),Z2743,Z2743⟩⟩,⟨⟨Z365,(R (R Z4040 u60 60) u124 124),Z7550,Z365⟩,⟨Z1374,(R (R Z5140 u78 78) u103 103),Z1374,Z1374⟩,⟨Z2189,(R Z5954 u68 68),Z2189,Z2189⟩,⟨(R u40 Z2856 40),Z6680,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u12 Z574 12),Z4408,Z7784,(R u12 Z574 12)⟩,⟨(R u29 Z1565 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),Z6114,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3169,(R Z6804 u68 68),Z3169,Z3169⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,(R (R Z5578 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6350,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3365,(R Z6977 u88 88),Z3365,Z3365⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7176 u88 88),(R u65 Z23 65)⟩,⟨Z979,Z4704,Z979,Z979⟩,⟨(R u40 Z1829 40),(R (R Z5640 u60 60) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2586 49),Z6396,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z276,Z3800,(R Z7340 u88 88),Z276⟩,⟨(R Z1222 u20 20),(R Z4879 u103 103),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u40 Z2052 40),Z5798,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2779,Z6548,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z452 65),(R Z4175 u78 78),(R Z7654 u88 88),(R u65 Z452 65)⟩,⟨(R u12 Z1416 12),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2232,(R Z5994 u68 68),Z2232,Z2232⟩,⟨(R u113 Z2933 113),(R Z6730 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z688,Z4506,Z7845,Z688⟩,⟨(R u16 Z1625 16),Z5472,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2411 109),Z6170,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3255,(R Z6832 u68 68),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z7231 u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z4754 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1868 u68 68),Z5694,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2626,Z6434,Z2626,Z2626⟩⟩,⟨⟨Z320,Z3857,Z7366,Z320⟩,⟨Z1322,(R Z5064 u78 78),Z1322,Z1322⟩,⟨Z2150,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2150,Z2150⟩,⟨Z2810,Z6584,Z2810,Z2810⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4236,Z7714,(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1489 93),Z5234,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2270,Z6030,Z2270,Z2270⟩,⟨(R Z2994 u124 124),(R Z6755 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4568,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5522,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6214,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3284,(R Z6852 u68 68),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,Z7259,(R u1 Z92 1)⟩,⟨Z1140,Z4800,Z1140,Z1140⟩,⟨Z1960,Z5742,Z1960,Z1960⟩,⟨Z2681,(R Z6470 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z352 u103 103),Z3885,(R Z7502 u88 88),(R Z352 u103 103)⟩,⟨Z1350,(R Z5114 u78 78),Z1350,Z1350⟩,⟨Z2176,(R (R Z5867 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2840,Z6654,Z2840,Z2840⟩⟩,⟨⟨(R Z561 u76 76),Z4346,Z7753,(R Z561 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5288 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z6078,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3048 u124 124),(R Z6774 u68 68),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4610 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R Z5556 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6254,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,(R Z6877 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z218,Z3722,Z7289,Z218⟩,⟨Z1172,(R (R Z4835 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1996,(R Z5767 u103 103),Z1996,Z1996⟩,⟨Z2754,Z6500,Z2754,Z2754⟩⟩,⟨⟨(R u40 Z369 40),(R Z4138 u78 78),Z7559,(R u40 Z369 40)⟩,⟨Z1383,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1383,Z1383⟩,⟨Z2204,(R Z5962 u68 68),Z2204,Z2204⟩,⟨(R u40 Z2860 40),Z6684,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z4438 u103 103),Z7790,(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1569 29),Z5426,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),(R Z6124 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3182,(R Z6809 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z926,Z4651,Z926,Z926⟩,⟨(R Z1812 u103 103),(R (R Z5585 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z6358,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,Z7022,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,Z7183,(R u65 Z27 65)⟩,⟨(R u84 Z1024 84),Z4714,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1833,Z5648,Z1833,Z1833⟩,⟨(R u49 Z2590 49),Z6406,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z289,Z3816,Z7346,Z289⟩,⟨Z1254,Z4890,Z1254,Z1254⟩,⟨(R u40 Z2056 40),(R (R Z5811 u60 60) u124 124),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2783,Z6556,Z2783,Z2783⟩⟩,⟨⟨Z466,(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z7674 u88 88),Z466⟩,⟨(R u84 Z1441 84),(R Z5188 u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2237,(R Z6006 u68 68),Z2237,Z2237⟩,⟨Z2946,(R Z6737 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z750,(R Z4524 u103 103),Z7851,Z750⟩,⟨(R Z1654 u88 88),(R (R Z5478 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2424 109),Z6182,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3261,(R Z6838 u68 68),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7235 u88 88),(R u1 Z45 1)⟩,⟨Z1107,(R Z4758 u78 78),Z1107,Z1107⟩,⟨(R u45 Z1886 45),(R (R Z5702 u60 60) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2651 u20 20),Z6442,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z328,Z3873,Z7381,Z328⟩,⟨Z1333,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1333,Z1333⟩,⟨Z2156,(R (R Z5844 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2817,Z6592,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4244 u60 60) u124 124),Z7725,(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),Z5249,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6048,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),(R Z6760 u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4579 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1733,Z5528,Z1733,Z1733⟩,⟨(R u49 Z2495 49),Z6224,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3294,(R Z6863 u68 68),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,Z7264,(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),Z4806,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1970,Z5746,Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R Z6477 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z3984,(R Z7507 u88 88),Z356⟩,⟨Z1356,(R Z5122 u78 78),Z1356,Z1356⟩,⟨Z2180,Z5871,Z2180,Z2180⟩,⟨Z2847,Z6662,Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4356,Z7761,(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,(R Z6778 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z883,Z4615,Z883,Z883⟩,⟨Z1762,(R Z5561 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2519 113),Z6270,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R Z6883 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3739,Z7311,(R u65 Z232 65)⟩,⟨Z1193,Z4854,Z1193,Z1193⟩,⟨(R u40 Z2033 40),Z5779,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2763,Z6514,Z2763,Z2763⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R Z4148 u78 78),Z7616,(R u40 (R u16 Z373 16) 40)⟩,⟨Z1389,(R Z5158 u78 78),Z1389,Z1389⟩,⟨Z2212,(R Z5974 u68 68),Z2212,Z2212⟩,⟨Z2877,Z6694,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4450,Z7818,(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2361 109),Z6132,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3205,(R (R Z6818 u68 68) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z953,(R (R Z4663 u60 60) u124 124),Z953,Z953⟩,⟨(R Z1817 u103 103),Z5608,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),Z6368,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R Z7041 u88 88),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R Z7117 u88 88),(R u1 Z8 1)⟩,⟨Z962,(R (R Z4682 u60 60) u124 124),Z962,Z962⟩,⟨Z1822,(R (R Z5622 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z6382,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,Z3769,Z7325,Z261⟩,⟨(R Z1199 u88 88),(R (R Z4865 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2038 40),Z5784,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2771,Z6528,Z2771,Z2771⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4159 u78 78) u103 103),Z7632,(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1396,(R (R Z5168 u78 78) u103 103),Z1396,Z1396⟩,⟨Z2220,(R (R Z5982 u68 68) u88 88),Z2220,Z2220⟩,⟨(R (R Z2892 u88 88) u104 104),Z6706,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4472,Z7833,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z5460,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2393 45),Z6148,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3211,(R (R Z6824 u68 68) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7203 u88 88),(R u65 Z32 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z4724 u60 60) u124 124),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1838,(R (R Z5660 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6416,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3825,Z7356,(R Z297 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z4898 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2792,Z6566,Z2792,Z2792⟩⟩,⟨⟨Z478,Z4212,(R Z7684 u88 88),Z478⟩,⟨(R u29 Z1477 29),Z5211,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2244,(R Z6016 u68 68),Z2244,Z2244⟩,⟨(R Z2970 u60 60),(R Z6747 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4542 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1659,(R (R Z5496 u60 60) u124 124),Z1659,Z1659⟩,⟨Z2467,Z6194,Z2467,Z2467⟩,⟨Z3268,(R Z6844 u68 68),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7245,(R u65 Z70 65)⟩,⟨Z1117,Z4770,Z1117,Z1117⟩,⟨(R u40 Z1925 40),(R (R Z5714 u60 60) u124 124),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u84 Z2661 84),(R Z6452 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z340,Z3878,Z7390,Z340⟩,⟨Z1342,(R Z5098 u78 78),Z1342,Z1342⟩,⟨Z2165,(R (R Z5857 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2831,Z6630,Z2831,Z2831⟩⟩,⟨⟨Z551,Z4330,Z7736,Z551⟩,⟨(R u93 Z1498 93),Z5264,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),Z6058,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,(R Z6766 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z792 16),(R Z4591 u103 103),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1749,Z5541,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6238,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3305,(R Z6869 u68 68),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,Z7280,(R u65 Z128 65)⟩,⟨Z1153,Z4816,Z1153,Z1153⟩,⟨Z1975,(R (R Z5751 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2731,(R Z6486 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4016,Z7532,(R u40 (R u16 Z362 16) 40)⟩,⟨Z1368,(R Z5136 u78 78),Z1368,Z1368⟩,⟨Z2186,Z5935,Z2186,Z2186⟩,⟨Z2853,Z6672,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4384,Z7780,(R u16 (R u12 Z571 12) 16)⟩,⟨(R Z1552 u78 78),Z5308,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2332 45),Z6098,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6800 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z908,(R Z4630 u103 103),Z908,Z908⟩,⟨Z1786,Z5572,Z1786,Z1786⟩,⟨(R u49 Z2525 49),Z6280,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R Z6947 u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7165,(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R (R Z4698 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1826,Z5633,Z1826,Z1826⟩,⟨(R u49 Z2577 49),Z6390,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z268,Z3795,(R Z7334 u88 88),Z268⟩,⟨Z1205,Z4872,Z1205,Z1205⟩,⟨(R u40 Z2044 40),Z5788,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2775,Z6542,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),(R Z4168 u78 78),(R Z7646 u88 88),(R u65 Z441 65)⟩,⟨Z1409,(R Z5173 u78 78),Z1409,Z1409⟩,⟨Z2229,(R Z5988 u68 68),Z2229,Z2229⟩,⟨(R u113 Z2921 113),(R Z6717 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4502 u60 60) u124 124),Z7839,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1621,Z5466,Z1621,Z1621⟩,⟨(R u45 Z2397 45),Z6158,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3235,(R (R Z6828 u68 68) u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z7227 u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z4731,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R (R Z5677 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2615 113),Z6428,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z3847,Z7361,Z308⟩,⟨Z1307,(R Z5059 u78 78),Z1307,Z1307⟩,⟨Z2136,(R Z5831 u103 103),Z2136,Z2136⟩,⟨Z2803,Z6578,Z2803,Z2803⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4228,Z7696,(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1486 93),(R Z5227 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2257 12),(R Z6024 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2990,(R (R Z6752 u68 68) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z779 16),Z4556,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5506 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2484 u80 80),Z6206,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3278,(R Z6849 u68 68),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,Z7251,(R u1 Z89 1)⟩,⟨Z1131,(R Z4776 u103 103),Z1131,Z1131⟩,⟨Z1943,(R Z5731 u103 103),Z1943,Z1943⟩,⟨(R u84 Z2670 84),(R Z6460 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z349 u103 103),Z3882,Z7397,(R Z349 u103 103)⟩,⟨Z1347,(R Z5110 u78 78),Z1347,Z1347⟩,⟨Z2172,Z5864,Z2172,Z2172⟩,⟨(R Z2837 u103 103),Z6638,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z557,(R Z4340 u103 103),Z7740,Z557⟩,⟨(R u29 Z1506 29),Z5281,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R Z6770 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4604,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1753,(R (R Z5548 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2512 113),(R Z6246 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3312 u124 124),(R Z6874 u68 68),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3716,Z7285,(R u12 Z159 12)⟩,⟨Z1160,(R (R Z4823 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u40 Z1983 40),(R (R Z5758 u60 60) u124 124),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2748,Z6494,Z2748,Z2748⟩⟩,⟨⟨(R u40 Z366 40),(R Z4124 u78 78),Z7552,(R u40 Z366 40)⟩,⟨Z1377,(R Z5141 u78 78),Z1377,Z1377⟩,⟨Z2197,(R Z5956 u68 68),Z2197,Z2197⟩,⟨(R u40 Z2857 40),Z6681,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4410 u60 60) u124 124),Z7785,(R u12 Z575 12)⟩,⟨(R u29 Z1566 29),Z5418,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z6116,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3171,(R Z6805 u68 68),Z3171,Z3171⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1791,Z5580,Z1791,Z1791⟩,⟨(R u49 Z2530 49),Z6352,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,(R Z6981 u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7177,(R u65 Z24 65)⟩,⟨Z988,(R (R Z4710 u60 60) u124 124),Z988,Z988⟩,⟨(R u40 Z1830 40),(R (R Z5644 u60 60) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2587 49),Z6400,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,Z3809,(R Z7341 u88 88),Z277⟩,⟨(R Z1224 u20 20),(R (R (R Z4880 u60 60) u103 103) u124 124),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2053 40),(R (R Z5799 u60 60) u124 124),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2780,Z6550,Z2780,Z2780⟩⟩,⟨⟨Z455,(R Z4176 u78 78),(R Z7655 u88 88),Z455⟩,⟨(R u12 Z1419 12),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2233,(R Z5996 u68 68),Z2233,Z2233⟩,⟨(R u113 Z2934 113),(R Z6731 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,Z4516,Z7846,Z696⟩,⟨(R u16 Z1626 16),(R Z5473 u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2412 109),Z6172,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3258,(R Z6834 u68 68),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z7232 u88 88),(R u1 Z42 1)⟩,⟨Z1091,(R Z4755 u78 78),Z1091,Z1091⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5695 u60 60) u124 124),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2628,Z6436,Z2628,Z2628⟩⟩,⟨⟨Z321,Z3861,Z7368,Z321⟩,⟨Z1326,(R (R Z5065 u78 78) u103 103),Z1326,Z1326⟩,⟨Z2151,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2151,Z2151⟩,⟨Z2811,Z6586,Z2811,Z2811⟩⟩,⟨⟨Z512,Z4240,Z7718,Z512⟩,⟨(R u93 Z1490 93),Z5240,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2273,Z6034,Z2273,Z2273⟩,⟨(R Z2995 u124 124),(R Z6757 u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4575,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6216,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3289 u60 60),(R Z6853 u68 68),(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,Z7260,(R u1 Z100 1)⟩,⟨Z1141,Z4803,Z1141,Z1141⟩,⟨Z1967,Z5743,Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z6472 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z3886,(R Z7503 u88 88),Z353⟩,⟨Z1353,(R Z5115 u78 78),Z1353,Z1353⟩,⟨Z2177,Z5868,Z2177,Z2177⟩,⟨(R u40 Z2843 40),Z6656,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z562 u76 76),Z4350,Z7754,(R Z562 u76 76)⟩,⟨(R u29 Z1510 29),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3049 u124 124),(R Z6775 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4611 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,Z5557,Z1759,Z1759⟩,⟨(R u113 Z2516 113),Z6256,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R Z6879 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3733,Z7290,(R u65 Z221 65)⟩,⟨Z1186,Z4840,Z1186,Z1186⟩,⟨Z2003,(R (R Z5771 u60 60) u124 124),Z2003,Z2003⟩,⟨Z2755,Z6506,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z370 16),(R Z4140 u78 78),(R Z7575 u88 88),(R u16 Z370 16)⟩,⟨Z1384,(R Z5148 u78 78),Z1384,Z1384⟩,⟨Z2209,(R Z5964 u68 68),Z2209,Z2209⟩,⟨Z2867,Z6688,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z579 12),Z4442,Z7793,(R u12 Z579 12)⟩,⟨(R u93 Z1580 93),Z5427,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6126,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,(R Z6811 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z928,Z4656,Z928,Z928⟩,⟨(R Z1813 u103 103),(R (R Z5595 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),Z6362,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,Z7026,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,Z7184,(R u65 Z28 65)⟩,⟨(R u84 Z1030 84),Z4715,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1834,(R (R Z5650 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z6408,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z3817,Z7349,Z292⟩,⟨(R u29 Z1255 29),(R (R Z4891 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z6558,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z470 12),(R Z4183 u78 78),(R Z7677 u88 88),(R u12 Z470 12)⟩,⟨(R u84 Z1444 84),(R Z5189 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2238,(R Z6008 u68 68),Z2238,Z2238⟩,⟨Z2952,(R Z6738 u68 68),Z2952,Z2952⟩⟩,⟨⟨Z767,Z4528,Z767,Z767⟩,⟨(R Z1655 u80 80),(R Z5483 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,Z6184,Z2435,Z2435⟩,⟨Z3263,(R Z6839 u68 68),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7237 u88 88),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z4760 u78 78) u103 103),Z1108,Z1108⟩,⟨(R u109 Z1905 109),(R (R Z5705 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6444,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z329,Z3874,Z7383,Z329⟩,⟨Z1335,(R Z5071 u78 78),Z1335,Z1335⟩,⟨Z2157,(R (R Z5847 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2818,Z6594,Z2818,Z2818⟩⟩,⟨⟨Z524,Z4247,Z7728,Z524⟩,⟨(R u93 Z1494 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6050,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2999,(R Z6761 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R (R Z4580 u60 60) u124 124),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨Z1734,(R (R Z5529 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2497 49),Z6228,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3298,(R Z6864 u68 68),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,Z7272,(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),Z4808,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),(R (R Z5747 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6478 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3990,(R Z7508 u88 88),(R u40 Z357 40)⟩,⟨Z1357,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1357,Z1357⟩,⟨Z2182,(R (R Z5872 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u40 Z2848 40),Z6664,(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4358 u60 60) u124 124),Z7762,(R u12 Z567 12)⟩,⟨(R u93 Z1530 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2325 109),Z6088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6794 u68 68) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z904 u20 20),Z4616,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1763,(R Z5562 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z6272,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,(R Z6889 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3756,Z7313,(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),(R (R Z4856 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2034 40),(R (R Z5780 u60 60) u124 124),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2764,Z6516,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z4151 u78 78),Z7618,(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1391,(R Z5161 u78 78),Z1391,Z1391⟩,⟨Z2213,(R Z5976 u68 68),Z2213,Z2213⟩,⟨(R Z2887 u104 104),Z6696,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z4458 u60 60) u124 124),Z7819,(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z6134,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,(R (R Z6819 u68 68) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4664 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,(R (R Z5614 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z6374,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,Z7067,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34998 ok34998)
