import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 891802894092255268) (lf 57349)) (node (lf 1286299) (lf 900825488791502872) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 13422395464) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 1130533260654116912) (lf 7852597349) (lf 7852597349))) (node (node (lf 13745036271623) (lf 878296495940796446) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486285992611741450374) (lf 9371702681051725103134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745161) (lf 137997836943368) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773485231) (lf 138004547928172) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3154255887) (lf 14362894422) (lf 3154255887) (lf 3154255887)) (node (lf 25841409253391) (lf 117659019165736) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 85221681561614) (lf 16309215443) (lf 16309215443)) (node (lf 3285391) (lf 7674638245168773726220) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657363) (lf 7895990169053459496976) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258007) (lf 105565196304436) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 1269848) (lf 1827027) (lf 1827027)) (node (lf 3309873) (lf 96768029491236) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3309941) (lf 936845485422542896) (lf 1597579)) (node (lf 10551816850382935736334) (lf 9298113859841822457880) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 17046683724) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1071964473856475204) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370119) (lf 11274838056) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 1144001175226859550) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 1130493675819008012) (lf 15772246155) (lf 15772246155)) (node (lf 13724936101522781798484) (lf 96766150443016) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1187857) (lf 684626311821590544) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 9371756731943835041836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330671253) (lf 1130512368053829652) (lf 121510330671253) (lf 121510330671253)) (node (lf 3358987) (lf 129751902421006) (lf 3358987) (lf 3358987))) (node (node (lf 6641530511650192507012) (lf 105562780565520) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1581209) (lf 123157382692916) (lf 1581209) (lf 1581209)) (node (lf 1135030266232471708) (lf 1130500274499485732) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195205) (lf 11141038118) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 108858631192646) (lf 11074084997)) (node (lf 1368227) (lf 92369446043676) (lf 1368227) (lf 1368227)) (node (lf 5839069255) (lf 137999849668635) (lf 5839069255) (lf 5839069255)) (node (lf 1621353596925313064) (lf 138001997791302) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 7379454317793767399556) (lf 900827139535339566) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772016811) (lf 139648580960286) (lf 15772016811) (lf 15772016811)) (node (lf 7449747471) (lf 1130533258238197772) (lf 7449747471) (lf 7449747471)) (node (lf 1007723) (lf 747672311913824264) (lf 1007723) (lf 1007723))) (node (node (lf 97316511015053) (lf 6198817656675055681552) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783057) (lf 9371846803936382615596) (lf 106114751783057) (lf 106114751783057)) (node (lf 103367511432038389123694614) (lf 1130494776001740822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3490073) (lf 9932832788) (lf 3490073) (lf 3490073))) (node (node (lf 87421443301523) (lf 123154966773776) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 14227767350) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 137999716106276) (lf 14967038111) (lf 14967038111)) (node (lf 3408207) (lf 13154304068) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764852231) (lf 9664225296) (lf 4764852231) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 12886179868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 16845438984) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 130852286480472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 109964249628744) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 1008898681950617640) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632368042000) (lf 792718756098211854) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1148555359906676926) (lf 1062924286098604040) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 82814444134824463330082835) (lf 7895963147455695224848) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 105564793831470) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332377) (lf 137998776565782) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260709) (lf 10067181590) (lf 3260709) (lf 3260709))) (node (node (lf 48929945346057) (lf 864785696656031768) (lf 48929945346057) (lf 48929945346057)) (node (lf 11658900734476825231388) (lf 123158187999308) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490139) (lf 950360) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548871) (lf 3506539) (lf 90167738957860) (lf 548871)) (node (lf 1286173) (lf 12886147096) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 9371900862525073948744) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 96767426084912) (lf 7315693637) (lf 7315693637))) (node (node (lf 22541666230281) (lf 10603749406) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663461) (lf 774706002426953758) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 1130534357481406472) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407344877742) (lf 5239505895649074839560) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96216999387275) (lf 15033172035) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 138549740404776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972369477) (lf 698140415546802196) (lf 48933972369477) (lf 48933972369477)) (node (lf 3350935) (lf 82472901722126) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 810727101388193808) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437260579116744491030) (lf 105565196484660) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728715) (lf 15838961772) (lf 1728715) (lf 1728715)) (node (lf 3408183) (lf 11006705700) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3342711) (lf 96764942811184) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 9371909843336049639448) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 138552693194836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 107762542362692) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 878297596391964716) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653541) (lf 12886196254) (lf 11879653541) (lf 11879653541)) (node (lf 59928820162629) (lf 1130500272888872972) (lf 59928820162629) (lf 59928820162629)) (node (lf 13724936101521842143284) (lf 9127526408) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 26939175854089) (lf 83572547584016) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 11543167020) (lf 1450033) (lf 1450033)) (node (lf 117112082825364) (lf 85222084116500) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162383) (lf 882783598196326414) (lf 3162383) (lf 3162383))) (node (node (lf 7822230220957683957892) (lf 1144019868133081104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007677) (lf 12885524534) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 1130512369127571492) (lf 8523620447) (lf 8523620447)) (node (lf 3342661) (lf 11811881008) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 8781713137456840015942) (lf 13221601413)) (node (lf 29140078370853) (lf 9297933718055750565916) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 129752774959212) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133265261412394) (lf 138002668650576) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 774711499985092648) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879407054918) (lf 137998105477132) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2056427) (lf 792708308187611144) (lf 2056427) (lf 2056427))) (node (node (lf 114910844559503) (lf 864777999537651728) (lf 114910844559503) (lf 114910844559503)) (node (lf 864788446912544936) (lf 116559775957036) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 999917328870719638) (lf 1130511268676403222) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3473693) (lf 9933062164) (lf 3473693) (lf 3473693))) (node (node (lf 118207768879239) (lf 864776900562878488) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 15033172022) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 1130511269750145062) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162451) (lf 129755660517446) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597689991) (lf 13087473688) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 7896161312436369653788) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 1130494775062216712) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639725) (lf 10402840664) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321394720901) (lf 116553870311491) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 12886278184) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027391120) (lf 891797947900542990) (lf 14027391120) (lf 14027391120)) (node (lf 2089185) (lf 6493893502061884063756) (lf 2089185) (lf 2089185))) (node (node (lf 12013723795) (lf 774698304369164304) (lf 12013723795) (lf 12013723795)) (node (lf 11363464594523139899412) (lf 1135012670891589678) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12691760790363645214744) (lf 16845668388) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211559) (lf 10067296278) (lf 3211559) (lf 3211559))) (node (node (lf 1261056275853262856) (lf 9297933715856727310360) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12685058205) (lf 963886881375436884) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 137999850324006) (lf 1876163) (lf 1876163)) (node (lf 3408225) (lf 966760) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 882796794349125670) (lf 1204357)) (node (lf 10478020865789331144716) (lf 9371846792941266337816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 139651399532616) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 936856485035114564) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605864921497911300) (lf 878296496611885096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 9371729702649489375262) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362699792520) (lf 137997837058056) (lf 114362699792520) (lf 114362699792520)) (node (lf 7986913395) (lf 78074452492296) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 17046683715) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 783720898263105580) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135158293) (lf 1130493676355878932) (lf 64327135158293) (lf 64327135158293)) (node (lf 3514795) (lf 90169483231246) (lf 3514795) (lf 3514795))) (node (node (lf 117108525703317) (lf 98965710602256) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503480342) (lf 1144019870549000244) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1663131) (lf 2056308) (lf 1663131) (lf 1663131)) (node (lf 3391803) (lf 96768163708966) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 936856481612562500) (lf 1409392645)) (node (lf 999903581552459926) (lf 9372080980121890029592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907571875973) (lf 138552827412566) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 108862053744710) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187435657) (lf 94568939356204) (lf 110511187435657) (lf 110511187435657)) (node (lf 792726454291169416) (lf 9371846796239801221150) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12249124497688531386436) (lf 1130512367516958732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13798732086116386390102) (lf 9127755784) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 44531361882121) (lf 6198808649475800924176) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941055115281) (lf 954868685662224428) (lf 26941055115281) (lf 26941055115281)) (node (lf 65426915254343) (lf 85222084214804) (lf 65426915254343) (lf 65426915254343)) (node (lf 3522833) (lf 78073245138958) (lf 3522833) (lf 3522833))) (node (node (lf 30238650343447) (lf 109960827043856) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558540946620442) (lf 138551351017526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 137999715991588) (lf 6376054815) (lf 6376054815)) (node (lf 3293511) (lf 11812126768) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7231862348606289805445) (lf 774708755769425936) (lf 8781713142954398154832) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 7822230220953321111580) (lf 99517413531813) (lf 99517413531813)) (node (lf 963880284776317062) (lf 698134917183275016) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943819) (lf 1130533262801600592) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 1335350) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 864786797241417768) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 698140415144149006) (lf 5436448841) (lf 5436448841)) (node (lf 16980484317) (lf 8707745983091911983112) (lf 16980484317) (lf 16980484317))) (node (node (lf 114910844559497) (lf 86871082516496) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 85222218203158) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408159) (lf 936830092259754004) (lf 3408159) (lf 3408159))) (node (node (lf 7895918115861830975622) (lf 9297861658262689251352) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150015983770) (lf 1144052852273938486) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 1130517866820010022) (lf 15101321425) (lf 15101321425)) (node (lf 3424599) (lf 13959495760) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134610055) (lf 783715955829489692) (lf 10134610055) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 9371909845535072895004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 1130511267736879112) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233580) (lf 130852286480488) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 702640716170477700) (lf 1597516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488486540) (lf 109962437656616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 85221681332238) (lf 1728595) (lf 1728595)) (node (lf 2072769) (lf 96766418878476) (lf 2072769) (lf 2072769))) (node (node (lf 1220629) (lf 7822194185559232315408) (lf 1220629) (lf 1220629)) (node (lf 12148170917) (lf 954858784151928878) (lf 12148170917) (lf 12148170917)) (node (lf 778315) (lf 16845766704) (lf 778315) (lf 778315)) (node (lf 3326247) (lf 7231871356900223533078) (lf 3326247) (lf 3326247))) (node (node (lf 10268893321) (lf 95667712540696) (lf 10268893321) (lf 10268893321)) (node (lf 16980091037) (lf 1135024766727454806) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 1130512369932877872) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 15972876398) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 882802289893998640) (lf 1335431)) (node (lf 990895282651873428) (lf 1134990677303197720) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 1144030862041055308) (lf 1614019) (lf 1614019)) (node (lf 129757741613220) (lf 107762542248004) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 84122371432583) (lf 900812289283219496) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 98966650126366) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181279307) (lf 698140415009931276) (lf 7181279307) (lf 7181279307)) (node (lf 137455262646450) (lf 6124985639985762959368) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 783705509597364358) (lf 5756068777307456864272) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015105872015) (lf 810742496027377708) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 1130500273425743892) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227913) (lf 108861181181966) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626117) (lf 79169937915920) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148088985) (lf 7896161325630509187124) (lf 12148088985) (lf 12148088985)) (node (lf 15101304989) (lf 2056310) (lf 15101304989) (lf 15101304989)) (node (lf 3277117) (lf 11140792358) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 107760059088964) (lf 4630683653)) (node (lf 319523) (lf 86871887822876) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 139654889193596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621353597059760168) (lf 1062958374113345606) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7379382255801213173892) (lf 11543273516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 117658348077086) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531337228) (lf 137998105247756) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056315) (lf 8707601867903835865096) (lf 2056315) (lf 2056315))) (node (node (lf 10035389090457605750796) (lf 7379400270195359711248) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524526761) (lf 1144019870012129324) (lf 97318524526761) (lf 97318524526761)) (node (lf 65426781003799) (lf 16845553686) (lf 65426781003799) (lf 65426781003799)) (node (lf 3277077) (lf 91269397528596) (lf 3277077) (lf 3277077))) (node (node (lf 47830836371475) (lf 116557896908816) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 116553870311478) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1130534359360454692) (lf 15101321431) (lf 15101321431)) (node (lf 3457357) (lf 13154189380) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 810727102260609040) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 1144000075715231772) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 698139315229851656) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 138002668896336) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42334217707533) (lf 1572931) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 95668786282536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223377) (lf 738675560569667598) (lf 6510223377) (lf 6510223377)) (node (lf 14093884496544902398014) (lf 8707754990291166740488) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 936845489248256136) (lf 864783497095872528) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12148170899) (lf 105564793651246) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 1130533258909286422) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522847) (lf 107762206408726) (lf 3522847) (lf 3522847))) (node (node (lf 963857191810515078) (lf 9371657641756916432920) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107765) (lf 13423345736) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 137999850209318) (lf 942181) (lf 942181)) (node (lf 3277145) (lf 13959610448) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355901063) (lf 963856087935901724) (lf 13355901063) (lf 13355901063)) (node (lf 127004935774343) (lf 9372080982320913285148) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 1130517864806744072) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735147) (lf 16845291624) (lf 8523735147) (lf 8523735147))) (node (node (lf 774704907479523460) (lf 963886874261880867) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189349415) (lf 11274911784) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438002440724053245970) (lf 1062934733740933134) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3187075) (lf 9395961868) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 864786795630805008) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058197) (lf 117659421818926) (lf 12685058197) (lf 12685058197)) (node (lf 1810643) (lf 16845946950) (lf 1810643) (lf 1810643)) (node (lf 3457327) (lf 882787996242837526) (lf 3457327) (lf 3457327))) (node (node (lf 237595) (lf 900803493190090776) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 1144037463540351072) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 138000521166896) (lf 1925283) (lf 1925283)) (node (lf 3309923) (lf 8707610890496253411364) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3260777) (lf 90166933520420) (lf 286725)) (node (lf 1302683) (lf 105563317436440) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 7896161336625625464904) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1071953478740197424) (lf 7047258181) (lf 7047258181))) (node (node (lf 22541129293831) (lf 105563720015902) (lf 22541129293831) (lf 22541129293831)) (node (lf 1035920284480454790) (lf 6420241643651337650206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455614661) (lf 1062934733338279944) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452463) (lf 138004682145902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3154370575) (lf 1144031961552699427) (lf 3154370575) (lf 3154370575)) (node (lf 61026049810471) (lf 123156577386536) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 137998239694862) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 882782498684698636) (lf 3293443) (lf 3293443))) (node (node (lf 99516071190675) (lf 95667175669776) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 954862082686631988) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827019) (lf 2056280) (lf 1827019) (lf 1827019)) (node (lf 3326257) (lf 108862657576996) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597587) (lf 3162487) (lf 8707800048277673082928) (lf 1597587)) (node (lf 10551960965571011592206) (lf 9371900836136794882072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 1144052852273938508) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 1130534361507938372) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111943) (lf 13087604776) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653543) (lf 105563720089630) (lf 11879653543) (lf 11879653543)) (node (lf 128656485138570) (lf 747682759690207244) (lf 128656485138570) (lf 128656485138570)) (node (lf 13724936101522781798452) (lf 107761266884616) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9346855575561) (lf 864774701002719248) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651726) (lf 105564659433516) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 120960574963908) (lf 936833944576983060) (lf 120960574963908) (lf 120960574963908)) (node (lf 3457291) (lf 130851414065166) (lf 3457291) (lf 3457291))) (node (node (lf 7822122132367603810436) (lf 954868683783176208) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1384601) (lf 138550545711156) (lf 1384601) (lf 1384601)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 107763951239216) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 1062958370959065158) (lf 13221568645)) (node (lf 1400995) (lf 864785696924467228) (lf 1400995) (lf 1400995)) (node (lf 6912925767) (lf 138000520839195) (lf 6912925767) (lf 6912925767)) (node (lf 1925227) (lf 108862053990470) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 95668450983982) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 6420241649148895789096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449698375) (lf 1071941932861472780) (lf 7449698375) (lf 7449698375)) (node (lf 2072827) (lf 8707610875103090622472) (lf 2072827) (lf 2072827))) (node (node (lf 114908697059469) (lf 6346391609265000529936) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318390276241) (lf 954857684640301100) (lf 97318390276241) (lf 97318390276241)) (node (lf 118211661586583) (lf 792718756635082774) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375389) (lf 9932963860) (lf 3375389) (lf 3375389))) (node (node (lf 118207768879251) (lf 138548129792016) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056383) (lf 1144030862041055286) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 792724804284579878) (lf 17114587295) (lf 17114587295)) (node (lf 3457359) (lf 114362497499206) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 13087408144) (lf 2617434119) (lf 2617434119)) (node (lf 8412526037914533249156) (lf 1135012669683630108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852103) (lf 738675560167014408) (lf 48933703852103) (lf 48933703852103)) (node (lf 13429788191944845590604) (lf 138004682096728) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86321394720907) (lf 13423108168) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390243469) (lf 11274731560) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 1130500273023090702) (lf 123709085524113) (lf 123709085524113)) (node (lf 2089213) (lf 1062924286098735112) (lf 2089213) (lf 2089213))) (node (node (lf 10134659219) (lf 92368640737296) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 954868685796442158) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972287513) (lf 85222218448918) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309861) (lf 129752439291926) (lf 3309861) (lf 3309861))) (node (node (lf 48929945329673) (lf 7822194189957278826520) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 1572940) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 91269867929638) (lf 1892581) (lf 1892581)) (node (lf 3539291) (lf 966744) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 792724799788285990) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 1144019868669952024) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325151) (lf 8265105225299742343240) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 138000521412656) (lf 7315693605) (lf 7315693605))) (node (node (lf 40134926082057) (lf 13087522846) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 94568603549726) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362699792580) (lf 85221278908424) (lf 114362699792580) (lf 114362699792580)) (node (lf 139654017663150) (lf 76974940848136) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 87420906365063) (lf 15033983072) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524510375) (lf 139649252048936) (lf 97318524510375) (lf 97318524510375)) (node (lf 64327403610195) (lf 10403086356) (lf 64327403610195) (lf 64327403610195)) (node (lf 3416479) (lf 7305586271203111387150) (lf 3416479) (lf 3416479))) (node (node (lf 117110136283283) (lf 864790094165737488) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578662) (lf 954868686199095348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056403) (lf 16846258284) (lf 2056403) (lf 2056403)) (node (lf 3424567) (lf 129753378816036) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 8781713125362212110384) (lf 1409359877)) (node (lf 105014031999119) (lf 123155503644696) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943859833552900) (lf 139652204838996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 138001863589956) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370117) (lf 105564659351587) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121808009) (lf 1135012669817847838) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 882790748511567884) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826975260759) (lf 9127657480) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 44531361898505) (lf 9297843639466133225488) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365801) (lf 1135001672419295276) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960574849172) (lf 137998642249748) (lf 120960574849172) (lf 120960574849172)) (node (lf 3375377) (lf 891790797451083790) (lf 3375377) (lf 3375377))) (node (node (lf 7822230220957885309060) (lf 900799095412162576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516147) (lf 116561118134326) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 90170356072484) (lf 6510338079) (lf 6510338079)) (node (lf 3162439) (lf 11812012080) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 1597475) (lf 114356189331536) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 9371720694350722990108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 138004682096667) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 114359612014672) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350181) (lf 7895981175048344272936) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322848423588385046542) (lf 85221547360268) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2072701) (lf 7674728314962298044424) (lf 2072701) (lf 2072701))) (node (node (lf 97316510998665) (lf 7379409277394614468624) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544912) (lf 9371900847131911159852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060220809366) (lf 891797948437413910) (lf 122060220809366) (lf 122060220809366)) (node (lf 3490077) (lf 9933078548) (lf 3490077) (lf 3490077))) (node (node (lf 118208171532435) (lf 7822122132363240767512) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 1144037459110920246) (lf 1400987) (lf 1400987)) (node (lf 193520556818520) (lf 891803996086911014) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391829) (lf 130855172161606) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10134560903) (lf 1143997876692082712) (lf 10134560903) (lf 10134560903)) (node (lf 30239724199943) (lf 116558702215196) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 792718755695558664) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127590573) (lf 16845291608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 116561319460940) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 900812289551695912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15034097808) (lf 1130512367651176462) (lf 15034097808) (lf 15034097808)) (node (lf 2089153) (lf 7674485122781442850828) (lf 2089153) (lf 2089153))) (node (node (lf 14161207443) (lf 864785696119160848) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950764785700) (lf 1144019870146347054) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12691792317210438467608) (lf 11141341222) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227943) (lf 7305649325995941199894) (lf 3227943) (lf 3227943))) (node (node (lf 1261056275853246472) (lf 9371720692151699734552) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16980091061) (lf 14228652116) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 882802294390292528) (lf 1876131) (lf 1876131)) (node (lf 3440993) (lf 130857722298476) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 91266445148198) (lf 1597573)) (node (lf 103914386137229) (lf 954846689524023320) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 9372081006510169096264) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1130517868833275972) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869319544422404) (lf 783718705078321192) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 864790095105261598) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362699776136) (lf 698136016963354636) (lf 114362699776136) (lf 114362699776136)) (node (lf 7852679251) (lf 6493893499862860808200) (lf 7852679251) (lf 7852679251))) (node (node (lf 96217938911367) (lf 17047249022) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 95669054717996) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610181) (lf 747682760227078164) (lf 64327403610181) (lf 64327403610181)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567))) (node (node (lf 99516071190661) (lf 9297969740255699828752) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953493673) (lf 8265042163909842763828) (lf 12953493673) (lf 12953493673)) (node (lf 9224371956932425629850) (lf 966683) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473723) (lf 107763280150566) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 107759119564868) (lf 2483134469)) (node (lf 999903581552459918) (lf 6346391615862070296604) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377182341) (lf 139652339056726) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 138001997561926) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261177481) (lf 107213927055404) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 10603823134) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 936833944040112140) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13798732086116386258998) (lf 9127772168) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 44533509398541) (lf 6346382602065745772560) (lf 44533509398541) (lf 44533509398541)) (node (lf 11215841098488869093392) (lf 963875884916981804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 137998642348052) (lf 48934106488855) (lf 48934106488855)) (node (lf 3358995) (lf 8781713106670514438158) (lf 3358995) (lf 3358995))) (node (node (lf 47830836387863) (lf 954842291477512208) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 139650862661686) (lf 1564861) (lf 1564861)) (node (lf 1040479) (lf 1062939682415673380) (lf 1040479) (lf 1040479)) (node (lf 3375437) (lf 108864805060676) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 774698305241579536) (lf 129749620686936) (lf 1105927)) (node (lf 95119098552453) (lf 105563585691676) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035937878814244998) (lf 1130480481410842632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943787) (lf 1071971070926241872) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932939) (lf 109964048269379) (lf 42333143932939) (lf 42333143932939)) (node (lf 59927477723173) (lf 7379481348182792060968) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223437) (lf 1130485979371716622) (lf 6510223437) (lf 6510223437)) (node (lf 1139548160517701820) (lf 7674737322161552801800) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 792713258540826760) (lf 9297870661063897497616) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691421747) (lf 139649520484396) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 137998776336406) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440927) (lf 1071938082557329428) (lf 3440927) (lf 3440927))) (node (node (lf 963857191877664914) (lf 9371648634557661675544) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548349) (lf 109964048302152) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 91269867700262) (lf 15101305041) (lf 15101305041)) (node (lf 3490135) (lf 129756331606096) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 123155772080156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 891797947497889800) (lf 44535120437257) (lf 44535120437257)) (node (lf 138554371817644) (lf 138004682096744) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 774698310208405636) (lf 138551552344140) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 9298059825442386935848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 137998239465486) (lf 5839167571) (lf 5839167571)) (node (lf 1843393) (lf 107761535320076) (lf 1843393) (lf 1843393))) (node (node (lf 15944596496403) (lf 94567664025616) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170901) (lf 963865983540887598) (lf 12148170901) (lf 12148170901)) (node (lf 680011) (lf 13154607172) (lf 680011) (lf 680011)) (node (lf 3375405) (lf 7305703369191469744150) (lf 3375405) (lf 3375405))) (node (node (lf 10268876937) (lf 98966247473176) (lf 10268876937) (lf 10268876937)) (node (lf 9298023808193998979228) (lf 1144031965982212182) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892515) (lf 936845489918836784) (lf 1892515) (lf 1892515)) (node (lf 3539297) (lf 966772) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 7674737344151785357360) (lf 1597575)) (node (lf 990895282651873420) (lf 1143997876692156440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 14362001484) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 138001863475268) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454791) (lf 92369916100648) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128457) (lf 9297969747952281223198) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167996939) (lf 10403020812) (lf 5167996939) (lf 5167996939)) (node (lf 68727329415253) (lf 82472499068936) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 783713206245908618) (lf 6198790635077291409424) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384938639) (lf 7822230229749414133804) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544182333624451366932) (lf 882790749048438804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260681) (lf 114358739402766) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670533) (lf 954842291477331984) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482921) (lf 9298113875234985246772) (lf 1482921) (lf 1482921)) (node (lf 16980353237) (lf 747687708499165220) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 11140923430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 1062957271447568452) (lf 4630814725)) (node (lf 352291) (lf 6346436651858344083484) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 137997836312584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 1130533262130511942) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454313395251101828) (lf 13087637548) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 9371909846634584522782) (lf 11611234443) (lf 11611234443)) (node (lf 5436432455) (lf 85221547245580) (lf 5436432455) (lf 5436432455)) (node (lf 1024123) (lf 738665113464373256) (lf 1024123) (lf 1024123))) (node (node (lf 10035389090457605750792) (lf 7822122127965194256400) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751783085) (lf 900814488574951468) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 738675561106538518) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 96766955749396) (lf 3277079) (lf 3277079))) (node (node (lf 47832446984211) (lf 9298113855443775946768) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056381) (lf 622646) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 90170356301860) (lf 17114603743) (lf 17114603743)) (node (lf 3490125) (lf 129755526299716) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764803079) (lf 878300893047848976) (lf 4764803079) (lf 4764803079)) (node (lf 125905692565637) (lf 105563585871900) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 1130484879457419272) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930564993069) (lf 10402725976) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 42333143932933) (lf 1597632) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292645) (lf 7379508369780556333096) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 1130493675953225742) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884496544365527102) (lf 936823495189987336) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 936845489248239752) (lf 7379454313390888255504) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308936883) (lf 11677384750) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348761) (lf 1071941933532561430) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178789) (lf 108861718052886) (lf 3178789) (lf 3178789))) (node (node (lf 1253401) (lf 7379454317788934766616) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 1144024269400817736) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 1062940781927301158) (lf 942183) (lf 942183)) (node (lf 3359067) (lf 852056) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 6346436652957855711262) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 85221278679048) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438324271) (lf 1071986464089030764) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 8265096200508301541416) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 1130533258372415502) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 129751768203276) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 7379481334988652527632) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148056213) (lf 123156980039726) (lf 12148056213) (lf 12148056213)) (node (lf 1810635) (lf 13959913552) (lf 1810635) (lf 1810635)) (node (lf 3178801) (lf 891795196571336726) (lf 3178801) (lf 3178801))) (node (node (lf 253979) (lf 83567984427032) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 16913006716) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 96767425970224) (lf 1990851) (lf 1990851)) (node (lf 3342691) (lf 747687705881919524) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 90167873044516) (lf 548869)) (node (lf 1269907) (lf 954868684320047128) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 8265096218100487585864) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 1130534360165761072) (lf 7047258149) (lf 7047258149))) (node (node (lf 40133315338247) (lf 107212987531294) (lf 40133315338247) (lf 40133315338247)) (node (lf 1035923583015338118) (lf 6641602572536254922782) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 1130533257969762312) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654017663206) (lf 130852286546030) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 81604190059559036492267526) (lf 1144031961552699459) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 9298167911833444024360) (lf 34637770711055) (lf 34637770711055)) (node (lf 8929188018558074372242) (lf 85221681577998) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3318163) (lf 936825694213242892) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235091) (lf 9297942718657935556624) (lf 117108257235091) (lf 117108257235091)) (node (lf 65425170161703) (lf 12080037940) (lf 65425170161703) (lf 65425170161703)) (node (lf 2056415) (lf 1269864) (lf 2056415) (lf 2056415)) (node (lf 3424565) (lf 114360215797796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 8781587024572645507120) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 117657945423896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943860034904130) (lf 117661971955796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 107762542346308) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432581) (lf 783720904101576748) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824393) (lf 954868684722700318) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 1130494775330652172) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936101522781667380) (lf 108860778528776) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 26939175854093) (lf 7379382255796850196496) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715618958) (lf 900814488306368556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990909030104334484) (lf 85222083985428) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3490059) (lf 9530425358) (lf 3490059) (lf 3490059))) (node (node (lf 7822230220957885309074) (lf 12886081552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105565197238424) (lf 139650057355316) (lf 105565197238424) (lf 105565197238424)) (node (lf 6510338135) (lf 1130511269615927332) (lf 6510338135) (lf 6510338135)) (node (lf 3260741) (lf 108863462883376) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 1062958370959196230) (lf 10000375941)) (node (lf 1466531) (lf 774704902915325980) (lf 1466531) (lf 1466531)) (node (lf 5839052807) (lf 96767426125872) (lf 5839052807) (lf 5839052807)) (node (lf 7449976939) (lf 138001997807686) (lf 7449976939) (lf 7449976939))) (node (node (lf 80396297311661228071944203) (lf 107214061273134) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1417261) (lf 864785697729773608) (lf 1417261) (lf 1417261)) (node (lf 7449862215) (lf 1130534357749841932) (lf 7449862215) (lf 7449862215)) (node (lf 2089211) (lf 747672312719130632) (lf 2089211) (lf 2089211))) (node (node (lf 97316511015049) (lf 6420178585559972954128) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766673) (lf 11543347244) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 1130500273559961622) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391773) (lf 129752305074196) (lf 3391773) (lf 3391773))) (node (node (lf 87421443301511) (lf 139647641436176) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 14362001462) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1130500274633703462) (lf 1843297) (lf 1843297)) (node (lf 3539279) (lf 13288276038) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764917767) (lf 83567984533528) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 1144019868938387484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1130493675550572552) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788191944845590572) (lf 10402824280) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95117487743115) (lf 13423370312) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 900825489865244712) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034097864) (lf 882790748645785614) (lf 15034097864) (lf 15034097864)) (node (lf 17114833121) (lf 74774576168968) (lf 17114833121) (lf 17114833121))) (node (node (lf 12013707411) (lf 6420241635954756255760) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299813) (lf 963875885051199534) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332287234073) (lf 137998776582166) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326245) (lf 130851950936086) (lf 3326245) (lf 3326245))) (node (node (lf 1261021641035644936) (lf 7895981166252251250712) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559197) (lf 138551351017548) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 137999850307622) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 15838576744) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 792724800862027814) (lf 1106053)) (node (lf 1279055281468424212) (lf 7822320290746845429784) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1144019871287591070) (lf 117661166649416) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7852564549) (lf 891820488761327684) (lf 7852564549) (lf 7852564549))) (node (node (lf 79790579942186610048679940) (lf 1144001175226966046) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 864786796570329118) (lf 57727112241189) (lf 57727112241189)) (node (lf 936859236700815496) (lf 137997837041672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139654017630382) (lf 6493884492663606050824) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015240155303) (lf 864786797509853228) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327135158341) (lf 16845537300) (lf 64327135158341) (lf 64327135158341)) (node (lf 3449251) (lf 675618015336906766) (lf 3449251) (lf 3449251))) (node (node (lf 86321931657349) (lf 810727102864588816) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578646) (lf 963875885453852724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728667) (lf 15973179502) (lf 1728667) (lf 1728667)) (node (lf 3506487) (lf 130852890460196) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 891820484265033796) (lf 2483101701)) (node (lf 855771350710796430) (lf 138548666662936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377215173) (lf 9372081013107238862932) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 936857584546742342) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261111941) (lf 900814494413422636) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342749833) (lf 1144019869072605214) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162573) (lf 1130511268005314572) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826975260727) (lf 129751499767816) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 44533509398543) (lf 9371630615761105649680) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365777) (lf 1144008871808253996) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 1062934734143586324) (lf 1761367) (lf 1761367)) (node (lf 3408145) (lf 891790799464349710) (lf 3408145) (lf 3408145))) (node (node (lf 1237015) (lf 7822320286348798918672) (lf 1237015) (lf 1237015)) (node (lf 516123) (lf 117660629778486) (lf 516123) (lf 516123)) (node (lf 778327) (lf 137999715860516) (lf 778327) (lf 778327)) (node (lf 3211591) (lf 129754184122416) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 878285499884830736) (lf 1071971067906162768) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 864786796436111388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044231) (lf 130852286586990) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 138002668781648) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 1135014320159031342) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 8264916056523206393896) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879407054862) (lf 137998105493516) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1711436586065756220) (lf 882780299661443080) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 114908697043081) (lf 711647911062257680) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446912512144) (lf 117659287601196) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 118211594469526) (lf 1130512368188047382) (lf 118211594469526) (lf 118211594469526)) (node (lf 3522845) (lf 747678907909849108) (lf 3522845) (lf 3522845))) (node (node (lf 118208171532423) (lf 7895909108658213191704) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 16912449590) (lf 2056363) (lf 2056363)) (node (lf 193520556818512) (lf 1130512369261789222) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424597) (lf 13288521798) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208302727) (lf 756694358065217564) (lf 11208302727) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 9371900838335818137628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 1130500272620437512) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554371817700) (lf 129752774836328) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 95118293082253) (lf 117660831105100) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 7822320299542938452008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329702032) (lf 936833944174329870) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114603713) (lf 81373255860236) (lf 17114603713) (lf 17114603713))) (node (node (lf 14161436819) (lf 7379472327789397770256) (lf 14161436819) (lf 14161436819)) (node (lf 11363716799950764785684) (lf 900815588086579246) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12691792317210304249880) (lf 16845684774) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260711) (lf 738672808166719510) (lf 3260711) (lf 3260711))) (node (node (lf 84122774184073) (lf 864786796167675928) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 1144030866470584404) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 1130511270421233712) (lf 1925351) (lf 1925351)) (node (lf 3473761) (lf 15838658668) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1062940778773151782) (lf 1138823)) (node (lf 846763051944411276) (lf 963853888912982040) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 963886874261880908) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 107762542116932) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209030) (lf 92362600939555) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 810734799445983262) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1130481581190922252) (lf 1663051) (lf 1663051)) (node (lf 111830139851395719213236274) (lf 7674485120582419595272) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6420178585566483398790) (lf 1144052852273938499) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 810742494550982700) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 1130494775867523092) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 96766553096206) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235077) (lf 9371756716550672252944) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953493657) (lf 954862082686812212) (lf 12953493657) (lf 12953493657)) (node (lf 15101305045) (lf 1269878) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 108862791794726) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 1062957271447437380) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 864778000342958108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404162) (lf 138553498501216) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130857387475110) (lf 108862053875782) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 110512261243017) (lf 963864884028997667) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154485291) (lf 7896161313535881281566) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 1130517865075179532) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13798700558169410289718) (lf 6493992579054663139336) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 44533509398537) (lf 6641530507245635469328) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369121227842879504) (lf 12886310956) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 65426915254295) (lf 85222084231188) (lf 65426915254295) (lf 65426915254295)) (node (lf 3391763) (lf 82473304375316) (lf 3391763) (lf 3391763))) (node (node (lf 47832447000599) (lf 9664299024) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 1008916274136809526) (lf 1548467) (lf 1548467)) (node (lf 778271) (lf 1130533259848810532) (lf 778271) (lf 778271)) (node (lf 3391821) (lf 114362363281476) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1006706695) (lf 878296495001272336) (lf 1006706695) (lf 1006706695)) (node (lf 99517145063557) (lf 954848888547098652) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 698136016694919176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 1130534362313244752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 12885524547) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 783718699239850024) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 10403037198) (lf 5436448785) (lf 5436448785)) (node (lf 2089087) (lf 891787498916200456) (lf 2089087) (lf 2089087))) (node (node (lf 936828446616682632) (lf 6346436645261274316816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7717953587) (lf 9372080991117006307372) (lf 7717953587) (lf 7717953587)) (node (lf 48934106603593) (lf 85222218334230) (lf 48934106603593) (lf 48934106603593)) (node (lf 3473695) (lf 91269531746326) (lf 3473695) (lf 3473695))) (node (node (lf 963853893275631750) (lf 864778000074522648) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 954873085050912840) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 137999850078246) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178841) (lf 130855843250256) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13355835527) (lf 900827138327379996) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 138548935098396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 1130512367248523272) (lf 57730333745221) (lf 57730333745221)) (node (lf 138554371768492) (lf 16845275240) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 774704907479523466) (lf 139646433067075) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488437388) (lf 9371846801737359360040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7718215763) (lf 85221681463310) (lf 7718215763) (lf 7718215763)) (node (lf 139654889996480) (lf 108861046964236) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 29139004465171) (lf 9371720687753653223440) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 11677564974) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844098957338) (lf 16845930564) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3457325) (lf 792716003695263766) (lf 3457325) (lf 3457325))) (node (node (lf 84122707067016) (lf 9371756720948718764056) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564735) (lf 15033958496) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1130517867491098672) (lf 1990891) (lf 1990891)) (node (lf 3162467) (lf 6494001601647080685604) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 891809489148756016) (lf 1204363)) (node (lf 8117414155484147122316) (lf 7896161310237346398232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 15033172044) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1062957274601717828) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499207) (lf 107213658619944) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121824421) (lf 105563719909406) (lf 97318121824421) (lf 97318121824421)) (node (lf 876619) (lf 16845471756) (lf 876619) (lf 876619)) (node (lf 64329148440629) (lf 90169080578056) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 783713206245908614) (lf 6420151563962208682000) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7010555477762724118670) (lf 7896017206044386557996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486623764) (lf 1130511268542185492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293449) (lf 9530179598) (lf 3293449) (lf 3293449))) (node (node (lf 117110136348821) (lf 9664118800) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482905) (lf 9371900851529957670964) (lf 1482905) (lf 1482905)) (node (lf 14832803997) (lf 1130494776941264932) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 129753513033766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 936857580050448454) (lf 9463472261)) (node (lf 417827) (lf 7379454319987958022172) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 85221681618958) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282128667113555558440) (lf 1071965573368102982) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793297612932) (lf 1135014320024813612) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 123155906297886) (lf 15772000427) (lf 15772000427)) (node (lf 7449747527) (lf 137998105378828) (lf 7449747527) (lf 7449747527)) (node (lf 1040507) (lf 6494001586253917896712) (lf 1040507) (lf 1040507))) (node (node (lf 10035389090457605734408) (lf 85771570872336) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318524526737) (lf 7896107278036934131756) (lf 97318524526737) (lf 97318524526737)) (node (lf 103367511432038939215151174) (lf 1130493676490096662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375385) (lf 107762072190996) (lf 3375385) (lf 3375385))) (node (node (lf 47832447049751) (lf 9371900831738748370960) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 138546787221558) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 137999716089892) (lf 15101321375) (lf 15101321375)) (node (lf 3539277) (lf 130855037943876) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1543626759) (lf 79169938022416) (lf 1543626759) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 954868684588482588) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964805) (lf 698140414741495816) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792429645) (lf 16845176920) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42334217805837) (lf 138551351017539) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 8264952085320225423400) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395921) (lf 747682759824424974) (lf 53331750395921) (lf 53331750395921)) (node (lf 115457101795695841518534718) (lf 936823496263729160) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1204243) (lf 756683907336044560) (lf 1204243) (lf 1204243)) (node (lf 1089970077883973778) (lf 1135002771930923054) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 48934106505241) (lf 1130534358420930582) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195173) (lf 114359276273686) (lf 3195173) (lf 3195173))) (node (node (lf 13745439023113) (lf 92369177608216) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 116561118134348) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 1130533259983028262) (lf 843843) (lf 843843)) (node (lf 3391835) (lf 15838576728) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 783718705347707014) (lf 7379454321087469649950) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933703852041) (lf 137997836812296) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523735087) (lf 1130534364192292972) (lf 8523735087) (lf 8523735087))) (node (node (lf 25840603766799) (lf 14228676692) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060967) (lf 116559507521576) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309199059) (lf 1071941932995690510) (lf 16309199059) (lf 16309199059)) (node (lf 3219847) (lf 130851279847436) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 783705505100316688) (lf 46732801187861) (lf 46732801187861)) (node (lf 846776247694688404) (lf 138550143057966) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056413) (lf 16846028880) (lf 2056413) (lf 2056413)) (node (lf 3211569) (lf 82471291781142) (lf 3211569) (lf 3211569))) (node (node (lf 221203) (lf 10200989720) (lf 221203) (lf 221203)) (node (lf 4228243487) (lf 17047224446) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 138000521297968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178857) (lf 792723701350400036) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286727) (lf 3342697) (lf 1062939679261524004) (lf 286727)) (node (lf 1269899) (lf 963875883574804504) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 116561655005256) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 138000521396272) (lf 7852630117) (lf 7852630117))) (node (node (lf 13745036271621) (lf 963857187447529502) (lf 13745036271621) (lf 13745036271621)) (node (lf 1384489) (lf 7379472335485979164702) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 1071941932593037320) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144045712696983726) (lf 138004682162286) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87420906365067) (lf 15033720928) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 9371954888128416448552) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 137998239711246) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 8781713105571002810380) (lf 3326211) (lf 3326211))) (node (node (lf 99516339626131) (lf 9371729694952907980816) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 1144013269854765108) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 2056296) (lf 1826971) (lf 1826971)) (node (lf 3359031) (lf 11006574628) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3277175) (lf 96764003287088) (lf 1089541)) (node (lf 10551960982613777399822) (lf 9298122867041077215256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 123159530176596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 138001863573572) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 783720897659125804) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766217) (lf 963875883977457694) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710733) (lf 792718755963994124) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724904574675183108148) (lf 114358336749576) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361898509) (lf 7822104113566684741648) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 954857684640120876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960574963860) (lf 137998642118676) (lf 120960574963860) (lf 120960574963860)) (node (lf 3244301) (lf 7674638246268285353998) (lf 3244301) (lf 3244301))) (node (node (lf 7822230218758660702340) (lf 1135012668878323728) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516157) (lf 9372080995515052818484) (lf 516157) (lf 516157)) (node (lf 794719) (lf 891802896575283236) (lf 794719) (lf 794719)) (node (lf 3293509) (lf 114361021104176) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 108859570847814) (lf 11074117765)) (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 107762542403652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960491) (lf 114359611883600) (lf 7449960491) (lf 7449960491))) (node (node (lf 9597722763) (lf 11677319203) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131685) (lf 7379472340983537303592) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449665551) (lf 85221547343884) (lf 7449665551) (lf 7449665551)) (node (lf 2056435) (lf 7674638242969750470664) (lf 2056435) (lf 2056435))) (node (node (lf 114908697059465) (lf 6641539514444890226704) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751733905) (lf 1144008871808434220) (lf 106114751733905) (lf 106114751733905)) (node (lf 122060220809414) (lf 882790749182656534) (lf 122060220809414) (lf 122060220809414)) (node (lf 3440925) (lf 130851816718356) (lf 3440925) (lf 3440925))) (node (node (lf 118208171548823) (lf 9372080975723843518480) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466523) (lf 1135024762163740726) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 882796796832153638) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244369) (lf 13288407110) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4765048839) (lf 10201096216) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 10469605404) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 747682759421771784) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429720636300764741676) (lf 16845275224) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95118293049483) (lf 1144024264971190339) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577741) (lf 963875884648546344) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329702032) (lf 1130511268139532302) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114833089) (lf 78074720927756) (lf 17114833089) (lf 17114833089))) (node (node (lf 14161191059) (lf 6641602564839673528336) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 12886327342) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438565960) (lf 11007123492) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162407) (lf 10067279894) (lf 3162407) (lf 3162407))) (node (node (lf 1261056275853262868) (lf 94568200896536) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12685058221) (lf 139650862661708) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 91269867946022) (lf 1990885) (lf 1990885)) (node (lf 3375457) (lf 15972810856) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 882796792335859750) (lf 1138821)) (node (lf 1279055281468424204) (lf 8265042148516679974936) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1581233) (lf 9371954905720602493000) (lf 1581233) (lf 1581233)) (node (lf 7852564517) (lf 1130512371275055172) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760533807327459983364) (lf 774711505823563816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 95668115193886) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514207752328) (lf 85221278924808) (lf 110514207752328) (lf 110514207752328)) (node (lf 1144045712696983726) (lf 7674476113383164837896) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938927759) (lf 16913031292) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 7379481350381815316524) (lf 97318524477583) (lf 97318524477583)) (node (lf 46734814781461) (lf 738675560972320788) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 675618017350172686) (lf 3482023) (lf 3482023))) (node (node (lf 99516339658901) (lf 7822230214356251344912) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512780695877238806) (lf 12886376500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (node (lf 3359035) (lf 11006820388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 936856480538820676) (lf 4630585349)) (node (lf 999886538786652302) (lf 139648178307096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111478853765) (lf 123159664394326) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 1130517868967493702) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001391241) (lf 900827139401121836) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653513) (lf 8265042151815214858270) (lf 11879653513) (lf 11879653513)) (node (lf 59928551661581) (lf 891797947766325260) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826975031351) (lf 130851011411976) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175837705) (lf 5829873768000938803216) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189333009) (lf 105564659613740) (lf 26941189333009) (lf 26941189333009)) (node (lf 48934106587207) (lf 1130534358286712852) (lf 48934106587207) (lf 48934106587207)) (node (lf 3457297) (lf 936826793724870670) (lf 3457297) (lf 3457297))) (node (node (lf 30238247673875) (lf 7896107262643771342864) (lf 30238247673875) (lf 30238247673875)) (node (lf 1007679) (lf 1572918) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 90170356203556) (lf 8523604055) (lf 8523604055)) (node (lf 3260743) (lf 130853695766576) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 878287698908119056) (lf 114356994637904) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 95667980976156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575462789314) (lf 16845291547) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726059) (lf 1062963871671484496) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 12080144436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 94569274638376) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 698139315632504846) (lf 1712209) (lf 1712209)) (node (lf 1711436586065690684) (lf 882780300735184904) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 114910844559501) (lf 7822131135164449013776) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446778294416) (lf 123156845821996) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 122060220711062) (lf 936833944711200790) (lf 122060220711062) (lf 122060220711062)) (node (lf 3359007) (lf 747678908983590932) (lf 3359007) (lf 3359007))) (node (node (lf 711652314142883974) (lf 85772107743256) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 2056347) (lf 17046683702) (lf 2056347) (lf 2056347)) (node (lf 193520556769360) (lf 936839992360697894) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359063) (lf 13959364688) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 878296495806578716) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952419553314) (lf 117658213859356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933703852101) (lf 882790748243132424) (lf 48933703852101) (lf 48933703852101)) (node (lf 1135037413930598572) (lf 138004547862632) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049477) (lf 622659) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 7896107275837910876200) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159329702032) (lf 1130517865209397262) (lf 123159329702032) (lf 123159329702032)) (node (lf 2072801) (lf 90169349013516) (lf 2072801) (lf 2072801))) (node (node (lf 7748434236364146507923) (lf 774698305845559312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950764670996) (lf 109962840309806) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 778323) (lf 11812429872) (lf 778323) (lf 778323)) (node (lf 3309863) (lf 738672810179985430) (lf 3309863) (lf 3309863))) (node (node (lf 10268893333) (lf 783709903146827800) (lf 10268893333) (lf 10268893333)) (node (lf 16980091053) (lf 14362869846) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 891809493645049904) (lf 1990887) (lf 1990887)) (node (lf 3490145) (lf 15972860014) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 91267250585638) (lf 1204359)) (node (lf 990878240020267148) (lf 10201169944) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 14227767372) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 138001863344196) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869320014209028) (lf 900812295390167080) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 7896017198347805163550) (lf 57727649128485) (lf 57727649128485)) (node (lf 630859) (lf 698139315498287116) (lf 630859) (lf 630859)) (node (lf 16309182643) (lf 81372987424776) (lf 16309182643) (lf 16309182643))) (node (node (lf 711647915559436422) (lf 1144052856904466556) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384971407) (lf 864790096044785708) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 792718756500865044) (lf 64327403610133) (lf 64327403610133)) (node (lf 3211529) (lf 107761669537806) (lf 3211529) (lf 3211529))) (node (node (lf 117110136316053) (lf 105562780385296) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581237) (lf 12080218164) (lf 1581237) (lf 1581237)) (node (lf 16980386013) (lf 1007734) (lf 16980386013) (lf 16980386013)) (node (lf 3522875) (lf 114360350015526) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 1071964470836396100) (lf 2483200005)) (node (lf 303139) (lf 711654508132024348) (lf 303139) (lf 303139)) (node (lf 954873085387358340) (lf 139653010145376) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1621353597059760200) (lf 138001997692998) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6198790635083801870468) (lf 11544059948) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7181033515) (lf 116558836432926) (lf 7181033515) (lf 7181033515)) (node (lf 12249124496039062568972) (lf 85221547114508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13798732086115580952630) (lf 738665111585325064) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10035389073414974177288) (lf 864776900026007568) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369121227708629008) (lf 1135012670757371948) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 47834326425623) (lf 10403102742) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 90169885884436) (lf 3178773) (lf 3178773))) (node (node (lf 30238650327059) (lf 1134986279256686608) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 13422362678) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1071946881670430756) (lf 8523603999) (lf 8523603999)) (node (lf 3440973) (lf 13154058308) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1543577607) (lf 783715955024183312) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 10469425180) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 1130481580922486792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 138002668879952) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 1573027) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 7895990182247599030312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223433) (lf 16845488142) (lf 6510223433) (lf 6510223433)) (node (lf 14093884496544902529118) (lf 891787499989942280) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7674638247921714299016) (lf 6420223621556246741008) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7717969971) (lf 98967723868206) (lf 7717969971) (lf 7717969971)) (node (lf 48934106603545) (lf 137998776467478) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490079) (lf 96767089967126) (lf 3490079) (lf 3490079))) (node (node (lf 963857191877664902) (lf 86871619387416) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094074909) (lf 1008916280579457096) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 91269867831334) (lf 843877) (lf 843877)) (node (lf 3211609) (lf 13959594064) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208417415) (lf 107212853313564) (lf 11208417415) (lf 11208417415)) (node (lf 96218610196615) (lf 139648446742556) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 936833943771676680) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 10402840680) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 139651063988300) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433647) (lf 1008898681950797864) (lf 1433647) (lf 1433647)) (node (lf 7718232147) (lf 137998239596558) (lf 7718232147) (lf 7718232147)) (node (lf 3162371) (lf 114358605185036) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 783705503623921680) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058213) (lf 116559910174766) (lf 12685058213) (lf 12685058213)) (node (lf 1827037) (lf 13288824902) (lf 1827037) (lf 1827037)) (node (lf 3506477) (lf 792716005708529686) (lf 3506477) (lf 3506477))) (node (node (lf 1269787) (lf 105563317256216) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 1135030264285593696) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 96767425839152) (lf 1925315) (lf 1925315)) (node (lf 3195235) (lf 747687704002871332) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 891809491162021936) (lf 1335435)) (node (lf 34636696838159) (lf 116558433779736) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728707) (lf 16912449612) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1130533261996294212) (lf 7986815079) (lf 7986815079))) (node (node (lf 92919001325703) (lf 11275624488) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766245) (lf 10603642910) (lf 11342766245) (lf 11342766245)) (node (lf 614411) (lf 738675560435449868) (lf 614411) (lf 614411)) (node (lf 68727329169461) (lf 91268592222216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783713206178758790) (lf 6641512492847125954576) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715651750) (lf 98967589650476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 891797948303196180) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 9530310670) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283269) (lf 1134986279256506384) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581225) (lf 117659824472116) (lf 1581225) (lf 1581225)) (node (lf 16980353181) (lf 792723704772952100) (lf 16980353181) (lf 16980353181)) (node (lf 3178821) (lf 130853024677926) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 936857581124190278) (lf 10000343173)) (node (lf 1351843) (lf 756690504405811228) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 90170356359204) (lf 1630279) (lf 1630279)) (node (lf 1621353597059530792) (lf 1130534361642156102) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 7379454317793767399558) (lf 900815593925050414) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745452171) (lf 138549069316126) (lf 11745452171) (lf 11745452171)) (node (lf 5436399631) (lf 1062934733606715404) (lf 5436399631) (lf 5436399631)) (node (lf 1007731) (lf 747672310840082440) (lf 1007731) (lf 1007731))) (node (node (lf 79724190736521) (lf 9371648630159615164432) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524493969) (lf 109962706092076) (lf 97318524493969) (lf 97318524493969)) (node (lf 103367511432038939215151126) (lf 747682760361295894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424537) (lf 114359142055956) (lf 3424537) (lf 3424537))) (node (node (lf 84023517546404981246148614) (lf 117657408552976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 139646433067062) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 90170356318244) (lf 17114587351) (lf 17114587351)) (node (lf 3359055) (lf 13154287684) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617368583) (lf 107212048007184) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 963875883843239964) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 10402988040) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930162339885) (lf 138004547862616) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 80999653353768227677749252) (lf 109962102145096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 900812289283113000) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 1130494775464869902) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718431) (lf 74773770731528) (lf 17114718431) (lf 17114718431))) (node (node (lf 1543675923) (lf 7822176171160722800656) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1144009971319881774) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 85222218432534) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 10067050518) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346069) (lf 774702702415675416) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107741) (lf 117660629778508) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 1071947981182058534) (lf 942187) (lf 942187)) (node (lf 3473755) (lf 15972810840) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 1144021518205829148) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487970) (lf 92369580261406) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 57729796874249) (lf 85221278810120) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538450182190) (lf 129752774901868) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 2080514063) (lf 14362001475) (lf 2080514063) (lf 2080514063)) (node (lf 61026184060943) (lf 8265105207707556298792) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1130534357884059662) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 9396207628) (lf 3260675) (lf 3260675))) (node (node (lf 83418980840614172431630340) (lf 7822203192758487072784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 139649654702126) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810587) (lf 720923) (lf 1810587) (lf 1810587)) (node (lf 3244337) (lf 91270471270436) (lf 3244337) (lf 3244337))) (node (node (lf 221195) (lf 1134990677303017496) (lf 221195) (lf 221195)) (node (lf 8523341871) (lf 1144052856703139964) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 1062946279485440048) (lf 7315726437) (lf 7315726437)) (node (lf 3211625) (lf 891802892078989348) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p31710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1752851c07b214545ae0e385c10a95075e0c8859d0a4d074e0eb801703a545a611f804704b9459e0b181a08ceb16542ea46738cea179433951658d76036487b866105b21dd641c88170ee9458e10b81630fe94586310863ca2bf147c2c9423387720ecc2de8232850b101c142515d82c607428adc6c50239419e18486bd20cd45663cd8806849708dc01982d5049508c61018405072608c48abc163034d1c2631e823705aa00cc3845155818e04628a9c0c70229454606380f2a0e7080c8398592a29f06248a341ab880606aa8a6c1190576031c17948498832165421e479790920ec43ce8796a2970e348a4c8430f1720ac3c551478b3a41528a2c4190c2e43a40c4843c8437080410d51438b7a17528a0c0c701e144fe103820101e144f627e8698903b20bc40e513b818e045a89cc2430576009289bc0190bf944d62098067088d44ce3b0881f902a207a898c3b907960baa897c04d034544b612086310bf944ae3458714a25302443aec75d224f20bc38b512590021dfe412877ea24718ec890c271223f1a2c3fe477b905a1dea88ec0910f5620b438a511b802e007408b511988fe119463a511785720c723e6c82b0f9920ce021843a8e1720cc38591158fd2172a213c411084d444e41687aaa22344448898f9b05123e22889c29705223dfa888cf811f560a347c8510f82f23cf2886c2370495442e18e8688a21310443018471084d441e393875ea20b1a2415c83d0a207180c23a863ca203440409981251e354406773812d1ded43fe0b181a2a1fb43d42058407023903e624b84b281eb03d400780f8a1f707ec1fc81b1044943e60fd83fd0206089a87bc3dd0cc21b3a87ac203046106ae15c833b06450696361859b0da503060d28011035502fe060800d017d43ce03580be8dfb013421b46fb80161bf437d50f18ca2128a877c0c901e543b62e686db21af20f43f3473f90561cfa869c0090002434a86ac40901011c6e867871aa18b1814125509584820a8c14147d98c3a18fa3b2c00900024352380c04d034d1b8641687fc88af1c043ec8568810b0b141a5408382c60752040c6c50dc1001e040812f0106021402c805b00aa014c00380011e323e947ca830f04820a1413e85e30bda186c14e8fc71f06181431e87ff0dfa1d7412582c505aa19c47e44081825e04c40418081010a048402c805500a6106c8768f971e263e4484a8119001e115c7c98483219a178c21c445780a63e647cd841b02421d947cf862f08ae435c30f8fa0a12b43b402c81311f2e01547898f99025e3e440418081010a04841898f9f0eca431424184e88ecb014c7cd861d0836048486b84570bc617b47d09095095e1d947ce8f7f05ca19c286bcf9b0c0614b486b50ed825e04c402a8053215a43b47d3830f1e3543b602990ad0c6604bc02c805521da431424190cca1db014c1208633050642b4041808500aa43b4188830f053a3c8c78f87651e2143b6319841b025e020c0408085024201540298f150636115c7d78fab0a5a180c30e8fa921af435c31e50eb8b8a13aa874c419047e013c01250e78a0e15a2872c61308792086870863c902720b440947058e0a2082871ccff19fa164a870d0db0ffd437e30b804f087143763f287a6a1b720bc3ae50d98a5a15a286bc8030e0213ac3ec85c50ad5283628a8a0ca15305941e847658c3a180c0038001215218f406c8709900e092c186c7090ec9033e10380ce86170c3418583d0a1ab180c31e90910851434e2b490970851434606b80d9148d433e40a87d888a3106c22850cd8836114a865c62f219318cc18f50c18836430285bd08f19c11fce12980248e271d642e687130fe51d3e85b874ea18f19dc19150698fce17323e1d0690f85425630f9094a18b3c5c7d1830f1f25430e36282850c621b82860c63308a542fe1208284a17b05a40e750bb82c6073a3a5c5990e9542e61f68218a16f20fc3f350b58336062401250b3830a065401242198b3a0862858c41b08ad42be20d863308ad42b61208633050942ae3d18727904a1c9a854c61d21294276100909c8f7f20fc3df50a78f4a1ce640a8738901b209440650a5905e1e82851c6330505428600480010c12199c213880d104a1e8a3e7c83f0f9d427e3a287e88e1f1c3c3e147d3a0be1fa23e8c7f10fa51c3638687d0a11b0804846509d87ca086a84dc7a70fca1d8a84cc3e320f1425e3d0882f0fad42362cf908ca12b00240008603084e424e31e90918f4220bc3ff508f8406081c08b508d87e2086a845c785105620da844c2b9063d421e2f785f50d0942162f185e50d09420e388883aa103034432b9078a0ff20f4418507d878a0c9a83dc243048a0f4283cc2b905e11b3635d86cc8e8b20d43a2507784a20f9c1755075822608ca839c16b046141c620e841f0b2514fe279853ea0df0ae41f383d0841b07e4106506d87d2063c82a506b8206252a3fac21b042e0fa40d3468d8eb61a2e4168766823b1a2c2f6868c8237046c00a811c8df31be43fa85e0a0cf419c36d5069902e2112833c8450ef3205c3bc506582c60092831c2030465418627d8526a0bf20d4419505d907e1d3a3abc8470fe21d5a41ec83f1079416e1f382eca0b317843fe882d0fe91d2e1f6821a8e231c443a5413983f2035410781390e8a20d439650578b4e173210cc2010322086282ac2010431) (ReplayFast.packedGroup 6 0x1ff431fc6410bae18fa900c5bd045d47d63fe8636a28b45147c251cf80de11428e1c5c3046946666d38da90b25463e88f917ca31345f430180390ffe4294214517f80be0bec3118270a2fb180c31d51658c5e11528b1c4ab2211451625f8f82a247184c21c50f781c60092862c5bd20c5424e25580350c06424c88450c38b32085a83ac311107f18c414048358bfe18e2005c739001520b63198454905701dc903482788da45f2412c20122c51fd610087f482730f6c09c48198c46448a3ecc6230fb1205e3119188902b0f748b24809809e45123fdc24121851fe603992008edb01a43b647f188d2470a3f7c055239d1f9602c91988fc7019c8c747e1882645fa3efc23721891f7635d90f681f3134c07c422183f60882113c1fb044d093e11b824e849b08dc126420f83f2083a108c1f90421082e0fc820a884b1044212442b882210aa114c1fb045108960fd8224844707ec1114275847209d2136c23904d9111e209844684e308e4138426f847209ba3edc40720e91b7635e86dc8db31af436c46d78d7a1b5a367c6bb0d9d1b6e35e86da8f3b11d48fa47598f3a1d623a6c79d0e991cc63ce87308f231fc43c847238fe21c8a3ddc7f10fdd1e6e3f887ba8e831fc43a047078f361c1a3c1c79b0f051c7e3cd871e8e071f9438147b18fca1ec237fc8170dfd1ee640b87b88e5f205c397478590561e1239ac8350e691c9641a87248e4320d439047b5906a1ed23c9c83f0f25058641f8160818b20fc0624787907e1e1a1f0c81507c11f2640a88268f8f20943e344f9905a13e237bc82d0ded1a5640c86948c93202432445e18ff617823ccc7f90bc115d63f185748f2b1f7c2ba47938fb615d23c8c7e10ae91cd63ee857489f31f2427c43e18f320f821d8c79507611cce3c983b08e4b1e441d841618e660582390c73502c1031639080c48e471c9406246ff8e460312005c6ff00151bde37b800a8e071c0c00547078e0e002a8d7c201235d48362cc9142a337019c8cd51a788d6469a8b8c41b22e10a161208284a27b1b1c89e424b8c16092a878c41d21e143e62da90f88dfb106437e50e588324392905c07721291d2e100874a82df08140b746998d8e1a62161c24305850a06120828084ff090413f44a3883a128a10ac2010429085e1008216843b080410e4265847e0992131c23f04c5097e11f825e84c308fc130427d848209f221bc419086d10f620c843c8cab1b2432a4455883611521aec24506b9141620f850484bb08fc12e422f840608ba11ac203046908b6101822c8da71b0c369520987be1b3221cc419087110d620c8434a15b01ec85650df8832437a903c24103a6043c13e520589f6151a879c2a5028a43ca901c1c1004948061528145017547fe0838024a12311d484851fd83e20abc87951fb854e428a139c6230472479c13951f98c061e9c8fa42f580da0904152830f05010bbe17783b705e947de24290cc8edb0abc0a280b68e7701bc85841bf80c608e40df873b0ed9460623a9180a3eb00e48c051238522448a8f9c06f23e318bc86647ab8c9619b2370c6210f561b848b051ef8c2646b28f6c2a700da0a0e12086310505448631886848ee31e6c3b847ab88261eac223852d03a91f6614882390fb20bf48905189852218fa891c23905fa448a3d3d1890f4d47ae3008636a3d316fc86a50918072440c8489180a1db16a487651e7a23e18f28f2c0b723c7003c08c51e18df61eb23e5c8350f95460620886032301477e15190a2a3bb016431e91b923a5474620991d0a3b701ec857515f82ce164a290c52122bd10a62088428a3b308e413951d785ee46828eac1230121474e01581e3012547462998446a30b08e48c251cf8c4646628e6c0c90b25472e03a90b0a393180c8e3c61d0c7547160978090a38718048b051c18c9a164a8acc71f22b218ea8dcd1590e3d06fe0af81df037d20be0f991b888a7106c0378452901720bc40551bf8c1a14643534729905a1ca28dec2d10c1212bc8d551bb8ece0cca8dcc03f01791e3e41f878f076146de0af81df0a2a00e40bf51b583c6145c2b4519984720a3c8cc51b38bea1a22851c241214514ae0f680bc8a5314a42bc852aa3631c14353443b883210ea8d7c59d042d1dee2f286888ecf1dec3b351ad8832012421c437986f20dcc1e847a18f42145441787d70ad946ae32286668be717c42f98024a3530bdc08c518f88260e1c8bf919b231e1ec28d3c05b23291fde41787f70bc1469612082828e0b1c143d34823905a208a8d1c6b3011d468606381410231025e3258670812b02540008096a33f10440178428a24f192c344408383de020a35bc7450ea10b0616083d08d67449c3d045db8d6e176c359519d805e20ca8cdc2390c5a09ca8ccc2fb04e1465e17b811ea32b104c3148531088d464e3fe863aa323102c2e190f4900f201c3b8518f8fca1dba8c6c7b12313462431b518b85ce03ca8c4c7e51009461e88987fca30b0bf413848338822183428984288a9f106c24288328a9b15342c0854ea18301ec860518389f6152a8c0c515085145de1c39176900f1e6c4038638a2ff18a429d8446a2fb458402d917b900a024c38ec7e50e3945e601e813f22a145de11c876ca2eb004400681cea2e700340e8476d8c46018c139444f8836113a39dc76d102a1cea8b8c07508a545be2ca916d8b72)) (q (ReplayFast.packedGroup 6 0x4dc684f85caa6df13642d3936da0b24dae84f85cca6c316242c1854aa1171d3c2e5505987b6035410750078b5216ac5564ff9a0b218ea75cc59f26c10dbe75c900705263fe2192d08b06dd0c8619283bf06414da60c891aea6b70fa49ad5367a6621f729b2c1910a494d8e2cc906ca6c30fc482a530d85664c3240ac2b5065a2052114c5b708021abc114535f80e609f228ec51d106d4d7620085b70db54d6e0c78214a6b3185413050c780ee42ea114c1bd0dba1d5c114477381f6431a16bc78f0ee60b5a9abc07704f91dde3bb871104210dae1a9824906d54d561f88218a6a71a7c1b65351892e12d228ec7cd0a394d3e26985c6a69b0f6434f86cca69710fc2a3534981d6039401244b1892e12c29a3c1970a4d4d162cc874b20aa0114073818100490db61ec836d0d994d0e2cc9054a67b0fb499e5341907a1b6a99fc4ff02dd4036145900ca67b1664982533b85d64ce630a8262a66f13ec2a4533581da42321c5c26907154cce24b84cca5fb179c97e533190761eec2e3532f80f242ea3bac77505ad1e5e35e86af06a61e5a987c407261d1f163ab82268a73040c2da86bd0cfa13343e087c50e1e1cd43ac8845045214e436e532d8b66125c993532b8cfa1b6a98dd31b09914ca60bb820c86db422c1b653278db61f0c266532586fa0f1417653238cee2d6c07d81aaa64313ec291531f877e0bb298ec42102e2149298dc7c30db94c660ce9054a62f198453a47918f22211a3cbc7970db94c562018322a6271abc36c531187aa03740be8210a61f043c862530d84ce0c7a3e8c7d1108d4c2e3cd883aa613128c2c9530790721ee425a530581da086a981c2eb057a19b2980c52325ff013489152fd8bea19b297dc04b04b9466e2cc909c8eab166410d473380f2114237fc72f0ea9127e3089298870714542b690cf00721e94943437f83da4572165c04104c10b1e02a8129011906ee11b84130e2e1c5486d868b222644348cd844705960b1c1c1837f03761ccc37d849f0dfd41960389064a5f318b413852f7a53204bc894416582ca0d7297ac71d100a4892926c07324994bce302802d0e2e1c5486d868b0fbe093492d83d5056a0c22978c02d025e44a496a47798b8243d2003c093000e0252184c62300b2496c8ec835307ee0c243bc8732a5df024438e880522c14bb603a91f0a5d700ac8e986b32301488e28c9222907f01cc41f43058c4618f2180c605005a188c02a87170e2a436c34587df049a1fbc92d91d906a60f54180830525d31e3c3b982d8a36717bc8d952e7805611dc94352c38c2e4b0a972c2950c1e0d9c046875d04994b8e2e09062a5c301dc8d252df89a628aa96ec049086d4b6e048871d100a45f296cc60522c14b5e2a290b0a5ab181494c52d38c2e013c21e50f1819243c2968d22b01294b3e048922b8e3a48aa966c62108da00b4965c605257d194e32982c2a59300bc04948218c0a18744109298a38f18148e35159a2b24756014805523a94b1e0b1837b034d4b1614f90a2a587013c21d52c18052187409892bfa2b2024295ec30f23414ade20792b6a5770c1c92d52b9890646b295bc2a3069d4ad630187958852109c27984b50f721e52959c2cd066546163139184a5630dec13152af8c4e1f92956c611084d4aa6313802902464aa2940c51525014aae3138270a5530c1c953c091254b44ac1385095a54a42542f1826306170dc4185827ca54b0b841bb825ca54718cc14052a185b60f4294fc4650c754a762558aeaa53701a409f80c7249d4a6601982cd2219449619991250c7d4a5e2bb854aa52b178c866529387ce41e2948c1c302dd4a3e03581f101794a36148921b223e440a945c63323ed4a262c085d4a50f145421452858c464982941c53308c6111a940c611221a426c214527f90421f7a93ec61704c549ee4d789250366252a93cc3bf05e149de0218489017549d630b8260a4e70b8c130527183be49be8e8853308af115c3d751e182be030c01891e0a4db01ac0f880b6a3c3104c8f091d0a4d7010412e52698c0a2082933c0390822057c00591b6a4cb436c3ff8638a4c7436c12652618076181431d87ff21b6443492fc2c522f14976302863ca31f188c8c7525b8c460a4c13852598e4a495e3c4838ca4ab016414991d2a4a7493c928c01d03a9493e31680670d1646a4138524d863647fe31890be9edf058c8ff915c907f0c6c41f4f6d9eda14cc7b7524b8ffe429426a9108a3a301948e852498d2220cc35a87c90f49491e2e587350fd149160b78024a00317b43364f6ba0023daa855c609018600d416880e12156109a914c2912451490e2549108a4830d7c1d2523f881e0d328a2d1451e2148568ca8531242948f62ff918ca4770edc10d52398bfe18da8a2d1451e2201bc7c284c1216218bc7c647a18f421e7291bc62f216106fe1c38535037d463e8c7917ea45348a48bf5235a14a48ce3ff863ea463102c917c5c320c548b63fe9160a457201431f52298d161902913d0a50ffe440a0c5c18b02dd4896300863ca2c700d48b152238c1a10a2910c1b5088d487e4ed8aef036629f290ec6031031486e17d8270a4330f9482a5217880a08b2802d1870c7d3dbe29d90049edb3db42988f6ea42b1ebc867856aa4270d640b752118b061752907c2a500da41d2800c5330a6a40023e3c7c70f45481e29384368c83) (ReplayFast.packedGroup 6 0x1df440590db237a092c462c8c5009e010c63148c598de01046d148b39986321c16880431c4212bc56480a712dd18961e583c108560c7c19182f7094a009c31291971166182c886875f0efe0ccc1e583c1271e0c8a312c3cb078210ac18f8323094a081c10186250f03048408b46258096081c10290e905ee009c10188c51622189458c82d106661df43c0880b0e3a46f40468d1b03b607745a3d1751a8d2c66655846116311896103820521d218940484b1185ee330c71082d11ce211e489248c5840e081487488c516220254312c7170e3242943bf833305a232ac64b86090c492c4602b8207040a43a410181db1622073c3228c991a8e0b4425790a09623016c9628e3c918b016c22c8b191622231471e4b1988b223146574b1185a20ccc3be880b237a3834462c63322e122ce01385910b0e15fc2c69197193e36dc09788b306661df43c0880b0e3a46f46d1804d1a1e2914003808d08b2016c4624a45840a080c0ed81dd0e3f073c69d442b88561c7c6b348c5a2e24662459c61b0c66369c6d7805b0bfe11b495f471f8e3e22cc14a88b7852e31fa459c8b3085636348cb824b0ebe1dfc45782070406047c66a48b38e3e12942158d8d232e314464f860b004e0a5488690db0ffe32ec30e863b090232da38fc71f1935220610382031cfd1c7e252804307720f2c178842b1b1a19148cb820704061c7c440860b04961d7c406877f237a199c62488af1cfe3392457c2ff024a0cca440c043040e080c6d184af16222b2417f80a7022a336238fc0430e3e22cc6d1471f80860a5c45784af1c3110ae6c68207040a43a4252804b00820ee41e582f1085622046558c51192e182438f8ca30502186c65d829b27191c7e147871e91030b4444088b3895e22be58885870782020433e8b4691030b446378e1905362b3a215c04b0082081c10290e9004e0a1c12a888105a210ac637812f053e371c17e862700b20ccc3b3827088570b4410084af0c1246f45228b19101e4374213842b02fa316423c8d2891030a1c65d861d27191c7e17e862700b209c43b490a50c4b4b9c65b44a587720f2c17882050782081c2528881047e091c874886f0e3e009445b862505a24e546618ca3063e0bf4465462588360f2c10083c1197e39ec70e8e390c4a0c7c6ed82fd118a037443946258c4a00d414382a1190639b4097846100b64b6a440c4a507720f2c17882050782081c459919711020c7c1208e4e9103465c102820704064e4c9c888811cf636cc17e82ff0066376c67c8241022a009409088ae91034e4c1038203023e08141038dff0482009420c8880a7234e4c103820319860bfc08f8c92a32f465c9c88cbea32f0b341688db29bff37fc17f82fb1bbd37fe2c885870afe163466e8d2d85fa438a635c2070406047a459c3b907960bc46ff88b3194d12961dc83cb05e212946ff8ca70e3e22ce6cf82d5040a081c69684ad095e37cc6f58419004a09042f58dc30872122463582b10516223a38fcca71bfe0ee41e582f1040a0804103823f21d221bc0128deb050e106c2578609006a37bc459887701aa217c8cb88e1084e02cc3d48c6b0e3e4e728cbc45f1bf5442e6e382fb19c921be1028207232d129625283b907960bc44378205040e22dc16782d1193e08fc87480250bd20984143910b189223c2885c2d1083632bc1038205059e327c8748cab1946442c033862d0f8231440178461254d442e2fb85f107960f0488552a7840e080c08f908f05ee04849535399a25602428cbc261047e17a401248b787720f2c1788205040e22dc727c8bb004934b61028207116222cc0124c49989212b42548caa989332cc2578e109103080c4598881020633942578c92915322a414b82911b3522a66d782891bad1f060a3908e894b08141038cbf094a009411f8db3059a0ee41e582f1116d12961dc83cb05e221bc6ed8cbf0cee081c10184190836387471c80350c5a019c2528db3059a1844144910d0f821d6a252c5e904c209942528e6c8f831a2c90d8271232e33e2252c2871bb6106c71c80670c5a106470e803518920f2c0fb82010782117c3018d2d1c9e43743d88429084e458c22384a509e616b439a87c1099a03ec17d831d10e603744544e4f80ce18b410382030ede20148bf8271253e33e417b8e4f1cff051c08a4d2d8832387420d8e3908be0a1c6ed8067006a320c097837b012234b473f8717214a488a437c205040e09040128419083617a49cc8cbf1c3a38e401a886f1b66098414382a1190639b4097847900b6188496d486f8832387401a8201059a22cc43780d7115f39b442a841b1c72106470e845f052e1f7c45788910ec602cc38e8c83273b016c0485399a7324e529cdc29724fd4e6616788baa72f0a5c93287dea72b17a49ca82d111754e5664f829f04c14e4e1028207115222940125391859e327a9c7c121211d4e36103820521d232ac020804b18a2325c23c938ba31214646635389840e080c04a82c70242045c64953878366088a22bc53108ae46529c2c0dd041d4e0e30985228487090c120831ca703167406680c70b260eec10d537f833e14a29bed08d008a3ae29bdc1cb039a00929bcc5a90d7a07e439a4ff9857e0c8a32fc331011204f232dc65f0cb63fe2833c2b50202419a9bbc5c1038e08ba9bac5c1038e43d2833c32d07fe19f48335373a0b2))) (q (q (ReplayFast.packedGroup 6 0x81c20c8043004924c66bd8d6f10ae04cc1e083cb063a25741dc889d05d6001c1028201040e465c01288a9126224e40538ad290af0f041e5831d12ba22746bd80071ade32bc6518c93193e0a2409682fb08360814103896d0be6009486688930166215a4b6c96d12fa255c26880ad12f525b605480a715a6134456a495da46a0ee41e5889d05d635ec0038d6f19364acc4aa846508b638624aac8a90266080496a89311272029c94e8d72927326ac49c80dd12d924c605680a91262257406e8954a5ab22a40998205040e4b5401252b3915204cc10282070086009495992d5a5aa359c16688910166214296ac8ad259b0b346b352b388ca118c72d4e6d87960f04736523587720f2c44e82eb01be48ce2f485f70ce123861668da2913b35ec1038205047e001c0208025232e35bc64d8207040a08fc020802521d235cc09984ab08b6217c47080b3113a47fe6b582911b09465e20d8d7691230814103888f112200928acccaf097a330a88ec4bd1c41441e23e8e5aa1930bac33950ab85d619c2850d2b31b453a160f18dd29cff11dc72d4e7b9bbe372c2638cdc9cdb0c7c6354e618a2a115a727d223233a349271cd10701c1387618f82fd1625321e0168029193d001e0038d8498df016c88e91a6811b14b4645400781be0f2c10283b9040e001c0468c6f21d20bac6d94c6f88b247c46378c73890211e470a4c6f98e6117c63748c9919211e423f8e10919331dc2388c6e84ab120423f8e46811b001c22c8d6f011a0954240846d196e231c7308175053636ac67882cd25aa2c6445748c7853616442c3857f0b1a466471e860525aa18749324255811a35bc6288c8718c61874302829724ca4b52046c007040a081c874808d18de11d463d408d840e0814874823f08b235bc14d847908da32ac706841b004a02340bac3cb0782081c101811f219245c2046c04b1a3604bc0148e21079608041e0832319ca030c02a82ff11922b6452788c704aa2d5c0ba81770df61c5c0464de7898e3392003c0071b01376e02a8cf09b67184c04b4d239c1a368c67cc05b2599014614b92d4800f35bc102820700a2001c6288c6f21d2318c14b92d521b61ffc103820521d2318c38fc2970c7d001e6b7829b000e32ac31f812f00520a6c3ff880521b61c7496a80911b46016c02c8e0d258a371a003cd6f05360814100820721d2001c64f8605005a18fc3ff880521b61c74126938906be076c0f081e31932325c0269166800f0a6c00392d521b648ca003c207040a43a414d922b00520814101800703b6078438f405180a235ba65fce850c62379a645c05b088d0146645829b2456322c14d9235053600bc210879d1066331c097809100a201646f14051998e04bc048805b000e07840ed8205040e090467c829f1a46347c0288cbe9a47080c6914cf9840604bc003809103b6078402d8cf91a47431c6af4cf9a146347a645c60318a200d46458c8f0c3e1e9a645c833191532fe20d80249907192c8964c49851a367a5a1c205040215fc2c6852303452c462f6867092df180c3028deb009e367a499c61f0c7922de97a80908be7081410385f28e131c246f7477d9bde12f46f947099be612fc67040df81be35ba252c133095625ba06fc0df1b110cd602b81dd0119037e25283b907960bc42bf858d066a037c3be82d1116e010c01f8525126602a458888c51c2a1c247088c49026625ba384c4871c321c247064b1185a212bc5a1896f190604940998ccf0f82348a499c58d0afe010c01f85250efa0b4458884af1686320c692893323e2347a641c5151b012c460218d728e13182c14b862108d21c22499c45d167522de06f8c5e901f35dc22f8d848efb009c6288043008200fc6559197193e325c65d82970fbe1d8c86e9181196d10ae22f916081bf326c19a84a5004e0ee41e582f1025e203c3be805b01be214c67a8c6b05ee0c6c6eb828f0c5a09c4953876908c2436c70c824b0855214e02d85ff053611b497740df80b6104c09782d1004e030c42988b71c32013c0268daf1a5208dc14a824b0eb61d7c3b186f70e4e1c7406f8173011922de09784610c49214e2ff829b08da18848ac477d804e214c09782d11c6a0a6c45b87690efa0ccc17b8c6b19d245fc8ff8dca916f17fc2c882050b0e15fc2c68207214a436c125919921d23834459c4af08f2109a429c2d1040e080c31790cd08b2120c4598933023e0c6c45b8e191b8e0a6c429493385a2339445bc4af168922ce09786251c320a6c408d22b23a9203e09782d100fe129401383b907960bc440884ad1892392c027829b1f0a08dc96a875b0ebe1d8c3bf871d06660bdc635815719da015440782c6902304bc168807f07720f2c178881090a7016431192a69023056c4b7480f804e08044b7893310a612b462480d3009a1bdc0b98d228f07081c101831b023d189625790aa866b189419a829b1b091e0640790dd084d10ae0278dae866b18942528781066a108445b88c4866b1e0462882d107960f0421583231b1a081c1018c6f237a20443c1811705ee048419a478187720f2c17884a5078210ac19180430082465c3c0814718922d123c0c20704060f2c1e0842b022e0c8a312c3cb078210ac19182f7094a0ee41788207040618943c0802711662c446288043008232ac8cb8c9f0c120ccc8868b19a1b61df2588c2d10666) (ReplayFast.packedGroup 6 0x1cc4364939850e129450e8d3718c62d0c6d7802d1cb6078402b85870b1a39dc2a589391a161c54047845908d620b471a4d0ba226469c8578e349273129450e8b430402048449c8d0b024632ec17380f49a6f08142c3858d040601dc851854703b1319e30984191b5612041208591040a161c2bf858d040e01348948025233201dc3108d3b03c214cc8e887af219e439c21e4b438532359a50ecb43143a31fa382c705237d21b6633886d098e342e67a829919b1319e3188311224d318e6aa82991a753126318912696872d0c6eb828b1b5d2d0e14982991b352876633828d18c524e61038203061e0452454c1ed016d213e30a82e904c1154624580ba894b0a1c2c3858d094a076c0f981f1109e154412089390a9622a441688571a6e35dc6c08d0b1ae636540328e60915302ac2f991a490a304fc0a28006909f01b42a8c287109e15444288d66894b129410282031a6e226e03581ce90a3010491945f98b0e15fc2ea44a5894a00fc02185f88e1312fc66a45f99a1635cc2bf858d0a4a360428a81df143d12961438b43094a214405b85f9113619c419e82870be60a04384489b840a081c44d45f9840a081c2fb85f9004921460368b430e13359c2a8cd6b051a3612252cb4318922d0c50e8287016e129409f88a9035a08142c3858d040e0904012841b0aa24514384829710a1312603688a9915237ec6248dc296870a1c30a9233168609828ffc57f0b1a478629392d296870ba45a14a1d943a05340a88b43800e01b44274a1d911e06b414385870afe163405f80b708b2121c029806900da15245a1852523fe48d430a923304c20ba48f08e191a5238d450e8e5aa3c308e4311829119c2329c6fb8def23c2345a91ac58d0afe14942c381ad0a9248d4934929d143a36ac1468e5aa53b38d41468da6a4d3368c1468e18a46b34a41468d0ea4670b949ac51ff8b1a15fc2928587035a15246e98dcb1b8e344c50ec5330a2a077c50e51bb8292423a8cbc43f091d09b601491d5018609b438a468d8d1a44328c0c049227d45660a6803d017544a61028207048201ec012511d8c2200ec885d129221942ae189811aa14301d42484931861e24c2736c28b012117763138471051a424a136c2390e521a2c138826d020a17740db86f69bcf0a2c23f8623259532ce25f8d7698d716dc1134b1980ea31aa4d5c00d023d25763e3842692ab17fc149863a9263081c1018073023d232646492db1c2123061ef86ce915f37ec2368dee914701ec951486f88fe181414c92c090db36dc14c8e7090ab15740d98d5090a333d44378e4a909f47fc6b747678ece370c14d8dd68ecf0a3c1498dfa82ff014458c833281bf0bf48dd91848017002c0bf40ad8c5e449a053c0071ade326c092812f19aa01a462f4007814e001c2528d6f193604943b340a781be001c252888f10da029c05980ad1ade0f2c10283b9040e213c012823f05d624c4428484f894a001c05380df111e21b40598459050e35bc1e583b90402213c64d82ad05d6228c06e88549147359c6b987c1807618444aa849e8ecf1f0466a40a781be001c3b384a5111e21b405384e88ecf08141038767113717a42f580248ecf081c102889b004a17dc06f87670ce122066db84c719b11d9e64d8207040a226c012841b0be6037c00384a5111e21b41438d6f07960ee41e082c505d60a8445187671c1a257418f8e211102379a451c3cb0782228c20d8e3507960f0418f8e711102131c67a476788360f2c1e089ab063e22046ff88c108be372c6748e3d22fe1d9c45749ab8be625761e583c111471f0418e91269137037c1e583b9047e17e4855488f8c26010c244843890db12940038d6f07960ee4451823f04820bac454888f10da0b343e0824119460f041218c9305f6224a436c20110da08fc64f80dd1135228e00388a3007e009c6c28d6f12ba326c6b98d0b00a21d8c86e91811b0125760208d66914736146b78207040a009445182910be646946b54857901e35ca252c00710ae0a9c2524955a136109a448d26900a1129642b8283094921be25f8e34894b001c42b82a71af6001c42b8241040a081c2528041004a106c44844a59ade001c42b886f048224e406f83cb07720bac4aa803f12ba18cc95182f7135604cc65984a501524332659ce191b4632cc8508b1900a126ae65d8cab08e226aa659ce19052e368a4aed15912ba12ac25280a91676116c2388e3492bb44747064955840a081c919802490df0b14437895d12a921be020886e95ab32ec1668dae92bb257485188709357327c65d8cc3192e0a5c30e938a92bb10fc8ac82cd097a36da4aaccb3059a3e12470c8e1195522466bd8d77097a363242bc857112239b2498d2cd1935224642b895d000e22446bb889d890a4bb2448cd6f000e35ec44e83b907960bac4ae9197193635cc6c2847112a921c62c885870afe163465782cd2331215e1dc83cb113a0bac6bd80071ade037c42b88711152229416688c300a21d8c86e889122c6442a448c1330c26010c49c8851112202cc21c48c399ea0bec6eb48a59b360bec66c487190ae0f041e5831d0772227417582011262229443880dd118525b66cd88a922fe36ba498cd7b1ade215c09983c107960c744ae83b9113a0bac0038205040e24e44989197004a22a44b682cd1b4611c46d7496d92ca029c5614939840a)) (q (ReplayFast.packedGroup 6 0x1f7a0abc105011e08141018157048209542eb8e3d0c3a1cdc8e488050e3a024404a805300ae076c0e78d4a8e6f023c6c48205040e383420c8049004a1bdc02992ca8baf023c6c48201040e016c31080910e2e1c5438e90a521b6444c40284470e6e1d9c2eb87df058a03da39cc5ad0c42180c94f8739084d1d9e62685ad0c42034404781f70092011c7108db70c064ab494f8739892e1e5239bc08f1b12131c25e91c919f21ca402480471a451ca61008207078e03c407b81430e330ba47c242558482023c6c482050402081c013802f005a175c37b84c7078e01cc012841904aa348a37bc5910402161c2bf858d040e09548cc45d78402081c12a8db6878f0804103825519b10b5e01382d68373050c8474157820a0f2c1e0831f02ae37bc70184c70372338216bc02d1b3e095617480f68373080c3be81430235055e0ab81051b1a01640478201040e461406f876f058a1c74048802701ed055e082808f1b1208041038dcb19f2366c174804701ed04160ab8d89020a0f1c12a85d71c690416082800700e201cc0ab8053014e023c0dc82d7195e372c6a5802901221c5434591771c850b5e04780a7000e014c0ab810500e601c40dc8c9b011e00a4048871522260b5c6b18c6f1aa10b5e31086f6837338d46eb8d550fc639da082c157020a06e471a8caf19d20b5c2ebc45908f2437c70642d7811e20420dcc10502ae001c02980a7011e06e423686210bae01dc16b802901221c5438c91130efe1ca466891d119e11ca600380771b12185400680a7011e131c3948d431ab6192c318868905ee09dc13082c506651ca631080530def1f848e88e6885af1884236808f1926326416b87152226474465b45d78c4211b400380530bae00a46538c9319461fbc3b787b1088e32dc2988cca8baf11b4053808f0bae34146378cf08baf11b40038053014e023c04887150d160f041e5831d098e175c7048c6f1bed175e047846d1b1245fc73d864b0d1232fc6378dd284f3180c21341b9800e014c053808f1bf632ec67a802904aa024438a868b0372355403b8dd7047b18b43f241b99976001c053825500a600a404780910e2a444c39b410582ae001c02980a7011e36241e583c1040644c464383c701221c5c38a90db222609e4209823d05ee0c7403b8277020a37ec6d78cbb19ea355411b92f7059a030c37d85d714f606e422341058826029c0038053011e321c04887150e52444c31084470e72336464f8d3b018604140dc81bd112a1bda39cc0a7011e33e213cce351bde21c43ef8da6847b001c11e807f056209e4053808f0e721d9c67c88808ecf449c6c44739800e01fc1588077014e014c0478c871b12055c1e380910e2a444c6aa87378fc239da1e3d131115e095471a8caf08f238346d988c684ab11b42358e5a847b023c053807f02a6258a0abc0a7000e01fc047807b00ea08f4158825502ae258a12ac07f000e01ec11e82b1078201d41e5831d00a600340478d89015a1c6c12a8dd71b36370c65183c71b8d1c6e241912284ab001c02982551c0639c46db8cc31c420f1e23c92f084ab321c898800700a6029c1e3876f0e3a024412a830715861c6c470847915a91c6e6fd84791bd50f1e313918504e20c1c670423d8782001c03a83cb00f60c74029808f1b1208f405684a5078e380c6f58dc319c237ec653847925510f1e04783c70e3633f467a8cdd243a339238dc2d70e2a1c7434588050e0e1fbc9578e708e0f375c6ef91c91b8d129624190de878f116486f8c7304db39fc70c425599ea11e4672423d800e029c11e826d04aa441c725426d80ea01e403d8053011e0f1c65d8d5519ea375c461826c878f01d403c807b00a6023c1e38cdd19a2324c01480910e2a1a2c8bb8d04878f01ec04782d70e2a1a2c8bf8d6a85af475464d423d800e01d403d8079011e370c6708dfb194e350c6f9847f23aa1c5434591771c1108ee6e782fb19d9023e6c48287011e24e43b3823b036e001c03d8287127208ec0db80070ece01cc00d82d7053633d471a8615078e1634263823d1ce10b5e49c8767050e08ec0db800700e6185400d83c70b1a37bc67084c71c0608f63258699225908ee11d8dfb0532367a11dc29b052a36ba10fc39d03a506de023884e811f36242528287040a080c43682470c2a48cc172804b001a009c12f835f011e06dc4628c7f18f631643018475250e14543d28739219e46dc62e81cf03b2076c86c41b79b0a0a4c6b5408f9b1221b430a828705ca097c1af9233009e012c2948027001a011c1238329094a161c1e0858d1a6e24c483a80810a961cdc10f808f19ea33c46678d0119ca31cc0db919c843f35546a38d091aa2358c6af860325ce145434891b0811f01540478e5b1c2a32dc6928e6518e6048c0ee91a31c9d023e04785351cee38a469a860325ce06de85391b6811f07dc1008203011e08ec11e88b510f2221c48183db043e1af416b408f836e34d40478cca836f015429482030e3634a46988d1b192e31cc30f919d0a26492420880c30f522ad40db87068e37023c65d8cc7195631cc8ce86910e09023e0f080550246030c9338e191c4a31cc8da871b011d1cde2c3858d0a96009c4628c7b18b2314462e8c55191e10448db851502be030c02e85350e6e23e437b486d894a21b462f4939894a317a436c4a5143a2d0c49c807b1c6a) (ReplayFast.packedGroup 6 0x6e211dc23b1be50c066bd87091aed0b5e0a6913e84db00ec308910c84ab44fc05341f7803644da0dcc427213644320abc1e314190416082891f02f224d2082c17d02f62462075cd89020a03ac22c91ef18e603ac0828d8908b247bc13640eb9b0a04146c48201040e03ac12a81b9004e00bc016802b02ae03dc1e387188373095407581051b120b5c0fb8301037207dc20d91290f060124022804719ca37ac68d8da300aa04a470a81e325ca3892180c10501d6095416b81f70836023c1809129009201140238deb066a0484094908f19c90c0608280eb04aa0b5c0fb808f1b120814103830121d20f1c7c28e531be6373c30285908603371c26280591bd63394094830101210f1e30992b8860337ac6ff85d683ef3624068808f03ee0804103800d00a601ec03a80f7227e1c1c17481210e36368c0488c471b8e0c0467242d781d604140478d89079608041e0820708420f1c16b800d00a601d418e80ad227e03dc09082c505d2024488e8d9f114a175a383cdf30e2a373a16bc3c704aa03ac0828d8905ae06e60dc8dcf00b21c1a0dcc3cb078202b40dc831c8e0f188c383471599da04a49cc87ee8e0f023c6c483cb078202b4953831c85af0f1c301842104aa03ac20d8105011e0b5c6e180590e0e01143948d168e0f023c1028201040e44fc01280f7024208fc162911d1b3d0b5e2628dff05ae01542eb86f7825202422ebc7150e3a1a2c402925b0e0d0b5e66e82d70b23016440c44c580fe03ec84782d70242050c30e8dcf00b223221e3c25501d6106c082807b2252011426281211ade04a41e3908f199d0f1e2c88121083644a4023807b0c06023c09482d7078e18743ff88052312436c38e85150bae024c8478dda8b23106c8948047008a01ec3c185910242023c10080f5058a1bdc02a81290e534bac6fb46f799b24a0467845919a2e04a466744c5820a03ac20d9129008e0114301808f0e5213144998d34898b023c075810504aa131438b90a524461e7473244c5883644a402280470c061ca403d8091012a01540f18ddb0f060f1e8e482d78b22161c2bf858d21c606e47294255820a023c16b8255001a01240228047078e131437b8783066a180c31f8729801a080c3ff8805214a436c38e84290122025402b81db0bae45d468445d78bae291219ac2031b46346c3028e210c3a18ec402871d012a0cd40ed8b468def003402484c5008e011404786f71b46346c672860500aa024438b90db0e6d1bde00684c5008e133c03f808f0402056407a82c50dee1c5c38e90db100a1f7c8be861f1b7d1bde048805519a9175e0bd824c898b080c0908135025644ec67043c784aa00341e38121026a04ac85b43c7820a095402282d7011e0f1c048809500b23a1468943c7820a0954023804500920b5c047871d100a0f1c26280591bcd131638b90a51b8e344c9118de2878f368c6cd860306090956075841b22520b5c082808f0402081c07b913f058a048412a87df0ec61c7404880591ad5095689f81211b12081c10080f705d2106c894808f1b3e366c02c80910e2a1a2c3f7825524b50b5e075841b020a023c6c48201040e009c01682d7225204d407b82c505d2366c914912504ab0f1c17b8b1882af368c68d861505d20dec13240eb820a01fc6c4815704aa03ac013802f005a00ac37b84c5099e080410380f705d2175c6d144c5811e362410082070e5203dc1748da31a1e36ac6338dbb12da447c3f840eb8402081c07584c5024203c2262c73901d6023c6c48201040e1d9c02d80910e2e436c07b84c5058a1f7c39444c5811e016c04887150d161c5c86d90a51b120344100857f0b1a081c07b82c505d21f7c262896d1b46184c21e8c670a4d1d9e0478d890402081c716913f028603dc67482c505d201546d380910eba1f7a39cc0eb011e04d439c87170122016c6bb4739826a03440478d890b2208042c3857f0b1a081c85290db0e7235cc07b82c505d21f7c26291988e73133c03f8d890baf12448f740eb8bae011c022800d011e0b14075873921b61f7c6b347398e72081410187170f5a0244049812903b635dc31084470a5a423c0e88ccf03ba334239cc2070406016c02c80551b9633a418d81148baf011c022804901a2023c100820301ea04842eb87170122025402d805703b645d46a545d7811e436c2eb8d1b1b46181439bc24d06ce38922ebd0a5098a347c3ce8e30898b180c208808f03ee016c31080910e2a1c748898805088e1ce435f86c1187e08dc37c4255811e362410082071bde016c12a82d701221c5c38e90db100a131407b896f22c113160478d89058a0ba43ef8d9e85af080410382d684ab016c10082070242095401380f084ab0484100820701e204843108c4501a2023c0fb82010092011c4b78deb1b3e03d416287df0eb61d8c88990dd088e109c24b85ad09aa4ad20abc10502ae048412a8def1c06016c89f80270c423114068808f03ee080402480471bd6367c25e80f5058a1f7c3ad87632226437422384c509864ad212ac1210b22161c2bf858d025204d412a85d721c644fc006908e8baf188404782010bae44fc07a80270092011c1628da30c0a49fa2ebc62100b6034404781f7040600bc8e487ff0ffa42948898447098a130c89f92b5001a44ec61e4255811e080471e913f230203d401380471c1a0b146d391c921c2)))) (q (q (q (ReplayFast.packedGroup 6 0x5413e4d6b81ae082a6b3c58301ce033a6b1c3df0e290d6e280835a995f10042db8caf26b9357e1cb8bf499cb0f7c67242df85be0f426adc2891d3935560808f249aa343d403890629a9f0f9c0cc80ef0429352e05b8d3f007e08526a3c831107a1e526a1cf911e2a0c1c7d74d3f807a02da69dce931dd204c47934d379d263a340938ec69a6b00f405c4d318b6210043ca81bd195d34a603491e49a4b01ac0ea438f8f160e3a691c06d2349347e22c863c8d0710243414d1b880e41ba68bc0ef05d514fe2ab853e9a2706c41c64c4d8b3a3132687c5b721f5342e25686ce9a131be48fa4d05801a09f2655d0ad04fa01dc2a647fb8b86102c3fd46838d061a0465546b78d6e1c52680c3bf05e533f62d9932a99f301242924cf5a1461532678c1c908961532676d05d0b6932be3ab8224848b09146574773a6ba1dcc6354ce9a106231a672d05f0e8a231c36780d10cae4a4a670c6c9057a0f42643c5b7190d33760e2920299b301a405d4cd583824cfa0ebc4fb03ad33461fe8226999f08141ac906e99970f7c665820c9977044c65d4c458fba4c2c6224ccba1064822663d063018e31ba661c18703320092622c661188932fe9bd90f48ff71fec039922e8ef7178c3bd4cbb8222009265bc183004932ce87a907303a90d6e1ad86988e0b1c1445a49079216241c2fe4caf86b20092655c3e720de41ec1ad85fc99330c7c64c8322994f3c4c788828d1e3d328e0248492992f415464b821a993f01d42474c9980e6469264bc04501e5324e10d9055008a4542647d1011de23e9c0938f14991704c47784c8781fa089a639c1bd04412b5656a837c98b30f9c62c4c6fa1ea418c038811898cf453485080692299318e1f383712541317e024843c8e77124c39d848a98bb01b413e45b581fe16d41134c5985da31561b883d09037206c3534c518cee02062e1840b010131360ce821c988f1a0c2fe480f8b3a203a622c0d9187f13549a84c3d82e214a25a3c04724e5224e1f48892968706f42d882249633065c2944ad78572416a56ac3c505e50dd61ba82f2956b1a6c3fb4a7b852a4bda522c47f25812876311928c941b0a7c84a49558d7a43b21c8c45f0721175e24085d682af11dc0ab43358c4625520bac33502e926be100938093030a5c978496f8c424a7a4b6c47121252586238918e8f4311d43d047378b4a1cda4abc61d24712516300893285af183c16b494189f64d9249cc4d326a124d62d99066926316c49c34625824a189248fc3d726512476240925490430a5c410406580ca4a0a48cc29919f1240e02c92ba91f300e494348e182d20752360c04923151afe02f921a82c307f40b044f9882e13e2324c6c10c911a5635f86948e4307f4390472383fe1c8a062c1ff018923261ed93848fcb16dc3f2479587f61e52463c3df041d231603992bc8b0f01bc2c348c380ce4be245fc477233922d601c9222915f18bc96b48a583de431a1bfc06b06fd22561f693049127167498c4887852245fa3f0c0650fc1220620290c48fb7080c3ed487987ca0862132c61504c921c620d912890db013c93a482d80f620b2428c40120ba214242ac40526e921462db8225035a152a427d0df23de0baa408c21b26fa03ca407d0550436031c85a47ef833608723f2c4010db11ea60bc87a587be08323cac5af26251e0e1f693448efb03b49ad476f8b4a172a37fccb9196e164a09dc2270dfe04ea005c0c30062002a3b3c5cb0e73435c36c47378aa614fa2bac4970ae91ca61e283b504a20bb238cc5311e191c5606b820e8e13102c8e143ab80820aac9194265808e0ba41324391805e180c41386210c06458401787ff0ffa429488984290aae322a1c7c39107560e3a383c02d0c0a209a2f9c05924b5175e30187a72339161e2439158898b00ec3088428878301ac0b181ed03a90cd603a91ba860318bc34242d786ce0932121c00d219908ee311805f01d7479c13840a780e2076204fc071023d023e30184751031001e0758c5f013e001c0348850800f3624053800700de203c6c480a7000e01bc0478e3119e2385444784bf1c8d023e6c4809f014e001c036809b00d601bc047888f10ad023e2c3858d0a920f041e5831d011e090c716823b1a9e14cc56b424388c611ec71a400788b20cd400385f305ae47bc86682431c6238b42378e0c8487090c70a84631c21090e22e845b1c8d029e04f8335011e081410380a7000e0b5c1808cd51af6090c012841b1965090e6b78cd50782090412188bf05f635aa180c335040a081c05984c5004a106c18044c58782090412188931ad6335417d8d6e814f0f2c2c383c10b1a080c037809d00da01ac04d8099063a1524569921f014d027e19a809f04ab44fc003409f813e0cd404785870b1a01bc03680a3014201a4035854904aa0f041e5831d0406255c48d894112c206cc053c7091a85027e0478d890796161c1e0858d098a001c053806f00da01a4035831d0a92175c04f8dfb1bde350c6fb87070a6626ba04fc08f098a001c05383c100da0f2c034831d0bae01bc2c3858d00d615246c4820311861c1c384895b013e49ea384cd3f05f63342383c857111e08ec232847b1c61175e03785870b1a01ac2a4820312f6255c4c08945013e215448e4591874602e20dcc6110371131619a913e878f41ac4bd4335801a00f400341b98076) (ReplayFast.packedGroup 6 0x39b60168e6ca37b01641478090a26b18b489a4781895e00d43c091bca26744cc12651e58076093a8e1c5950a4547061f28114a37f16e499b51bba37626c426d89b4a377137c26e8c00a29716a48a551b780da0a02704c0171c1146d62ca9320a363082c84f85c8997f101465f51a383620fe47fb519d8b2a418256ac3e704a22b528c5c5c70fa648228c0d3830cda1b248e04e4386a6390a8bfc4070b8648c487a81c1197514769a6869f0a3945f61eb820c8e0f0a643834175a5da05d24b0c29112c131ce1fc8c7299ab061466a4cfd87fe33f216bc03705ad22be03c88aea29b0f2c003865707720bc20ddc06703750c261498308a04f0a4c97946e180ce1b82805c07124a51e5e1fd87968a73100429c4f6f80e23dba5eac3e9198609141be4a05a0160a4c813418b885e062c0124a01940a2f542b08a00940b15942af8a04a2930fec5ac511d8b5245242e54ae595ca15645734ecd9d9a11c476f4a818b5216ac54050e3953a1e5455650d9802a003407b41838306438a55dc5a90b56169455d4e91a1061f72668c0fd19a13a3e69b8129024a04b47474e89826a04cc7444225844a17324bcc6330bf9257e4bc9020924b4474492491b92be158448d46a58d4a436474881351e35305629a8c14a02742bc21b497992f23cba75fd0131dbe0a4475f44558bc611528a5c7390b9945269a087e6a27f0cb459c5137803a00440795131895e3bda894c59f0da540be06583d0989b0fa4626418b89fe062a7c8cea11f560a4c7c849ad88f240ba492c9ad1249447e6619054a23b15942af8926a1c7140c871510794860cb452648118b3e42340638810a0270a3c14d9012a20329945f380d7135143b68768a050ab62fa2876c5610aa6281a857c04f215d0fae1f586d28ecf16a43b34c8ba14e322a519c0d71465439e2d587130445062e1ac818a8597185416550e386b24a42870c1d302dd43663528129025a3a9a863c86d0a4542de02c886ea07b40f4825846d1db53b9e1f393249d17184c21a4c5f8c26317a65bc03f196e02f2093cee7024e3a2c77b508b83e607c49224e8b82463a9a093c12702563a2a801c06f008202ea112c74f04493b9e78d8ee702623a42352cf150d4a3e9a7fbc5ab2116089251bc0d901aa28da62ac37718a93ade8018eb7051a0a6475f4eb79d6e0a4c7fb5003a0063b7c1459012a15f0f9c024804d15a9429e8538ef7025e3a9a853c133026a3a2a850c3c5076e0df2645cfa719163a82840c06f02b12b4617f82fb1f3d25e6094812d1db50cae4bc908106562b124bccb0d15a20cc44bc509b8b9a1d3c1135095818e00f407949598522230a195c32b065a2562849c57902dd26b62b089aca11f00549285081865e0cac4b5507b8b3a2252839c017001a06a2835c2f100964ce2746c3df0e8a417c46386cf01a23a32833c3531d8d416e8b492fb042925062ce894083ef024c3ae910c822b167410d4019803207dc2fe40a7822a029a68bc1151b4d094e1298d16a01b03bc7fec18d042934ee0078d3a9feb07c487a4117801e003408b4e53808202da08ac01d002e04520fbc1f7004204526e9c5b30202394a1c5c3fb0d5e374c8a4838a9e3f06f471a4cbf8b8232fa110c1b104411fbe2ce83ed01de1fba788c3fb1ba5321e1ff8c869e1b03448464daf9b5e0892774c04b05d53b26173834a97970fe42008bca9d8f0ad41ea87249a270d4c6894e538cfa394a75ec11d0c6937ae61a8deb169d1ade35b85b49d6b0fbc1e84e2d9c5a0832749c1ef21e9007e30a866c8033007c00c81149d1b195c1774e8587ae05dc1b4891e9cff01140d04e7b8d2e140c1ae4e77a0ba38c2738c487017139a600e801101e1399600e80f08ee7417441e877286db1a7c0bd836c9ba716bc6e94e619c52420c9a64e53892e13542664e4f986e19f45bd4e43836a38d2498c4eb1ded1e1e07f893084430fe43c3905d0712088413380fb063938f6189834a89fb13fc27e835c8ca70f4418bc3170ca538d61fd86af22961e52718c4010b6938b61b392089c530f5c0be820c9c4b05f49a94e1987be1d1482f8e188ee710043b94e21807e06825a1c3f91685386646390810d9d384627d916a8e8f013c93e43698e8e1e141b44e0d8022005c05b46a9883e106429146a582563a822ecc6a90bb21a92623c681188d382600681a29c070c8c18f8073227537fe00a800d01e537ee2db8401044937de1f581a498d710046354df3880e37ca320c68b08b219026f9cd4b022601ac11644b989724c2c3ee4defa17641526f5c6611839379e22484909bc719dc07d83209bbf01dc19047c5a6ba10042db87c49bb701a489d4dd78c2a19ba6e9c6af0db90b0636482c0870320f41c0867726b90e0635e83f903f6417441e8c6b070203ec3c782b30645373e1418dcb80ee0c726e3c3f90b690e061fd85b70fca0e04112428386460a0c18e4dc39d563a7c1468e9c9b7f102c6634d3b801a0462329c0cb0ca534de69b8d3b024604ac7804dbb8e7e079a0cec59d033936de03c81d4833b06748304daf8ea61cfc0f24dab807e068a3cdc79b0969369e03881ce9b4701a405b4d9f880a418a6cdc58b0afa14926c6c2b906720bb26bbcd771ffa40347644d779aee0a4c14c8ff49b0b16cc993480d901a20021b8c4eb1f4d0b7e1f3837105bd35de75a828d1d791a1e31886869adf)) (q (ReplayFast.packedGroup 6 0x38340d346a1802200340ea45df82ba18da1d8c6030d2218dc3ff90a5103a0ec421484250d42177c64251198ffe255a55ac6ad0fed1aae26187928c53397435586291cc51a1e36486c506221a1a314c62902ba1b24362811d0d0a0bdc31891190ffa2ad46e486030c6d2ad6314815d102e18dc30185ff156944660ae91130fc21a2c0628dd512b217cc63e80411aa637e40a8926c9a13012c95846ab9cba19dc21f86ab0c6a18a40ae85850b16385c2a386030c6e1ffc3fe90a522261f846a980770106349c45a8e669203054405f484b85263792355c629087e104c0ae80c50b0a162c72e8e170a8e180c35586151cbe399c32286910c6e1ffc3fe87f7222608e43f08dd525c2354a355c60302ba1b2436386c30d8a08fc2fe86ab0cda397a355c6451096244c48086ab1a11357633e8c108a9f0f341dd8d5c82bb153c0ae8d7918c211ac6c144b5896a31d275ec46d250d344e88c8c7908da38ba2a7c15d018a153c3a38d1324f638da6aec14d02a20bc2689c15d018a153c3a38d131a5f117c6c34d13a4f6386a2a7c15d1a2611642a74d2b99d6130471f4cff897a33fa689c15d08b203141e683bb073a02fc0a681511af2361c22f8d7510da223c1784cb7a2b2051c06747bd88f6118c71b454fa1be153c3de8e3308b639223dec46f08ba38ba2a7ce0f1c26118c70b415d88b203140ae87bd2006361c2a7815121be49fa2a7c45902ba1ef4062804100de02f4801841b079a163c11f854f0b0e051c067802504ba060c8e7425d818a0f341dd825d04c61854178454f9b0e49fc22c815d0f7a0314020806f017a15f42c586170e8e4d1c2a74c0785fa2b625f8cdf505f311ec6fc415d97e2057417c8e1a97e3057422c848121be385a55ace1f253a37b23dec15d05f231c20aec15d08f21ef422c847508e231f411f86c70d92106c2fe862f0e7a0314020900304c20b140908e491cc6051c0a88cf31bf237544bcc29100be037a3dec15d08ea11e422c929500de31f23cdc41b018a0f342c783bb047e400c2c380bd02a2033c1788025030609720aec459251a3204037929502b91e3617f8b1282bb03149468c8108b201bc0209003083608fc39e82631bb2002c726846f1cb9002e11c835f017a076c20883cd0b1e051c0a68cf7197a033c02f8025196e0574695800b0a2a39723bcc63300f6124c8664741805e490a39ec6c90d8e106c4bc4723a14a22fc72f466390162ad433147218a461a6e2898c068ccb4484644464997e619f45b245df8cb2000c3fb450d897a322431886c90d8a12fc347831b18ad12d62348c7c818b0a7c062449b80964b1a24ccdd51bd211e4301802f12661ffc85288331bc903160628d6c87c309940ad40c5855a031463041af88f631f2062c0c50d161ff46c3828706ae49440d743b18c0611e48cf43578c7e0be622c90de835f188c31c40c580b2361c1548287018a120423c846d035d07f66fa8887230a395471792ed19dd06be6fc9185253d03166c38d2f1aba06bc0628d90835f016414382a91b0e34bc6b888050e3a47143fe9113230a221c2f982f71c46339c65680c71c5645dc6a4807102c2383c89a924f0a5a04840418091005634720b0c6c90d8a49d2062c059050e0aa46c38d2f1ae23574402871d238a1ffc852880b100649442f982f9110e188c8ec83f704721ae4208802f04f2467c45a850d252220cc8de81fd026a0cb406287f706ae1a4434d869d0cca058424d86fb035e1c8492b41618e4612d41d887bd07c21d3410540c5850e0aa46c38d2f1ae23574402871d005e46f409a87ff214a20cc02c929124a2467c28688b504f210448e2881d0be60be48c288870c46476411c85df0932192439186590f1a1a8c1a9874122ee079c39e80c502c21bea3a0cd870be60a1c311805923b20fdc402871d25220d4c1e186c31a260e340d681b5073e2aac3bc8bf08e471d0439181e7035e1bea324c4990f3619226aed251050e0c12697c2a91ae201646c38623050e461475e915b1caa04d46ae837b1d0634bc300802b21d318ec8dc91bc9abb01648c28e8700b246144438cff24e645dc31a8d5d00ea43a4662922b238943a602c8265018e39f4874833502c62014697871d005602428adcd870be60bdc8ad4ebd9b0e49cc912862f1d79489693984a50c693af693985f305ee1b1475e4c41808e0b8c0ffc14122a107f60fe81ff188208e438148b38c464892014c0290bfe22ca953c4af084d4a7636486c325394a8e36492a18d8a0c0294fce331c2e398c3179272a53b0b946eb529188f24b22946c4771cb94a1e2408e32a50739742368c7ca503017c50e527fa4fe385c2388e48a4ff11d423d8e12a4f749ec22f84691c2d49ee71984751c1d49d6317868ea4e71b24363823f0832185c2fe52698c0e144c2548424a4cf0bdc347525b8c42188c6e652559ada35c44438cd6a4a737546fc888719e5494630186011c4d2576254860912ba1382924c29100ce03aa91ac2cf221948be4038886a453017c14882fb01d5488e4e18661136910ae301842aa43f0f9410a46a78a261834353521d8a6218a435a521b86f645a2075c62301d53dfe6e1829905263dfa341c6c50d05480e2de840521e947d601b860f049d07de167829503ed41be1f3906f19c21a22295c06b007e14aa8f3c12109d1199e35385df0ccd4716014828f2389) (ReplayFast.packedGroup 6 0x177e22a80c525463a0c8518de10c46175c731454f8526016407544559afa1154359854f0c3a002c2ff815d018a177c3ff87fd214a1a2c6b88d41114231c46468629116a314c64a8c5a9143429400585ff02ba031445089031b92379431488b5194a345464ac2e3243522860058677214a340c2ff815d018a32546b08239052622842f94d619b92337c314807523423292681c5ff02ba0f341e182f7064e17cc6e486291882329264ac5ff1bca325417b85f2992b389c681862900ea468466448a185ee187432290a50bfe325434888a10fed32567158d070c5201d48d08ccc8bbf002c2ff85de8a9f002c2ff802902ba03142be858b0a9e383c6f88e3312ae1ffc852881d0c5232c41719169218e39041af85130bb210943308b488f37429488c454f818a1f246b844559afa002c32b80c50d663254020806f090e400c0a3854f0f3611541304c959afa1acc30e800b0bfe057464a8c71053618ec3fe868b1a9235046e44d4985fa17ca6a0c0c5214532566be86b30c3a002c2ff815d192a32343d3815d018a31f441980011032348e8518c68992b18746c885d71b052b6e17b82fd114631a2359c0291af1115e0148e0f02ba15f42c58e41116a34842918456801700a4005801f1c75154635991bc8017057406286c90d8e08fc20d85511c3639bc0db8615253a32f439e85fd1bfa00d46ec861b0c5e39cc17e87d91902010403784872006002c13147d9851e04bc02c92a52379154636486c5060203142a8929d1c3e39f430e87c9190a00bc3ec8e1f02ba397c7408a1da44e20ca3ecd29d018a1f246428293214637723e4c48702a2400a2a8c23f0aa21f6439e86152182121c3e447d99ae21ebe1488d6c8aa315440ae80c5079a0f0c11f8e1f1c4637b430a873d1b920c7c17e87d915a601642438c708aa305742a891c91d0e251474145518ffe42940ae80c50aa239f40db8cc5006a398c4198e828aa30574062861d15e2121c00f87af1cbd0ec636486c31bad09763d38628805309740148d7c8723131c677425d943a031456d84a90956097473781b7197909761c88c95143a2b6c25580c50aa20ec40db825c876332541c88a1d15b612ac1d84391943a2b6c25484ab253a3304620839095b700a456d4cd38d920f341e186c50d0a0474318831c87630ec42a884bf0c4205740628cfb1a3a18c49708d0719a648f43f04551876200a421f80c5107e348c0238d411b8a0a6c2a88c689a83011c1d88029087e0314149829118da1546034813f0aa1348e65482911949347667b8ce30522337a64aca1d097a00a400f8e7d09522b6e21f815d0916300250ece1b0052384c1d880c50b0a0f0c25e84bf1c46339c41f8dc905260a446388ded00821db40a28ff52155212e3478e228763057406283b115e11f5e72f81b70dfd1f560628e81036e3322391c0c5077615f41bd81f322b603040a5821a8c5300d4953401f8d921b0c00f456781221c8c38b43b1805210fc2454391897e33ea12ec4bf192900a66c38621005218a421f815d018a15f4361858b0a46494412e8e270c7a1ff4345911323a235241c885171a3a159c247837b15b50e462c5857d0a4605740628aed091e01041e683c3237249b40a3815124a909766c380290c520e442c5857d0a4618840ae825d0a2614546468d330ace440c6b087fd2226474212ec58b0afa148c01480c515f900a60148e1b04ba32043148e75117e1e7c88991a71cf100a612e862902ba00a46388293053637246f68687253a388c70f89570ffa444c8d38e2a805318a412e86210c06057406280290c2a4a7468483b1191a467c62d43b18536175c70340298c520974310841302ba00a41d88c8d0536381a1d8c5130bae0ec464847c9990a0a6c70040298c52188412e80290f5f3a042eb8c84805318a42c5857d0a46097421f848f00521ebc4258c8c8f5f057434d40298c52162c2be8523087e123c0ae868700521a6c646402982ba1ebc74189570ffe429401484c71992231468147af8c42175a12ec25d1b0d159e0358041018a0eec2be81ed1ca643fc0a6821a84bb18a42c5857d0a4601040ae80c5079a0f0c310925104ba389c2b391d11ac246e49368de502a20a44703456782ba1eb485288f91a66115e0628d0906f6456c30a854f25f5097622b86290b1615f429187af04ba144c28b8d491a3a07c424d425d88ae1ebc2c2843f0c52162c2a3857d0a4601040ae80c5143a14c460185671a92097493645678a6205742b387d70faa42948898833000246522b3c585087e162c2a3815d0ace1f2250ecd651bd249b414881511c151f26020815d018a300c86985688acf1b0c362805300d201ac6698d651a8228742988d450ace171420786f48f5f161421f86290b16151c310857d0a46057429991d10f5e433c3e48d230a26300c2b392250b8a02742754d239c56372434883872439115e31486210b1615f429180c500da115c91285130a2e347469185e31a1148962998585087e162c2a3804102ba031493790d31805115e2c2843f0c52162c2be852324a2151c036804102ba03141e683c3237235946a485310a26300c22b90d383b602dc12ec15104b9115e29890d308ad097602086c30d8a138c0a686f5072e09728dcc06d24da051c0a8828318b918a63148e6aa33f1e9c45a4adb95e62bb434f8adaa2b701041bd81f32243))) (q (q (ReplayFast.packedGroup 6 0x68c43485cd0fd2255c47e48698346241c40ec81d083217442e98d751ae641c240ec4191f69068e47289ef16e2241c1048023002622a40d1841911e223f4434881d221d2dc626784190836123405882090d9617dc2f48013004219b407888f1103a2dc2483c5f70be217a42fd890696e310645b88b73895a3eea5b8c4191de52db61ef8b118e8a417c68588c693df134c47849578e8a30f43d2481d895612a440e48b7a106230245ac74520be1e9428c92089153106420f91c291431d342ba485d8d8a16ec838484b88323eda40ecce91181145628985151995203601e8ca283ef182c0fb480ba05214ec7ba47a7a2c611c43d347d78c3e11d48fc47d5829a34fa3e0c5e31621199e3ff880b103a199a353c60f007644cc353477980da20ba3a0c055025611fc048473d8d16444c91091d88e47016c016910a8e4307c469246b39f523aa40948f1c8cc70f94407462989561f022efc2ef167d175e30486288aa315447ed8fcf08ca3f122b5c56b1eb614d47e6456b8a6614c47b445678ace3cf42898f488acf145c28a8fbe8aaf12fc79245518aa23f442348fc28aa311ec2318fc6885300ec21440c5818a000c30b8d090afa162c8f04499992231f42988c74884f12148e741618baa1bd20aece3f1d0e14c47314039890a437a014c4bf19fd007e2988b00801738dc25e8e728007002c267800300fe1acc3bc801f0d66000c005815d005200e42ff84271bda372402c854f10320bdc0b08e22884f002c00f815d000600a401c8741214a1ffc19a8dc50536126201cce1b1bfa37640178609095204d42a884268053007c35980030016057411f80291c3637640178609095208e4213879f1cea159c73985570c4e00e22b3c41b0d921b1c362862f210a17f22abccf7098239ca01cce1b0c12104401c8e730c8a1be43488e7880730c4c0b04029803e000c005815d018a1b2436285ff0052372414983350a9e1ff417b868b007212b46568b471882178c6738903109500e6001807f0016133c0ae80c509262baa014c00b003e000c0ae84a90e8242943ff83350cc5007e001800b02ba00e400f8e1f1cde00bc255860319823a040148ddd0c460a4c02c83b11c02310467d812b116d0ec61498623026a43a2014c01f0d660ec473e8e810006387c017800b02ba031403d9075107e00a47008cfb026a01542b343b1803e387c73780030c3a3a042eb8e5e8073000c03f800b099e124c359800302ba03145758029253a39bc14990c11bb900a601486b3000608fc6fe8e010526185439e8dc48053000c14d801f1cdd000e0148d79000600e41d8801f19090ec61d8801f0d924a8473e43b180160574062823f0aae387c0db8615253a0ec4656873d1bda0b146e4829102660bf489245578c3a002c0ae86030c6e1ffc85291630ad6155c3ea456b818a163c2c2857d0b161f5a2abc15d0c3a002c30186370ffe42948b1806f0082106c062823f106600042ab81b70c2a4a7439e8ca9011e32922abc3bb0afa33042ef8455898233ea01cc0030836002c0ae80c50d920f3436383c30afa162c11f8e6f1c3632040db8615253a32f439e85fd1bfa12ac6ec862f026639cc18f82fd16da25f422480b11cba2dcc4f785570a462dc2001c0030ad6361c6ba92c5001612a40ae80c50afa162c01c87210e4611546f247238c461c8c1488e071bf21e6e45492688e47188c31785ff0d921b1431d87ff214a490c000926701d51c866f08e0505222be201cc00b095217fc01c86639bca15f42c584558a4611546ea40398c46002c0ae80390f4e442201cc15d007200d43d3815d018a109428386630a263324699814b22b5198e3918d268ad7002c0ae80c5190231c4646856b24721ffc852926918f915ae64086231a45000e005815d00063204638861d0ad631b43318c531152458a331c00b1882130462b456b8016000c63884a90cee03141e683c306522b6c5ba92c5063d000e005841b02ba03141dd857d047e010403787210bfe000c2b584a90f02198c2ef8cb90f363322331caf9065219dc1e683c30646228c5ba82ff1a3915ae19485ff00de19dc20d83cd07760f0c2be856b0bbe0c8c67388a3245237222efc13f018e450405b8025030241522b5c3290cae0f341dd82f1195a12b41688b4480071c8430e85ff00de0104005864502ba031440685e30bbe000c70b8e2712ae1ffc40190cf114202dc0ed84c119ce0bd46208dc9195a08e425690b10a5a15a42b5866309b22172450c1450982339a001c15d0016177c390861d1142057400580030f36162c2be8523214a1e743918d328f371e6c9344003801612a430e85ff02ba399c00184251153429445040038952104430e85ff0c8a05744ab87ff214a198c00192428bbf15f42c58ded1c0e12a42ef8df8901b1c84020800b0cee03141e186c5047e1cf4130880d05c637b484484a9184219f45ba480d8082031413082c50bfe002c0ae88a9195a12b44ab880d235522a602080c504c20b1430e85ff0016057425491ab101622863ff92388e4339d40058e1b095215f42c58e5d0bbf148c22ac513182d002e6c3802908aa002c70792a31c45002e22a8d7d0bbe002a22bc06b1151002e00584572546322222bc48723e6363a005c00b0bfe00a40ae8c7508ae42943ff86370c3e39122efc02902ba01fc2ef8e410afa162c719848f0e41) (ReplayFast.packedGroup 6 0x19940628c65052e00ec30e8c8d143a31f2479cd7511e6241e0628d6891e704d446f8919218235e246fc4710652031415888df1b3a0a5c57848df88e20a4457848db81723fd48a948b188fe2cfa304c6091c3649fc0628da51c3e0b3c1e6832907760bb459f46098652031446d86090c3222c446f88f31f0a347401d939691e7237c062847111d636f43cd8dac91bf03141e6832907760bb46d88e4d059e12a45a248b1800603141e6832907760bb436486c70c3617f446f8db11c9a0b3c25488b091bf0904311927f1ba212a446f48eb8c1200ec167939a91b703147288db51cde0a5c23880031cde031436486c70c323a0446d861b0c4617f41208ddc91b703146da803b143a397a466c2d11941232e5bc867d186522d66ae8b6e911703146dc82cf1cf921fe5638441159521ce01d90a521b610a434f824c90c70abc480485b829a34d23f9c12502fd1f3e57a8ad30bd229f23e6c03f00d607b405c47b78ffe0c123abc00326fa4dea394c4d920ad1aae00182f105da031c3f946a9809e21b4949927c82ff0a5c166817e8bf7000c07490f68bf300448b945f789ae30022f8cf910be23aac1478f9a8be30a6c1488e9e8bd333f43ab90f8883b14ec7e243ad8f9a1eda12ac5af0d7a13cc2e387e7107a1f3c36c86d70a7a0eb435542278b9a39dc3f3402381ae24c200dc83d19f900662e080208007000c46d401381f61072001c003119a244a001c01911161004001890b0b56349c00988630b9a1f9c82e883d044e03ec0d58cfd11950066001890b13de1bc400d80230006242c00c85a700260d142e6839f0fce17e441e8cfd10e5006e00980190bee17a435493350035008e46686f110fd006e336801300320d142f480ed120e487c17788eb1a110066001890b11e617dc2f885e90bf622d400d801909d6216c78d401b80260cec12a801307c6218c2fb85f10bd2008c00d85fb08060cec15c88850de219b465183d1234a1ca41ae48f3919a23cc00188b5121523ce4898003121616a4202801310c617c42e687e7107a33f4465833b05720e7c64c48bd86760baa442c4030676422243ecfa11fe20c1c79246a9880a03b444a921f0aee3a4a20ecad11a85106e07682ea883306c411241a38b522212009c41d099e000c48580130de2068c45e8d03119223ca009c87d0006107427280030d520e8420e841b0046004c20c84eb091e053490f8397034d34be3b990688bf3218c2f8810f242e4b84190441d883a17e23c0c6090f01349e00189ef1215348e0628dad1b4a144c6de4d1d818a3e141678df499930f346644d15852a0a2414b8ec09a071d143f4905699ff0fec4aa4ce9916e247a43bc0d70ac221da0dcc2cf03710086087802099cf12ac2548efa99973ed48988fd2999303141764cb982f235aa48bd36b119121fe48b81a310fd328e06283cd07760cec17648638bee17c446686848dbf0cec36f46a98b3a1aa242dc85b10c5326e0879230919b1bac46d487390e6068c4664c95888213225b8c4d30b99255e1458f84921f172484f891e920f008c00983ed120d194e1ae8652920f03b483d81a7042923f62758fd291ef159c7a048f187e20872476c40b26e911862308eaa91cb1fa43da89389177169c2699366916f427c2e748b589b2218a454c7e920be4d32442c4dd0b9921de0bc91b090eb435c2e340038dde000a12ac01b0026095229cc49709aa14e2001c003121d21a619d909890bf414482484bf1e6521762dc854690b7222c07e88ca8bf317e4472480b9016407242bc5b90a91213620292e28dbf100c88b45f98bf21b7a425c60b246917e6425841b0bf211d47e3484b883211742348fb8903b101c9ba481b8aee415236fcfdb0dbe117c42546df88363f122fcc41b08323eca112c5ab07f20892010c40720c5000e001841d0041107e25e8ff0883b106c20c848a8043107c472400391e21b2c0d1841f004217dc2f4866d0bf217c420c8661117621f41f6859910ba244c342841d079a000c6c782ed0cfa232c19d88da8bf3362c20e40218bee17a40098419004208046b988750bf2138c07888770cda326c2578d88883f106c20c86df1036215c20f481b883634bc6bc441f883a106c2a8441d883a107c2e885d30b251b7e40e841b08321b7a0d1c1a30836106440d8fb31f7211a47db481b8346206c22e845f1fb5206e0d1841b1f8e11d47e246df9f66118c7db46a78d221a9a28ac8b70f49144674888c889f313e440d41a38dbe068c483450f8a1e1e4a0d1c8e50346106c20c84e30915068e43485110346213442d851511f9216e2e98fce909b004c104802101e214440d188ed116a14543a888a9109a217c6c18d8120e221742de88f71c622212426ce610a22035c257885b118220ec38887a9073a2132476c86911f922a620e841f0dfe17447824869915221a2475c34304a20bba434c9070dbf1b7c28888690fd21d1482f88c7095e2302434c1a320ad1b7e0d188690b9a168c36f48698a2210643f488b512ae23aa36fc41b083e17342d2854711d914460d1881d083214444ab87e920ae241a288c8fd0a0e14440d1881d04121b2c20c85a110d2169c2e687e90e8a417c3d292090a2e385c70a90708a23068c0fc86bb0b4621a42e687e70fd21d1482f87a524122dc428885170f2617dc2f8841b083240b426190370dbe1a125b8c4190b46)) (q (ReplayFast.packedGroup 6 0x1156323864525d110a60628c65051a188c92e87ff21b60f1c03a860523ae03aa1e3c0c518ca1b0c629803304961f7c3b28c84860f361c0b0809b00160be406283cd0b0a0f0c36283c7064e0c1c1578d6d1ad2418c14687ce860f03146e28da11c0a338c302828d04770c1c11d43c7818a0f1c2148d71081e0abc69c8d6d1ad2018c1a68605051a0bdc07543c780d20f1c214c1451ae10f1e0f880c523fa02e46e28df51b423814021803d1bda1774654416181360f1c0b08dfc878f026c0b08bf085f305846fe8df505f205846fa8dfd018a36843028dc5051a188c33b8585078618f47038e0b0ffe1ff486d868b05ae45dc68c8d4502c607bc1e3806b0dc2073c6f892ed20c50f1e402871d0ffa1a2c3ff90db1bfa03146d086051b8a0a3462186b90d8631b4158802d0be62bcc3a087df049a0ad41ee83088723031430286011b7900a6182863d0c3e37a2005c09b00161a1c6b8400ba182002c04d8d7121820a8c1e380c500523e147178e5508aa0a6463c8429072111563628af50cfa131c569830f19dd00a604d8d7121820a8c1e384550a1a17ac46280288bd7031425e8db91912331409889188a1b03142c785850afa1b142c58c75233238fc14c8af50cfa1304569830f19d5115621480291a5510a603687f9028a0c3c8f143c782c243041e341618b0a15f436186c5081e05821e3cdfd1bea11946f8409b8d921b0c19484290c12199404d41fd80a2188c93241af818a35a46c78d871042327204dc429035e010c0fe809b08aa0f1c15387790c151156021858507863fd405c90630006010c19486090d9216141e186c5021e04fc08387d721ea10e44568b41161e178c9bd867d164a1a3c59e86af1d0d0f1e0fe8429120e0ca430483cd07861b141e382f7063e0c7433b80fb25da11541678e6f1c763774302924888ab2d043e28a86878f10a40d78907013607f402183290c121be41e3850d08aa17ac17d84bf161e0b3c71d45eb897e373222ac6c5219a18bc22a88b51bc10f1e66f85eb078d1be62ef87d71676362c6be84ad19390f1e37c86c519ee337c67d8ceb0c0a0b3c03380eb168217a4543409b83fa06bc4838329079a16141e186c500da01ac0348235063a1be43e7809b19ae143409683c68df30a5c1448dd88a1b39346e88605245107f621481af120e0ca430483cd0b0a0f0c286806d00de01ac0348723046a0c7437c875f05f61e340fe82cf097e38ea3c6c96501fe2a0a3afc75f19ed1be6483806f00da1c8c14483cd06520f0c034831d0b0a01ac304858b01361be42a48ac310fe0bec675450d885214340d7475f99de119467547239bb237342328dd08a1b14342a846f9865207f416787bd1cbd182e2be858b240d14364838043065218241e685850786162c305928f1b0e1c7c37c850d063a11542a591648e3f16142c5854b1059182e48383290c120f341e182a70c1639bc6ec82cf0e3e4bb470e8e728e3f39bc1678dd906520f341e18cf7063a0bec589460b854e182c37ccdd108f63752305c907054e010c1948609079a0f0c286831d0bd747c422ac5eb0c162c4c44582cf08a9182e2c785850afa162c17d8d2c8bd70ca40fe8e550f1a33ba286c329079a0f0c976831f0a1a177e2c283c3027e236a286c7d7168a2c4c17e8e7d1caa12b466241af865210a430480c5035e177c37c850d1f0a36c44588c648a1b0ca406285eb1a260a5c56382b10e3e1ffc86d87df005a31e42868c748bd739347378c811c6e04d4305829508ce1c8a005c00b1c99177e19486090d921b0c3328329018a07f42f581350bbe36d473789191c75177e00185eb026a1f5c0248329018a0b3c6d88da908fe0a6c2ff896f0c42016c42987fd100a12f4015871d111612fc688809519b6031c2ef82b11b3a225c39e90651a79177e36486c50c620c6c34741af8852031437c81af0bd6177c6d882cf1cdd17ae0628c65059e32122efc4290df206bc19481fd08fe0a6c06290c105622bc20fecd1d1ca106be06281af03fa3e1463c82970c0a00b43ef90db0ffe18e430f8e5883fb06bc06283290c1222c46328297159e430415841af835e1be40628db11c9a39bc640860b026a0a54016910d0ebe1dfc199800300920ca430483bb087210dc2f585e303fa33dc03a80c7101e03da0fec2f705f6376403d90be835f1be419486090fae06bc7268e6f197a12b45a241af8df207f43eb8329018a177c23f81ae8faf03143eb88cd1b691f5e16782cd198107f621f8329018a3e1463c8cb5052e04bc028817f0eb60bdc34581fd215a37420fec05903f91be619486090d921b0c332c6130cdd182606283cd07760bac8f78cc88853361c3048329018a10a47c28e1300760a5c3328e550c3a49fc72b8a1d1c91199670986c30cca31e437c8765858a19ca37cc0c51f0a00ec3ef876321ba395c45f8e488ccb199436486c30df217ac3364665818a0f341dd86c3219110a63048329018a0f341dd86c31aea11c4332842911c6432437cc6f919a6000c01e83c90b1604fc063908b01711be60348cd28853363c06284290df20a1c1488d9d0ef234446e087d71b591be630e84710c0603142be858b1a46148c5768765054e20646ce44298c3a11c4301829724ba1ffc3fe8d910076436c12690a5085208dc20886c30d8a21cc34e8c130cf21be2332cd7508e21b2436288df11e6) (q (ReplayFast.packedGroup 6 0x1d962d48b708ebf16f43ed47238cfa255238fc0c51ae235a414b8d868e3716f4862800321e91bfe6358c8726464d7237cd1fb09151a36016828b00b21a348ec46f78b760472050c0ab0142009235cc6210c06117c31b46b5818e011400146ada0c61a761d9821a8d1f017c8c24687806e18ec8c487ff02f6498a02ac0550ded1a0e03a8450858f221c89582c682573f64792812b1d6518362dc920486231834208826d049a1a7432d427f8c620c4413f467f8286454233dcc5f0da519e6326866f8192128a001c00320c9198e00186628ccb000c8bf4647800632fa0c5c00303151916001911e8c17000c5ea4245800609122fec003198517ae0018cdc8bbf000c62345dd800632ea286c0030d0512d6001880e893b000c641445580061e0a223c00326f510a600190b28827000c85a43c780064d221c2c0031edd0e0e0019138860f000c89642f9800617f2012c003004907fe17381fe856f43342f684a2853b0164813802884d7051c66c424b80de47da11dc29d214507f609a92d0837f0aac3e441af8c5a492c92e40a7808610da030c61f0c3a3a1a029c0c50a62370200dc01b1061002e5d18b1f0cc22e5a002c0051b0d002602d846b24290016004800500161ebc1c8805309023af47358dd52546187c73188071a91014e004800506520314005807f05621ebc578402980b239b2005c009000a002c01492a300c2014c11d92a3035d018619483cd07860c7c3d780c518d20ac46038c8880a74a8c3d780c50722014c11d8061199a37a40fe8dc080c34a8c1c88329079a0f0c18f87af018a187c31c87ff00c2436c0df8d9c80c3187c1e6832907760314175806f07224a8c3ff87fd21b61a2c4439177014e1f5c030824b00a2443466280012309092e11c80c51b7236f417e86450d22229c3fb40a7879a0ca41dd80c505d61b24361888f014e19bc94c85e322e2336a11dc06f0b0e0e8c42d40a78b1e16142be858b0dfe11d46564061818a35646da81f100a2216c660405386520f341e1831f0f5e03141588c8915b62b62014c00500120ca4005802900a60e4425a927b24b61ebc062804300c236a46e686390ffe1ff486d868b00a2221c6588ceb029a4542030d27b0086496c3d78329018a163c2c2857d0b1611a46d68dd50c721ffc3fe90db0d1601444ac92530dfe0bdc03485de80a7182493d4029800a0024005925b0f5e03142c283c30b160e442a380290ffe1ff486d868b2226014c6488de91b8239ac722888712b201448e88d0705ee33346b28147198e029a029c58b0b0a151c3d780610b1616142a380c500521ffc3fe90db0d16014c6d48dcd00a2221c8bb8cb119d635340a6803d00d207c405c4053a2261a2c19487e100a637549298d53028e07c48054053818a14c48ca8aef226a014c1d18d9d10b606fe0288ca480c30ca406282b1037e31d463e853115dd0026002800b099e031400481bf218208ec6328c9118ea08dc302861f082612d48b08c8d18fa1ffc3fe86910a62444c41187f70d6a1ac422383fb00c219e424e8d848477430475e8005001600240df80c51ad236646bc8d830c0a469c8c38932837f031414b829b18c9002606282a70ef200246b48d991b0634346ba8297010b187c8484005800a35c2004c003054e1de40368241079a163c1e183c90b16010c93b91b9196e4912002c00b120e0e44207823b051a0214004800510c607c40f98d991b0634e40df8d0c80130a34311848108da00b471992a31cc600244818cf3029213a2004c6c30ed21a2c86d87fd221a20d416286731cbd001614686230d921b0c6468c9118fa1a44234847518ea31c49518c89000a436c3ff8835190a184c3364005851a188c11b86c305ae316c026871b190a092c322883518a61ffc3fe814f0fee1a2c47780050012243443087df102a09c2042c28d0c4618f43ff87fd100a436c345871d010a3664630917710c607c469c4085851a016401685f31cda1f7c17b8121010908ee20786c30d8a002c37a85c5120e0e4411d8d6d1b060a8c578829918c201b43bc886302a234340ed9277070635d211dc23b1baa09ac94191df1c6508ee2348475090208ec13591df18e909ae151806d10c605440f892770e3e49ea11dcdcd1b9231a4037804302c3054404dc2af0175002e6c383910476002c0b08d8704de09ac6b68059018a1ae404d83050ffe1ff440290db0d161c742f983f71b82313c016824d0fbe024c1a98ec70f120e340f08e6a8137361c0058161047609bc6b687b705f20adc6c3800b1ada188c11c90db01361fda17cc00b02c2361c11d826f060e031444c82b1081e234a15bc00b02c2361c11d826f04d61b143568af5073e2f6a04dc09b00160be40b08d87047609bc6b686c51822188c06286b90c7a1ff4402868b0e3a17cc33d82b71caa36e4625802d049a1f7c3a083d5061109be062829305323672135c23b1b0e058404d800b05f203141358db91bc2181402c827284d708ec6c38161018a0e1402c826f04d637021c2c00b1ad909be30e80c500b2476434587fd128a36f4135c60504e508ee1838d8702c2026c00582f9018a1ae46368c7918d232246328c3b081e188c302828d24ba12f43ff87fd18ea436c34588130476315c1e380d1028210a4000824d0fbe0b14648826b04de0bdc1a5426b87aa002411c826b070a0d4c22a8ab50cfd) (ReplayFast.packedGroup 6 0x51c11e449f811e3c940338eb300663f34144849f1fe24bb422c86291fd24a1477f449f811e3c940338eb30512189c24f86291dfe49847f4449f88e23fa211ec08f1e4a00ec0338eb300663f341448ae31fd23fc411e87df21b61ffc8e482cd88ea3f8a11ec2c5059a425477f408f80663f340338eb300be08f40968fd915c63fc47f4808f1fc508f611e8fd912c23fa211ec0671d6608f477f805f05f603ec21080331f9a01bc144832904ce121c571885b029a3fc4190918512f61da486d826d058a25f407a842312fe25048e7423d80be18440338eb300663f3414482cd093e0494061875b12321a2c25591851fb202b65718ff080cf3fa411e8fc10c2201640198fcd0c4611e4475806710323fb417b80ad1fe108f6016805900663f341448fe90c0a188c11e9185110e3fc479292ed08b2120c1d88fd8847b00b43b4868b21b6314c028884b08b206ee77f91ef1fd9019e144862308f217cc3458c528067019c7f48605047a18b4759802d076200cc0dd8fd88c5b3fa411e862d188e3f64448873c847b08f47f4473d9fd206ec11ec4691fc506ee77f86050c5a019c1448d931b2e313c759802d18a61a2c11e85f31e4a0bdc0a180c7023201c47b4873d0376024a629c6052325313e3028289245a312e345929b110e3c92623c62d051212fc7928fe90c0a25bc44887fd25363bfa577c54d0ad62bba621c06f090a3fa405c8605103207c40318f6898771874120813508fe4afc31d8057100a3da438e86b5012a3d2c609c1e31fc51a3e14382ab05420ba47d88fa122f21a3c79242f59fc60a1c22c8fc105ea3f342458151180e3e849078ff1098e3c941878c5c980f1884143828d1f1e01041d5926d1fda3fcc7b4851323a249bc3d681df214a3d2c2eb837b1dfe0b8c93542f588b2121c7ec82f51f42188c1468f8f07563fb43cd8ff285eb483c3198ff105ea30062608f2497e305145edc2af17ab188421590910ffa3d2c889845723a23da25e0c1e303c23d2c35a8f688973198425c4b6f87e244a234ec22f045a15dc34e4891852e224246dc8db123d2d0684283068bef134c2fb4b3f8406346a59ec05923892cee2cd906088af00fc22b478d8b821e323bcc2a70ef1126e0f7849a964b18448f24b0f86ce47d20bac07502e9295e0f28a5695db0eec6644ae3890e47ca56dc0c51b512b4e0628da495a303146884acb818a3192563c0c51b592ad60628dc083770a240dd4a879aa232ca541c3d71c591e5e2d7879694f73a2c809464587d2191216fc0c505bd28360628c62806700cc53d49ef818a28324acc0c518a9137e26f8af092af331c9b4452589fe14924a2c6c31d6924ce099817e88370fb420d4919806638e4886491389c6450a485c3531e3d240e0098d431e460bf478948f3847e090488848f18fd21ca2471c3d70e29237e2a98ff691b71d143f486d691a30f9c17948cd851a31a2409c8131df60b5616a8eef059e3bc21b6c35306d923166358de326b922c62d486da915b15842e548a78b3e23c244bc67d020608a2445c5ab19a122064208cfc90ff138c33a4873a1de164a431cf7f1b863e6c1458f8890c30d4c71248358ad63f147f1853b1ebd20b67b68f6b1ffd208e2df9182904312f478c481385aa3e2c1668fac85ab0b541688f80901f255c7cb412f9a6e3a3c7448e95025e3baa403c0d901ae292a3fcd22312e51fde2e292df142d1f863e782828faf1dcc3f347cf802a003407847bd8d761cd23d7c4b30ae6146a3c4c407218907960f28bae8f0706cc2ad8ff68ecb101c087822c8e9f058c82a472f880e1c6a37fc49709aa1cbc3dc870f026e12cc265807f0842465a0f2c3a103c9197e718874f0e5107964fe81e5153e197c2cc859f0b3a2f245e68bc10b5615842e587e920be1e2232fc6f31792197c4ce889517762ca437586f1179e2f343ee883b0f761d9232fc6f3179213640f28a9f13fa1bcc5e485ab213a03442e687e70fda417441e872f03ca2a7c375839f179e2b8c37f865f1651006e00d934c8a7307ec29c41e583ca26745dd88d10eae2f243de8bc1080a0f943d787e920be1e0c468934d0fba2e14594889501da353c2bb821520c643d4083800283cb23443ab8bc90f5e1f9c41e81e516b61bac67e8bce8f134d341cb8b848eaf0f942cc87550f1241520f2c75703ca2f123abc40507ca23442e0884d21ea04443238757179a2eec6228b2906760ae40778ee9042907961f288d10f9e07945e4859924061d5435a905483cb0e7c0f28ae28f9f1ef45e0840507ca22048319217179215dc0d683a10f5e154c82a89fd0fd605c46dd47bd91a20f948a7859d20aa066c20287c90b862f3c2de8bc90f5e1f9c41e8cfd16b6177490b81ad0fd61cfc10c89fd0b822f142ad817103cd1ebe1d089fd080a0f9446887bd17821f242d185c1178a156c3d785c68f93418c6a884b48f7b2eec2d383a113fa15849a747b78aa6169488a47af89a62eea0f2c1e5074227f20f2c7af133a13642d38403011217341f287ed0fd61cbc39f81e5035a43d4116857701f64274068813683cb07a40f2856102e2451c5e047af8b4e0f94087802100322eec90b8577178a134c0d690550b9a05c40f787eb13fa1cfc2ad81e68f1b140c0e5854a8daf156c3b744bb8d7a12ec25e873510821b5a3c4d2030d6a22023c1c6f117991c2e2d4870b2699)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8c0b08f6900ae07844c081f7037505860b188a503de01dc0ea85c10dfa147c860854682bf023c032805d1fe618046c98d970c4600cc7d882af1d6600b402c8fe3060a09cc3ff87fd100a436c345871d0fbe0934138809306c20d941fb82b503c24962047c065011e3e840198fb1055e0b1c759408f854e3acc236828880cb057c7d080651d66058402e802b009a3f8c0478f692146229497080770bc6020c21d85c10a3e151a0b0c1db0e0e428c7e6415f80ca3acc016805d1fe6180402c815f03b63f8c240917b0609057e0198fb100ca3acc016805d1fe618047f18481060a1ffc86d840f24820932047c48103c2276a032c02b0ef220bc0f98fa100d201bc0198f251f9a3ec4480808e80bb00ac14380511f1e0a641468eb30ef23e82028c6171a1100de31080511f9900c613f823c805700c47d88fe91e963f8c01b8eb3090200ac7e6805100ba3e3c11d8ff31f42180414991dc80bb3fa40188fb100563f340288fe3006e3acc2408f4b0c0a0a6402e91dd1f4101760188fb10056477c7e640518c4618747d08ff100f600e6151907480573fa43108f4b1fc600dc75981e3090200ac0188fb11b2a00e47c7804f1fe6180428b882724e20a4c7b48fa100ee27ba01cc1e30e0d00de7f180391f1e00dc7e68fe90c42014430280311f620abc8c68fe90c42010c0188fb123a23da4947926d091205142ab8fd8806f00c47d882af1fc600e47c78f4b1fd200c47d8804300a2121403780bb02963bfc0a28f250186181401b8237251e3da40af805d00ca0a34098d0c11f41019644c86fb21461ffc1828fa080a3010c0188fb11fd21164234847b1f9a3f64037816080733f8c0188fb11fd200e4234847b1f9a06fc7ec40399fc6014401c8fcc80a300c47d883ab1fda185c1558b471dfe0144021826306be09841628fe90bfe3d2c3108ff30a2e199c8f54051895a0b4a018cfe900623c940288f8f0262092c7e680650a5a3f8c16b84891fb20c2417f8fa1107e107a17fc46905220bfa184c469050e0a847d082ffa00a44d217dc119045640ba032cfe902620b5c2448fd904963f347f184690c4200c479280511f1e185c02782ad04c23fcc16286010c6e1ff440091130efe01947b4926d03e204844158fa105220cda16bc05121be3e3a125c13100a200e47c7413180a23e3c0188f251fd23d2c759802b02620bec7e682c71f423acc7f482ff05ae092c3178ff085ff3acc7d080591fd20a6c17f42fb85f63aca17fcfd9026a4b3a17dcfe908da3fa47a581311f423f8c48e871d100a205a125c62300b2013c17e88190fb217fc77f8fed05d219fa098cfe905363d2c1258fed0bfe0bec7f8861d02623f34236805b0c76201438e91d31fc504c617d8ff100a23e3c0188f250c660b5c0988fd885f701447c780311e4a0a7c41f42d7890645c2125c0311e4a092c7f8831b1891092e7f4829b00a23e3c125871d100a0d5a125cfe9053601447c78f4b02623f6425290df1f9a11647f1805b23a504c625e92c51f9901460188f251fd23d2c01b829700a20bec7f6813105ae1ffa098ceb31fd20a5c12581311f99092e0198fa11fd20a5c319824b05fe18cc18d912685f73acc0198fa11fd20a5c01b884b21b61ffc0988fcd0c66092c92e861d249a3fc2125c45922e104c623692d880a300cc7d08fe9052e014486d87ff02620bec7e6413180e64a2a028c29700a21f7c92f8efe8063092c0188eb3090a12240984031849611640188f8f1fd20a5c7a5803700aa1c5c16bd0db05ae3fca17fd1c71fe1092e0188f8f00663e847f482971e9600dc1258fed1096436c3ff8fe905120bee30286210c710b1e2408fe2849700c47c780331f423fa47a5803704960bfc7f8863105ee184c21c800d217d092e0198fa10fe63bfc1258289a1823f32125c621052e18148f78fed24ca212a018c0fb1e96185c144803100563bfc75982c71f420bec1258fcd097e3f6424491ac85130a247598309058f0a8403690a3058e4692184c2891d6603ec7d082fb04963f3425f82d39fb2122486f424b9fd23e841488329049618bc19082ad15b10a267f48f4b18260a22163cfcd0c6208f2144c29b21be1164144829d9f9a120c0fe8fd885130a6c1638fa1025201fc30b80fb0652214c26384bf1fda3fc47ec8db30c9618c417486850cda054c37284ea847b131c7f841319f9a023e25f8fd880cf023c77f81311d660a2403480331f620504024828d0c46181431d87fd2536019c7e64131811e3bfc0198fb10282031c3608fed051a181407d8d931b2e00b423f83350a9e1ffc3fe82f721b61a2c3ef824d05a60b2418484bd1f9a01d48aa408f81f600cc6c98d97011e3acc02c847f026221bc14e408f80663ec403481450086023c7e684bd1fe20c4c11e876d00663ec405a923e847b010c019809b1f6104b60f68f4a811f010c0198fb1028a01a4033c485013500ce0198fcd00ce3acc0478fc11fd204b4792889d1fe20bf411e8121027e05fc77f423d811e3f040338eb300663f340968f25113a3fc411e8fd91fd2010c621828988f63f8a096c0671d6600cc7e6808f1f823fa411e8fd9090a0a2417d88870fe604b43b58eff0efe47bc19982cf1fd908f67f486230c0a0a2411e922f1e4908f60338eb300663f340478fc100861214037826b028e1642047c0671d66023c792849f1fb2) (ReplayFast.packedGroup 6 0x3bfc31287811e4a20fc7f840399fe601b401b8fe900523f048f68ff10c3a00e47e68487013500e67f4861d00523f0425e8fd90faa3f8c0ed81f10a2649bc7b44031806e00a47f480311f420a4c01c4031806e00a47f480311f1e0a6401cc2f51d6500c614380291f823fa43018d95006241d47f8861d13de011c12e8efe80630a1c039807b1e4a00c47e6403780523f047f486031b2a366401c8eb300aa0a1c14d829305323ec47d08f8f006e016c7ec805f1fda18dc3ff90a50bae3bfc02382e3029e37fc4f7405f8c2a0b94919825f001a0ddc185405b80b63f347f4829b1f6200dc0148fc1005e180c3d386b91dfe1ffc05690a524863fb202dcfe905363ec4149805e80ab04ac02d8fcd00523f0401c8eb3005e3fa430187ff100a429438e808d1dfe01547ec92430e823fb479292ed1fe218740338fb1076230ec7d0406780523f047f4860300ce31040ff92911f1e01143438f4a80ab023477f80551f62053c2744055900a1c743fe868b00b63f340148fc100723acc0178fe900aa3c9497691711fe218cc6a48fa0811b3fa40148fc100723acc01787ff214a201438e805b1f9a458c8ea8fd91e4a45c43198fa100b2479c048405b80523f0401c8eb3005e3fa402d842b100a1c74048812124960232095c0291f823fa430191610c7a3f347f48623026102b67f48287053206dc7c7406780b2017e8ef8fa0806f00dc7f4403980723e841538fe300ce3fa402f8fcd0c4200a47e08aef0a5642447a540679fc600e47d08fe900ce3e3c3bc8f4b052e3ec49078ff100be3f3431080291f821e743cf911323a2131c7b48f2503e243ca033c28700be00e47d0802900823f8c94787790ad614a42b3854d1805017e09880399fd200a47e0862300723e3c02f82911f620eac7f98fed00ce3f340df809b9fb21e6c7f1406780523f0401c8f8f1fd2017c1488fb107563fb40338eff0bae1e7c889828700824a3c7b4862323a23f8a033c0391f1e3fa402f82911f620a1c0148fc10136052c7e68c071fc5017e01c8f8f00523f047f480671fda0eac7d8805f231e3c9202fc0671fda00e47c783ab1f62017c7e680ad1fb2051c27440ad9fd2188c0148fc10c0625bc3fe896d18963bfa02fc0391f1e019c7f683ab1f6201047f4862300523f0402f8f250256026c1358eff12da3f6202fc0291f823fa4301896100be3f6440c80ac825701bc01c8f8f00ce3fb41d58fb100823fa431180291f82180c9768ff11032472403187ff0ffa3da4852868b0d1e3bfc4b68fd91fc6051c47c812d0171019e01c8f8f1fd2188c0148fc10c0618ec3ff90a50bae3bfc0338fcd055a026e7f480291f82400c2c3814b027e3f647d889611e49019e0148fc11fd2188c301863b0ffe42942eb8eff0ffa1a2c01c8f8f11864a6c6258f251f620404155814b12b500e67f4828d00721ffc095403980ce3f3403780331f6200a47e0803b1fd20a3485290db0fbe0b140af87fd0d1604f47f687c100723f648b18eff007a052c04d403984ce2b8c8b88f2500be00e209ecfe9051a00a47e086030076436c12687df214a131413c80331f62188c11c807f0822490c32d84af06223f6427a83550d2a0544398813d1361057e0958fe8811f17d4338406780663ec41578066811b13a47ec406780663ec40338fd902a213a2033c0331f6200a47e0803b1fd20a340d7895b028a155a02ec07105f6345a01ccfa11fe221f4955402ba41e3fc2014cfe900ba00e47e6808d1f1e00a43d888050c0a116431086368053019c0468f8f00523acc02e84891fb23f8c22c80391f9a188401591d1097e3da47928457028a04fc0af4067811a3e3c0148eb300ba12247ec8fe308b200e47e686210056023c3fe911323a212fc7b48f2500ce3e8412082a50d6a057e7d888911dfd023e143808d1f1e181402e8459007245847e6408d9fe6017422c80391f9a18847f1808d1ed247443d8880523d502360148eb300ba12247ec80391f9a01ac0468fa105424694318841e811b00a4759805d0056058c0f68ff30c0201ac22c80391f9a1b841438050807300a4759848500ba3fa2014cfe90056017422c80291f4200e47e686211fe63f8c0478f8f05321c1c3f881e10ffa3da48898077011a020a047c029011e3e82014c0290e3a2014149805d08b204ae4598ff280530164149805d08b201fc015815f1f1e181401680290126076c09584831fc63f340f08f6902c63fcc3f887fd0dc21a2c0388d550be504ae7ec80670255057e02e84590056185c68482a91f622cf477f823f00560dec1328fed0bfe017422c86171a120aa47d892291e4a1ad47b483350ffa444c14986231fc62f048e8829c807301ec01c408f8056185c14f8d0880cb131c792403980ba11642418fd900723fc430e80651f6208ec7c78299005a4974402871d0e823c9418782a31145019602e84831fb200e47f1863308b20ca414d81fd048200ac02681e11ed2058c4528025050a42fc2ee8ff8807300e4143829b20ea3ec201cc05d09063f647f1863308b200ac01c8fb103fa07847b488a5115e0a14926906280bb01740158ff30c0201947c7823f2586014428382a9055a0a7c7f18fb11d663e842408059060a20643fe8803100a3fc434590cf0e3a221c59e8f251dfe4bb435a8bc10ad615a2032c15f1f4201941538eb3005a0a8c7d8808f0056)) (q (ReplayFast.packedGroup 6 0x10ec13081af00ea0b5a11ac5c102c208d20c7c2df121221ec0c7890d0de223620c7c3b1031e0bd419b844710cd0cde2ce86bb082e105446c909d01a20d5c2b2855b066e1bac44681fb0b561e4c3d9841086af1bac4354337875a0cda19ac3350a8d0cde47384b512090bd61d088d8831f0ec40c788ff0ab6154c17a833711a90bd647f8357095e42e49b480d105ea22e2257c8ff0aa623ea212c21926d20ed41d980e901c610921abc55b10cd063e1ab81d706ae23ec0c781c726ea4ddc07583b3080e153403a8119018e086c1cac57922d5063e0c7839d0b521aec26587e7106217349a684ae831f16a40c783950989132e20b84150995131627a85a90d76105c20a87930989063e0c7818326b608fc0e4809903e913d60fd8882872b1aec20b8415072a1314265c79303f62222262c831269a233a075c0eb26ee06340c0841286af0ec443385650ac20d5c47d44478ac223ea1abc5a90d76105c20a844703f610043c987350fce21043a883570b99111e26284471111131644188d3096b167483085c109f606240cd843b135e0584012844b05ad10ee2e084fb0b3a080411790630d5a05841e191cc86af0d5c36d43b188760ec41b740eb838e4dd49bb80eb077a0ecc0859055212608fa1d8c6bd0b520ec2259c413045d12be26c8858894b17044268405211a3ae424fc26121e910ee21d891088ab1bac46e44478b820e120c3c5030396061c909443b8dd62362215c5a7099510a61f68214884b335420981bf0459104620880f911e9107e209869c85eb104420a82f48827042c083802487bb33b43f343c7880e06e411643b1882e10546bf9246875b170c1c243ab827a46ba1c2c3e5080a092a1bbc3f10b3e19ec84640ad880a02b490c436f85be24221b2d191211a3ae4130923086c312cc1d6851a86af1304635435583be1e9219bc8e910f2219219ad23125da0202188cc5109910c3e2dc9182861714d43f24309800a164a182c44f08a2178c006843885ff10e48da425d87da1d2c073905501de097217dc4e924190be6021806f01710bd63ee866110721ee425b42e98cae2dba172c5990ba90b7e37988d885af170499b42d3820203fc54742cd870e1a32163c2a113d90ab60d182aba13e238a154c415082e1cd2152c561269a147441d856f0f7622b202fc23f2476033a02ac05500bd0a8e0c0823e85430ffc26c8722853b1ea42b088b685130fc440842858d424a3a13fc14b04f30afc0674115804a06840d380e7022909ce1f6821a84e30d4c9a9426b877a41f2132c10f0641019630b82a91a1100ce032803284c3019435a40a180ca028212ec0650e5d095e032871a849701943e4424580ca1d5a120c0650d5508fe03285fa80070194001423d80ca198a11dc0650cc908e60328646831701940c541ff80ca19120fec0650c1507de03285fc837f01942f541bb80ca177a0dcc0650bb906be03284b482c30194223415f80ca10a209ec065082504c603283c6825b019422a412b80ca0e12046c06505f100960128065811a019447940eb842a085c1d980ad8aee43d204dc59922d9023644f839f11ad019e1b78067202a0a2c771406785320a347614065881e235a02fcce71de5016e91886f480ab332c6738b7280830f743ee86610ee900ee998934c8073101c4a2403798461c5453c40338b3a104c8304031a146151a014c257048900067f480291f820b34000402b903643d2000c0011d6600a47e0802b0ffe42947f188bf1fe500ae018863f1fd1000601880371fd200047ec84871fc63f3401587f11fe500ae01b80011fb2121c7e68fe900723e84311802b1f6200c40148fc10ffa010462580351dfd00060008fed00563ec401c8fa100663e3c7f48623006200a47e0896d12c23bfc79282e922f100067f480391f42188c0158fb1006200dc0148fc10c0618ec91487ff0ffa3c9485280690bae3bfc94d813f018e3f342438fd9248600048d480ea807300ac7d88031006e3fa40148fc100da00e430d86211f9a121c7ec803b1fda12a40dc8f8f0542469201dcfe9006e00e43108fcd090e3f647f1803100523f0431f87ff214a458c77f80551f1e00ec4198ff280ab0a840db403980523f040188fe900720152020c0291f82016c7f44039806200dc7f480291f8200d401d8eff1f1e0a840db8fed007212a47ec8487029a3f8c5ea8fcc807300c40148fc11fd2180c02f402b806200a47e08fe90c0601047f680391fb212a4015805f8c761ffc85284251fe6144c7f1402b9fd2188c30e802b1f4100e601880371fd200a401c8fc080830eac7c780411fe2483c7d08fe90c4600a47e0803b00b700c402acff3143a3f8a020c0291f820eac7c780311fd218740208fd912da3bfc9308c00808300c401b8fe900523f042438fe31f9a2fc4032403982a2121c7f18bdb1f9900c60188fed008200e4759404180aa3e841438fe91b2a366414d82991f62017c7c74039806e3fa401480391f1e0a5c17a8fb0807300c47f680551f4201b401c8ff1050e365430a80410596098c8d286331f9a0b7c2638c5d06323c9202acfe905260a341488eb31f1e0eac7d840399fd200e47d880551f420a4c1468eb307563e3a02ac0391f620a1c7f48d951b32017c9078f8f05323aca01ccfe905360a4475991ed1f4100c61438fe900523f040188fb105360a447598fa10072) (ReplayFast.packedGroup 6 0x3be0c4811911da03bc371819d23761cd42d585cd0fd2417c38b4189823206240ff43738bc610f2171c4d3136d07fe17180ef023216fc0ff842885c70b8c07781ad0e5d0b362f182cc85c7046404081cd0396102c2df86c50402171417184e70eb613ac3b4862f06e5139e0778429924a0672171c68d08510b362f385e506ba4412139c071217506762e284ef23763f3a077c11907da03bc2ce87ef104606240c885e101ce08720c4c8230b7e13ec2a380790b3a06743f783ed03fa062408a41fd87da41520f6c5ab213503be08c83ed0b8a03bc0fe81c903d907f608c80ef0a9a055c03a806f001a07f486086fb0b8a0b14277800104e61a9426c843705c63d747cb8ea71f6a3e143158611059907f608c83ed0b8a33c40ab81ed83860fac10a81c307d623b42df818d03da17841c186250236435427583131915055e2df86fb0a96140c38140ef823216fc1f685c50dca07f426c84e71f9e1c243ab821520aa3cfc07792dd0af23ed42a3815700f202e475347578b7e1f3437e8fb5265e3a9c7e78001058a151c7e185790c8a469c139835f0f5a098486d86a5164a1d5a384cfcf000216fc37d854b0a9a3d74139850321824b741f58f971f6a01bc1c38ea703c211dc4fc41fd823216fc1f681ff21d61c2410a905501ce03bc2bc854700f20fac89d808525a612140fe86a5074a0ce43b6c4d90ed70b4c78d4085800213642498085050e3832042cfcf1f6a3cfc0428fd08e1316fc0ff90bb089601ac24841ff8a9607fc32246e5823216fc040876b0e121a340e691f10dc91c26384854c8ed704641f691910d1a085408c80810b7e102c2e291910eb618bc27581cd0f1a1b14100876906e71c041b9906e8ed31e3420586c5092600fc1c18379034d1d6e34686e58dca151a384c08125da1c2239cc1c903861ce23abc2e31f0919463288741819a128a39ec4dd17c51ce61f5908c823304644d247359296157c4a74731929e4d344a3472f929226844cb84d304491c6e2be837883ff153437d844b03fe09ca38bc9a3134e4d344c547138a9a1bec03a870387d609ca37dc579252d1b962bc8272854b24b44de899502f624b44e389bd054a26521bac3c506e91b863a3848e8d830ae419c82ea8d7304045b546b5887a4b4c3098c668d571a741fd8bae8d3b16a439c87288d330ffc8a4468d81ce1a3234ac5650ac23022347c5010a9518fe2d3863e8d1b03bc0b04689a69a2faa343c57b019d094e15c833904a519fe86092ed211119ae5b7866b0cd218ec0464667807e229a332c5dd16dd18ee28086988c4f0074281930884a70fb412945e1839218ea1f5c0e70bc1046608c83eb0c4e199231fca31143627d451184dd0c7d19962d58a0b17ce13742e687e720ba43ec5d9464587da15e4281827320aa03bc0d346278cbe0462246c06f1ce10fae5fe84c507da086408c83eb1d7242341bb818101ce0094246840107bb16ac1ee85cc87d710041ce83ed043216d43a8905d20be1f9c0d18be517ba4d345c441198c8a2aa42e2811926fa1bd208cc6270b82191c331859f1d7242340738161045e047408c860b00ea01cc1ad83eb0cd619a431a808c8cc7171437a465b877e35441c146478b82101c83190f5039606e2322c623155118fe45485cc8c7b33c4012463b83860092246c4cf23760284225848c8c6f1bac4e2441187fe1042316c8550b82101487a81cb109a10146a883ed0232331c0078115243d18a602582f28c4f0fb42ce827303364152312c0e7019e15ec13941ff81ce07fa311c4c526ee071c2a6878d22d601d42bc8025018e09ca265c30d099518862d587131115023e1e8816516de179c047460b802e00340d34603807e4482300ca250ac23092092cf052042049479745fd81fa17ee3788bee8bd723942e645e181de00920f3c17b03cd177e04481e88bbb19ac334808c8baf421c1ae45919ac6427c0d143c7880e0ae41f684c500560f1c0dc81bf1ace418a015c1c1030200aa1c7c38f1085161e1eb820e8ad30cec15c83e310d20bac30a8d090e8e14a22abc7cf2275153e1d98cc681fb03f45f744c587da40320c7c4c5031d0b862e687d30fb90b6e16d82e107a114ae1d08bee81fb0e8407e451d8d12020228dc16f004909762cc825c8a2f33f461944f587ce2b541a682f0831f063c3cc44cb831e1782262c18f0e05015602a8cca895f43e45b240fd97de1bcc07e449fa5ba1bf48614447999e075207ecbef01fa30ba20bcdd30f8633f207eca2501fa111c4df8c31082e0f941cf8df309b226fc2758ea701122c0220bc41706760f8c5378e1911e1111e375844688ab2e7c48f8a6e888f26fc5bc82a1186503f65f78c2f0dd626fc07e8ab90806111c15c833b18661f5c3944447937e2ae461885ab169a13642e687e920be1f7460d4417969a29bc2888c1a827738643f440fd957228945bc85ab137e306c26e80fd073e2c0207ec0fd07fa0224197813a84fb4d7c13e8077242d1056203878921ea07040dc44118cfa134c99643b18fba1f4c5b843ad91920dbe84f8b70866f08fc7fe418f831e2362154c7430fce20c44638d0b0b99063e37883370d76063c1b781f90b4e0aa43f48b7111dd0cde19b845512290d5e0d68822866f23bc1b785a9031e105c20a937905eb1fa45b842df82e245f216bc1c71045084e20285c1093e21320cdc2130336))) (q (q (ReplayFast.packedGroup 6 0x13be06b86ff0e9113b64078ea689cf169c99944df8da219a4984446180e242f2175c95905d50ea6729911086f33a9c7d3828f1f2d08d6682823486b7453c1f540cf8576033a1a8c1af0cd90c6e8ba87cf1cca073a0cec2a116ed01ce0098073072e067418d839f022e0d4489d807500e215321a8c33b05720f8c99d886886371b7c0d5863104b30e7c12c419d86b601cc009819d05720cec08981110b8a13ac26c885507c60e7c11c8fa7101a429c72982ea80e70c6c08d831b058e004c42a8d3b1b460c6c69d8073061a1714275914119150c6e00983a106360b1c7068cab06b6226c1a88e5300de153218dc013061a0b1c655884d0be20c6a1baca4113ba2bf414e8b0886b72134009435180260b1c426831b05a6329a18dc4d906b50b062f1900084431634127419d80260e84009819d08060cec1cb82b9058e1bac1f185c5017e0b0418384ed191608842f8831b1c05088600284df150241a47e78d7b1d4e3f441e8848106a22b7c4ed822114f90c1e15c82030b82093c33f8546858306ac36f863104b34b8467a419d80260964160801323761714277830d058e02fc37880730dd632ac7e885f1033a3a9c240830686b729fc3108ad8866b23dc7f085191f6d09662e284ed0026096442a876c84b30b1c2e280bf04b20c362078012860f28f45758af50b222bca163c39f00250b0642a811a84eb0814854425989da1a92128d30305dd01ce00986f100e5088e20183e303561b7c1119087210a0b04183422388060ae414181ab002e175a039c073072e004a0f6c48f0dc2317c17641af85e21854175419f89f61912039c20100261bac1f185c5033e07b415c833b08060e7c1d084d909d635f47e783d106a201cc0d7914f0ad20d748438e02835f16ac2e687e70ee618fc2b08221178501ce1f189d70446158433b81ab110a2adc03981ae8447088c560424f8b1639ec1e8422399fe07920f6c19f0b8a136419a41bb804a0fac06741b9857618920cfc01307c61704202885521ea354434681cb243e0454025819f057222f20cfc62d0025049e24084751d95040e5b182a117d9040608181ec81df1fa43a28a6117d62fec3d48a0880532fac2b08a08802726940148013044617140cf81b906e900a64d281bb0026088c2e286f50d961b0c1ce85c509d603bc39e82231fae3f3c01490070b9a1f9c3f487450f6a040432f812680531cf41af82c50b82101c59f90631aa2191c0888029004e3e14307824f0ec2207c35185d90d2215843558a0a8377004c20486c50daa0ae411182c50a5a0d6c8f481bb04b200042e2873d09d63e146bd8fd71fa20de4348861f1e7e1ac4587830d105106261638a0a824f2fb453283a917cd021608d808482032a9451a89d519722a8a042cf1b00bb03fc0808a8c80272694111839d01de1714111805d033e004c230865f200e1cf45598aa5146a21dc4ea40138446171402e86f50e7a067c04284eb1fae170400086910026153422482748027088c39e85c509d63f5c22c80ef07ce0d7c0098d3b21fe1ad479f87051f69004e7e7811d1e361ae4163839b0ac20d34655801316c503c6245804309210216500819c80bb1cf402e88ed155216ac2e687e720ba222c5b3405d8a1e1b8c2df822301de1714042805d10460f14275811b07ce45d485e81cf21760df400e825101e20d3464740858d8a1cf411183e701de17142d084eb09ce17142758d7b0236000436a852d010a06247ae40858b7e1b1409384f522ea073c31380850bca10f2287c223073a1b8c39e82230b8a0674500805d0c2113d68ba90fe85af171427581571f9d067e0cf86f480bb170416b805d0de9139e2e082032462464404086e31a7619442d086b50b26150c24543c589f6151c03c9182824f1f3c035812686eb1714111819f06b613ec2df882323d2151c26c81bb00f21844216839d217614a20cfc35b1bee1c2459d85dd033e1124275854d073649b42484335823613ac3b541b9880e170427d86c52462333c0dc8335085e4dfa16bc35b09f637dc38485dd0892151a02ec5c1040613ec1f386c505ae208c918840b0102151c317805d198e449c1e2837509e90d5e26e8a66844726940778b8f09ce143c11187290fce1fa482e874511c62a8c6e38ba8844728d407f85a70e521f9c82e8e3104460d5c532450f89ce13ec5c7850f0e521fa43a288e3123e45ac50144e7971e143c39487e90e8a139a287c0ef14c10ea60fc85a70e2a035c24b8d6b0752143c07c470989f6166c1f78b3b0e074c040d2461189f613b437a85bf1046151c03c91f123d21842372c54b0a8e07248f8461182361daa2f3cbed172238a453245db974e30b47148a788a034b0c1774039857200e2273c8e322fa05f45ee4461955a2f9c5b584dd0c410b3616689bc885310bc24743878086448a189c9371c52262a166c93f132a39844e3427587de1bec2a586d30a02177210ec21d04ea117c23042759f8e11e4752421d9f663ee42368ea283ff010c02681f4831315348568f9700c618ac1c385db10521dc413a91d9050e0cbc1a68fa68233275c2b08ab6820b041449d892702ee263a077c3ed02320624077859d0fde064410e80e70bc2208a0abc4d3136903be0c4839d0312046447685bf0d8a0fb410080ef19e2055c39c81c307d613141c185e10c4a046c20490d50d020b34189866d20f1) (ReplayFast.packedGroup 6 0x1704426810721ea02141258161039602a4074821b243e15e4380851905fa0e7c2f88ad885fb0d140a4867300a90a761b8823505fa2df44f88a4f053a2dda17ec2f10026017411a8a8f080a170487a884d020e0584217937f13e20bf4196c5a706dd08d602e82f106e2004c11a83450ce60cb41ba84050b8221346a884b521ea02140a491a10396487c380805486eb004c1b8805d046a0d1482b87e920be0e0a196c3470dd610b420285c1109a354408390f5029246840a2816100aa0cb4217837486ef19f4560423580261bac02e842d023a08d41d480ef06ed0ea6178801300ba1bac21684050b8243d4426810702c202a427d8519073e17c40778b0a846b10141d4839f046910b60778ac087072afc3ee8a8a85f31f9c3df82f880bb01742d585cd0fce41744f885ab21f62d6a17ecb57123e293a178c0130b8a1bac178838309ca04747ea88b50aca27c2178c0130dd617141c1805d01de0bc421684fb0b822134272811d0a320bf41a38145065a2c2a216c9d90aca2ac21c1c5c50705107e52c91a313a50bf67d38fd505fa3e5a1f4c9e70fba28b21d4cfa91f320bf47ef438389ca3f3a178c6951422157c51142bd94ae2324594425b8262177417882ef057a0e0c12d808c86f329644648b2c86ef28bc2b08c2a86e31bc4009435b900e24fc06e8974866f2d7c8d18a90865b0a1c9af840f06f10cae26e89288193136406441bb870606ea183c011066d0a160f8828485f3134c27342eb87da0d6a0abc4d902ad0b5e2a9876e858f01cc2fe42bb890a0be2152c2b908060cec8a683e305d50a862d984ba84ab154c12a424f95da3162111c4751439037e14880de8333134c26b8bd2831f2aac8d18bb0824b0f7c58887e88027004c06dc4d317c5034e46388c101b6034c32c865d031d040e15d82bd0945004e0098103151a16ac4f685cd0fce417487d8b588207004c2d385cd0fce417487c8aa8820328d448f8a9280bb0ff4080402992ca25f4014898680b70b843ee86610ae24c1a019cbe517fe298c59b85a9122d00a62d482e08027016c009822316c1004e02d80130b4e0664014805d134e0b844b540298052016c0cc8a090066049202dc02903322824081805a802700a40cc8a09002641ec0428103024a2f9c5f28bdd171215843854125810a169c5b881250fce20f467e8b66805300a45b3422397ce03be1ff8722805306645048be30a5a03bc2b0802917f61aec24b85a716e21f9c3f4883d0e8a417c67e8a6503f2230490487a5123e1e4c32e869302e613e2014c4970b4e1704040867716e21f9c3df84c9087e151c27d802881df125c2d385c10a5a17243f387bf044603bc27d82a114ca141c24b824e854319f49a584c8849f169c48781f90b921fa482f87450fce20f467e8bff0d761e948c588c1248e05cc349860709f103be2d380ee8447169c2e487e70f7e125c2e080810cee132421f920501df03bc2e4419996ce1b8c0cc8bfd19fe2eba0ccc67d17f9061e2e084fb030e26bc0858143075504965d9812517fd00ce0c38107021600ca0c3c59d0b8210ec07486ac820702142e08081081648c48c886771aa203ec08381cb047e0eac0818ba917ca2e241b68bdc8207169c273870f0fda00a42e340858b82061c04280e901c6104c0b0822e810b17040c38103083e05842098084831304c4178413d90ea33f2092cbed06da2e42081c3e90332085202dc9a509b2016a051cb67065a2cd202dc07300b604f40928103065a2d9a02ec05d0542028a02dc05b023603ec04086770e521f9c3df84e717c504f603985c506960dc2051c0a316d1049689f8b6a81472c340518b6082070a8458640c989a62682051c5a705c1021683183bf0d0e1ab202ecbff16d62ce440a8be680b701cc02e805b134a171427584d9010901762e284eb069603d41118c8f02ad016e4d285c524621bd402d805d049e167c1f886c30b82080c2758073014603cc064859309f619ec2458543045d028e26c85c524621bd402d805d0b3e0fc4361811d0b82080c27580730696229c0928189054a0cac051810309160694216813d0a42128433842a59e4e4094263901a83370a9c62e41898b8a13ac039834b00b6136409284852642040e0818561031101762e286f5134a17142758073069604bc249819b06ed016e2e284eb00e617dc111805b1e3601744d242238696088a02dc07300b60fc4152805b0b8a13ac039834b134a04bc163819b83362cea163c5c509d60d2c2fb8a0112bd0a962cf937d043637fc05c424f807a199a02dc5c500b5088e07a8fa71dee269488380d501ae2d12039c0130742004c1cb82a5049e004c37582c708060cec15c807307c6171427581571afa35ec1cf83d1044615a4230911b0e26155a152c24f00260b1c201833b07c61714323884d073e0c1c2b484eb1019093e009839700260b1c201833b057201cc37586f1054a16a412785d70b9624a42b089b8849f080c00982c708060ae41f1824f0b82004c163833b00e60e7c3ed80310752246c16b45d78fce1fa43b9905f0bad16361fd858c846b4d7c11a45d98cfa25da1d4c3a90be1175e3988952858f004c1d082c68a1f010c21e42359ade08d2186c4490c690b1e00986eb058e01cc4b1830d1956143c69485f08a1f01cc287458d87fe25da28cd0ad0a8d143e08e8903130513d686f884f05d9)) (q (ReplayFast.packedGroup 6 0xbe45388a4b0b4a0b841c042f998661b5c3f487450de20dba174c9c509ba0b1c2d2855b0b920e5c3f4874514ee238c5d2405b80ba0ba402d42f18fce1fa441e905f0f2a25a43ee899e83d70bc40f542f58ab613742e284eb1f9d0bc60f48171035a02b2174c0130bfa16a42ad85cb054b1f9c41e879503c9016e02e86f101de0a9426e89c300b624f2152c0ef0b52156c2e387e7107a1e544ce8a570b222f32077c0130bf9017602e80ef17fa004c15280831866156c5a988bb085d0a960098bcf18662b042ad91a281df017400985a901de07945f787950d5e390c0da8843171e1c34449853f17d5099655384191759020e20280ed112a487c2bb8d51010643d2077c05d002603bc0f283fb054a07942698cff0cee232c1a080210eca0e5c13285770d4201dc90c842d22ad03be00985a903ca0fec07782a58ab6083e357876681df2ae48d190fb0c021bc43a8907b1862417c3ee8b4c80bb03bc02e820f17f90a766e58446841f156c2d285cb0fd21d1453b891f072e2e9202ec0ef00ba083c2ad85a50b9609ee3f3883d04b31e545d7420f8ab616942e587e7107a1e542e587e90e8a0af411381ab16b503be0098c3300262fbc00980ee8357043c1a0840507c60ae40d586df0232421c842849d053e3632077c5a916e21fa43a2839708a90176009805d18662ff455d8ac10ab6172c3f487450f06008c20f82f508360e9c19b82a5041d0176009805d17de03bc554405d80ba004c55d84d30ab6171c3f3883d0f2a03bc54f405d8de2004c55d825916e2017453742599572468c5e2422789a604f2092c4d30d5e095208cc10f1b9e1d92077c4010f0501763f48745123e01743f487450fce417487d8dfb06aa2f1a02ec397152d016e09286d680470ff43c1401380462f8c0118a170026016c00c80230b8a26d402e83e502ae13ac1cf8df315f20224753405d803201cc5a289b526de299a02dc05b0dd6008c610405b80b6008c55989b50b52055c113405b80460a74009802300b62acc1cf83410b5211843f388ad073e0d041cb80ef07ca2be460b805d085a09ec12c405b80462acc2d4802314ce016c3a1891f05f9016e82e90fb1775008e08c80230656004c02d864712524dbc62289cf26fa28b202dc07313cd008e0118013023247a433b923101f6169c17c8b70806713c43c940238656055c08c8033004612945fe8119065600cc011805b05e203640d187e90f6a0ba449c42f1894a269202dc4a500e62cd2011c32b00e6171407a805b00460364498402380b60cac03980f50066171437880231485016e019832b0de22692019c32b0232004c2e2803305e20de406c805b17f60f941cf84eb1be63a9c0448b0886f30cac01982f100e62cd40398119002617141f2839f09d637cc7538089159d0bc603986730b8a1fe447e4033865601cc33980f506f200cc06c805b05e24db42d48c3885e3036498b8efa80670cac039837905e200cc521859116710bc6178807316a21644523437992e60de42d4835b00b6271a1bcc2e113850cae08c85c10042004a08cc32b0232275a195c11906561bac504432b8232282408c8379065604641bc80730b5617343f4905f0de20fa21bcca2f06f21f9c00987e920be1bc420183410ee60ae41f443798b561fdc2e641198706046403985c506f212d426e86e309d619cc7e984bb9516198455f44b58232055c1c1811900e6171437184eb09690e0e08c8379070613744a8438386f22b04554811900e616a42e687e920be1bc41c143798232055c2d585cd023201cc1bc44b58ce612863fc8fd288c320f482e8dfb118a06b467a443f925e03744a1443b87da03b419e90790cda06be1f682b901da06ba086c109021a0092154c0db17f60b8459a41198552046455442a9823216ac5b885ab0fce417487d8bae82031d145558a3519ca040208cc01305520e7c378839701de10fc23081190875118627d859d2382148c068842115162afc26984b881df0d04077443f8b560de45b8443b951622ec55f40ef857203ba216c3e52382453c11f42a9855210b43788abe885f1bc461c442d885a1bc453a442d8de216ac216905d21f62f32216c743123e0e5c5d143818de229e21bcc7e70fd241743a290fb05790bd63f387e920ba1d1487d83788553004c1a082a9147216ac17a838120ba43ec52b438190621f7452342f58dd6100c15c8a770b561dcc3f38b7085530d0428882a915160d0415486eb05ea16a456042f587c60d0417a42a987be144437584030b5610b45a982a907022ca2154c3df055110b62d583e305eb386417a441b8fce1fa482e874521f6247c5c342a581a20a921d4c0fb08210dd62af803a86e3198461c436f918e23245aa42fd872e2e5a109c67d1fa903be1f280ed083641ac90f402987fe1af4833401380522dd410980290026055c077829c8427084c0148013053b1bac610421380522dd4014867d07fe1b5408e80130bd244744aa84cf0bee1fdc55984050b8243d442681cb082602a475781e31e8e084c207815a80bb416c888402989a60dc414e82fd0052036402d8b7c80530a7402e807306e2004c375802885fb0a7402e807316250a7602e8371002603bc14e86eb05e2205461c42f18dd601cc5a9429d81de18da014c029130908d68ab821482c30364519405d85e2004c14e83e5046a01741b88a8f080a) (q (ReplayFast.packedGroup 6 0xa42848b3307522c32284c69903f24c443a1874d107a22c42d486bd0c9215d4278916a80532ea4597802916c103e628d81f9103a2f7c59980dd2622134c24b87430e921d143c987b90fd203e428485c685f32ff431684f90c4e1af42a985a505f2036c09e42f996c20be4586462d89f2189c35e85a50eca06b42228ba905f22c8a313c5a504aa2e02223c44714ed00a601488808c4b16944ca8255131118862a9852a8a2f145c440435b86b62eaa30ad1b30ca518462a9803a8c0f169c28d81f916ce18449ba83f517fa19f430386da8c232ff45b381f904b2181e4208b3500522eba28bcb3100522eaa12cc2590a2d18063ca8bee8a7f004c0f387e920be14fc2ce8a2e8beb1e5452b438f871e1e522cec7e7107a16722f7c25914c9177e5a181e48baf2ecc1fc8d31037a237c5f643ad875a2f8a0b0c161146e2a221eec4d907b909fe851849080e301c46ef40b78eca07140e080210b06043c20380a5015e06fc13f80b68b932f9c3ca8ba88a7f285451387dd13c9144650b89cf13ce14445164455802614fc22a89cc84174dc410545b783ce004c512459d8f2a27f22c8d0cb2395119e233904081a7277c3ca89ea816f034c141406d80da02da2b4cfa7052e3f422b2d0390a763de2286c0790a1915864e28a7726de2d4a19bc0a5066d135e2d484d7027914fe0f38a148a5f079c50344b5896a2d5a12ac7950d5e210c38682548a37146c27c84c68a3b2c7c5cb87dd17450ea61d4937682cb080c26283ed005636fc32d821507a202048d981648a3713e41d08b8e8a331a5c1ae450da46e0202150c1e7141109560fc84f30aa60954150853c871b06b41c645078aa64dca27cc39d09cf079c27344f7892e4de429784c889cf0e5c50444cd8aa6287a263c1e713e512d61ce84a783ce27c224ec83d16fe1e545ad445591922792223ca6714ae29bc0928a6a8327079c51741838306064c0c181c7014a07d2222c6af0f2a1f4439b4347819a164c28285ef0bea1472192c9bd0f2a266a149c0a503e6146a145d34d0d3e05f4192424985163aec80482931ff501060208bf5068e2c0a020c04117ea0d145a7404197ea2e841a083790652092461a8c1d00820ad45bd43e9824e0fa2221c149246110ee0a2923085170a2c14682991d890a2e80b828b1dc9049e21d8127049510ee237847b08fa3b3a20fcfdd1d5a078c7a2441b9e823cd40f08e9688333b7481e84691da50fa67668eda8763013421c43a7801e26aa1c5c0a9013a00921c1c163225d028e05187d11e21099674582648207040c2c94183a6ee060c20940a38b5e028a17ec67d05f90d6e1ea82b506b50e0686c838083d707ac866438181ee057c67c43798de22fd21b7d16924d6054a17ecf110f860bf21adc67d0f2d0d560af81f482330cf415c8118842f063410b432b8d7a13cc3c88f1082331d94203810f0382071408c813106550cde04c8024865702bc19f81528623031c08f41cd9a8e1f720c4d0c5046648041df81cd0396062217ec5ad092e134464a42f983f24c4427988a085eb19f41a9838a806716dc0fd86bd00662142174c5950a4d0aa609882ee853b0edc15f8c96841f083c2274265a5a60bca125d031209611dc76e4235a19a45c4840420f8d0607ae31790c1064107a651586f31411079e0d780230dd62f8a0e8d1371bfe07420d7c0231842008c0098c1b1776156c1fd820e831f211c3dd81570b8d05ce3f3883d0f2a2eea077ccfd16c1034e15f8024814706d4357853e80b7028c4d2402380b6004c01184dd01de05cc17c8bef0b4a156c2e487e920be034c1b28b350fba2fea069c01305f22fbc0b980ef00b61b8c06941738046048417a82c681df008c09082f901de2aa42ad84dd0b4a17243f3905d0f0d04ae1d387148203314426640d38b4a156c2e587e920be1d1406988c90fba298a069c5a50ab6172c3f4905f0e8a1f9c3df88ab14862cdc0fc86bb11821e944638b6d094e05cc92384f70622111422180d28047016c371810100460be42d282a88203004c17c8bee80bb16ac1d8402380ba0e5c08089a507ce016c00980ed0046464491886a102560852011c01301da3134876820100b607ac37180230572102419e81af087641dc28685ed1931008e17e8022820301741cb805b0d8a004c0808bef132e156c8d189490816170c8c88d51211e111c637410180b6004c0808bef0b4a156c2e587eb0e7e2ebc0da9191031e0cf41a187fb15d207a403f840b0406283475b418f88161b140c782b9021e0a720c7c39b0ff62fbc2d2855b0b961fac39f818f15d207a403f8ebf1409063e0da8bae82030f9c02d801303ce0cf40f580db0ab6173c3f4855b031e468c3718100831f156c5298e190dc6063a0f3c2e903d5017602d801305f201741f682650b4a156c2e587eb0e7e08d44cb898b036a468c0f389491346102c2e1824a846b156c11a8baf05fb468c554402396b2008c54e426580ba26fc0f5823581da0fb48c8907b0d4208d20f5c4d304c9017602e85a50ab6172c3f4874503d50be6375805a80bb0cb402e42e99552008c5b341eb971e247c530405d94be247c5c6405b80b62ff4009805d00b62fbc4d2827b0345016e02e805b00260ba42fe89c50b4a156c2e587eb0e7e07ac1cf8b0a83d702240f5808905f22a840d981e885f306d42ef42e98026271426e82e906b6) (ReplayFast.packedGroup 6 0x2ffc5b4841117c903b61d0801b14c203b43be83ed266a085485c817117d62e3c5fd827114ad0b5e357838e857f004c297428b87ae0a2a132d2dd04c90af606282da85571fdc0f44039840600e20b6c16d0a3106be0ed81ae83cf076c0f342a58d86137a09cc4dd26d6358a089c4dd26d5006e1d0801b166901762d285ab154d006e0898be300362aa402e8bfa822704e41f8859f0226195c3694113803604e408986e3200e2f8c78689a509ba17aa089c13917c64d5475c908d02e20344151811319e22f641528bea8227006c09c82ab26aa1b8c2d580db0b9a1f9c41e82bd0c02044a15ec5d717e50aae9aa8aa5154e0b5c3f3883d0dc6438a152c4db0846157c15287e90b8e15c42b78360854b1ed43e587ae85130a8c75c42558d9a1a7c5f5423b91520b5a113cbfb06ea2faa10bc40107fa2daa102c4b51c522d8a0c7c4dd031d04e609c85ab14c20eb459a413980362aa2089cbbb065a0af2047d05d107a0c2c6fd402b835208148af40299ea20d9c827401b80561bac015840b0b8600a400d811312ae00a40ab8227005203d4089802b0b8a13ac339834b00b6408c78087f9246203ec04790d102722d12089c02b0036044c0c8823b26d2012429441138052055c2e284eb042e089c089801b0222057c01582550476010c2944255805600a40408e3d0ce603d464584a0844f1b8c0154217a46200ae1d0801b005638445f7418f85561732015c01b0b8a00ac9aa88790de903e63308bfa80570e84015408f94ce291c6228a748057298401485a5134a13649b68b34805300a464d801b084a13e48c881c1081648c4362820307421b8c1f98615010100a601486cb0b8a0e8437a402980522f343788bae805300a400d8e110bf630c2014c01b084a169401480f90f2a2104422870f011e063c1d08b2f005619f4269819d8b4a13da0c7ca490de2290a047c01b084a00a41fb851b06a603e43ca88410d7a3b1c0fc8446805303e401483a116cd00a628d83530f2a210c3c586af07f60e343b240258ab2135a00dc029003623b40478365004a17f42d286eb02ae30a45ee82e11691023e014801b004a46440e092310826063420585c31aa208fc90f8bea804b00a400d923101f623b41b286eb011e17f40c7851b0aa6169426c81010049063e00d88ed011e17f4375923101f6189a047c02900360d94476851b0dd6023c20585c31aa246440e0923108260c1c1e98c31269a1a7c41b878507462ccc5d6836b15cd023e2a985a50052006c91886eb0a3603ec1b2810101b6009601d8be480370094047801b033a30aa012c01b004a0e844d1408f844e136400d8029004a20742fe84f9011e063c12a821707b2415c3f387e9107a417c3ca86cf177219845934255804a006c01484f9011e30a2113c025003600a427c808f103a17f44b889b313761f74418883d0649085e4c78b1b172a31145cd418f937a30b45a58c451831006e01280f9044e063c00d85fd00524ddc9ba83b3072a324a00dc21709b2154c28d85a90b8e00ec3f3883d0f2a2d7400d8b2a831f063c014802505124ddc2fe908d044e0e8426c85530b8a2dbc76484eb00b640820c7c029004a0a249bb85fd044e03e42a985a9031e16343ca85d91161089e07c8025005220742fe85530b52055c15285c6842f154c10b822705c64d34418883d0f2a134c4cc42278aa6085c2d485c700760bc44db421789f2259c4c688bb1325071633e8982824b0e844d2408f880e080c3618eb926fa42341f880f3057e023a07cc3a117f9017e5b2805f16b1009601283a880572ce41138b2e804b00a401280eb0a5500962d38553004a00ac1d08bb3044e2ea2015c5530b4e0e845fe8795108e1eec06d85c6804b00a4012802b07422d62015c029004a017c1f2840500562dfc22281ad015a485c0c6841280bf2dac0928b608037006c26988bb00bd006e5df801b1779017e09e8bd0804b00843b2810f0aee160c0e281c1047e017c10b8024805303e41d08b31005203e44dc936f14d503e612a80f9246213e442a840b0dc602041f9916b062e088212ac0f90052111c29585a505ae1fa43a28e290dd60d6a07cc25501f20be49b78b4885f303e401489b884ab29ac07cc02901f2095471487450fd20b5c29588550e52269212ac2f904aa13e442a898b26de2c5a12ac4f90a0e09549b78b1c84ab16a427c855326e6095458a45078c4a26fa1adc4f917de262c2838b1685f313e417c87450fd20d6c42a872913510d6e27c82f90e8a1fa416b852a85f338a44ca9059164103e607c802905f20e842848a6485f30e8449b40f9903a14ac40e85a70c4202de2e587e7107a0e842f74029875200a405b83a10a3638a43a288ed0fd20b5c5f740b7805223b4537835b005300a405b80f9074207e428d8bed0a2e2d8a07cc02914d502de01484f9103a02dc3b2810f0b4e06b407c82f90682181c0ac8153099e03442e6909f0b0d0be65f482f917d9181e5c18b9d17322e541fd86af09a6452a07cca5114da295407c8a68805300a422383a10c0d18b60528412888f0e845304029874200a440e84468c4f169408089a08a13290c49a8a4c87530e845f5435b8b4e48c407d81010742296a080c55309a6125c2e387e70f7e040217cc1f909f22e2c59882f906b62d8a17cc765035a2eac07cc3531c6900a617c8bfd0d7a16a407c851b03f2))))) (q (q (q (ReplayFast.packedGroup 6 0x6c1e3805d0b9a1f9c41e83a121c5096612a865f03f6009402e83dd09b203fc39483af07f2439c3f38259092e2efa12cc7bf0b4a1e4c29b842a84ab00ac49483a102ca020400d83c7004a08ae1158948810301740d78080804b006c01282c6810302044f883a101022d9a112c9d11c522882109cbdd055a2972040c02b00ba047404085c509d6055c109408180ba06bc040413982723082010c05d004209544d4419980ba008436581ab01fa169460c82cd027229b2064c2251c51020628d80810192063e02e80210356274c50d892d0332063a064c05d0042146c00d82c70b4a03241d0825580ba0084532910117ce044c2c3420b8b4a01740108a6517da44040be85530415032602e83a11351020604080c904590206040851b00ba00840d585fd047630aa040c05d085e017401089a90d720202123c05d14ed08b602e8a2e845734c44cb416580ba2712038c3ed07d641e202ec4f900ba1bac5c7405d83ce1bac02e8071058e006c504405d8dd601c4375805d02ca1694113ca61134a04e45f141658dd61b8c5fd40c9a172006a02ec02b00ba032437582a08193102c2e1835f0d8a006c1e3816480bb06ac375805d17de03242e687e720ba177c55442258e8a1eda102ca5311c62ea20d5c01300e6006a0d2c01b13c24dcc4e4419d8626268a0bdc17b14d506662d285a91451064e8688a6701aa2d12011c929004626d209ec4dd156504061eb835f048e1d1c61e836922f903b6228873300ea08b206dc1bf045d03468e78451012f01d40a9403b8ae61322015c0210dd6025a010c0250b6e079c0128a2f004234c401281e713f9008601280d1012e009427381e701b60d04010803b005627ca06dc0970dd600940f382ab0b4e27c42e687e7107a33f451740d183ce275a04bc1e700e30094504403b8dd6009437881e70556004c2d380830a7e171c51281e7099900ae01281e700561bc4076402b804a004c0f384050b8a00ac3739231232203ec083810b00e200ec202820307c6238467040718b42170c36284a3150d00ee51281e70556169c04b8071099a00ea04bc1e71426184450c40718202288201dc03b26ce278a010c02503ce326c01087650b0215dc155813d20f6470421680d100e2421404b8b6f01b6148a09ec6f1004a079c076c511193606aa06dc421142e28b425c89e6805700940f3801301b6064c512802503ce169c15589cf0056285a06dc025094d00ae33e813d06c233f2012c3a1004900a61bb8a8e804b00ac00d8029067a00942d580ed01b617343f4905f03322fec1ef8e1907ce09545c74199804a16ac07680db0b9a1fa43a2802b04121b8c0cc839d0bcd066601285ab01da036c2e687e90e8a1f9c41e802b003600a419e8beb175e38a4300846107322e3a015c01b00520cf401285ab01da00ac06d85cd0fd21d1470c8e8d0f4a0f9c0b8852907461d1a015cbfb004a16ac07680db0b9a1fa43da874500360fbc37181a50cae00ac5f384b108422c6429482df172100ae00d83ef034a00a401285ab0b9a1f9c41e905d00560ae419e82f91bf60ef45d781ad227a18042a684490bb900ae00d8029067a00942d580ed033217343f48745005600942d580ed033217343f48745003600a419e8bfb073a0ae412d817122fa2e3a08ccbeb0aa62fba02fcd31175100a602f80db01da00942d585cd0fce1fa482e87450051017e02f80db004a16ac2e687e720ba2ff45d78225168606b441184ae80bf0094200832480573a3412c87a4805343e410240259552006c015833d004a02c40149231232223b407d81070a1a0c1c2d3819c8053198c01580250162006c19e834307de1b8c08e802926ea4ddc655830b077a0efc0a0830d0c761e342ee8629082500a6015811900360cf428d86e3068600a402f411980360cf428d86e3068638445b3802997fa2ba45f782f5175d009628d80db005200942d38226804b006c19e86e3004a4ddc07d808196ce2ff42088be2804b006c3718029067a017c0128bfc8053171400d84e5000a146c1af820301b60cf41a18e110232198c918919108161fec21d8107021607040af808123660d7415e8f85005213b457241199c22080c1f7836b034a0bc416e82e709fa05541e88107021608ac1aa402b803600ac08c8aa884b70fbc27a852884b3437c61e402b80562aa400d9231232223b4083810b038206fc09880a504b2056a113c22717b109662d39191037e143491880fb0b8a13940cec42917c62fbc0808bea804b2f640128bee805713e4554811d0036146c01580b1033a4dd49bb8e1106160ef41d983a301f6042c0b88cab05c20c3412c82db04e22eba12cc63b0f1a096a0cecbe317fa036c07685a716ce09642e3835b065a19f442088450e1e06745f742598fce20f412c405f80be2d8a1b0c841108a1c3c0ce402b81da082400d800500560d8212cc25917f90dae05281a50b36448c29185290b0213fc1e084b286c3171427285f706c100ae8b593770056140c3164361823a3f5445a88cb0ab23f3a1adc69916d60fdc5d9402ba2d64dd49bb85c11c220c2c2bc85890a060ecc1df810b005604c4774432d8b4e22c436c864919fa1abc5ac432581b6255418bc67d16cd0c2e0e381f4860f06fc04f42f98b5234ba178c59b0e06149a171c15305de02bc052826281df03bc5f342e197da2d8c2088bdc85b7) (ReplayFast.packedGroup 6 0x473c83981f4824b03743ee8661092e20e441d87b90e2212dc98e8210822701d491b41018ad61074000408f80e2023c5fd8be3188a2cd2047c6ef003501ee1f4812700f6092c239903280f711fc4d640718742005a01bc181038607d200bc00b0bfa131400b800b0bfa01ec03886f50e723ae4846854d03020fac047803680e3002c2fe807b078e0ae426283ed0dc616fc20491e904421b942a58cf10bc201c40dc40178b3245b40968015002e18f4274407b801617f4311811b001617f426283ed037217842a693610df6415403d8cf100de002c2fe83a309d20d348b686a500b901c615c83ed001617f48f4911b22761a04855835100e1023e0e480750a9901ee0c68181037500de226807b006e09ac3354037a10e1992005c39d0742040409c813b00be166401b829d0dd204f4005811307460d3c092400b801619cc5d28fdd011e20c428e413d8202264209dc05f006e09740808a990dd22e946988b8482731bbc02f411395362a146228a9482030e8402f8599006e0e8c089829d069e04040c8821926d214a41d98dff00924544141410180be1ba437781130201049601b852d0b7a101c3c490f502320bec7fa859103de123c02490c28227017c3778599006e09741f690b920aa05c40928209022607944858271156d049602f859907da41540b890b90dde1ba461c81e504e230aa08cc5bd082904060808bfb023241fc34441198f2a2cd42e48c45132d04065ff81011351044e52b890b157d040659c8c4517cd036e0098ae1160e073457b40d380262d3a01bc0db26c600dc5ab83a101b64d8c01b81010226034c4c88935163d044e08080db26c600dc0898119082e2a5208cc8971701044e06d9363006e2642080c0db0dd24d8c01b8ba481df004c61a40db802600dc6af80b780262e82040c0131abd00de01b805f048a02dc040810103222d8a040c0b700be0204374934d093a20c205bc03700be091405b810103222faa05bc05f006e036c2968081016e09149a68831107a2cd408e805b06961b2c33980ef102a19844d481c5205504062cc85bd2186153c82a40db806e017c1af80d2810300dc04080db048a1bbc5b440db80262dec040c0370102091401140d3a41a09142de83ed025a1d2c85c84c501ce13a400b80db0142196c03a83a3069a07b205bd1910382102c91886c50b3216f41008cc718de4da41a34081810202dc01b40c980262c0a05bc0c900260e845fc8013016d032600983a106ca2fda05bc41717c1024e22c8092810300dc02e82450dde269a039c013157900de0398a8f00e6049402f803703f616c404088790dda2dfc5bb84f305a6079411481bd0d5e31cc3a887530f7a1c34261854081032d9c039c3a115520e84092805f0dd22ff429c8be280bf0e8400d405d8026270201cc01316f500de1d080248057004c61340258036008e3778bfa8043004c61b401b97ea004e27c8013098e0e845c780138056006c009802100460ab40f38a168047004c011402183ce06ba00dc01b00270e840098021006e00e401285a5027a089a01cc9c3055a307a01bc02107ae00942d2801300ba00dc09c8164806f04f402e8c23138e044c01b402187420672009c6f10025006e09e81e7031d004e0158021016e004c15f855b13ee248c1fd86af0d39004e05b802100260f5c2d480810036009403981190b36017c01c816d0a4e05c4106815726d5017e11582ad00be096a009c13d126e03244e4855b0025032609e805d004a17bc42387bb0346296a009c01314bd008601581990042247c3a287e90e5208b2010c05d0042009450540218b4a04f401040b7805603240b980b7020216a40d585cb0fce1fa441e8745123e0694102813b041601743ca80d320b22482102c5a90b961f9c41e892b13fe4dcc3ca82c713d106962d485cb0fd21d1448f87e7107a04f40d241ab820216a42e587e90e8a082c1098101819205cc05b8101033206ac09d8205047504060648173016e0404112823b802603f2112c05d11b6282a080c13d00ba299205bc025016e1dbc3f4874522fa417c08080250ede1f9c41e82250f2a2f32112c3a1016e00943b787e90e8a45f482f822502032a0c90483631f0e0e8c080422d80ba26a2112c05d17fd084e2d285cb0fce20f42fa40b7804a169409e805d016d04ee04082c706760f8c09d876e8357017451889c709b233a20b9c6f1035616a409e8173033a172c3f387e9107a1d1448f81a592460ab40d282c70f2a27ea0b9c025042608943b782ad02e508961098025027a0d5c13d85ce842700942d485cb0fce20f43ca8996835f04f44e741ab833204f402e81ab035e1582102c05d0b4a236c496937313d506be09e82c711b6063a0d5c199004a1dbc3f4874500ba05944718c20833b04f45304199827a091a064c1af035603f42d285cb0fd21d140cc819d074203220cec1ab01fa079c09e82250476272c49382ad142503260d580fd033204f40ce8213019208ec5314199827a01742ed823b033106be0d785a90b961fa43a282050417079c09e8025058e1152102c13d035e16a42e587e90e8a1f9c41e87950de208140ce41af827a079c0c78025041604f40f383a1031d04f602e81af04aa04840d585fd027a08b450b859d034508b6116813d84aa096409e425b80ba2a8c87190d7034504f6040801b078e04f401285a50102)) (q (ReplayFast.packedGroup 6 0x674027815102e1013e19e811d004e3ef40ce8fd51eca04c433a81711fbe052c2a58efd1fde000425585131829009e99e804106860cf41a2804f0262033c02680270baa19d4424838325a610dc70485e30ef6116414086e902f6152c00090b102823e32013c027033a0cf41a285bb0b721bdc032810102e205ee18b8bfc82e33f7c75781e11ec9040602081d280cb051402785b9019e01948a28427004e0dfc03f833d0dee16ec2d18171033a0d0c1a28c5d000215440a080291196085c0808dae82833d947e58fe71f3e0a343f141318af24a22067c343019e01040da40cf8262052c027818d028a033c013833d068a1ba4206814123fe28320a0c3e7008642841be82f306b2184c1c584388263013c013819d00820d0c19e834502e60e941f386e9043e45b42dc840d0af215fc506854706fa01e485e404f89c6437c0a78151033a4cf4020804f02e6013437e92ff0a3e10e42ca85e50ba2001408182f307720f9c2c981a1003a128a027c4e3029e009c99e804122ea10dc2ca912321be1744002804f233a074a027c51f22ce040c46840278082080c2de8027029e052427190c5045e08cc86f83bf02f609948918595001e1a8427d82a52301009e2de933d0082013c33a8027009a0e0c8729201028243d2013c6ef067a1ba408e85bd0cea013c0ce8343058a06f41f38a7b06fa0ef41ac90f5218a3544209813126ae051401390af086219b43218863000207040df81e31e8e3bb479b8f391e7e42dc7a141bf9fb63e647e78ef91f0e06fc7ef41c19d563a7475886050fbe187c11b8691099506fe02c8605148906f60208343036b0d141d24141828205ea027c617009e21248a1419d808207a20becfdb02fa411c29a8f7a82fb14c42998f7c82f70ecc6804173883605cc0ee81e31ebd05ce75481df1d3501060be8173008205ec1a1833d068a0e7427186ef016e124424988a30e8e2fec5f58ae90d3e09220ccc8a3092105f619e817b008205cc0b4834517d62f64211933d14c22d9c1a18ae9033232ac5d7826902fa02dc53d8f9282fb05f40ce8f4d1d3212047a7419d8dfa3e4a0ccc33d02e60d145b38bef17b205a437481b4832f2d9c55481bd17dd01060cc8195030a065c02081ef03460cf41a2819d16ce2fbc55486e9037b2ff444b8bae8347104c900419d833207bc0cb830f008106660d1819902e6067443f4199868a068c0cc8011001a05cc0bd81f5067a06f48ce81d8837b38448a1844302d22d9c5ec8bef036b2ff417e8bae82070f2c08141a38b2a05ca0ccc173033206762c085268333149c1ce817b03ea19d40a781490b12033c0df84fb068a0646374818f816e2aa45fe8baf12162fba0bdc15102e60d140bd418d8af648420bdc0b103e206048e7817a83031bec8b6417b8aa22f620b9c39d008105a65f186f302e505960bd80b680bb2694379805c824713ec28181a6822b3984077c11500361bc407741158de6008a01dc6af0075043e7458500821716f443f410781a61bcc59a40e98dd6008206dc3db0eee0b62065cead1df6048c79040c996a60dc461040ad89762aca041c1b3036a2a7a009c0c9002610142e090f50396354442683e50106104c11f80cb01b6086a041c0ad01050326056824500ba0e7c0748013048a00641a2827d0be20322074c3e5080a004c2e090f50d1a08540e58d51109a21540658413022a0e4c6a540ad8242101400985c1070a3544426885507ca02b46a580cb0472031c1188214815b004c2528245015a079c339812109d608947e940db8af2004c42a81e90b820e14252824507ca079c339839f072e416c0188067033a06440c7836d030102b60908013080a170487a82450d1a02b42758c8a815b02b4122833b0071032e01f803d243d02b617b81210026213420285c121ea0e1442a83e5040234ec6378cc70196085410d871b22ad020e122805c80270e5c00985fd0016091410486eb0356008405b8e4314ad004e0838013242e02b408582a3021d004e08380e301d2020c122820b037e043c6cf92310aee48640b183c11b6e075403b8013029e0e7c1cb836f03ce19cc033818f0346036c0cc4013841605641a0811d0026079c339885e821f07a408380e301d2020c122810f0216050c11e9179082605a416185e5087a1bac249807b002606f40b281c501460702083c40507ca085410d85771b3e43d40838003031a1a820b4c40507ca08041138d9f21ea05a400183d10afa4862113c40507ca15dc2c282752431089626a8172844307c4149420588e6081210cc4bf1f9501b6153806c842716ec42485d4816f02dc3798b8e841b091409d40138026393a020c0130081082e009837883d3004c0f4400980260022102c01312b907b60098bca83cf004c6f541e580261e820e6c01309c10726009856c838b004c5da41c1802630120dec013181506ee0098c2e8373004c55741af80262f5a0d5c013145506960098a0e8347004c57f419d80262b720ccc013159906460098ae0831f004c582418180262bea0b9c013183905b60098bc882cb004c607415780262e4a0aacd571cba14cc71b406980d2327a09eceed1e763cdc79f89331e8504ee2cc906d011d00ee2d686dd10862114386870f007614f206cc15b02aa0cfc04f40d581aa28ec06c8a3e81ab035406b8ac882730ecc93c412d802629ca093c73308a2) (ReplayFast.packedGroup 6 0x2840e590b12146164416085f1057203d406a41cb802202841d0842917d60e745308bfb175e218405b41c9874e10e205ac0b5013105be109801282a3144c45f9097039105262718012826f3ee409b8fda81b7473c34181588187004c2cc85bd029e0524356403b83da058401d40ab82f2036a052c68b0ffa347a04cc3a10017004c0f881f30132002c900816f04323362005c099014a010c21b800b002607c40f9919d239e20d455340a583e614a400581f3156e026e2b38334813307c4009800b016202ac55485bd2322046487e81a502d605ec7d7400b801602940f98013013204c40614099801613a400580a50086223c00981f3013205340a880a70872437c177881305d2178c2c484ff066e026c140911115890296052800b239e038e0718fc71fb6072c7dc41ab8356082c10a8fce83573edc0de8fb4826f06ac7e840a583e2004c2a690a300de1bbc1ce800b030247c422991590bc613a416080a502a2051c17182630642240c8888813158504ae0b08fc481c7038c0ee82151f65038e7e281cd1f6d035e7ed85351ec1002e058805d0016298403f816901ae03fc26a81370e561cb482e8745025616d2061c04305d210da04dc10d04f1005e2b2902c8017004c00581f30b3241541da90c3029a038c09880c28017004c0f990c3007a005c0f8800b1bfe2fbc05d854d090e026a0b5cae902d6017210cc1f303e2004c0b785bd21ea101c69d920082df16f487a83bd240202940a38413026205ba048c4590121072622c81c8812b116404a411588ee045210bc4790229085623a8114841b134408a420b88e20452104c47d022908162ae811483db155408a41e788da04520efc46b02290776234811483b3119408a41d588c604520e6c45f0229072e22e8114838b116c08a41c1890204520dfc47f022906f623d811482070f34081414588e20512087d2dd021d00be017820483770484106413b824204ea0dcc5af065506260138188836b1664861803f0fe906be8e7807a835711bc08a41a58692009c1a641a1a222052a0cec5630229066e40585330a623dda0c6cf73101614d480f40d58296035477d4187909245b20b5c32f16cd059e0b3816b02d905de704808082db07d404041658cf2128c0668152805300a40d988ca80f701ec249811482c3110408a408b81160452027c491009e04520abc21d022904f62118114825f035c61f412d9cd239fa08acbd901df1bcc00940e989f6460206cc6ef0025034e0c3916e811f058421f894c810305cc0f44073824204ec040808e802f4cf49b18016805745b400940198056006400985b902620e8c0184019802600ac00c80730922151408a82e5024201dc07781cf003a42ec8ba80e90926116406991a5050e42fc17b920b01b245bc0ac90e503d203dc18c8315049e0b140a08f3b224a3d0a08ac0d32416006401580ef00ee073c88d801322da166418d812f234a0a7c8b790bb217e0bdc1cd8105027903be039802b01a601dc85f80ef101a191a077c019002601dc06990bf261e482c645805c81d3080c8ba887080e7006403990c1009d01ce8608013005601cc2e081310a8d01ce03b80210056099c03940d380320084015807704ce379c319804f00e617042a3857901a50386098801281a71704067c5d5002501ce0d681cf02d6151c2d185b9037206940e281ed21f61d4c3c5838906a6055c1cb81ae803300ac15380190062017e2dc8012803301dc153802b033607c40b581cf003200ac27d82a725c2178c8fd80f1087a1be200cc019017d00ae8ed802100be12440158267035a30345db82d71821017e0f882a70e42066c0e98e0d00734c3c009402b88b2013c153828480431ba4009401b89e215d2009c0ef0d76033c01580d302da017c0d5801300e60fe40fd801b06a6008476387511a1e03a2010c6bb019e00ac06983d502da017c0d5801300e606c41fc81fb00360d4c01c840f08061bac0108caf1bf619dc3a887530f160e2498687248057006c074805f02da06ac009807303620fe40fd801b019e0d4c35e8caf1bf619dc3a8875301de1e2c1ec83890e4a099c18188850071004e00986eb0035004e010801b002604b4015803919fa21043a280cf00be247c0d5402b8042017c00d80cf035605b472181bb081e16cc2e083fb0d7a004c09683d702ee07e4202835301de045448f851500561d0c742865709f620f43c782c90a8e0f143c686db0566034c8658677262a32641f18240819f020405b40c381320882027c04f019e030c0708ed4829705a456786611611051625591630f8e0732026c2ff236a01348ce4141816e05dc0b241018162138c0ad40e1819e119476f40cf809e030c23d84631dad030e23f847d08cd013e20c903d090211ac81f4027804e0d1400d40278dd20cf4013834502f5010602a8168806b12a40b440278dd2067402785b90b7a009c19e811d0082074c0b84027804e0cf408e82c502a200d47ea406584323c8a013c33d023a009c7de4035824200d2027c04f004e0cf408e8fbd033a01041a18345058a04840328fd5018600d60a581450069030e19e811d068a0d0c020819d004e013c0328fbd1faa3abc23986751fbe3fbc249869a80cb04747de81511d5e138c9ab83a51fbe078c23b8f4706f6218c57840359dfa3c8c01a84ab0186038439387a322c63f9a027c33d023a))) (q (q (ReplayFast.packedGroup 6 0x138c1d0839d074604140f78053016e01842a385fd01aa1264049870700122b1a049c0c50b1e16142be858b233234841b38e4080131c1c0048ab480c3004c0ed84e30d921b1424183012146018463e8c8118e2079462d406183b6048c1c880611a3e1ffc40290db0e3a0254050809315a22b4c8488ac6812700b43ef8093058a01641a78dc48247397470d81511ce9014e0098585079e163c2c5802709c60314029848321463adc124821302a209bc70d40538b0a162c2a385fd01aa126414c805315b504160098585079e163c2c58027016a076c2a580130b0a0f3c2c7858b004e138c2fe88350906360c6308d7502a2364206ace5d1c6e14c473c405380a62b1a01fc0130b0a0f3c2c7858b0afa009c06a8489007e138c06283c9073638341be85231b55035601f808f80260d7c2c283cf0b1e162c0138d8318c2241c6c8808f0532361a047c9070c1e00b4126876321b643743ff88bf1aea120c6c387f11af100fe009858f079e162c2c2857d03d2009c27180c5079a1b0c082803f011e343409680c123020bcc0c98c9c811f360c0f18c60807f004c2c783cf0b1616140f4802709c6121c244803f1b36048a01fc01303d216142be80c5079a0f3c1e186c30b1604b40608e21007e460400e816303da0bcc12b85fd01aa023c0568cc0820b004c2c783cf0b1616142be802709c604a46868527020904a606283cd079e16142be86c30b1604b4060918105e61fe46c541238282343206ac1b31a7102c61f5821c80d3004c99e807101de01a41d2406d802616e485d80d480d301b410e80130b7201a413b933d00e20fb412e859907d6140c6f7854a80db004c034933d00e209dc12983ed00da0a7c3608d8d05d6317c8ed821e80fb4d0c009406980260fb42cc905500261664034933d00e203bc1d2833901620fb412e821b22da07a4073804f00f60ac44048075024501a6009933d00e203bc1d2833901620fb412e8599042a0ac4062821b01ce01a496988090a3e120c03e8273237e089203ec013267a01c412e8599040201f419081d321e20632034c01301624cf403880ef074a0ce415883ed0b32086c06281e904ba08040948069064243c4091818d8b72164a091cbef03a6048a034c069227504a6009933d00e20fb42cc821b03d2059c0cf83eb17de074c03481238002017435981290a6a3a6a06ac1230a9502c606a833900264cf403880b081ab004c0c6825d267a0fb42cc821b1bb60c84110818d01aa089e0778225906a2fba110c06f246d063600980d5267a01c42cc85b902fa00fc0918549091a45b20bec01307da4d0a06ac013267a01c41f6825d0b321d3c44d401797de074c0c6817d105a03543028d1f0ffe1ff486d868b04da1afc00b90110a6a3dc210fc48f02ad08763a580128433187c06b421580264cf4274421395962334640420b8c5e025e866800b00de025a104c06f00d615320f9c00b07c20ac20e6c00b00860732007c00f001a00f41d5412980fe1acc0f08f0902523d5a0f8c6130a1d07b62818856826f04dc0f68e4b038231da0f6c209037a31fa09bc13718f50736024815a8117022c74e8eab052e3a820cdc2b90cfe0c72038d36300e106360cd818c838b3a847d68089029506fe2cc83c30776095c82a41bb910e0a4432041ab8016056a048c02d052a0242055c3b3263d009e2e983088017002c077802717dd00ce2608820802b178c09d80152199009e01080ef17fa009c59a80ab155203645fd80130b7205a424b87dd006620c209bce47037e396a057c4ad02d1002e29680ab0016076c0e980d9015e06cc0138673026e3d8a0a7c17b023a3d4a058c0ef074902be055809981de2aa2033c0af013100c60ab912301b9002e0f4814f0016004c271916d0b2e04c405880ef004e06ac19f8673026e00c4249886d00ce2ba20d5c0ef07460692005c0130dde053c0f4801303220e8c00541918b72467427d81ef0a95002e077800b004e19cc0c8813701850646077800b004e19cc43686fd086e10d40fa800d0bc64b8486680dd10c6052a06ec0dd032207740f38ee083233b640e09042806316e4018414f83d2004c05580ef073a064206ecee320a6077c82240c381863b8476882151dc5030e0619035038240ea061c217022a414a055c03901de069405583a303d102ae0b480ef0186004c01380ab029e110c59a80dd0dde06aa055c0130b7a19d40dd86ef018605a406e803901de0ca45b38beb026e0ad405541bb81de009c59a41ab804e19cc01c811d01de05ec09b8f0681472ebc0bd8beb17de028c5fe40c3818605ae0778a608187004c061920c82771794251413781de009c07ccb3501f205a209acea903ba3a92088ceab02223aa2097d2dd014e056a08cc5d3035604da07ac0f502323ee40e28fc68233082c0ec8fb281eb3f0c7da81cd1fa100be09a802e81ab035407a85350a763caa07ac7191e1503567968f310a663c3a050c0a11552035408c801302760484194855701ea0fd453081690d6e0f7c01240f581ea0ae43f04119802602841d0813b0652072c06a8aa914c22ebc0b483f91b8e1adc3a883d30f6a41e432b812e8223085475140ed87460262050c0a107420e8c06ac12102d5028600983a30f120444203937502321d7c0dd86ef014203b406a41cb95d20cc459a40d58742048400584e9009d028609083290022) (ReplayFast.packedGroup 6 0x4e02682f70bc601a40a4800b02a6004c10181c90145004e2f680690016054c3a0804d05ee00dc2f181490062087c21a83b10872004c055c6a102d900c6034800b0bc6052401880d08027017c27d80128063052401884350762050201bc5e300d20524005804900ce03442268153006e060c1d384390061013602680690016052402480d1089a0e7401b404d807601a40a4800b009a051c05190df05620bbc4318813159d013600583210bc601a40a48635015602d406885e3009902d600583210076178c0b480690292048421a8b77027a3ca48199035201e40dc781901905a225e2026c149009902ae0f48149033a08145bb804d16f101a6034814d0147052401840698292002c034814d002a05340a4800b00d202067558fdb03be3f1a034d1ad0bca19bc2f191ef21be4b74866830500be13ec009820107720f2c17690d880b7052402440398bf205b2003c00700720364160845300720e1c07a4007800e13a201cc00709d2013c03d80c31d1500c608880310382085c7db40319fb604547dc4015826a07040f38fc4800f036432b80a30072005400380490d4200c2003c6570016001c00a80d9014602ac7458156802b016c00a4039802a00e402dc88f01b2028c071403981b2005405180690cae002c00392fd0072004c0b380b50a0a016c28f821e80b7016c04040b581b21534051c6570016001c33980a30582114c22790cd0156003403c817703ea0e7405a401581b2002c160823501ea07348914005819a0c1400284fb00be023c09b8593002a0ec409640cd886a029c21b85e30486013a061c095060a06ba05dc04300de121405d40b782d2135402e40ab80be023c074406380c6037a023c101018e056201bc04900ce02ac02390cd014602dc01b81d7007608fc08980d301f2030a055c00b0155011e023804900be019c00590cd0bda00ec07281c3038e150c081810f011e04240668153070219bc1038012819b05d404f80cd0025042600581eb021205d415b8012808f0124033800b218243342f1803b0746098c12f80470096054c09c830b0245040e0e381c3009201e4033800b0206430486685e300760e8c131825f008e054c09c812383360e9a081c00b2182433415885e3007610d40618103021f002c15440e580920e8c85180670016016c07286fd018602d402282ef0207036400581a081cb012402d800b030a0654091814f041e0e840108196816b049c0d4805f02ce152a055c095025e01ea024c3a301b2019c10f90df009e002c0a8810f00d20e84055803101ba07fc21980490f560b04970866d02a6094432783b3063e005c1d340ab8016043c047860921be195c1778143235a0124072813b0156016c28f852102060ee427a40ab8016195c05580b505de03940f785e11dce00840c7415180ce19cc06e83a101f102de144908c804f02dc530828b17d5004e013801282330464009414f8322004a0a0d19d002504c60da8012825b0ba4009404d809a004a094c1810025049617280128247068c009411b830e004a080c1010025044e24f80128217097400941058c1a004a075c7890025039e8da801281ab1d5400940d3a336004a05ad0c50025028e99e80128143430c0094095a2de004a049c8490025023e2ca8012810b16ec00940718b7a004a034c5d1002501862cc801280b7019c0fa405380a63f0c0de8fc680a707540ee8fd0807f004c271800b043e00c497f91ef002205cc6d381528077036416040398c9a0592014c11302b100968e591db0641008e42e8012802f00840098023021600a400b8024805300fc011c01317fa00e45f5817b004607a45d7802909c6244c098859902d229848b5849703f206e45f740298076004c01181e9175e2fac075818314c21bbc05b886117f5008e0098beb17fa00e45b3811d02f616cc0298bef0046138c8b681690b2e166424b8bfb14c233f40fc83df02f221043a2905f0f7a08443679209095a142c82640238026014c5f781db0052008a029c0390a5a028a01fcbef0026042c5fe85af00722d9c1ff85bd0cea2ebc0b484cf0d5e05ec0b08497263500ee5f7803916ce2ff41ff8beb175e05a40bd820d007500a60f48baf002e2fac0148a61010a0db405b4029802e07a45f58179033a00e40b4813d023a05ec0a786fd206d005e009803916ce2ff41ff86cb0b7a080c2ca916f09f6034c267802714c205ec0b49181092a0f7c6c2812501f6062459a4009802616142be858f079e162c01384e3002e002482a821b008a324c6ff913700521bcc1a5805b1ae100a600983c3218a163c1e7858b0b0a009c27186c9079a1b1c3628029081e4adc1a783a3064e0e6c951806d007d00a618e8b410645005e2be800920aa086c073801700d207dc0098585079e163c2c580270736138c047848708ae08241134017802615f400490550436011407381bf0b1e0f3c2c58585004e138c03881e9018a0f3436180ef002e0694176918118be00a41af8d83120e3644000871f0d4e35d2014c60322ae00a200bc58503d201141cd8017055e00a48ab90bb078a074a014c5850d8a04742c5854b02e200a469c40178d861b141cd8287023604741628045018a0f341e785850afa162c17682c12302317c8ab860b0a9642fc2fe90b102aa057430e8016807f073c1134009807e004c2c283cf0b1e162c01380b503b6)) (q (ReplayFast.packedGroup 6 0x4e00e804c801b19dc3e240078006014a002c005002a000c00280ed017e0e7c0038043017201ac2a68012800f038c002c003001a0e8c01b8005057601bc0018d35000e0102006c00300b6001600184e90009002e02e8003801a005c0018fd11fce002c25e8fc68007000c0108034802f0084001800b010200d4011800b00560bdc00c8003002e00c40138121016602a4014813f021a0094016801f1dea05fc7c182cb00ce0b1418c81d31f2a018c7ad401f801612f400f402d801a00c4014802501c202a4015810d027e02cc01182f70032000c00b802702423bf40bf8f8d2672019c1bd808e8053002c00f803300c900960058023003e04fc01784bd1f7a00f477e400b80320094006800b044200a2012c02b0032002c012803b0005008e0158019004600c4006800b02423e9c750809d005a109c8ed92371f463eac1908145027e3bc2016c00b0062008c75080a9001a000c245861302de00b401ac64b00761a12016c00b006a3eba015c031005a02cc0154035803e002c25e8fa4805f3bd47e3803d1f6500b6006800b02b200b403a804e805700ac00b802114fe2c2c2f48ad8805b005c006800b02b20c440ad402b8056008c0018031001a002c0ad8ea1033206dc6ad8e9e805700c4054800d01c20064001800b007646dc39d91110c26014404540198062000c0158019001a02a4013805f024a025487f81f101de026c5f5402b801a04a2011c02b0046002c006807f02b6056406380030062009c027807b00ea317c077818b03e60e92015c07f0006002c006815b0062013c03d880d23b6184c08d402380fe000c00cc00d01c2002c0ac815b04c200c4249812d18bd000e0068023005a3aa4001805700b23d7c00c8f988007003401680030056008c7548fdd005e3edc0e680170062009c09080391f0e185c08d81d3005a3d7c00680030056008c7548fdd005e3edc0e686170236009c01f81e8805b008c006804f005a008c041803503c2000c0158f63005e3d640b9800b001a056c0ac80c7002e00c403a811f1ec20bdc2ff829b008e476c8e58f550c3602942f94047808a009c006800b00be025409280f701824b4c56b403580160034011815b010600b40b9804502b2031c00b80271d3600d403a811f007e017c04a812501ee03041bd8ad6807f005c01f403580460202016c0350046020c005800d02b60564130841f005a078c015809102d100d6011800d01060064005815b02b2098420f802d03c63a7c0138017000218ac00180c7013e0bdc09085f11d5617fc31c88010efe0ccc16781d31d3a0254969402d80160034011815902b6005c00c82610056000c018802702423a5c79c802f051e016479e802d039a3cdc30b811b03a500ae005800d0046056c0ac8fcf1d4e020c0f081e31eba098479f4023804e00c4015848501de008c00b81d30449008e0188485004500ae01a816900563f942548fb880570034018848b006a05a4015809d0166000c0238fdd1f763c849408f9d0c664692023c03109523c5c0dd90a31f2500d6018800d005602740598003003e3f3c78d80471f6a3f4494090a31f2d00ae0b4800d004200c409f80b300160154242801f005612f401a811d0d52012201acfeb095a3bf2015cfc9095a3bd2001c00b1f5200c4013800d006a05640ad8ea1018e20340f4802b03c6000c79d403580163eb40068fa7006202cc04e80931f4a011c01a8fa28127002c7d6800d1f4e12fc78a813f015e3bc2048cead09523a8a047c3bd21c10206006804e804700340708022803f02040068031009e02cc0478f8501c2008c006800b00023f3c2b4801e811f00c4006804f016603c424580510c2e024c00680e10a4e143a045c12d0879020e01381e8810300347e1403d82660512008c011007a04c2009cbef002607a2034c3df17f5019e0628747199e21b202dc0ed017d011e05d84850086009c05e402b9eae07847d44027801a019c03d839d07461d1c018800b02b2013c13f80d902022034023802b07422fec02d8d771a2a009a02dc3a107462ba2023c03100160034033804702b2013c03a80e102be04b200ac015010100261dd8008800b01ec002804e80570034030802b06e6472a029c08301f901360fe80f3014100fe0418bc503622ae201cc295005b00b4425875d012100de00684e8806300c401b91cf001a014c0188037239e3f140068fdb03b23f3a01bc031006e029c0068094806300dc00681ab007200c40274039811e4b7201bc00d01ea0464018c00d0016033c02f80da801b00dc00681490062010c21c8021210900c600680310072052406e80690016054c01b805b03d2437c17780d9007e022c0a5403fa49a0ac201bc0370062003201cc149000d00c603481490415004e102812a801b00e4009803100b607a40a490df00d2002c0268043002e0034083881305aa00fa006c043001a004402d81e90292437c0878657007d005e0778016809b002c0a4803921be01a4891804985de204c083400d8292437c07780690016003489182ef10262cd201cc013006e00c60348149012d004e00981492182178c0248031006e10d41d88439020a010c01c40378292038a018c149002643042f18031086a038a018c149218201240828031043e0ec405584388063023c0388149028e08bc1e08d25002210e429240138016013400981471205) (q (ReplayFast.packedGroup 4 0x740f4800900c2033c01b848702e6120c00a802101b203bc00080070d1e112c22480e70a964d8428180b10ce6007c1cd806d0032045c0258045076e1864065808d019202b432a80ff0019001e0058bef000e035c74d8f5f1ece3d6410c80870112088a007c005001203bc2a6822480130054004800b000601ac00e800f00c2226c85d80128013002c00181ad003a07a400a802101b20024008867303a6006c20f8273217637fc065401b802e032405686bd0b6607ec6fd81690a8e1d6400d401f8006002c33981cb069e0712008c00b0012007400a817d02c602c403b816301de087c0e981050e02126c1cd886315d1002603c800902fa058c05840098016005c03c8061019e00dc2418015003a009c00480230022457400f80a08023002c00b8003003a080403080e70a8621cc0084023801600748ba4015804a0364077800b17f605a46228417166a042c5b3400581de008c00a816b00160364077800517f600a40b4841716cd00a62d980eb01f605a400584ef1ac5009e00180b6802b03bc5308025002a0262012c0ef004700845fe40158016036407780690802005200fc00303a100460308824801f003c0084009801235f200ec3a100e5006603e80d5008a069a00bc0ef002e01c45544017810a2ff402f8bef1a622eba00ac6b702d1) (ReplayFast.packedGroup 0 0xa003c00b80030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31710 : (runProg 6 (evenMask 217) (s31710,get4 s31710 0) p31710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h32 h39 h46 h56 h80 h91 h92 h102 h103 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s31710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R Z7537 u123 123),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z5002 u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z6476,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z146,Z4196,Z146,Z146⟩,⟨Z985,Z5207,Z985,Z985⟩,⟨Z1838,(R Z6008 u116 116),Z1838,Z1838⟩,⟨Z2828,(R Z6680 u122 122),Z2828,Z2828⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4680 u56 56) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1160,(R (R Z5404 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u109 Z2121 109),(R Z6158 u122 122),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3324,Z6974,Z3324,Z3324⟩⟩,⟨⟨Z486,Z4820,Z486,Z486⟩,⟨Z1376,(R (R Z5587 u32 32) u91 91),Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3550,(R (R Z7399 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R Z7660 u108 108),(R u65 Z30 65)⟩,⟨(R Z745 u16 16),Z5040,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,(R (R (R Z5813 u56 56) u102 102) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z6554,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z176,(R (R Z4299 u56 56) u120 120),Z176,Z176⟩,⟨Z1018,(R Z5257 u91 91),Z1018,Z1018⟩,⟨(R u109 Z1917 109),Z6048,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2967 u60 60),(R (R Z6781 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z353,(R Z4739 u91 91),Z353,Z353⟩,⟨Z1197,Z5442,Z1197,Z1197⟩,⟨Z2180,Z6200,Z2180,Z2180⟩,⟨Z3361,(R (R Z7077 u16 16) u80 80),Z3361,Z3361⟩⟩,⟨⟨Z506,(R (R Z4850 u32 32) u102 102),Z506,Z506⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5643 u56 56) u120 120),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R Z2381 u102 102),Z6356,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3633,(R (R (R Z7421 u16 16) u80 80) u123 123),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R (R Z7776 u108 108) u116 116),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5084 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1770 39),Z5902,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6592 u122 122),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z193,Z4384,Z193,Z193⟩,⟨(R u93 Z1083 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1987 39),Z6084,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6812 u116 116),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z382,Z4768,Z382,Z382⟩,⟨Z1235,Z5472,Z1235,Z1235⟩,⟨Z2215,Z6244,Z2215,Z2215⟩,⟨Z3437,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z539,(R (R Z4894 u56 56) u120 120),Z539,Z539⟩,⟨(R u93 Z1491 93),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R Z6396 u123 123),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3682,(R (R (R Z7451 u16 16) u80 80) u123 123),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4035 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z932,(R (R (R Z5144 u32 32) u56 56) u120 120),Z932,Z932⟩,⟨Z1822,(R (R Z5972 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2754,(R Z6638 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z270,(R Z4556 u102 102),Z270,Z270⟩,⟨Z1132,(R Z5358 u91 91),Z1132,Z1132⟩,⟨(R Z2056 u56 56),Z6122,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3263 u123 123),(R Z6864 u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z429,Z4793,Z429,Z429⟩,⟨Z1316,(R (R Z5533 u32 32) u102 102),Z1316,Z1316⟩,⟨Z2255,(R Z6284 u122 122),Z2255,Z2255⟩,⟨Z3493,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z574,(R Z4955 u32 32),Z574,Z574⟩,⟨(R Z1526 u32 32),(R (R Z5720 u32 32) u102 102),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3739,(R (R (R (R Z7471 u16 16) u80 80) u108 108) u122 122),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3808,(R (R Z7554 u116 116) u122 122),(R u1 Z11 1)⟩,⟨Z671,(R (R (R Z5008 u32 32) u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1594 93),Z5773,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R Z6486 u123 123),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z158,(R (R Z4239 u56 56) u120 120),Z158,Z158⟩,⟨Z990,(R Z5213 u102 102),Z990,Z990⟩,⟨Z1857,Z6016,Z1857,Z1857⟩,⟨(R (R Z2836 u103 103) u120 120),Z6713,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z329,(R (R Z4695 u56 56) u120 120),Z329,Z329⟩,⟨Z1172,(R (R Z5413 u56 56) u120 120),Z1172,Z1172⟩,⟨Z2138,Z6170,Z2138,Z2138⟩,⟨Z3328,(R (R Z7053 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z492,(R Z4826 u91 91),Z492,Z492⟩,⟨(R Z1381 u28 28),(R (R Z5599 u32 32) u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2322 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3574,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3857,(R (R Z7671 u108 108) u123 123),(R u1 Z36 1)⟩,⟨Z750,Z5046,Z750,Z750⟩,⟨Z1736,(R (R Z5848 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R Z6562 u123 123),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,Z4316,Z180,Z180⟩,⟨(R u92 Z1026 92),(R (R (R Z5264 u32 32) u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1936,Z6056,Z1936,Z1936⟩,⟨(R Z2972 u60 60),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z359,(R (R Z4747 u56 56) u120 120),Z359,Z359⟩,⟨Z1201,(R (R (R Z5450 u56 56) u91 91) u120 120),Z1201,Z1201⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6210 u116 116),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3382,(R Z7130 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z510,(R Z4858 u32 32),Z510,Z510⟩,⟨(R u29 Z1472 29),(R (R (R Z5654 u32 32) u91 91) u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z6368,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3641,(R (R (R Z7427 u16 16) u80 80) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,Z7787,(R u65 Z68 65)⟩,⟨Z894,Z5100,Z894,Z894⟩,⟨Z1799,Z5935,Z1799,Z1799⟩,⟨Z2705,(R Z6604 u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4407 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1102,(R Z5318 u102 102),Z1102,Z1102⟩,⟨(R u39 Z1998 39),(R Z6092 u122 122),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6823 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z389,(R Z4773 u32 32),Z389,Z389⟩,⟨(R Z1249 u120 120),(R (R Z5490 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2237 u108 108),Z6256,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3455,(R (R (R Z7199 u16 16) u80 80) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z547,(R Z4910 u32 32),Z547,Z547⟩,⟨(R u93 Z1495 93),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6412,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3697,(R (R Z7456 u16 16) u80 80),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4108 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,Z5172,Z941,Z941⟩,⟨Z1826,Z5980,Z1826,Z1826⟩,⟨Z2769,(R (R Z6646 u108 108) u123 123),Z2769,Z2769⟩⟩,⟨⟨Z284,(R Z4595 u102 102),Z284,Z284⟩,⟨Z1140,(R (R (R Z5369 u32 32) u56 56) u120 120),Z1140,Z1140⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6134,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6889,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4801 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1328 u28 28),(R Z5540 u32 32),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2266 u60 60),(R (R Z6296 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3500,(R (R (R Z7305 u16 16) u80 80) u123 123),Z3500,Z3500⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4964,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u93 Z1532 93),(R Z5732 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R Z6444 u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3759,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R Z7595 u123 123),(R u65 Z21 65)⟩,⟨(R Z696 u46 46),Z5020,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5785 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6538,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z164,Z4256,Z164,Z164⟩,⟨Z996,Z5234,Z996,Z996⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6024 u123 123),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u49 Z2895 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,(R (R Z4719 u56 56) u120 120),Z340,Z340⟩,⟨Z1181,(R Z5422 u102 102),Z1181,Z1181⟩,⟨Z2146,Z6180,Z2146,Z2146⟩,⟨Z3337,(R (R Z7068 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z498,(R (R Z4834 u56 56) u120 120),Z498,Z498⟩,⟨(R Z1385 u28 28),(R Z5607 u32 32),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2326 109),(R (R (R Z6340 u16 16) u80 80) u122 122),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3591,(R (R Z7411 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R Z7742 u116 116),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),Z5056,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1754,(R (R Z5858 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R Z6574 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z185,(R Z4334 u102 102),Z185,Z185⟩,⟨(R Z1038 u116 116),Z5276,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1945 u46 46),Z6068,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z3020 u60 60),(R (R (R Z6790 u16 16) u80 80) u122 122),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z366,Z4752,Z366,Z366⟩,⟨Z1213,(R Z5457 u32 32),Z1213,Z1213⟩,⟨Z2197,(R Z6222 u122 122),Z2197,Z2197⟩,⟨Z3399,(R (R Z7156 u108 108) u123 123),Z3399,Z3399⟩⟩,⟨⟨Z518,(R (R Z4864 u56 56) u120 120),Z518,Z518⟩,⟨(R u29 Z1483 29),(R (R Z5661 u32 32) u91 91),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R Z6380 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3649,(R (R (R Z7432 u16 16) u80 80) u123 123),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z87,Z3990,Z7808,Z87⟩,⟨Z920,Z5120,Z920,Z920⟩,⟨(R Z1813 u103 103),Z5954,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2719 113),Z6612,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,(R (R (R Z4498 u56 56) u91 91) u120 120),Z247,Z247⟩,⟨Z1111,(R Z5329 u32 32),Z1111,Z1111⟩,⟨(R u39 Z2031 39),Z6106,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u128 Z3198 128),Z6843,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z398,(R (R Z4780 u56 56) u120 120),Z398,Z398⟩,⟨Z1254,(R (R Z5504 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z2241 u123 123),(R Z6266 u108 108),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3462,(R Z7265 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z560,Z4919,Z560,Z560⟩,⟨(R u93 Z1499 93),(R Z5707 u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u128 Z2469 128),Z6420,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3719,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z959,Z5182,Z959,Z959⟩,⟨Z1830,Z5992,Z1830,Z1830⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6658 u116 116),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1145,(R (R Z5378 u56 56) u120 120),Z1145,Z1145⟩,⟨Z2083,(R Z6142 u108 108),Z2083,Z2083⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z6934 u16 16) u80 80),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z459,Z4806,Z459,Z459⟩,⟨(R u92 Z1335 92),(R Z5552 u102 102),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2303 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3506,Z7322,Z3506,Z3506⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4975 u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1536 93),(R Z5741 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),Z6460,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3763,(R (R (R Z7484 u16 16) u80 80) u123 123),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R Z7645 u108 108),(R u65 Z26 65)⟩,⟨(R Z720 u80 80),(R Z5027 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5801 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z6546 u116 116),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z172,Z4275,Z172,Z172⟩,⟨Z1005,(R (R Z5243 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u45 Z1879 45),Z6038,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2942 u122 122) u123 123),Z6751,(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨(R Z349 u103 103),Z4733,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1191,(R Z5434 u102 102),Z1191,Z1191⟩,⟨Z2156,Z6188,Z2156,Z2156⟩,⟨Z3353,(R (R Z7073 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z502,(R (R Z4840 u91 91) u102 102),Z502,Z502⟩,⟨(R u92 Z1453 92),Z5632,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2359 109),(R (R (R Z6344 u16 16) u80 80) u123 123),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3602,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R (R Z7752 u108 108) u123 123),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5069 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1761 u102 102),(R (R Z5871 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6582,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z189,(R (R Z4355 u56 56) u120 120),Z189,Z189⟩,⟨(R u93 Z1070 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1950 u46 46),(R Z6076 u108 108),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3105,Z6801,Z3105,Z3105⟩⟩,⟨⟨(R Z377 u16 16),Z4758,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1228,(R Z5463 u32 32),Z1228,Z1228⟩,⟨Z2205,(R (R Z6236 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3417,(R (R Z7189 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z525,(R (R Z4885 u56 56) u120 120),Z525,Z525⟩,⟨(R u93 Z1487 93),(R (R Z5673 u91 91) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z6388,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3675,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3999,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R Z5137 u91 91),Z927,Z927⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨Z2742,(R Z6624 u123 123),Z2742,Z2742⟩⟩,⟨⟨Z263,(R (R (R Z4539 u32 32) u56 56) u120 120),Z263,Z263⟩,⟨Z1119,(R (R Z5336 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u39 Z2039 39),Z6114,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3234 u64 64),Z6851,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4788 u32 32),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1286 93),(R (R Z5521 u32 32) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,Z6276,Z2247,Z2247⟩,⟨Z3467,(R (R Z7297 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z564 u91 91),Z4936,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1507 29),(R (R (R Z5713 u32 32) u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),(R Z6428 u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3729,(R (R (R Z7466 u16 16) u80 80) u123 123),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4165,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z972,Z5192,Z972,Z972⟩,⟨Z1834,Z6000,Z1834,Z1834⟩,⟨(R u39 Z2801 39),(R (R Z6668 u116 116) u123 123),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z299 u102 102),Z4649,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1149,(R (R (R Z5386 u56 56) u102 102) u120 120),Z1149,Z1149⟩,⟨Z2107,Z6150,Z2107,Z2107⟩,⟨Z3318,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z472,(R Z4815 u32 32),Z472,Z472⟩,⟨(R u92 Z1345 92),(R (R Z5573 u56 56) u120 120),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2314 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3540,(R Z7355 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4992 u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R Z5746 u32 32),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z6468 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3773,Z7496,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3797,(R (R Z7546 u108 108) u116 116),(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5003 u32 32) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5768,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6478,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z147,(R Z4211 u32 32),Z147,Z147⟩,⟨(R Z986 u91 91),Z5208,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1845,Z6010,Z1845,Z1845⟩,⟨Z2831,(R Z6692 u122 122),Z2831,Z2831⟩⟩,⟨⟨(R u39 Z320 39),Z4689,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1161,(R (R Z5408 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u109 Z2122 109),(R Z6160 u122 122),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3325,(R Z6994 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z488,(R (R Z4822 u56 56) u120 120),Z488,Z488⟩,⟨Z1377,(R Z5591 u91 91),Z1377,Z1377⟩,⟨(R u109 Z2319 109),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3551,(R (R Z7402 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3850,Z7662,(R u65 Z32 65)⟩,⟨(R Z746 u16 16),Z5041,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1723,(R Z5816 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z6556,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z177,(R (R Z4300 u56 56) u120 120),Z177,Z177⟩,⟨(R u92 Z1020 92),(R (R Z5259 u32 32) u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6050,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2968 u60 60),(R (R Z6783 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z354,(R Z4740 u32 32),Z354,Z354⟩,⟨Z1198,(R (R Z5443 u32 32) u91 91),Z1198,Z1198⟩,⟨(R (R Z2183 u108 108) u122 122),Z6202,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3366,(R (R Z7078 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨Z507,(R Z4852 u32 32),Z507,Z507⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z5648 u56 56) u120 120),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨Z3635,(R (R Z7424 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R Z7777 u108 108),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5091 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1782 39),Z5906,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2681,(R Z6594 u123 123),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),(R Z4386 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z5313,Z1091,Z1091⟩,⟨(R u39 Z1989 39),Z6086,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6813,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z383,Z4769,Z383,Z383⟩,⟨Z1239,(R Z5474 u102 102),Z1239,Z1239⟩,⟨Z2230,Z6246,Z2230,Z2230⟩,⟨Z3451,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z542,(R (R Z4899 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1492 93),(R Z5692 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),Z6402,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3684,(R (R Z7453 u16 16) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4036 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z933,(R Z5146 u32 32),Z933,Z933⟩,⟨Z1823,Z5974,Z1823,Z1823⟩,⟨(R Z2755 u56 56),(R Z6640 u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z275,(R (R Z4574 u56 56) u120 120),Z275,Z275⟩,⟨Z1133,(R (R (R Z5359 u56 56) u91 91) u120 120),Z1133,Z1133⟩,⟨Z2074,Z6124,Z2074,Z2074⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6869 u116 116),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4795 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R Z5535 u32 32),Z1317,Z1317⟩,⟨Z2257,(R Z6286 u123 123),Z2257,Z2257⟩,⟨Z3495,(R (R Z7302 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z580,Z4959,Z580,Z580⟩,⟨(R u93 Z1528 93),(R (R (R (R Z5721 u32 32) u56 56) u102 102) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6438 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3741,(R (R (R (R Z7472 u16 16) u80 80) u108 108) u123 123),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R Z7571 u108 108),(R u1 Z18 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z5011 u32 32),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1595 93),Z5774,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z6488 u123 123),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z161,(R (R Z4240 u56 56) u120 120),Z161,Z161⟩,⟨Z992,(R (R Z5218 u56 56) u120 120),Z992,Z992⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6018 u122 122),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6716 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z331,(R (R Z4696 u56 56) u120 120),Z331,Z331⟩,⟨Z1175,(R (R Z5414 u56 56) u120 120),Z1175,Z1175⟩,⟨Z2139,(R (R Z6174 u16 16) u80 80),Z2139,Z2139⟩,⟨Z3331,Z7059,Z3331,Z3331⟩⟩,⟨⟨Z495,(R Z4827 u32 32),Z495,Z495⟩,⟨(R Z1382 u28 28),(R Z5601 u32 32),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2323 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3575,(R (R Z7406 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7678,(R u1 Z37 1)⟩,⟨Z767,(R (R Z5047 u56 56) u120 120),Z767,Z767⟩,⟨Z1737,(R (R Z5849 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2590 49),(R Z6564 u123 123),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z182,(R Z4325 u32 32),Z182,Z182⟩,⟨Z1027,(R Z5266 u32 32),Z1027,Z1027⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨Z3011,(R (R (R Z6787 u16 16) u80 80) u116 116),Z3011,Z3011⟩⟩,⟨⟨Z360,Z4749,Z360,Z360⟩,⟨Z1202,(R Z5452 u91 91),Z1202,Z1202⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6212 u116 116),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3392,(R Z7138 u108 108),Z3392,Z3392⟩⟩,⟨⟨Z511,(R Z4859 u102 102),Z511,Z511⟩,⟨(R u29 Z1473 29),(R (R Z5656 u32 32) u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R Z6374 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3642,(R (R (R Z7428 u16 16) u80 80) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3958 u56 56) u120 120),(R (R Z7797 u108 108) u116 116),(R u65 Z69 65)⟩,⟨Z906,Z5101,Z906,Z906⟩,⟨Z1800,Z5938,Z1800,Z1800⟩,⟨(R u113 Z2708 113),(R Z6606 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4408 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1106,Z5321,Z1106,Z1106⟩,⟨(R u39 Z1999 39),(R Z6094 u123 123),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3158,Z6840,Z3158,Z3158⟩⟩,⟨⟨Z391,Z4774,Z391,Z391⟩,⟨(R Z1251 u120 120),Z5493,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6258,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3456,(R (R (R Z7200 u16 16) u80 80) u123 123),Z3456,Z3456⟩⟩,⟨⟨Z551,Z4914,Z551,Z551⟩,⟨(R u93 Z1496 93),(R Z5701 u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6414,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3708,(R (R Z7457 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4119,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z953,(R (R Z5174 u56 56) u120 120),Z953,Z953⟩,⟨Z1827,Z5982,Z1827,Z1827⟩,⟨Z2778,(R (R Z6648 u108 108) u123 123),Z2778,Z2778⟩⟩,⟨⟨Z285,(R Z4596 u102 102),Z285,Z285⟩,⟨Z1142,(R Z5373 u102 102),Z1142,Z1142⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6136,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6893,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4802 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1329 u28 28),(R Z5541 u32 32),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2267 u60 60),(R (R Z6298 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3501,Z7311,Z3501,Z3501⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4965,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u93 Z1533 93),(R (R (R Z5734 u32 32) u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z6454,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3760,(R (R Z7479 u16 16) u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R (R Z7612 u108 108) u116 116),(R u65 Z23 65)⟩,⟨Z714,(R Z5022 u102 102),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5788,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z6540,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z165,Z4258,Z165,Z165⟩,⟨Z999,(R Z5236 u32 32),Z999,Z999⟩,⟨(R (R Z1870 u108 108) u116 116),Z6030,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u49 Z2901 49),Z6736,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z343,(R (R Z4720 u56 56) u120 120),Z343,Z343⟩,⟨Z1184,(R (R Z5427 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2150,Z6182,Z2150,Z2150⟩,⟨Z3339,(R (R Z7069 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z499,Z4836,Z499,Z499⟩,⟨(R u92 Z1450 92),Z5612,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2328 109),(R (R (R Z6341 u16 16) u80 80) u123 123),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3594,(R (R Z7413 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R (R Z7748 u108 108) u116 116),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),Z5058,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1758,(R (R Z5859 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u113 Z2617 113),(R Z6576 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z186,(R Z4336 u102 102),Z186,Z186⟩,⟨Z1042,(R (R (R Z5281 u56 56) u102 102) u120 120),Z1042,Z1042⟩,⟨(R Z1946 u46 46),Z6070,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z3022 u60 60),(R (R (R Z6791 u16 16) u80 80) u123 123),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z369,Z4753,Z369,Z369⟩,⟨(R Z1224 u56 56),(R Z5458 u32 32),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2198,(R Z6224 u122 122),Z2198,Z2198⟩,⟨Z3401,Z7163,Z3401,Z3401⟩⟩,⟨⟨Z519,(R Z4869 u102 102),Z519,Z519⟩,⟨(R u93 Z1484 93),(R (R Z5662 u32 32) u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6382,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3671,(R (R Z7444 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,Z3991,(R (R Z7818 u108 108) u116 116),Z88⟩,⟨Z921,(R (R Z5127 u32 32) u91 91),Z921,Z921⟩,⟨(R Z1814 u103 103),Z5956,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2720 113),Z6614,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z256,(R Z4515 u32 32),Z256,Z256⟩,⟨Z1113,Z5330,Z1113,Z1113⟩,⟨(R u39 Z2032 39),Z6108,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3209 u122 122),Z6848,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z400 u80 80),Z4782,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1255 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2243,(R Z6268 u108 108),Z2243,Z2243⟩,⟨Z3463,(R Z7274 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R Z561 u91 91),Z4920,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1500,(R (R Z5708 u32 32) u102 102),Z1500,Z1500⟩,⟨(R u128 Z2475 128),(R Z6422 u108 108),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3722,(R (R Z7463 u16 16) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,(R (R Z5183 u56 56) u120 120),Z960,Z960⟩,⟨Z1831,Z5994,Z1831,Z1831⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6660 u116 116),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4616 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1146,Z5380,Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R Z6144 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z6936 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z460,(R (R Z4809 u56 56) u120 120),Z460,Z460⟩,⟨(R u92 Z1336 92),(R Z5553 u102 102),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2306 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3527,Z7334,Z3527,Z3527⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4987 u56 56) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1552,(R Z5742 u32 32),Z1552,Z1552⟩,⟨(R u113 Z2514 113),Z6462,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3764,(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,Z7652,(R u65 Z27 65)⟩,⟨(R Z721 u80 80),(R Z5028 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z6548 u116 116),Z2575,Z2575⟩⟩,⟨⟨Z173,(R Z4278 u102 102),Z173,Z173⟩,⟨Z1008,Z5245,Z1008,Z1008⟩,⟨(R u45 Z1880 45),(R (R Z6042 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2952,(R (R Z6764 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z350 u103 103),Z4735,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1193,Z5436,Z1193,Z1193⟩,⟨(R Z2158 u46 46),Z6194,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3355,(R (R Z7074 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z503,(R Z4842 u91 91),Z503,Z503⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5636,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 Z2361 109),Z6350,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3613,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R Z7754 u116 116),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5073,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1762,Z5874,Z1762,Z1762⟩,⟨(R Z2651 u56 56),Z6584,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z190,(R (R Z4356 u56 56) u120 120),Z190,Z190⟩,⟨(R u93 Z1076 93),Z5302,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1978 39),(R Z6078 u116 116),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6803 u122 122),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z378 u16 16),Z4761,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1229,(R Z5464 u102 102),Z1229,Z1229⟩,⟨Z2209,Z6238,Z2209,Z2209⟩,⟨Z3427,(R (R Z7190 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z528,Z4887,Z528,Z528⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5676 u56 56) u91 91) u102 102) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z6390 u122 122),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3677,(R (R Z7448 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z928,(R (R Z5139 u32 32) u102 102),Z928,Z928⟩,⟨Z1819,Z5964,Z1819,Z1819⟩,⟨Z2744,(R (R Z6630 u108 108) u116 116),Z2744,Z2744⟩⟩,⟨⟨Z265,(R (R (R Z4540 u32 32) u56 56) u120 120),Z265,Z265⟩,⟨Z1122,Z5342,Z1122,Z1122⟩,⟨Z2041,Z6116,Z2041,Z2041⟩,⟨(R Z3235 u64 64),(R Z6856 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z405 u80 80),Z4789,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1287 93),(R (R (R Z5528 u56 56) u91 91) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2249,Z6278,Z2249,Z2249⟩,⟨Z3488,(R (R Z7298 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z565,Z4942,Z565,Z565⟩,⟨(R u29 Z1508 29),(R Z5716 u32 32),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),Z6430,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3733,(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4175 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z981,Z5193,Z981,Z981⟩,⟨Z1835,(R Z6002 u108 108),Z1835,Z1835⟩,⟨Z2802,Z6674,Z2802,Z2802⟩⟩,⟨⟨Z300,(R (R Z4659 u56 56) u120 120),Z300,Z300⟩,⟨Z1154,Z5398,Z1154,Z1154⟩,⟨(R u109 Z2110 109),Z6152,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3319,(R (R Z6941 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z475,Z4816,Z475,Z475⟩,⟨(R u92 Z1347 92),(R (R Z5577 u56 56) u120 120),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2315 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3545,(R Z7364 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4993 u91 91) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R (R (R Z5748 u32 32) u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R Z6470 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3774,(R Z7498 u122 122),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R (R Z7550 u108 108) u123 123),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z5005 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5769,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z6480,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z148,(R Z4220 u102 102),Z148,Z148⟩,⟨(R Z988 u91 91),Z5209,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1848,Z6012,Z1848,Z1848⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6694 u123 123),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z321,Z4691,Z321,Z321⟩,⟨Z1165,Z5410,Z1165,Z1165⟩,⟨Z2133,(R Z6162 u123 123),Z2133,Z2133⟩,⟨Z3326,(R Z7009 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z489,Z4824,Z489,Z489⟩,⟨Z1378,(R (R (R Z5594 u56 56) u91 91) u120 120),Z1378,Z1378⟩,⟨(R u109 Z2320 109),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3566,(R (R Z7403 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7663,(R u65 Z34 65)⟩,⟨(R Z747 u16 16),(R (R Z5043 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1733,(R (R Z5839 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2587 49),(R Z6558 u122 122),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z178,Z4314,Z178,Z178⟩,⟨Z1021,(R Z5261 u32 32),Z1021,Z1021⟩,⟨Z1931,Z6052,Z1931,Z1931⟩,⟨(R Z2969 u60 60),(R (R Z6784 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z356,Z4741,Z356,Z356⟩,⟨Z1199,(R Z5444 u91 91),Z1199,Z1199⟩,⟨(R Z2184 u108 108),(R Z6206 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3368,(R (R (R Z7080 u16 16) u80 80) u123 123),Z3368,Z3368⟩⟩,⟨⟨Z508,(R (R (R Z4855 u32 32) u56 56) u120 120),Z508,Z508⟩,⟨(R u92 (R Z1460 u91 91) 92),(R (R Z5649 u56 56) u120 120),(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨(R u45 Z2383 45),Z6364,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3637,(R (R Z7425 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R Z7782 u116 116),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5093 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1783 39),Z5907,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2682 49),(R Z6596 u123 123),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z218,(R Z4388 u102 102),Z218,Z218⟩,⟨Z1095,(R Z5316 u32 32),Z1095,Z1095⟩,⟨(R u39 Z1994 39),Z6088,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6815 u122 122),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z385,Z4770,Z385,Z385⟩,⟨Z1241,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1241,Z1241⟩,⟨Z2233,Z6248,Z2233,Z2233⟩,⟨Z3452,(R (R Z7197 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z543,(R (R Z4900 u56 56) u120 120),Z543,Z543⟩,⟨(R u93 Z1493 93),(R (R (R Z5694 u56 56) u91 91) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z6404,Z2435,Z2435⟩,⟨Z3688,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4087 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z934,(R Z5147 u32 32),Z934,Z934⟩,⟨Z1824,Z5976,Z1824,Z1824⟩,⟨(R Z2756 u56 56),(R (R Z6642 u108 108) u122 122),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z276,(R (R Z4576 u56 56) u120 120),Z276,Z276⟩,⟨Z1134,(R Z5363 u32 32),Z1134,Z1134⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6130,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u128 Z3293 128),(R (R Z6871 u116 116) u122 122),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4799,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1325,(R Z5536 u32 32),Z1325,Z1325⟩,⟨Z2260,(R Z6288 u123 123),Z2260,Z2260⟩,⟨Z3496,(R (R Z7303 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4960,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u93 Z1529 93),(R (R Z5723 u32 32) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R Z6440 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3756,(R (R (R Z7474 u16 16) u80 80) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z7572 u116 116),(R u65 Z19 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z5014,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1604 u91 91),(R (R Z5775 u56 56) u120 120),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2530 49),Z6534,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z162,Z4251,Z162,Z162⟩,⟨Z993,(R Z5224 u32 32),Z993,Z993⟩,⟨(R Z1866 u108 108),(R Z6020 u122 122),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6719,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z332,(R (R Z4715 u56 56) u120 120),Z332,Z332⟩,⟨Z1179,(R Z5420 u32 32),Z1179,Z1179⟩,⟨Z2144,(R (R Z6176 u16 16) u80 80),Z2144,Z2144⟩,⟨Z3333,(R Z7061 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z496,(R Z4829 u102 102),Z496,Z496⟩,⟨(R Z1383 u28 28),(R Z5602 u32 32),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2324 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3578,(R (R Z7407 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7734 u108 108),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),(R (R Z5052 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1752,Z5852,Z1752,Z1752⟩,⟨(R u49 Z2591 49),Z6570,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z183,Z4330,Z183,Z183⟩,⟨(R u92 Z1029 92),(R Z5267 u32 32),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1940,Z6064,Z1940,Z1940⟩,⟨Z3012,(R (R Z6788 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z363,Z4750,Z363,Z363⟩,⟨Z1204,(R Z5453 u91 91),Z1204,Z1204⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,⟨Z3393,(R Z7143 u123 123),Z3393,Z3393⟩⟩,⟨⟨Z512,Z4861,Z512,Z512⟩,⟨(R u29 Z1475 29),(R (R Z5657 u32 32) u91 91),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6376 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3644,(R (R Z7429 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R Z7799 u108 108),(R u65 Z70 65)⟩,⟨Z907,(R Z5104 u32 32),Z907,Z907⟩,⟨Z1811,Z5939,Z1811,Z1811⟩,⟨(R u113 Z2713 113),(R Z6608 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4416,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1107,Z5322,Z1107,Z1107⟩,⟨(R u39 Z2001 39),(R Z6096 u123 123),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6841 u108 108),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z392,(R Z4775 u102 102),Z392,Z392⟩,⟨(R Z1252 u120 120),(R (R Z5495 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R Z2239 u108 108) u123 123),Z6260,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3458,(R Z7220 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z556,Z4915,Z556,Z556⟩,⟨(R u93 Z1497 93),(R (R (R Z5703 u56 56) u91 91) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6416,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3710,(R (R (R Z7459 u16 16) u80 80) u123 123),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z957,Z5177,Z957,Z957⟩,⟨Z1828,Z5984,Z1828,Z1828⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6654 u116 116),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z287,(R Z4600 u102 102),Z287,Z287⟩,⟨Z1143,Z5375,Z1143,Z1143⟩,⟨(R (R Z2081 u103 103) u120 120),Z6138,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u128 Z3300 128),(R (R Z6902 u16 16) u80 80),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4803,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1330 u28 28),(R Z5542 u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2268 u60 60),(R (R Z6300 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3503,(R Z7313 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z593,(R Z4968 u32 32),Z593,Z593⟩,⟨(R u93 Z1534 93),(R Z5737 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),Z6456,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3761,(R (R (R Z7481 u16 16) u80 80) u123 123),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7618 u116 116),(R u65 Z24 65)⟩,⟨(R Z718 u80 80),(R Z5023 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5796 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6542 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z166,(R Z4265 u91 91),Z166,Z166⟩,⟨Z1001,(R Z5238 u102 102),Z1001,Z1001⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨Z2916,Z6740,Z2916,Z2916⟩⟩,⟨⟨Z347,Z4731,Z347,Z347⟩,⟨Z1186,(R Z5431 u91 91),Z1186,Z1186⟩,⟨Z2151,Z6184,Z2151,Z2151⟩,⟨Z3351,(R (R Z7070 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z500,Z4837,Z500,Z500⟩,⟨(R u92 Z1451 92),(R Z5618 u102 102),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2356 109),(R (R (R Z6342 u16 16) u80 80) u123 123),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3595,(R (R Z7414 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7749 u108 108),(R u1 Z42 1)⟩,⟨Z776,(R Z5062 u32 32),Z776,Z776⟩,⟨(R Z1759 u102 102),(R (R Z5864 u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2626 u116 116) u123 123),(R Z6578 u116 116),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z187,Z4345,Z187,Z187⟩,⟨(R u29 Z1044 29),Z5292,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1948 u46 46),Z6072,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z3023 u60 60),Z6794,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z372,Z4755,Z372,Z372⟩,⟨(R (R Z1225 u32 32) u56 56),(R (R (R Z5460 u32 32) u56 56) u120 120),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2199,(R Z6226 u123 123),Z2199,Z2199⟩,⟨Z3403,(R (R Z7173 u16 16) u80 80),Z3403,Z3403⟩⟩,⟨⟨Z522,(R (R (R Z4872 u56 56) u102 102) u120 120),Z522,Z522⟩,⟨(R u93 Z1485 93),(R Z5667 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6384,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3672,(R (R Z7445 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3992,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z923,(R Z5131 u91 91),Z923,Z923⟩,⟨Z1815,Z5958,Z1815,Z1815⟩,⟨Z2731,Z6616,Z2731,Z2731⟩⟩,⟨⟨Z261,(R (R Z4519 u32 32) u102 102),Z261,Z261⟩,⟨Z1114,(R Z5331 u102 102),Z1114,Z1114⟩,⟨(R u39 Z2034 39),(R (R Z6110 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3211,(R Z6849 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z401 u80 80),Z4784,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1261 29),Z5508,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2244,(R Z6270 u116 116),Z2244,Z2244⟩,⟨Z3464,(R (R Z7294 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z562 u91 91),(R Z4926 u32 32),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1505 29),(R Z5710 u32 32),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6424 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3725,(R (R Z7464 u16 16) u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z962,(R (R Z5188 u56 56) u120 120),Z962,Z962⟩,⟨Z1832,Z5996,Z1832,Z1832⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z6664 u116 116) u122 122),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4619 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1147,Z5381,Z1147,Z1147⟩,⟨(R u45 Z2089 45),(R Z6146 u116 116),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R Z6937 u16 16) u80 80),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z465,Z4812,Z465,Z465⟩,⟨Z1341,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1341,Z1341⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z6312 u16 16) u80 80),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3531,(R Z7336 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4990,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1553,(R (R (R Z5743 u32 32) u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6464,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3765,Z7489,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R Z7653 u108 108),(R u65 Z28 65)⟩,⟨Z722,Z5036,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6550,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z174,(R Z4280 u102 102),Z174,Z174⟩,⟨Z1016,(R (R Z5247 u32 32) u91 91),Z1016,Z1016⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6044 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2956,(R (R Z6779 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R Z351 u103 103),Z4737,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1195,Z5437,Z1195,Z1195⟩,⟨(R Z2159 u46 46),Z6196,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3357,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z504,(R (R (R Z4845 u56 56) u91 91) u120 120),Z504,Z504⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5637,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2362 109),Z6352,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3620,(R (R Z7418 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R Z7769 u108 108),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5078,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1763 u102 102),Z5883,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2652 u60 60),Z6586,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z191,Z4364,Z191,Z191⟩,⟨(R u93 Z1077 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1983 39),(R Z6080 u116 116),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6806,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4764 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1230,Z5467,Z1230,Z1230⟩,⟨Z2210,Z6240,Z2210,Z2210⟩,⟨Z3432,(R (R Z7192 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z531,Z4888,Z531,Z531⟩,⟨(R u93 Z1489 93),(R (R Z5678 u91 91) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R Z6392 u122 122),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3679,(R (R Z7449 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4015 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z930,(R Z5141 u32 32),Z930,Z930⟩,⟨Z1820,Z5966,Z1820,Z1820⟩,⟨Z2751,(R (R Z6632 u108 108) u116 116),Z2751,Z2751⟩⟩,⟨⟨Z267,(R Z4547 u32 32),Z267,Z267⟩,⟨Z1125,Z5347,Z1125,Z1125⟩,⟨Z2045,Z6118,Z2045,Z2045⟩,⟨Z3237,(R Z6857 u116 116),Z3237,Z3237⟩⟩,⟨⟨Z406,(R Z4790 u102 102),Z406,Z406⟩,⟨(R Z1304 u91 91),(R Z5530 u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2251,Z6280,Z2251,Z2251⟩,⟨Z3489,(R (R Z7299 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z567,(R (R Z4948 u56 56) u120 120),Z567,Z567⟩,⟨(R u29 Z1509 29),(R (R Z5718 u32 32) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),Z6432,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3735,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4176 u56 56) u120 120),Z139,Z139⟩,⟨(R Z983 u91 91),Z5198,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1836,(R Z6004 u108 108),Z1836,Z1836⟩,⟨(R u39 Z2807 39),Z6676,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z308,(R (R Z4660 u56 56) u120 120),Z308,Z308⟩,⟨Z1155,(R (R Z5399 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u109 Z2115 109),Z6154,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3320,(R (R Z6942 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z478,(R Z4817 u102 102),Z478,Z478⟩,⟨(R Z1358 u122 122),(R (R Z5582 u56 56) u120 120),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2316 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3546,(R (R Z7386 u116 116) u123 123),Z3546,Z3546⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4998 u56 56) u91 91) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1567 29),(R (R (R Z5749 u32 32) u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z6472 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3793,(R Z7506 u116 116),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R Z7552 u116 116),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z5006 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R Z6484 u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z152,Z4229,Z152,Z152⟩,⟨Z989,Z5212,Z989,Z989⟩,⟨Z1851,Z6014,Z1851,Z1851⟩,⟨(R Z2835 u120 120),(R Z6696 u123 123),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z328,(R (R Z4694 u56 56) u120 120),Z328,Z328⟩,⟨Z1167,Z5411,Z1167,Z1167⟩,⟨Z2136,(R Z6164 u123 123),Z2136,Z2136⟩,⟨Z3327,Z7027,Z3327,Z3327⟩⟩,⟨⟨Z491,Z4825,Z491,Z491⟩,⟨Z1380,(R Z5597 u91 91),Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3572,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3855,(R (R Z7667 u108 108) u116 116),Z35⟩,⟨(R Z748 u16 16),Z5045,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1735,(R (R Z5843 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z6560 u122 122),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,Z4315,Z179,Z179⟩,⟨(R u92 Z1023 92),(R Z5262 u32 32),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1934,Z6054,Z1934,Z1934⟩,⟨(R Z2970 u60 60),(R (R Z6785 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z357,Z4744,Z357,Z357⟩,⟨Z1200,(R Z5447 u91 91),Z1200,Z1200⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6208 u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩,⟨⟨Z509,(R Z4857 u32 32),Z509,Z509⟩,⟨(R u29 Z1468 29),Z5652,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6366,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3639,(R (R Z7426 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R (R Z7785 u116 116) u123 123),(R u65 Z67 65)⟩,⟨Z883,(R (R Z5098 u56 56) u120 120),Z883,Z883⟩,⟨Z1789,Z5915,Z1789,Z1789⟩,⟨(R u49 Z2694 49),(R Z6602 u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4405 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,Z5317,Z1096,Z1096⟩,⟨(R u39 Z1996 39),(R Z6090 u122 122),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6821,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z386,Z4771,Z386,Z386⟩,⟨Z1244,(R Z5480 u102 102),Z1244,Z1244⟩,⟨(R (R Z2236 u108 108) u123 123),Z6254,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3454,(R (R Z7198 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z545,Z4903,Z545,Z545⟩,⟨(R u93 Z1494 93),(R Z5696 u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6410,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3691,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4107 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,(R (R (R Z5161 u56 56) u102 102) u120 120),Z936,Z936⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨(R Z2757 u56 56),(R (R Z6644 u108 108) u122 122),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z281,Z4587,Z281,Z281⟩,⟨Z1137,(R Z5367 u32 32),Z1137,Z1137⟩,⟨(R (R Z2078 u102 102) u103 103),Z6132,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u128 Z3294 128),(R (R Z6886 u16 16) u80 80),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4800,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,(R (R (R Z5538 u32 32) u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2263 u60 60),(R (R Z6294 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3498,(R (R (R Z7304 u16 16) u80 80) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4962 u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u93 Z1531 93),(R (R Z5724 u32 32) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6442 u123 123),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3758,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R Z7590 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z5016,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u128 (R u92 Z1650 92) 128),Z5782,(R u128 (R u92 Z1650 92) 128),(R u128 (R u92 Z1650 92) 128)⟩,⟨(R u49 Z2531 49),Z6536,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z163,Z4254,Z163,Z163⟩,⟨Z995,(R (R Z5231 u56 56) u120 120),Z995,Z995⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6022 u123 123),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2839 u103 103),Z6723,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z334,(R (R Z4716 u56 56) u120 120),Z334,Z334⟩,⟨Z1180,Z5421,Z1180,Z1180⟩,⟨Z2145,Z6178,Z2145,Z2145⟩,⟨Z3335,(R Z7066 u123 123),Z3335,Z3335⟩⟩,⟨⟨Z497,Z4831,Z497,Z497⟩,⟨(R Z1384 u28 28),(R (R (R Z5604 u32 32) u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2325 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3589,(R (R (R Z7409 u16 16) u80 80) u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7741 u108 108),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),(R (R Z5053 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1753,(R (R Z5853 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2613 113),Z6572,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z184,Z4332,Z184,Z184⟩,⟨(R u92 Z1032 92),Z5272,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1943,Z6066,Z1943,Z1943⟩,⟨Z3018,(R (R Z6789 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z365,Z4751,Z365,Z365⟩,⟨Z1207,(R (R Z5455 u32 32) u102 102),Z1207,Z1207⟩,⟨Z2191,Z6220,Z2191,Z2191⟩,⟨Z3395,(R Z7145 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z515,Z4862,Z515,Z515⟩,⟨(R u29 Z1476 29),(R (R (R (R Z5659 u32 32) u56 56) u91 91) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),(R Z6378 u116 116),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3647,(R (R Z7430 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R (R Z7800 u108 108) u122 122),(R u65 Z71 65)⟩,⟨Z908,(R (R Z5111 u56 56) u120 120),Z908,Z908⟩,⟨(R Z1812 u103 103),(R Z5946 u123 123),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2714 113),Z6610,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,(R (R Z4455 u56 56) u120 120),Z244,Z244⟩,⟨Z1108,(R (R Z5323 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2030,Z6102,Z2030,Z2030⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6842 u116 116),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z395,Z4777,Z395,Z395⟩,⟨(R Z1253 u120 120),(R (R Z5499 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2240 u108 108) u123 123),Z6262,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3460,(R Z7221 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4917 u56 56) u120 120),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1498 93),(R (R (R Z5704 u56 56) u91 91) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6418,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3716,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z958,(R (R Z5179 u56 56) u120 120),Z958,Z958⟩,⟨Z1829,Z5990,Z1829,Z1829⟩,⟨(R Z2782 u120 120),(R Z6656 u116 116),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z290,(R (R (R Z4607 u56 56) u102 102) u120 120),Z290,Z290⟩,⟨Z1144,Z5376,Z1144,Z1144⟩,⟨(R (R Z2082 u102 102) u120 120),Z6140,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z6932 u16 16) u80 80),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z455,(R Z4804 u102 102),Z455,Z455⟩,⟨(R Z1333 u28 28),(R (R Z5547 u56 56) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2302 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3505,(R Z7318 u123 123),Z3505,Z3505⟩⟩,⟨⟨(R u92 Z594 92),(R Z4970 u102 102),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1535 93),(R (R (R Z5739 u32 32) u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6458,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3762,(R (R (R Z7483 u16 16) u80 80) u122 122),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R (R Z7620 u116 116) u122 122),(R u65 Z25 65)⟩,⟨(R Z719 u80 80),(R (R (R Z5025 u56 56) u102 102) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6544 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z167,Z4274,Z167,Z167⟩,⟨Z1002,Z5241,Z1002,Z1002⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6034,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2939 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4732,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1190,(R Z5432 u32 32),Z1190,Z1190⟩,⟨Z2152,Z6186,Z2152,Z2152⟩,⟨Z3352,(R (R Z7072 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z501,(R (R Z4838 u32 32) u91 91),Z501,Z501⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 Z2358 109),(R (R (R Z6343 u16 16) u80 80) u123 123),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3596,(R (R Z7415 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R Z7750 u108 108),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5064 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1760 u102 102),(R (R Z5865 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6580 u116 116),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z188,(R (R Z4354 u56 56) u120 120),Z188,Z188⟩,⟨(R u29 Z1057 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1949 u46 46),(R Z6074 u108 108),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3024 u60 60),(R Z6799 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4757 u32 32),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5462 u32 32),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2204,(R (R Z6234 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3412,(R (R Z7188 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z524,(R Z4874 u102 102),Z524,Z524⟩,⟨(R u93 Z1486 93),(R (R (R Z5668 u56 56) u91 91) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6386,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3674,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3994,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,(R (R (R Z5134 u56 56) u91 91) u120 120),Z926,Z926⟩,⟨(R Z1817 u103 103),Z5960,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2734,(R Z6620 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z262,(R (R (R Z4538 u32 32) u56 56) u120 120),Z262,Z262⟩,⟨Z1117,Z5334,Z1117,Z1117⟩,⟨(R u39 Z2035 39),(R (R Z6112 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3232 u64 64),(R Z6850 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z402,Z4785,Z402,Z402⟩,⟨(R u29 Z1267 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2246,(R Z6272 u116 116),Z2246,Z2246⟩,⟨Z3465,(R (R Z7295 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4933 u56 56) u120 120),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1506 29),(R Z5712 u32 32),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R Z6426 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3726,(R (R (R Z7465 u16 16) u80 80) u122 122),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4156 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z968,(R (R Z5189 u56 56) u120 120),Z968,Z968⟩,⟨Z1833,Z5998,Z1833,Z1833⟩,⟨Z2787,(R (R Z6666 u116 116) u123 123),Z2787,Z2787⟩⟩,⟨⟨(R Z298 u102 102),(R Z4620 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1148,(R Z5385 u102 102),Z1148,Z1148⟩,⟨(R u45 Z2095 45),(R Z6148 u116 116),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3317,(R (R Z6938 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z471,(R Z4814 u91 91),Z471,Z471⟩,⟨(R u92 Z1344 92),(R (R Z5568 u56 56) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2313 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3533,(R Z7341 u123 123),Z3533,Z3533⟩⟩,⟨⟨Z618,(R (R Z4991 u32 32) u91 91),Z618,Z618⟩,⟨(R u29 Z1564 29),(R Z5745 u32 32),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z6466 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3767,(R Z7494 u108 108),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R Z7658 u123 123),(R u65 Z29 65)⟩,⟨Z741,(R (R Z5038 u56 56) u120 120),Z741,Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5812 u56 56) u102 102) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z6552,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z175,(R (R Z4298 u56 56) u120 120),Z175,Z175⟩,⟨(R u92 Z1017 92),(R (R (R Z5254 u56 56) u91 91) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6046,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2965,(R (R Z6780 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u103 103),Z4738,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1196,(R (R Z5439 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2171,Z6198,Z2171,Z2171⟩,⟨Z3359,(R (R (R Z7076 u16 16) u80 80) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z505,(R Z4847 u91 91),Z505,Z505⟩,⟨(R u124 (R u92 Z1457 92) 124),(R (R Z5639 u56 56) u120 120),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u109 Z2365 109),Z6354,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3632,(R (R Z7419 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R Z7770 u116 116),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5079 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5899,Z1765,Z1765⟩,⟨(R (R Z2653 u56 56) u60 60),Z6588,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z192,Z4382,Z192,Z192⟩,⟨(R u93 Z1082 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1984 39),Z6082,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6811 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z380,Z4767,Z380,Z380⟩,⟨Z1233,(R (R Z5469 u56 56) u120 120),Z1233,Z1233⟩,⟨Z2212,Z6242,Z2212,Z2212⟩,⟨Z3434,(R (R Z7194 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z536,(R (R Z4890 u56 56) u120 120),Z536,Z536⟩,⟨(R u93 Z1490 93),(R (R Z5679 u91 91) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z6394 u123 123),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3680,(R (R (R Z7450 u16 16) u80 80) u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4016 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z931,(R Z5142 u32 32),Z931,Z931⟩,⟨Z1821,(R (R Z5970 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2753,(R Z6636 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z268,(R Z4554 u102 102),Z268,Z268⟩,⟨Z1128,(R Z5353 u91 91),Z1128,Z1128⟩,⟨Z2048,Z6120,Z2048,Z2048⟩,⟨(R u128 Z3245 128),(R (R Z6863 u108 108) u116 116),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4792,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R Z5531 u91 91),Z1307,Z1307⟩,⟨Z2253,(R Z6282 u122 122),Z2253,Z2253⟩,⟨Z3491,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z569,(R Z4954 u91 91),Z569,Z569⟩,⟨(R u29 Z1510 29),(R (R Z5719 u32 32) u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2499 49),Z6434,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3738,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,Z4188,Z141,Z141⟩,⟨(R Z984 u91 91),(R (R Z5204 u56 56) u120 120),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1837,(R Z6006 u116 116),Z1837,Z1837⟩,⟨(R Z2809 u56 56),(R Z6678 u122 122),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4679 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1158,Z5403,Z1158,Z1158⟩,⟨(R u109 Z2116 109),Z6156,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3323,(R (R (R Z6944 u16 16) u80 80) u123 123),Z3323,Z3323⟩⟩,⟨⟨Z483,Z4819,Z483,Z483⟩,⟨Z1374,(R (R Z5583 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u109 Z2317 109),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3547,(R (R Z7398 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5000 u91 91),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5752 u32 32),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z6474,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3794,(R Z7532 u108 108),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31710 ok31710)
