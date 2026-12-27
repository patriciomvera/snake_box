import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s27675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 9298122869240100470812) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 1130493675953225742) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960348811304) (lf 8560036937906308562980) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 8265006130714777223212) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 1130533261996294212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913489) (lf 9445840952411284226104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 945853788350218387) (lf 116561319460904) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105565532897460) (lf 112162266251316) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564368585) (lf 8707610875103090622472) (lf 14564368585) (lf 14564368585)) (node (lf 1144050110474928310) (lf 9445840982098098176110) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127663780156267462668) (lf 774704900767809564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 117661435084876) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7969876222341210996748) (lf 1990885) (lf 1990885)) (lf 9482770506746634698944))) (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 130303739125901) (lf 819754091852234792) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1153059503249293332) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 7969885242734605287460) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 3309943) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 9298167914032467279916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 138004682096720) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248952553) (lf 9445705851019532632132) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147990677) (lf 11678277678) (lf 12147990677) (lf 12147990677)) (node (lf 2056363) (lf 8265060179407863906358) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 9445615746041636225032) (lf 1810525) (lf 1810525)) (lf 114852565098911132447113276)) (node (node (lf 794689) (lf 94568469331996) (lf 794689) (lf 794689)) (node (lf 117111478853765) (lf 123159664394326) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 9445795892225754628108) (lf 7047258181) (lf 7047258181)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 954873077803057192) (lf 11745452199) (lf 11745452199)) (node (lf 130306960629957) (lf 137999715794980) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 9445840941416167948324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730988573316399126) (lf 9371810776238875213870) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103366625961301253300994070) (lf 1130537662727225452) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 9003056051943247773766) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159251) (lf 12886237248) (lf 12282159251) (lf 12282159251)) (node (lf 12685058221) (lf 9371864829330008408128) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 9445705818034183798792) (lf 16980353237) (lf 16980353237)) (lf 115457101795695841518534718)) (node (node (lf 125905692565637) (lf 7084369465202851627036) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 1130481580922486792) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 1062927584633421838) (lf 16443547813) (lf 16443547813)) (lf 3522845))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 131954281660588) (lf 1135023662652096552) (lf 131954281660588) (lf 131954281660588)) (node (lf 130855441318030) (lf 1130537658029604902) (lf 130855441318030) (lf 130855441318030)) (node (lf 110621361578709332567834670) (lf 9445777892120896274470) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 122893) (lf 1080953531236483100) (lf 122893) (lf 122893)) (node (lf 9076653869361651925142) (lf 139649654702126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8707529810309797806088) (lf 1777753) (lf 1777753)) (node (lf 69826975260727) (lf 1108016358136594512) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14564139159) (lf 1135019269370642508) (lf 14564139159) (lf 14564139159)) (node (lf 17114341567) (lf 9298077857433082495048) (lf 17114341567) (lf 17114341567)) (node (lf 15101296856) (lf 7231862344203410636812) (lf 15101296856) (lf 15101296856)) (lf 70926889525313)) (node (node (lf 1035923583015338118) (lf 9298059818845317169180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 1130481581190922252) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 9076843000750429503508) (lf 15638257831) (lf 15638257831)) (lf 3391789)))) (node (node (node (node (lf 155655) (lf 3473723) (lf 155655) (lf 155655)) (node (lf 15772000427) (lf 9371954881531346681884) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 137998239399950) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582820) (lf 9445480653445977653284) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2751537157) (lf 3408241) (lf 2751537157) (lf 2751537157)) (node (lf 101716973740197) (lf 7527172396562072010796) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 1153059506470518852) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084153425) (lf 8707755023276515573828) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10182836931262867980292) (lf 139648916504616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516139) (lf 123157382692916) (lf 516139) (lf 516139)) (node (lf 761931) (lf 828737103596027912) (lf 761931) (lf 761931)) (lf 1040507)) (node (node (lf 120956816359564) (lf 918820090991149084) (lf 120956816359564) (lf 120956816359564)) (node (lf 1728707) (lf 9371954907919625748556) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 8707754992490189996044) (lf 1990887) (lf 1990887)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 12684992653) (lf 1008905279020367912) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162629) (lf 137998776270870) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 1044925280483409956) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 139649520484396) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 1130531064315183192) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986896947) (lf 9445777908613570691140) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295670933) (lf 954862087988478004) (lf 14295670933) (lf 14295670933)) (node (lf 4362575901) (lf 117659958689846) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 8707754990291166740488) (lf 6510321693) (lf 6510321693)) (lf 9445872513900345131228)) (node (node (lf 352291) (lf 7379481341585722294300) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 139652339056726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 6125057700878335901710) (lf 7315693605) (lf 7315693605)) (lf 3195157))) (node (node (node (lf 13221568645) (lf 3211609) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 13422362664) (lf 16040452263) (lf 16040452263)) (node (lf 990904631520952460) (lf 1130534359360454692) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590605) (lf 8560118003799113007142) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 107212853018652) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 8855355985369596788782) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1130538762373087342) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706483601589) (lf 9076897071433748742214) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1761431) (lf 918844288233209928) (lf 1761431) (lf 1761431)) (node (lf 16980091053) (lf 117660629778496) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9445777875628221857800) (lf 16980353181) (lf 16980353181)) (lf 9445881521099734106302)) (node (node (lf 1026915284114751620) (lf 100066027552796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466154191170060422) (lf 1130494775062216712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 9445840929321540042766) (lf 7986815079) (lf 7986815079)) (lf 3195173))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 1144037459110920232) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 1130512370469748792) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 882806687403638840) (lf 16175194343) (lf 16175194343))) (node (node (lf 663567) (lf 1144003926019784732) (lf 663567) (lf 663567)) (node (lf 1515577) (lf 8264961099116549947444) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 7231862342004387381256) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386390070) (lf 8707908156658962727000) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14564139145) (lf 15033720928) (lf 14564139145) (lf 14564139145)) (node (lf 17114325167) (lf 8265105225299742343240) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 7231871351402665394188) (lf 843877) (lf 843877)) (lf 141304359002337)) (node (node (lf 22542605918217) (lf 8855355975473992138780) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 1130494775330652172) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 7305793441184017317910) (lf 16577781959) (lf 16577781959)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 138548935098396) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 1130493676355878932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131957033566408) (lf 8560118002699601379364) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 13490004101) (lf 3195253) (lf 13490004101) (lf 13490004101)) (node (lf 101716973625493) (lf 8265060173910305767468) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 1130533262130511942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363565) (lf 1062957271447371844) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981059645553156100) (lf 918841537910636588) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1548467) (lf 139650057355316) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 9002839845076273135624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056427)) (node (node (lf 12819030159) (lf 1134992876326158364) (lf 12819030159) (lf 12819030159)) (node (lf 97926681115943860034904130) (lf 117661971955796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 1098955282677628940) (lf 1925315) (lf 1925315)) (lf 3449251))) (node (node (node (lf 872488965) (lf 3490121) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 900819985864507432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59929625468997) (lf 1153059503383511062) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630956) (lf 1107975676206120996) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5167620109) (lf 3441021) (lf 5167620109) (lf 5167620109)) (node (lf 34638307581975) (lf 7084369475098456277038) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 1153059507812696152) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 1044943972181082182) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283269) (lf 864791194952532022) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 131953610063926) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 972852292208951304) (lf 8389369933) (lf 8389369933)) (lf 9335178535360133824700)) (node (node (lf 1400995) (lf 8855220867485170778140) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 139653010145376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 738668409583337486) (lf 15906709733) (lf 15906709733)) (lf 3211543))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 963882476215304232) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 1130504672680280102) (lf 16040681671) (lf 16040681671)) (node (lf 8855504637150434525356) (lf 882796791798988838) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 9371900848231422787630) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 6124949611188743929864) (lf 135804116164807) (lf 135804116164807)) (node (lf 134705544077493) (lf 1098997064119550032) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429642899) (lf 13422362659) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 9371954901322555981888) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 9445795890026731372552) (lf 8523604055) (lf 8523604055)) (lf 2105473)) (node (node (lf 30239724199943) (lf 7527136358968959959068) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259987013) (lf 137997836746760) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 8560036929110215540756) (lf 7449927751) (lf 7449927751)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3260777) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 1144052852273938472) (lf 12282388627) (lf 12282388627)) (node (lf 7584096337) (lf 1130533261190987832) (lf 7584096337) (lf 7584096337)) (node (lf 17114718443) (lf 1062950674377605176) (lf 17114718443) (lf 17114718443))) (node (node (lf 663561) (lf 98966985670696) (lf 663561) (lf 663561)) (node (lf 35737953542185) (lf 7896071253637961613364) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509781) (lf 8707601867903835865096) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805995245751) (lf 9003074085033454960744) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 972878684649324680) (lf 16107462768) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11806492703664705601592) (lf 9298239987019668127816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 9076545758776975998988) (lf 942183) (lf 942183)) (lf 141304358772929)) (node (node (lf 57727112241161) (lf 7896161312436369653788) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 137998105182220) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 8560181045397803286550) (lf 1908841) (lf 1908841)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856010252) (lf 900814488306286632) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 137998642053140) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 882795692287361060) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3162487) (lf 2885804043) (lf 2885804043)) (node (lf 134702322458773) (lf 8265105209906579554348) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237829) (lf 1153059506604736582) (lf 121510599237829) (lf 121510599237829)) (node (lf 17248952559) (lf 8560262135479863541828) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516339626131) (lf 878301994572759086) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 7896107283534492270646) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 7969876220142187741192) (lf 1728715) (lf 1728715)) (lf 114852675792889672658419804)) (node (node (lf 1556622) (lf 7527046286976412385308) (lf 1556622) (lf 1556622)) (node (lf 97926681115943859833552900) (lf 138552693194836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 9076770938758344933388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 12214255656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114897932) (lf 1130511269615927332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 8707908128071660404772) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479093899) (lf 3359103) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855654) (lf 7822284274044454305838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 1130538761970434152) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 1153030364848586822) (lf 2007157) (lf 2007157))) (node (node (lf 1252047976952643590) (lf 954870336271843392) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12953559221) (lf 7822338327135587500096) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1107960283043332104) (lf 15101305037) (lf 15101305037)) (lf 69826975227967)) (node (node (lf 88255274378863047984037892) (lf 7822230220953321111580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 137997836312584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 8781388847497343172622) (lf 16443613413) (lf 16443613413)) (lf 3391773))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 16174817455) (lf 1135019264605519912) (lf 16174817455) (lf 16174817455)) (node (lf 15973564614) (lf 1130522264866586662) (lf 15973564614) (lf 15973564614)) (node (lf 1957999) (lf 1107976775717748774) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 918823944650850332) (lf 11745222791) (lf 11745222791)) (node (lf 135802505322647) (lf 9298167915131978907694) (lf 135802505322647) (lf 135802505322647)) (node (lf 972895731106496662) (lf 9002641686692668473352) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1103514964915290292) (lf 1108013059601662032) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416376981) (lf 954875284275494988) (lf 12416376981) (lf 12416376981)) (node (lf 8523341879) (lf 139650862661696) (lf 8523341879) (lf 8523341879)) (node (lf 8657838169) (lf 6051171644292049518604) (lf 8657838169) (lf 8657838169)) (lf 70927023743073)) (node (node (lf 88859811120685952352403462) (lf 9371810766343270563868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1130534357481406472) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1098959680724140052) (lf 6912794663) (lf 6912794663)) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 98967589650476) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 1130512371275055172) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 9445777902016500924472) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 109964249595944) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 8265042163909842763828) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272279) (lf 7231871349203642138632) (lf 15101272279) (lf 15101272279)) (node (lf 1144050111280365782) (lf 9445804952201567518828) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1286173) (lf 17046986878) (lf 1286173) (lf 1286173)) (node (lf 17248559293) (lf 8855392030659290234956) (lf 17248559293) (lf 17248559293)) (node (lf 942115) (lf 9002839847275296391180) (lf 942115) (lf 942115)) (lf 141303419248833)) (node (node (lf 57728185999369) (lf 9298113862040845713436) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502125765) (lf 1130537656284774412) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040712) (lf 6789149506826970382372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506487))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 7181033515) (lf 9371909845535072895004) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147913) (lf 1130494775464869902) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960214593576) (lf 8707610890496253411364) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7305658333200028598407) (lf 3309935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 8855301941074556616748) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 1130534361507938372) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 891820483728162884) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1220629) (lf 1335336) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 116560312827956) (lf 516157) (lf 516157)) (node (lf 15101272265) (lf 9002758780282980319240) (lf 15101272265) (lf 15101272265)) (node (lf 9372058511608756486326) (lf 9445840985396633059444) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 103914386137229) (lf 783712100156768284) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 8855446073854818779212) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 8560172032700990390284) (lf 1876163) (lf 1876163)) (lf 1157564758318907584))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 12684992677) (lf 900818886352863272) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710789) (lf 1130504671606538262) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 8560181053094384680996) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476787339) (lf 3342711) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 9371954890327439704108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 138005084799056) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837160) (lf 8707908145663846449220) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295474325) (lf 819754099167117364) (lf 14295474325) (lf 14295474325)) (node (lf 1126004373065187498) (lf 112162400469046) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 891787498379329544) (lf 6510321749) (lf 6510321749)) (lf 141304224719085)) (node (node (lf 158336117375004) (lf 9371720694350722990108) (lf 158336117375004) (lf 158336117375004)) (node (lf 125907571875973) (lf 131955757547606) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 9445840928222028414988) (lf 7047258149) (lf 7047258149)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 11745452175) (lf 963880277192015912) (lf 11745452175) (lf 11745452175)) (node (lf 121509793800333) (lf 1130522264732368932) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 7231952430489609371686) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 109962840309806) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1130538762238869612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101521842143284) (lf 9076843028238220197958) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14429642899) (lf 12885450816) (lf 14429642899) (lf 14429642899)) (node (lf 12685058205) (lf 8265096213702441074752) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 8707908112678497615880) (lf 14832803997) (lf 14832803997)) (lf 141304358953199)) (node (node (lf 125906229436549) (lf 7527091322972686172188) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503909063) (lf 1130485978969063432) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 1107963581578215438) (lf 15369543845) (lf 15369543845)) (lf 3211553))) (node (node (node (lf 1543626759) (lf 3195235) (lf 1543626759) (lf 1543626759)) (node (lf 16107700398) (lf 14362001448) (lf 16107700398) (lf 16107700398)) (node (lf 62127843418185) (lf 1130538757541249062) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995246) (lf 9076861025044543668262) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5435940877) (lf 10940022812) (lf 5435940877) (lf 5435940877)) (node (lf 9076626847213796245654) (lf 7084369478396991160372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 9002677715489687502856) (lf 53332287348821) (lf 53332287348821)) (node (lf 65428660084791) (lf 1108019656671526992) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12416360585) (lf 1144026466477916236) (lf 12416360585) (lf 12416360585)) (node (lf 1564855) (lf 9371864833728054919240) (lf 1564855) (lf 1564855)) (node (lf 140752589652184) (lf 738667310071709708) (lf 140752589652184) (lf 140752589652184)) (lf 70926889394241)) (node (node (lf 1035927981061849222) (lf 7822338307344378200092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 1130484879725854732) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 9076861015148939018260) (lf 16577847527) (lf 16577847527)) (lf 3440941)))) (node (node (node (node (lf 548871) (lf 3506491) (lf 548871) (lf 548871)) (node (lf 15772016811) (lf 131951865233436) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 1130531059349127182) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 7231952429390097743908) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 4899282953) (lf 3457393) (lf 4899282953) (lf 4899282953)) (node (lf 101716973740181) (lf 109962706092076) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 138001997496390) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132323242064) (lf 9076689904751377694788) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10182981046450943836164) (lf 139651063988264) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 417835) (lf 9371954894725486215220) (lf 417835) (lf 417835)) (node (lf 761883) (lf 7969822176946659196936) (lf 761883) (lf 761883)) (lf 2072827)) (node (node (lf 120958896808084) (lf 1008892084880736284) (lf 120958896808084) (lf 120958896808084)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 972854491232206860) (lf 1892547) (lf 1892547)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 12080021544) (lf 15906349229) (lf 15906349229)) (node (lf 44535388872717) (lf 1130522263792844822) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1062939679261327396) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3020005387) (lf 3375485) (lf 3020005387) (lf 3020005387)) (node (lf 65424767508519) (lf 7896017207143898185774) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 1130533263338471512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 9076861041537218084932) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 1008905283517022260) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140541) (lf 123157516910646) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 9002902895471056437256) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345131196)) (node (node (lf 417827) (lf 7527055294175667142684) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 131956428636256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 6789140487533087719438) (lf 7852564549) (lf 7852564549)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3277145) (lf 10000375941) (lf 10000375941)) (node (lf 12819226767) (lf 1135017065582231592) (lf 12819226767) (lf 12819226767)) (node (lf 1062962225558880396) (lf 1130537657895387172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 8707691956389057855526) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453707914) (lf 774708756574732316) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669479) (lf 8265096203806836424750) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1153059509289091182) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461525) (lf 1044953867785797712) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642887) (lf 954873085252239432) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 9371909865326282195008) (lf 16980091037) (lf 16980091037)) (node (lf 9298167940976408625308) (lf 8781713103371979554824) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153061709118619838)) (node (node (lf 1026919682161262724) (lf 9297978754052024352796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646665) (lf 1130504670667014152) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 6125057704176870785044) (lf 7047274567) (lf 7047274567)) (lf 3260709))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 16107044904) (lf 12282405043) (lf 12282405043)) (node (lf 7583965261) (lf 138001057972280) (lf 7583965261) (lf 7583965261)) (node (lf 17114734831) (lf 8560172056890246201400) (lf 17114734831) (lf 17114734831))) (node (node (lf 106505) (lf 94568939094056) (lf 106505) (lf 106505)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549287205854937160) (lf 738665111048454152) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13798700558169410289718) (lf 9003056061838852423768) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101165137297544) (lf 15033983072) (lf 101165137297544) (lf 101165137297544)) (node (lf 2089151) (lf 117661166649416) (lf 2089151) (lf 2089151)) (node (lf 876645) (lf 747674509326467084) (lf 876645) (lf 876645)) (lf 141304359002305)) (node (node (lf 57727112241189) (lf 112160655638556) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1130504670935449612) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 882787995705966614) (lf 16577781927) (lf 16577781927)) (lf 3408175)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 11068316684945203691532) (lf 139648446742556) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296258696) (lf 1130504671472320532) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 8707691955289546227748) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960357789828) (lf 3228021) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 1130534361642156102) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194349) (lf 1098986069003206724) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312403) (lf 11544059948) (lf 10537312403) (lf 10537312403)) (node (lf 1548459) (lf 7379562420672666271798) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 9076626821371245559816) (lf 1810643) (lf 1810643)) (lf 2072701)) (node (node (lf 12751913102) (lf 1144000075715117084) (lf 12751913102) (lf 12751913102)) (node (lf 97926090784102505085681668) (lf 123159530176596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 1107962482066587660) (lf 1925283) (lf 1925283)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 918834384642424872) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 747687700647411739) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 1153011673150914596) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167751181) (lf 3473789) (lf 5167751181) (lf 5167751181)) (node (lf 65425170161703) (lf 7822239238048180518958) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 1130533264412213352) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1062958370958999622) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957683957892) (lf 900819991971561526) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 138550679928886) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1044909887320621064) (lf 6241755165) (lf 6241755165)) (lf 2089087)) (node (node (lf 1466531) (lf 95667980976156) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 7969732108252646506510) (lf 16443580645) (lf 16443580645)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 1008918473160097832) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 1130511269750145062) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368015970476) (lf 8707745999584586399782) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1215997189164187654) (lf 864780749122306076) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135801968418967) (lf 117659421818926) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 6789032397843495747592) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 1153040260453302352) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429642887) (lf 13423108168) (lf 14429642887) (lf 14429642887)) (node (lf 4362592303) (lf 131954281152576) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 9076897037348888281096) (lf 1843297) (lf 1843297)) (lf 70927023841393)) (node (node (lf 88859811120685952419553314) (lf 7822284264148849655836) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 40136939708425) (lf 1130522262853320712) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 828743700665794580) (lf 7449927719) (lf 7449927719)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 7822203208151649861676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755400) (lf 1130534360702631992) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718439) (lf 1098979471933440056) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 100066497314856) (lf 1204243) (lf 1204243)) (node (lf 1405154423445291048) (lf 8265006135112823734324) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 119311441764553) (lf 9002749773083725561864) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310323415) (lf 9076861061328427384936) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118759605059720) (lf 16912769148) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953575609) (lf 138551887888456) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 7231952416195958210572) (lf 843843) (lf 843843)) (lf 141304224686305)) (node (node (lf 31338833158153) (lf 8265096193911231774748) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 1130531059214909452) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227529) (lf 1044917583902015510) (lf 62129454227529) (lf 62129454227529)) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 11611234469) (lf 918828887084204072) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 1130531059751780372) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 7969876235535350530084) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 3211639) (lf 5033287691) (lf 5033287691)) (node (lf 6936804533563976614036) (lf 117659287601196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771141) (lf 138003205521488) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 8707836088069808390212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117108525670547) (lf 864786796906020910) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 109963377180726) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 8560172030501967134728) (lf 2056403) (lf 2056403)) (lf 114852675792889672658419772)) (node (node (lf 12751913102) (lf 7822194192156302082076) (lf 12751913102) (lf 12751913102)) (node (lf 117111747322053) (lf 139652204838996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 8707908114877520871436) (lf 1876069) (lf 1876069)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 11142328842320922066958) (lf 1008911876090232872) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886871749) (lf 1130512369127571492) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 9445777891021384646692) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 8265006131814288850990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1153059508886437992) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415253) (lf 8560262136579375169606) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10256777044238822162438) (lf 963877535526600768) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 8265060184905422045248) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 1152996279988125704) (lf 16980386013) (lf 16980386013)) (lf 115457138711704186634747966)) (node (node (lf 88255274414891845003001860) (lf 8264952078723155656732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 16844980251) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 9002749776382260445198) (lf 15906676933) (lf 15906676933)) (lf 3440925))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 16174817453) (lf 1144026463994478632) (lf 16174817453) (lf 16174817453)) (node (lf 13557612686) (lf 1130531060959739942) (lf 13557612686) (lf 13557612686)) (node (lf 69826572574767) (lf 1153012772662542374) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171591) (lf 918841536836894748) (lf 1171591) (lf 1171591)) (node (lf 135801968320663) (lf 9371954891426951331886) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068054) (lf 9076428662987640897544) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9298262528114529304756) (lf 1153049056546455632) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14563860629) (lf 1080976073842098252) (lf 14563860629) (lf 14563860629)) (node (lf 8523341871) (lf 9372081002112122585152) (lf 8523341871) (lf 8523341871)) (node (lf 106390194929471084095537232) (lf 9002677717688710758412) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 70927023743041)) (node (node (lf 127005875364007) (lf 7527172387765978988572) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 1130537656016338952) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1107966880113098772) (lf 16040927463) (lf 16040927463)) (lf 3375401))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 8264961094718503436332) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 138001863278660) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 9076861034940148318264) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 112155286634531) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 109963242962996) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 747672310303211528) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280365750) (lf 9445831973799331790956) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1946329101) (lf 17046683715) (lf 1946329101) (lf 1946329101)) (node (lf 17248559289) (lf 116561923440716) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 9076626823570268815372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157564759124345056)) (node (node (lf 10920724715757726105608) (lf 9371900838335818137628) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595147973) (lf 1107962482066153484) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040680) (lf 7231871364596804927524) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178809))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 11745468587) (lf 123155772080156) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1130504671069667342) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 9002758795676143108132) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 93089501971846011145191444) (lf 9298023798844391161900) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 1130537660042870852) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 7969885260326791331908) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801187861) (lf 1597480) (lf 46732801187861) (lf 46732801187861)) (node (lf 499755) (lf 117659824472116) (lf 499755) (lf 499755)) (node (lf 1008925627905638600) (lf 9445480638052814864392) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2056315)) (node (node (lf 121506572181645) (lf 864776894657396764) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 123158993305676) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 8707745985290935238668) (lf 1876131) (lf 1876131)) (lf 1157563658807279808))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 11611185293) (lf 918833285130780712) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 1130511268676403222) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 9076689887159191650340) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 131952938975276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 138005219033168) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 9003056050843736145988) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 864790095440904244) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 8265096208204882935862) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 7969885227341442498568) (lf 6510321741) (lf 6510321741)) (lf 141304224719069)) (node (node (lf 303139) (lf 6715398554930970476572) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 9372026971011221946454) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 6051198666989325418510) (lf 7852630117) (lf 7852630117)) (lf 3260687))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 1008916274136809512) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 1130531060825522212) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 828753596270444582) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774704907278172292) (lf 3539327) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669491) (lf 7822338317239982850094) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 1153059509154873452) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576213) (lf 9445777909713082318918) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237127) (lf 13087801408) (lf 1237127) (lf 1237127)) (node (lf 16980091061) (lf 116561118134336) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 9003056017858387312648) (lf 16980353229) (lf 16980353229)) (lf 141304358887615)) (node (node (lf 810742502000967812) (lf 7822239228152575868956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430036103) (lf 1130493675550572552) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 8707908115977032499214) (lf 1892455) (lf 1892455)) (lf 3293473))) (node (node (node (lf 2617368583) (lf 3228003) (lf 2617368583) (lf 2617368583)) (node (lf 16107700396) (lf 15033172008) (lf 16107700396) (lf 16107700396)) (node (lf 5436448841) (lf 1153059504457252902) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735787) (lf 9076897053841562697766) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 122889) (lf 13087506460) (lf 122889) (lf 122889)) (node (lf 9076653869361651826838) (lf 7822239241346715402292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 6125057697579801018376) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975031351) (lf 1153055653616320592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14563844233) (lf 963886881576763476) (lf 14563844233) (lf 14563844233)) (node (lf 17114325175) (lf 7896161336625625464904) (lf 17114325175) (lf 17114325175)) (node (lf 17181712604) (lf 8707601870102859120652) (lf 17181712604) (lf 17181712604)) (lf 70926084087873)) (node (node (lf 8486322024707295297670) (lf 7896125283639350624284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1130493675819008012) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 9445831925420820168724) (lf 16040911047) (lf 16040911047)) (lf 3457325)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 8633859947400709554314) (lf 9298239962830412316700) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258756) (lf 1130533258372415502) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108541542600) (lf 828752496758816804) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916265447589) (lf 7822338316140471222316) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 1130522267014070342) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577380161132188991568) (lf 972885277557784644) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10182981059645553156114) (lf 900827139401121836) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 94905178124558540946620442) (lf 131953475846196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 8560117987306438590472) (lf 778315) (lf 778315)) (lf 2089211)) (node (node (lf 120958896808076) (lf 1080949679992406044) (lf 120958896808076) (lf 120958896808076)) (node (lf 46734412161093) (lf 138552156323916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1044912086343876620) (lf 1892515) (lf 1892515)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218125) (lf 1135006070465789992) (lf 15906218125) (lf 15906218125)) (node (lf 59929625501773) (lf 1130531059885998102) (lf 59929625501773) (lf 59929625501773)) (node (lf 68726792233005) (lf 1071946878650286116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217674763) (lf 3391869) (lf 42334217674763) (lf 42334217674763)) (node (lf 65424767508503) (lf 8264952088618760306734) (lf 65424767508503) (lf 65424767508503)) (node (lf 9002984002601856041108) (lf 1130537661385048152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 9076897070334237114436) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 12080930868) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 9298167919530025418806) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9076689871766028861448) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345000124)) (node (node (lf 1351843) (lf 7822203199355556839452) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 9298240000213807661152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 7231862345302922264590) (lf 7852564517) (lf 7852564517)) (lf 3293461))) (node (node (node (lf 11074117765) (lf 3293529) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 1144024264971190312) (lf 16040583343) (lf 16040583343)) (node (lf 1062970472097464460) (lf 1130538757407031332) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 9002839861568947552294) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7527046286980775231620) (lf 783715955829489692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 116559910174766) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1153059509691744372) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 1062968266563715152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429905047) (lf 963880282359513160) (lf 14429905047) (lf 14429905047)) (node (lf 9298023808193998979228) (lf 123158187999296) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338135) (lf 9003074032256896827400) (lf 6510338135) (lf 6510338135)) (lf 1153061709118554302)) (node (node (lf 8412526040113556504708) (lf 9371765730346996776988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1130511267736879112) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 738671708118220820) (lf 7047274535) (lf 7047274535)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 16912449576) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 1130522266074546232) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735727) (lf 9076689898154307928120) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435924489) (lf 107213926793256) (lf 5435924489) (lf 5435924489)) (node (lf 31339772813353) (lf 7527136372163099492404) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549291054346977352) (lf 7969732104954111623176) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140204310421719) (lf 9076861052532334362712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118757323341960) (lf 1135030262339436640) (lf 118757323341960) (lf 118757323341960)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 8560036924712169029644) (lf 942181) (lf 942181)) (lf 141304358904033)) (node (node (lf 31338833174537) (lf 9298077833243826683932) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333810761) (lf 1130511268005314572) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 8560172038198548529174) (lf 15503777959) (lf 15503777959)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059428) (lf 9372080982320913285148) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874296242312) (lf 1130511268542185492) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960491) (lf 9002839860469435924516) (lf 7449960491) (lf 7449960491))) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 1130537660177088582) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363561) (lf 1107993268392165444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925139) (lf 1135001675037114412) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 8265006136212335362102) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 7305793433487435923464) (lf 1810635) (lf 1810635)) (lf 70926889558125)) (node (node (lf 1228942) (lf 6715389547731715719196) (lf 1228942) (lf 1228942)) (node (lf 97926681079912863791333380) (lf 9371954912317672259668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1152998479011381260) (lf 1990851) (lf 1990851)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 963870381587218472) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 1130494776941264932) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091627) (lf 8560262117887677497380) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 8264961095818015064110) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 1130534363923857512) (lf 48934106587159) (lf 48934106587159)) (node (lf 16309182643) (lf 1098987168514834502) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 918839888039215168) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 139650191573046) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1062924286098538504) (lf 8389369885) (lf 8389369885)) (lf 70927023792239)) (node (node (lf 1351717) (lf 9297942725255005323292) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858498) (lf 139654083887216) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 8560027918612425900046) (lf 15638241477) (lf 15638241477)) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 12953444525) (lf 1080976068271767592) (lf 12953444525) (lf 12953444525)) (node (lf 16040681615) (lf 1130512369261789222) (lf 16040681615) (lf 16040681615)) (node (lf 9298226494919463764140) (lf 891803991053746214) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171595) (lf 878307490923020316) (lf 1171595) (lf 1171595)) (node (lf 105015642742935) (lf 9371909855430677545006) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 630578719991365640) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 1062977062656868432) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429905047) (lf 13422362691) (lf 14429905047) (lf 14429905047)) (node (lf 8523358271) (lf 9298239982621621616704) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 9445831918823750402056) (lf 6510338129) (lf 6510338129)) (lf 70927023841377)) (node (node (lf 88859811084653856798556166) (lf 105563585773596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 1130531058946473992) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 9076689878363098628116) (lf 7986798663) (lf 7986798663)) (lf 3260711))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 7896017206044386557996) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1130537659237564472) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 1107986671322398776) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 105564055535656) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937331240) (lf 105565196386356) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 14564384981) (lf 9445471630853560107016) (lf 14564384981) (lf 14564384981)) (node (lf 140204310323383) (lf 9076897090125446414440) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118759605043336) (lf 16912449603) (lf 118759605043336) (lf 118759605043336)) (node (lf 17248559295) (lf 139651399532616) (lf 17248559295) (lf 17248559295)) (node (lf 876611) (lf 828739302619283468) (lf 876611) (lf 876611)) (lf 141304224686273)) (node (node (lf 57728185999397) (lf 8855392004271011168284) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 1130533258238197772) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 57731139051561) (lf 1107967979624726550) (lf 57731139051561) (lf 57731139051561)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 1008900880973791272) (lf 11611234445) (lf 11611234445)) (node (lf 1925323) (lf 1130533258775068692) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 8707745998485074772004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3228023) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 8855446056262632734764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 138004279394384) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175177961) (lf 9002983993249698086980) (lf 16175177961) (lf 16175177961))) (node (node (lf 117110136283283) (lf 878307492130979886) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 9371846809433940754486) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 8707745983091911983112) (lf 2056395) (lf 2056395)) (lf 114852675792889672658288700)) (node (node (lf 532509) (lf 7895981168451274506268) (lf 532509) (lf 532509)) (node (lf 125907840344261) (lf 9372081013107238862932) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 9076842996352382992396) (lf 7315726437) (lf 7315726437)) (lf 3260681))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 12885426216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 90165322481691) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 9076861023945032040484) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293049477) (lf 3408255) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104703966975552176150) (lf 105564793733166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 1130534364192292972) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 8707836089169320017990) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047979033059334) (lf 1008911880586788928) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12953559197) (lf 112163071557696) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 8560262102494514708488) (lf 15101304989) (lf 15101304989)) (lf 115457138711704186634616894)) (node (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 138004682096667) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 9076536752677232869390) (lf 15906676901) (lf 15906676901)) (lf 3473693))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 12886327468) (lf 1080980466318344232) (lf 12886327468) (lf 12886327468)) (node (lf 15973564558) (lf 1130533259983028262) (lf 15973564558) (lf 15973564558)) (node (lf 69826438324271) (lf 8560262118987189125158) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433743) (lf 963859940924637212) (lf 1433743) (lf 1433743)) (node (lf 7010591510958326464662) (lf 131953073193006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270018969750) (lf 8707502788712033533960) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1135041811574325428) (lf 1108015258624950352) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416376969) (lf 13691543628) (lf 12416376969) (lf 12416376969)) (node (lf 12953575607) (lf 8855355999663247949896) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 6125057699778824273932) (lf 141302345474265) (lf 141302345474265)) (lf 70927023611969)) (node (node (lf 819750800901554310) (lf 7896107269240841109532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1130538755527983112) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 8560262109091584475156) (lf 16577798375) (lf 16577798375)) (lf 3506473))) (node (node (node (lf 11208417415) (lf 3162479) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 100067101294636) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 1130522266879852612) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 9076897063737167347768) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 112163272884264) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 7896125296833490157620) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493385) (lf 7969741112153366380552) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280234678) (lf 9445840980998586548332) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 4093878293) (lf 17047249022) (lf 4093878293) (lf 4093878293)) (node (lf 1153027620231151800) (lf 9298113888429124780108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 9445561705045130936332) (lf 1892581) (lf 1892581)) (lf 1157564759124345024)) (node (node (lf 10920940896786378424328) (lf 8855401011470265925660) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 110514274869385) (lf 1107962482402443276) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 747687703466000420) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211577))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (node (lf 11611234443) (lf 9298167905236374257692) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1130511268139532302) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 9076545771971115532324) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2751537159) (lf 3375473) (lf 2751537159) (lf 2751537159)) (node (lf 93091568025198314593337380) (lf 9371810775139363586092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1130538759554515012) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084186193) (lf 8560181070686570725444) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46732801122309) (lf 138551552344104) (lf 46732801122309) (lf 46732801122309)) (node (lf 516147) (lf 8855446060660679245876) (lf 516147) (lf 516147)) (node (lf 778333) (lf 7231952413996934955016) (lf 778333) (lf 778333)) (lf 1024123)) (node (node (lf 103364630315148) (lf 900805692213231644) (lf 103364630315148) (lf 103364630315148)) (node (lf 1663171) (lf 9298167931624653324364) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 891789697402585100) (lf 1925351) (lf 1925351)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 15906218149) (lf 963869282075574312) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710733) (lf 1130512368188047382) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 972867685371740196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 909820592747806859) (lf 3187075) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1499191) (lf 138550008840236) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 140754333728848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 9076843027138708570180) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408773) (lf 918833290969448500) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 116560447045686) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 8560181037701221892104) (lf 8389402717) (lf 8389402717)) (lf 139104664527069)) (node (node (lf 319523) (lf 7084333436405832597532) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 138552827412566) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 6051207674188580175886) (lf 7315693637) (lf 7315693637)) (lf 3178773))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 1080973869248479272) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097464516) (lf 1130533259848810532) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 7969822193439333613606) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918820095354028164) (lf 89620666974236) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802505339063) (lf 8265060175009817395246) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748167) (lf 1130537662861443182) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 9076861042636729712710) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1499287) (lf 1144019869408149568) (lf 1499287) (lf 1499287)) (node (lf 12684992669) (lf 8855401031261475225664) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 9076842994153359736840) (lf 14832738461) (lf 14832738461)) (lf 1153061709118619886)) (node (node (lf 1026919682631049378) (lf 8264961085922410414108) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503777927) (lf 747672307484549128) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 9076861011850404134926) (lf 7449944167) (lf 7449944167)) (lf 3178789))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 1135030259721961512) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 1130511270958104632) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 9445840942515679576102) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435940873) (lf 1134996726765027356) (lf 5435940873) (lf 5435940873)) (node (lf 9076653868811560468630) (lf 7896026217641687826484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 6789140484234552836104) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386390102) (lf 1153056753127964752) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14564139157) (lf 14228414548) (lf 14564139157) (lf 14564139157)) (node (lf 1564847) (lf 116561655005256) (lf 1564847) (lf 1564847)) (node (lf 17181712600) (lf 9076536751577721241612) (lf 17181712600) (lf 17181712600)) (lf 141304359002353)) (node (node (lf 31338833174565) (lf 8265060165114212745244) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745221) (lf 747674506507804684) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 738672807629848598) (lf 16040911015) (lf 16040911015)) (lf 3506477)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 9372026939125384740892) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 1130534357884059662) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957033582792) (lf 7969822192339821985828) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13490004103) (lf 3178869) (lf 13490004103) (lf 13490004103)) (node (lf 134702859493557) (lf 7896125292435443646508) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632852) (lf 1130531063107223622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1044942872669454404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981059645083369476) (lf 918828892922937388) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564861) (lf 138550545711156) (lf 1564861) (lf 1564861)) (node (lf 679963) (lf 8707691939896383438856) (lf 679963) (lf 679963)) (lf 2056435)) (node (node (lf 990895282651824268) (lf 10469310492) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 55531042086981) (lf 139651667968076) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 1062926485121794060) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3408201) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1144013269854748712) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130534358420930582) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 1098968476817162276) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3020136461) (lf 3416479) (lf 3020136461) (lf 3020136461)) (node (lf 30239992635415) (lf 98967723868206) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 1130538760896692312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 972886377069412422) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136348821) (lf 1135006073083625524) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 9371954895824997842998) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 9445624753240890982408) (lf 6241820701) (lf 6241820701)) (lf 9445872513899808129212)) (node (node (lf 1368227) (lf 8264925057125391384604) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 138553498501216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 7305649321597894688782) (lf 6778560549) (lf 6778560549)) (lf 3162391))) (node (node (node (lf 13221601413) (lf 3342681) (lf 13221601413) (lf 13221601413)) (node (lf 16040452239) (lf 954875276826345512) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097415308) (lf 1153059504323035172) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167084) (lf 9445561719338782097446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828892453707908) (lf 810737553593761820) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 100617327796375) (lf 9298113871936450363438) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 1153059509825962102) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664330421) (lf 1071975465952673872) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 963880284506996808) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 9298167925027583557696) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 9076861008551869251592) (lf 8523620447) (lf 8523620447)) (lf 1148555360443678910)) (node (node (lf 30239724216359) (lf 7379562406379015110684) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 1130512367248523272) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 747678907372978196) (lf 7986864231) (lf 7986864231)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 17046683688) (lf 16308936883) (lf 16308936883)) (node (lf 7583965257) (lf 1130531062167699512) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 1044936275599687736) (lf 16175194287) (lf 16175194287))) (node (node (lf 663565) (lf 95668450738216) (lf 663565) (lf 663565)) (node (lf 35737953558569) (lf 7822284277342989189172) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054346960968) (lf 8560027915313891016712) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310421687) (lf 8781713156148537688168) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118759605059732) (lf 1144037461594194016) (lf 118759605059732) (lf 118759605059732)) (node (lf 8657575993) (lf 131954818023496) (lf 8657575993) (lf 8657575993)) (node (lf 827427) (lf 8707610877302113878028) (lf 827427) (lf 827427)) (lf 141304358904001)) (node (node (lf 57728185999399) (lf 9371864809538799108124) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852041) (lf 1130512367516958732) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266164902) (lf 891795194960723990) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059404) (lf 810742494416699432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679563) (lf 1130512368053829652) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 9445561718239270469668) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 9371900847131911159852) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 1130538759688732742) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194345) (lf 1153029265336959044) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295408787) (lf 1144008874291871788) (lf 14295408787) (lf 14295408787)) (node (lf 1564851) (lf 105565330604086) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 882780299124572168) (lf 2056413) (lf 2056413)) (lf 68727329366077)) (node (node (lf 1556630) (lf 7379472334386467536924) (lf 1556630) (lf 1556630)) (node (lf 97926681115941660810297348) (lf 131955623329876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 8707836057283482812428) (lf 1990819) (lf 1990819)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 1008906378532012072) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1130504672546062372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 8781623046772594769956) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293049483) (lf 3539325) (lf 95118293049483) (lf 95118293049483)) (node (lf 93694038668630720082395158) (lf 100067235512366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232775720983) (lf 1130537662458789992) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056519836713138) (lf 1107994367903793222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1252030384766599174) (lf 954868685058244672) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8389107741) (lf 109964048269376) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 1098953083654373384) (lf 15101305045) (lf 15101305045)) (lf 69826975227999)) (node (node (lf 29140078370853) (lf 7084360458003596869660) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 139654889193596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 8707601871202370748430) (lf 15638241445) (lf 15638241445)) (lf 3375389))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174669997) (lf 13690830888) (lf 16174669997) (lf 16174669997)) (node (lf 16040648847) (lf 137999850012710) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007367613317292) (lf 1044926379995037734) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222795) (lf 900827138327379996) (lf 11745222795) (lf 11745222795)) (node (lf 135802505322663) (lf 123156980039726) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068102) (lf 8707493781512778776584) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135041812513849524) (lf 1099005860212703312) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10134659209) (lf 13423370312) (lf 10134659209) (lf 10134659209)) (node (lf 4228309039) (lf 138551351017536) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 9445840926023005159432) (lf 6510288977) (lf 6510288977)) (lf 70927023841345)) (node (node (lf 88859811120682653817520134) (lf 9298023790048298139676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 1130533257969762312) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 1044916484390387732) (lf 7986798631) (lf 7986798631)) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579237) (lf 8264952087519248678956) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1153059505665212472) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 8707908139066776682552) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 109962102112296) (lf 10134659219) (lf 10134659219)) (node (lf 1405158271937314856) (lf 9371810779537410097204) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 123709622509769) (lf 6789149491433807593480) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310192311) (lf 9076870070726705397868) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 16913031292) (lf 237595) (lf 237595)) (node (lf 12953559225) (lf 7896161338824648720460) (lf 12953559225) (lf 12953559225)) (node (lf 942147) (lf 8707691942095406694412) (lf 942147) (lf 942147)) (lf 141304224555201)) (node (node (lf 57727112224777) (lf 116558702215196) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 1130534357749841932) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 9076861016248450646038) (lf 62129453998121) (lf 62129453998121)) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 15906218155) (lf 1008901980485435432) (lf 15906218155) (lf 15906218155)) (node (lf 1663115) (lf 1130537656821645332) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 891802891542118436) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 123156845821996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 138004547862608) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248952557) (lf 9076770969544670511172) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537312389) (lf 918829992434565166) (lf 10537312389) (lf 10537312389)) (node (lf 2056371) (lf 7822338321638029361206) (lf 2056371) (lf 2056371)) (node (lf 137453719142602) (lf 9076680864566774104072) (lf 137453719142602) (lf 137453719142602)) (lf 114852675792889672121417788)) (node (node (lf 794653) (lf 8855211860285916020764) (lf 794653) (lf 794653)) (node (lf 112713432342661) (lf 8855446079352376918102) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 9076861010750892507148) (lf 7852597349) (lf 7852597349)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 918844280247222312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871693) (lf 90168208523300) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 9076897052742051069988) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112710479093893) (lf 3441023) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 9298023799943902789678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 1099008059235991579) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781667380) (lf 8707908146763358076998) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1237139) (lf 1080969474624847936) (lf 1237139) (lf 1237139)) (node (lf 16980123837) (lf 9298077853035035983936) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 8707836055084459556872) (lf 14832804045) (lf 14832804045)) (lf 115457138711704186097745982)) (node (node (lf 125906229502117) (lf 9371756723147742019612) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 1130480481410842632) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 9445471634152094990350) (lf 16443547845) (lf 16443547845)) (lf 3490077))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 16107552940) (lf 14227767336) (lf 16107552940) (lf 16107552940)) (node (lf 15973531790) (lf 1130534359494672422) (lf 15973531790) (lf 15973531790)) (node (lf 13503584177088541573222) (lf 8707908129171172032550) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1006739465) (lf 1008895937198424092) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925158) (lf 138550143057966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 9076437670186895654920) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 1153051255569743952) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 13691805772) (lf 14563860617) (lf 14563860617)) (node (lf 1581247) (lf 112163608428616) (lf 1581247) (lf 1581247)) (node (lf 140752589652184) (lf 6789140486433576091660) (lf 140752589652184) (lf 140752589652184)) (lf 70926889525345)) (node (node (lf 1035927981531652258) (lf 109961632350236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 1153059502443986952) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 8707908119275567382548) (lf 15638257863) (lf 15638257863)) (lf 3375405))) (node (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 7527136367765052981292) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1130531062973005892) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 9445831945212029468728) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14161436819) (lf 116559171977256) (lf 14161436819) (lf 14161436819)) (node (lf 12953526453) (lf 8265060178308352278580) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 8560036922513145774088) (lf 15101272277) (lf 15101272277)) (node (lf 1112522164304265398) (lf 9076897093423981297774) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6241361941) (lf 1144052854756982908) (lf 6241361941) (lf 6241361941)) (node (lf 565315) (lf 9371900864724097204300) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 882782498147827724) (lf 1925349) (lf 1925349)) (lf 1157564759124213952)) (node (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 1153059502712422412) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282128667113555558440) (lf 7969741127546529169444) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p27675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d127eac38507fa3f52844c3fd2109421e0a68f56a10b012404950838d5616fc2cc5081890e0e5a83fd06f20e341c409d507d8b7e126c7eb4f2387063c8a83dc05d0276000c0465079856a417283bc80f10ea17ea83ac3cb07f217fc2d08e18806300d40188d62a0e70e041dc813920e30a94414506f8baa12fc1dc506da06a0184835c873011a41a642a879e85cb17a403a83c885c70b8c18b82e4a0cf010c80c506580c604e2831c5b30c194186031809700213eee0d28fbaa0bf1b4c1378656a0bb069c829505b834e0aac0f781d71fc2180282cc5950b12415e26683c8a0ab3f8c04650538b9a01a40eb5051834e03d415481d70276413e3ea82a591021eca150c2a506220a82826c3bd09ad3d5e0408f56a097052426d50498246150c25550478af61b9c43188a91135411633587469ecf0da47b350438b92167c35385f910d6229c44c86e8a08306b402681c4a07f105c22d503d8d7a27da36ec5370daf13f42b046578dba160436b46538cae15fc329503b8ee6159281cc7070a6202cc284862d042e40de45987e5911a1f9281ac5cb0bfd40ce43588a7206320947f8502f840208f2816c4970a3d40ae04e80c4a0531aac36a50278d5616fc36a5025861e0662811c0d50059408616382c50645407e1b1836703c93cfe79f8322a03b15fc33b501b8b76111432b4f1f847a1c2478f5015901e21d23f0d0150fc11e263c4886a9cab172c2e68e548373069401c82110371406604e80c8a02f1c34385877e8e031aac36c46fd8dfa16243805015915e22f279ccf390a3d404e2f581e4a02314e42b0500f8ac2403628a8458918b14f42b0480d918a0c3440b880ca0170aec804c8bf0feb22943fa50078bc61d0c37d4f6986ce3da2802c6fb0df20b6c26c5003834240060cf89d49fff02740634ffd88f21ada7fdc827112322a44484ff98362081c0164ff78e861e0a7fac2ab03ad1e263c48ff3904a1d127f8c5d90e8b0e041db424d849a1d1433b4fef849e098a7f6c0f11b253fae1c0806d07713fa63e58895910222527f3c0f101d636327f2c1af0bce16623c6c7d70f1a20ac1dd4fe3902a1e62264c0fd099212027f0c81510d53f7e41288a70f313f761f883d7179d3f6e63a827d183d3f66458883d914a20f27ebc383080e3f5602483ae9fa7166438786b10a3d3f464c3819f14893f3e02983ae9f9b176c3044fcb86a60dc238cc5270e313f261bf83949f8f229c4124fc5855628c27e1c1a503711c6e383871a8e331c1c38c4fc18e0e0cc438d46ad8e1e1ab27dfc37f0b420f8c1ca4fbd843e0c8a356c6ad0a3d3eee13e85a3007a06ea7dcc5a107ce17fa792c2f30fa2229c3fd419b8292066a067c36b0e99032e0658015019d1cbe1b18f248def14fc1cd84488d971c3437b874a8d8b1b2c36285988a130cd4316871e88731c341b087710e96178c19f853b0e5e185c7d84435886a142421c4f178a62189c78b4fb78e1a1dc47dac3610e993ece2a2872e9f631c2c396872f0d5616e42cc4faf835a011c2e0829303953eb602983aa9f573c4c42b4fa98b6a0ea27d3c5a303713e960d782c903c53e8e3e681090f5b1e343d64fa189960f227cfc4950942147a7cec5e103c53e6e0d785e103c13e662e3867f0c013e5e375856d0bfd3e5635582cd0dfd3df600580011ef93e4e29f844c9f230a047174f8b801200047c582f29e1f3c3c4f580b313411d3e386874e9f1f22043ff4f8d88ee147a7c5c10f1f061ff27c4c5bb08820ea27c3c5bb08820ec27c2c53f0a3d3e0e45487a890fb229c43e48978f1a225a7c0c5c300aa0eb23e4c8a90f911f3e35586fe8f1f1e3c3e74f7f848a09041914f7d8b4217fc7a583969ef702c4059899e9ef322044254f7785022c0a7bac5391ee7105c2244f718bd6078a7b7c1af03c91efe29e87be825b0d1c785411b825a046c0164117822e049c0164f0b8a863c2a7b6c53f09513dae33a845c9ed303740cc4f678e1a19d43a64f65835e17b40f24f63903e3d8644087aa9ebf0e54422862e90f3227c43c4f5d8d561b4a7adc70b0e5d3d66454881a9eaf17b40f1484590f2227c40e483f917620fa421c85f10891e463c888429eab151c7a9c33d03193d4641088550f99030e2a380c29e9f15ec788cf1110313d262a48f489e9b1c343a44f4b903622a44364f4986960632443c8870d153d1e2ee8606917316cc36a85890c0d18462be86fa8c1f183c2be861091171e5445a4887917222ec44347938f26222a7a2cf1311553d0e05f818c9e8306c40d983229e7f03ec0164f3d8e160d2432587309e531c1c794428b82da0a2c0b94f2b86a23caa3dcc8af0f713cee79783709e7303f40cb4f37870e0e2428f4f358d561b5a799c47509853c5606081bd04611a3678a868c9e6318a410b4205840a0d041914f2f915a204a796c3430242062a795c26905753ca629a871c9e4f04a40ba4f25828e065a791c5bf075d3c863e38815914e1f423cbc8c506e21e5c40a48618f1221842bd4f1f8e7e23043f6c88d0fd93c7611e88870fd322ec3f44f1b81ee00b278cc47709553c5e345871f1e2b2224456c8af11593c4e45d88b89e23229c43040c381861efe1a3818c8f2b1e543df4f0f815e02c45494f0d8b1e15fc1a5854903163c2c39881210db13c2e091818a9e13163c2c381970292051c37f4f078832111a782c41d08b1) (q (ReplayFast.packedGroup 6 0xc8a7afd0f71c5638b430981ed1c1a0b342ee809d0702310418090d30496090c7af828ea1d3182430785b5081d0a3e62090b90646099433c86a1051e38ca869c26302921a8434b80cf0df9220e2ee85d90702069c6f390d309760ee4413882b11522154431881b110642ac86886fb1c3243a42da8608840b07b4706816103da38346f390d3040a0dcc0cb4205a1ee38ac2ee809d0bb20e040f68e0d18820c040b38dcd01ea4454125824f048638b4309820504ca19e43508e33051e0c8c7afc6b30e9a1bea147c343051e032c0628e2f0842013c38a8f5f1c3108162ee8257040a183c35984fb0dfd445613186a10d2e41cc06784b30df9434e1638196a08f422c0f04951a1de38641bf838507fe3e8483183c90c1a183c7188e2f096616c435085cf0d4e38ac71986130e6a254482342d185a2017c02d911f1bf90b46168905581d6358a168d1151c3e448c1688e31219637f42eb81a720aa379c8908e27011a1e7c42a87d703ae0aac8698e0ca0ab175c0d382b520aa075a890c5df070a4482891c385188200bc01b80331c3237342da83fb075a0ebc221843d205944861ff9056a23f36c47cdc2471f35445603082d11c62432c6fe91151bce424c88ec0612196445c6fe511587020ad483790c7216342c441550cb9f36422e123909a8ae711141d642d185a237f402f908b1c3e3e8471390cb0ae63834869808ca1970e142ee8c41005e00dc0188e190b6a0fec1e483ad09a21c06221843d0a3d15ce7d08e2700be02343cd879f1152215440d87d71002432c02f81a70bba075c17985730ba609d471687010d2e386486ec5b521b9422e1688dfd00be176488a8e2721160234001911ba126379c25d9072a23302340198dcca22f422c046511585a237f402f908b21860232889c48b1c5d0b462ee8c41035e444c70f8fa11c4e07840f190ef05a20b6c70c8de706fe00dc02e808d0f3622a440d8701211a0e5c71784830b661aac36983451efd3e861c285dd07fe3e82889c1af0bba01840f182a705b6379c889808d0006430c71384bb02761ecc44088292221444e03087a1101e20b4888c683221f38b4886c5d10e89442e2ac84eca213090c10f80a30419441e1c184050936183c36c8fa90da61a841a28fb2a1f7182430686a10d2e10147198e2d1c4e1cd472a84b9105643ec37351058876147a881c0611ca94406357832285af0b4416b8322a1ff203c45147498ace38cc3a485590e6a2ec287ec8a910c615ea87dc855114143e62d890d6a1ef16c42ee90d6a1eb06bc0f14897912e2082879c8a7113143c639a85670ab22ec2877c5df07f643b62da860ca1931a9c7178c41080a126c30790c90da63ea4350828f1f6543ae25282950db143a639986790d2e38b4873c6130cbd43964138ff0a157160435286090af61a5c85550e38ab238ca870c5b10c11437e0d3805f1feb175c7fa50dd87f6181a86dc2cb03c543661bf8037072d435e34e8608a1830e0c860508fa11e193286ac6ab0e461b4a869c79b1152206c8698a4907f638641bf8037072e121c8688dcd1c620ad40ac8de6a1a30dfc86850d380be069c3cd879f1152215440d87d703ae15cc2eb85d31c6238b486783fb1c32434601b8397211a121c3808e2f052a3732867c6970c1d432e15382a92196433626a8de6a197177c1c283c90dfe0fec3558e191c5e00dc8464701806e0e5c84684831c5e16cc38050c98d4a1a9c71785b30db1430602990c0a18f069c2ec81d6a18b17847d250c3805e00dc0198dcd1c3212741c185b5218310141d750b38e8617640d38381200e1bf42c784b30cee0ee4119882b21620752855c6131c59422e3d09031901e20b47f84e558702175425c83b88d0709247cd46238c461a0c72a8ceb00ea01cc70f8dfd07b6389c0b48e0d03de41f471780731bfa01c46f390bd02ca37327f9c27505e5395607283df1b6201ec70f468380b21a0c675807500e201cc70f8de71bfa39548599031114e21ac2ff46839c5601640728db100f201ec03b8dfd1caa387c6f381f11fe6229c43585fd0cf219ec3418e2d1c66422c85550bf86d6065a83bd0770fb142f615482811e4a417285dc013004616fc24d83aea0671734154905d1fc24282311ce2b00b238648198ceb006e0fac0728db100f201ec03b8dfd1caa387c6f381f120d6188a85cc229043a0c8a85bcf59104d40ce70c805900ea01c40398e551bce37f48198003007e373482781631c19422e84587d8a16b203c416504f834e0aa40f78137209e075a819ce1900ea387c1e880731bfa01c46f38e551c56016481990b383de42bc70650b190aa1f5a857c16902c6389c6e690ad897603d483950979056425c2fc503387a240cc311c1a707a20dfc2fe86790cf61a0c7168e3321561f4c3ec88a9101e218c40d882d072a0ee48378623096638c42bd85e30e861a9437c50ab834e075c83c81d5054e38c411985e30e86401c854c58f0ced429e11680c90842111470c80370729428e009801d0b3a428a852d0a10bfe428e71585a1045a386422280c8a14316742ff509f99d6427603b909b81ca36c284cd0950bfd425e42a8872a12b3f1c43550938066373407b80371c320e0c018802f188203946d8809d005a06cc0d8909303220c8a849c229030640aa848c1a70b9a15ea847c58f0da542361bf85ab090a0e5a845c80f105a) (ReplayFast.packedGroup 6 0x38a404183d31c3216d41e586070d2e41541c1804f075a10f422c50b58eda1592006c00d026d42ae0418e2907ba0f3c67590cb1c3141c671485e101060f2c7cd860d1b6216d470c83d319d6024c02180e11ac5200e24e90c08f3b22ec401830c810f1ecc440879c8107021c8388082a13f150439442c789961bfc37c82c70e9941c603a8ceb1e6b01ec84d40ab8bbe4372041c08700b238a470f80ab010601c40398de71bfa17648574f11891213aa041ce290106021a147c6ab0df1020e675909d1c3e0b646fe85d9034e33ac055838100b2004c6f38083051e389c25d83b91056209442a88a70fae211c7888e31056a442c0ec8e3304660dec35082629e23389c2ee90e90d42442c719428f9bce0e0486181671b9a03d40758d63051e38c425f906f056a41c2147c1671b9a03d42ec81a707020a3c78884b320e53c462ee87cf0dfe38bc2c0860d0c12101434e8e191c56122c2d590ab1e220e5a147c5dd1b9a17640d3838118820a9c17e82fb051e40ac80c826504ba05e42a386790d2e1a74119818b1c5a38ac0ec834b0c261f4c3ec88a9101e218c3d4882d110a042c1dc8661090612cc3998f350df238bc2d290aa910716d42d991131c310b6616c8cea8157387c055807300e201640478dfd0bb238346f382a90702183c84f8e270976220a84fcdfd1c1a379c15481651b9a1a5c07a81371c5a1ed485a910ca0ff0db413a82f6a06316c430b868f0ca13f8e2b487448157427c0554f9da13633aa055cceb1c3e02ac6f3487b897e0ab483f40ab82e6383402c90c305b237f40f6808d1fc602aa16cc079213502ae15490c6810f38a40438ceb0156177c20182d920c6024c717815d02d2058c02480431bce389c6e68e191ac63e74258cf6321e10b662ef84030126011430685b310f502ae0438ceb1c5202ac0ae816921ed02ae70f80ab0816102425881571c4e38646e690311bfa1764036848721fe12e416c85dd1c6143fe1c083b921af2094453884709d50b6671384b3097238c47bb86ab0dfe0b6486b4f779c4e38646e684871c1a38bc15084ad1eed435e62085b30d56182437c86970d421d32866c2a7072940c61c081af0bc2078c15382db1c62175425c884c8963383470f80ab1bce12c42058e27097601ac1c090311bfa1764441c883077140c67068de70962387c71384bb00d6435a258c2a7055212c2055c0ab1bce057c0ab8e271b9a024c02480431c32121c6e68d6302f6277c8728b6690f7373470690cd1c5d0e560369031218d02ae04980451b9a03d40218d6300923864017806b0702183c33c80e11b621a7434b8f9b1c5638b46fe84330b4e184c0d383951042206442a88a710f61e1c31980ab002143ee0d78f56a1f30b4435386eb21fe1f62866c2a121993e760178049211a3862258cdfd035e3e72256c4ad0a2612c2426c487007e13ac424884d1152215440d88a1072e15b4375486780da219a818d0310fb143de0438ceb1c3e379c87b85d900d642ba87bce1f1c4e379c25d806b1c52021c67583811bfa06bc2f081e302c60a9c1658dcd1c6203d483f50f1807603d4243817b021543b61c183aea1cb150c0c450d791064442868c81b115201b487250cd85022bea865c5e1215b10248764ff5807e121c07a83970276206445387ae810f021c7144229a1de3862043c08704523d3e2ef859b21ae43bc7a7456f8ade15a47afc2a903ad3cfe22283b08ae70e0c02785728453387c0308087010a310479f90cb1bfa07b470680e501d636c46b1809d1fea389c8568e311caa12e47af90cd104a379c2c5858d114e211c8858e330d420dec307826304ca08a420750ad9c4e387c030859b0ad2021462085dd21ee18343048e2b081e1a8434b85a51c5e1aac8758dcd215a379c16680cf0df53fd60f68e0d1c3e01847fa9114a19b01842cd856d0ad243e487d8f4f9e9e38aa7fac59b0bba43dc3068e2b080a3d3e2d38e189e7f387c03080870ad2447400190c32236389a433ce5521620b423a4c41708b90b460d38ff4858b36c406f8d6285170aac15490cd1c61081640d8487115221242774087810e4152044c6130c65021e16880891882432c6fe81a703da383410285df21de38640438e310bae0a2c71380e51b621d24433845706f60b123a4ce271c623104125824f1c5a3cfc30486a10e913cfe1bf85b30b6238bc71586a7211a25463098f4e90cf389c7188c4104c6115c35082c58e8e38b48788e328517177c1ff89510c1e1a5c716408785a208148778e19219637f40f68e0d0112021c04290f71f4238ac71390d11042215443387d70516426a147c2c5058e42e2145cc4105160dec1b9819708ae1354166874d0df90a2e04e8fa121de38641bf85df034e3cfc119824b049e090c71685d30c2642ac0ec82a706021bfc14784d505153cfe8778e1906fe177c0d38c4104c6115c3508e2d019e174c855872f0df5081616890cb1bfa07b47068089010e02146208e1f01ca36c404e82051c623d7c6f3911f1c4e395425c8825114e211c8858e330d420dec30790e904ca098c207858b0b1a08a6114821d0496013c79f511f9c3e44567188f5f02c2379a7afc381056a12fc8378883905222043d9813c840b027470f81ed1c1a021462085dd21ee38ac1028e2711060b3487486a10d2e3d7c1bb837304b2096c7a080cf1e0a1bec10690d38d66))) (q (q (ReplayFast.packedGroup 6 0xf247cb81fc86df2b941c2800f0f421e7c407885510ea1f5c1b7807f1fee38c42e482d120ea37f42f683c89fef003c2f485d720ea171c2e68e2d1f4237f20ebc1a703ad0dbe3cf88550fae1e84407887515ca0e140078de71ebe37f404085ed06de0f240fec1fd1c613d7e0d385cd1ebd0dbe57285e90f3e215440087a1101e21d41c2800f01020f2483a85690b8e180c71682491eca0a9c17a867906da140c1b78ff71c65405630c9108a027003c2e5838119d601841dc8825114e1e64046800320e53fce0b3911895cb387c6758ae5105621544398ff320a92b96675806115c93fce00785d1206a38bc2d08e1909363cfe0278f3e9f9f07742f3824708bd3e861248f9780fa06bc16d90129eef09248874f4f99d6003c00e90a3214e188a79fc383001e172c81a90a10b363cfc7154f35854e3fca714c7a1101e20b4572c00f113b172c3a2489b8b9a069c0eb87d9101e221643a88a31f2d21fe00783f3035e3d5c3c682a710fe379c441c80f0f421ed483d487f914621d400782a7059638c42e48f96810f01741fa808701051e360d7878c90ef06bc7ab82cb1c6212f453140d781ae00b2434d0930119219625d83b8906301fc1e447dd80be1f740d78dfc8fbb017c02e8dfd1bce1e361648f568ba3167c81a45cf8d5616fc875457b8bd6436a1fac03301190b1e7a5903483fb172483a41d9a02a1e82041c0f50275003e71481d9001e0b1c67590ef01060f2c0b185df20c607f42568e270c1a373444185b11c5638bc3078c410d4238cc38a8b990e5214ec2ac8b9283fb15ec041800f058e076417483b309c20fd4418885f0fba07f22bdce2901060f2c0ec85df001e0b1c675860d00ea058c6e6888320c643bc2bd8de722421e322bdce2901060f2c0ec85df001e0b1c675860d02c63734441906321de1e342e780691c52020c1e581d90bbe0b1c675860d0b6238ac8778e1906fe16042cd90631c5e183c03a857b1f4217423c6c4ad14bd0b1e2e781a7001e38a40ec85df01060f2c620906321de183c3068e2f1c3219e42cd85810b621a5c350837f07d238ac7168e331c4e174c30982c71c621a9c39a88648af7173c0d3800f1c5207642ef8c410d2e1a8471682c70ba6184c71881d70d4e1f642bd880f10d1197e03f91208baf0e1403f84d50791173e6fe800f1c5207642ef80830796418c7178081035e078c1658e310d4e0a9c0f08233070a0f24259860f0c1a19e433785b11c5a38ac2e786130cc621fc44f889d0dd508a67178e0d1b9a0a84256828115c9003e32f800f0452175c71485b51eee01140ec808307961a0e03a80928cbf076471485df01060f2c30642299c520764007807521de08a470c45d79c5207642ef80830796418a007cceb03b23cd40078dfd1c1a33ac0f6805f034e38a40ec85df070a020c1e583c909660a2c32f8e2f0bae38c47d084d51c4e379c1f48e190b6a02ac33c86970d421a747168e331c56174c30987150b4a075c82887d31b9a22a40298877075a108431745d783da017c2eb90f88cbf076404183cb1c52177c1c283c91c1a003c6fe828b096633ac0f6805f034e31042d986070cf21a5c350869d1c5a38cc71585d30c26075c3ec880f110a198c32f82370e6a36c471884531f4213542688e271bce147c1f490511c3237342508fce801f076404183cb1c52177c040800f2196386430685b304523ddc21ec045012508a67148083079607642ef860d0b6638bc1c283c91c1a05946e682a10502122c27a8b02801f33ac0078e2703b238a404183e90451003e71481d9010238342ef808307960e141e484b31f4244847188de7055a01747a7868321de183c8318e2d1c321a74717837f1c561a9c2e786130dd6226c45188a9101e218c3da857b001e04ea1ddc6970c1507661dd80591c3e0e04714843d19d601c4039806f1bce37f46d881a70bb207642ed85dd1c5a38c411b84bf056a1e320ecc0831c5210f467581d91c3e42b470c83cf218305a471345d1856a38c20ecc3bb087a33ac0398dfd00e2379c70682a91c3e0eec21e8ceb00e637f42ec81a700de36c402c8083079638a430786790d2e1a747168e2b046e184c86081d8887b0eec02c8e1f01060f2c71483dd07a6389c70c90bb100638bc6e6843d0bc217746fe8e312186174470650c385023e42855c8a910ed1e363c681d8a13f105c28f50718b56122c3604f9183da0aac79282d08777387c1c080831c523e448388e2707ba0f3c8558ceb1c3237f4856806d0bb217740ae81631c62379c6e684b901ea0ad409d87b3110220a41dd50718106174470c83d302d233aa2e8ce2901060f2c30786971c5a1a7471586130ba21a847198679070231041c185b50c1a16242f085dd220e37f47188e2f034e1cd486485a510cb15ec432865f113e21fa7c8ce1f01060f2c7c88e2707ba0f3c67590851c313e4670f90711c1a020c1e58e2918823e44675860f0d421a5c34e8e331c56430c2ee860d20c638bc38a81651b9a0a8444182811606427c58750c382be38cc7168e310e6a38346fe82ab18820b8c3a38b349f23387c0418e2907a638644018f912135430633187d9101e2212401c5b510053e4670f90711bfa38a404183d31c3216d470681ed218601b41e58dcd087a16342ee8e3105a21f4c45487a920aa0e0c027809d075e00b4241849b01e63e44087443d9c3e) (ReplayFast.packedGroup 6 0x151c099405b99d6003c01883eb1c320e0c1f98e27006612741e58053075e16ec2be859b07be387c31183c8806700c41e58ceb001e0fac70c83df1c3e0fcc7138e0d070631046e6816b099a01fc1e490590afa17a42f68e311bfa3e4486182751c5e126c1d486db082e1514819403199d6021c6fe805f001e021c6fe85cd11060e140ec81fd1c4e33ac0198dcd0062379c269836f1002003a018c0331b9a33ac0fe8e2700b6021c6fe800f0b9a200470c810f0bfe1804850859b0b3e19e47158e2f10c600c4046879f10aa1f5c83c85cf1c61043e67581d9096621ac43988a710aa1ebc3cf808d000604e2019cceb03fa389c0ec805b1106021c6fe800f0b9a12cc1fa87a1101e213c43a88a309da17fc30085530ada19e40198de709aa38c437387330eb238cc1bd8782806733ac0fe8e2703b2021c6fe800f07ea1e8440784b3109e3c44717879f10aa1f5c27690791c6200cc87140879106016c0ec84b303fa389c43f8cea80671aac007803307ea021c07a879b0f420a9c454880f200e206c3d488751c5a171c0f28e19021e38ac2ce867b0bf9043e2df90d50e46120c8138275021d07961bf85a12101016e0ec8ceb11060bd402c805f00ba016c6fe8de71b6206bc2f6824702aa079217ac883070a07f47138ceb001e076417a901f09a6135471885c910020dbe70c836f10e621543cf8ae486df014c0078c410bfe42842cd859f1c5638bc25283b11f0e441217ace0d110633ac00781d9096637341fa87a10f3e203c42a87d705ea135471882d106de110e6fe82a721f50bd60ec84b319d637341fa8799114e1ebc6f380f50271076617a844302b207623c6c4b916d507660ec8e3108860bd40fe8e2719d637343e88e1f0f1a37f402f800f19d607f47138dcd03b238c42e488011c320fd43d0880f10ea17fc2cd90a11c56180433c859f1c5e218c6b180eb19d5218e007822d088a406c32887230c2e38cc7cc8e2c8fa3018472a8fdf07e9076622182f503b205646e641d985ea110c1668ceb001e1f4470f85e900fe1f3c7d28e2f1bfa167c2e6805f0bfe07641fa47d180c238a41fa444383fa389c675800f1bce01744328dfd088638c425e82b51135110e0078de710d217a417a88651bfa173467581fd1c4e01744008e1908860fd46e6808d005e00c443b886b114e1f4482e82a70f9e38bc2cf886d1152206c43180070bd233ac00780e51b62115c0cb809d1c5a0dac85387031c561a94309909090ef0e0c00790a5004e404a434c1fd1c4e003c2f88e1f082612ec5b54443801e17343d0879f101e215443a87d70bfe41e42cf8e31088638ba432c1fd1c4e0bd400785f110ee387c20984bb1485110e00784431bfa17343d0879f101e215441687d720ba0a9c3e785e91c3e1ba61c08864888717ac16587ce85eb07f4675800f1c1a220c1c2901f00fe110c6fe85cd00be1ba417a8e310bd221a217acceb00be003c2e682d10556416c3ec87d10cf2203c45388750f321fec850808d05ea40b47154869801e389c4008e1920a221cc42a879f10d141464819012900300dc8358fb88dd307f40ba44439106407c03f838503fa33ac00785f1035e17b41e484150dd2016c6d884431b9a03dc029802d013a4152221d01f110617b403f81af19d61ba402d8db1048e079416782d5054e0e1422b8e2d08a6003c4008e310b9217c40fe83c9082a38346208f8b20a221c444087ff05e60a040758e2f1ac616fc819804f08860ec2828c00f188217fc85086011f32167c71586791c6638bc80a872320660c8c220822b0ca53e2e62084831f160a047cf8e2e8dd3407c6758ae5001e200471885c90be207f4441901f00fe0e142f683c9082a33ac3d0880f10ea228c2ff90a10c0215b42cf8e2b0cf238bc3748e2d1f3238cc391901b20a91ba60d782490c2e079433b82a70e661ba2819c6ad0a3e03f4240501b845a406a400c00f0be207f4441901f00fe0e142f683c9082a06bc6758e0d1f2e3e841238e2d1b62171c02d880110d1407e6758e0d001e379c02e901f1bfa17341548f5f20661f643e88e2b101e229c43a87990ff6180404682f50cf240b6018836d045a099280fc883010217b479ac1af203e065a400c79f10aa20043d0880f10ea003c2ff90a10b36167c7158e2f0d56420c30b8e2d1f3238cc39186ff1e6a1b52251c4a32059404e029800f0bfe42842cd859f1c5638bc35584a521060ec431d86d2910733ac70f80611106379c7148ae5811a427484948839c3e07f471384bb202507f6675800f15ca07f425984cb099a38c46f38883110b0a9c15a90fb1bf9220e441836f8b9222120fecae519d60dbc3ee81fc9fe7069c11b81d483fb07f46f3816106dd0e5e1bf839683fb0dbc6758ff315ca003c3d0879f101e215443a87d703fa37f42e6907920ba38c415385e90f9e38bc7fbc59f0bfd07f63d0880f10ea0dbc5728385001e06bc04085ed07923d5c16581fc86df0dbc675805f1bfa01746f3805915ca016c6d88247028e3d921b7c00f1c1a3fdc71885c915ca0dbc2f68dfd05a21f64407887520ea29227fbcceb1fee017c02e805b1bfa379c6d882471f2d3fde57285e906df0dbc572838519d6003c0468037006600c470c8dcd07f212747d683c9088a428c311436f95ca0e14675800f0f420dbc407805900be017402d88751bfa379c6d885ed048e)) (q (ReplayFast.packedGroup 6 0xabc15882c58a220c3417b8852848b1354713803102c637340f280690d0601620f2c0310092010c0f28e190962358a0f2c031001e00bc0248e1907ce07920cdc37f0b420f9c7fa413d8aee1baa069cde71bfa01a402c800f1c1a00340f782a9079641743ea88810f66066c713813d070a034c018419b9bce37f470682a9001e07bc82e87d511021ecc034803102ca373407a8136801b0b147138de700b20e14018800f1c1a00346fe81a70b9a07bc15490530fb2203c42788751f7217fc70c859b07fa3f5424184eb01a712cc25e82e51c610036018805900ea0e140d785ed03c20914123800d03360f22006c1af00b217b4018807503c2091c6d8824504663d5c15382c51c4e379c1c2809107fa38640068e3105c212f4138802d012a04f43d988810f4a034a006c00f0b4206bc02c85ed006201d40f082491c5a171c1238db1048208cc7ab82a71bce310416b822b0bf221ac453800c8457003c33c867b0cfe38ac719822b06f20992006c7a30f5e00340694573807e0792162c2c509ab05a401842c5801e00c402c84d31c62172420082c51bce01d41c28e0d05b20ab46fe81af0bda0f2425981651eae07846e68249048a091c07a845d05c236c409d841f04e21ec43da802d1152203c017804900861e2c4518e191ac61bac1bf857920c1134e200838509960b921fac51508b50ede2dd857285ef217c40542c58062003c2cf85a11c5e41f470c403380e600ca0f1c80f0fb1016602c800f1c3e172c1c08031058a389c1ed816302ae38346f384bb077220ac42a87d703c637f40fec1ef1ebd078e0188073035e003c70f85cb07020b1471383db00b2055c6f384bb077220a444087b305ee17ac0fe81e285ef00c41628e27001e387c1ed805902ae379c25d85cb07020ee441488810f66058c7068e31055a04f2162c03102ca016209cc69f046101660078e1f02720f6c02c85cb006205748578de683b7105c22641d99fc217f209cc03121820162087c6171e09016670f810f00b237f40078e0d03de389c1ed8dcd03b6003c2e58dcd1c4e0f6c0f7836f1c32219c71885bf0d56076430090a10cf238ac162813911021ffc42584ef0aa6156471987230daa41fc3c242c5801e389c1ed85cb214238ac0188dcd06de3864024838309063cfc7c38d63031205ec4c741d9801e076471341db9c5e1744140848910e222043ff884b05ee068427741d987b605062e5878880b3387c087800f1c1a389c1ed8dcd0b960e0401881af00e601646f380f509760b141dc8e31105217ac44087b301060a9c0f14059806201cc0d78e1f021e003c71383db1b9a172c62081d91c6212e472a882b104a215445388731142211c275910b090612242438e331c5e38642df838300920ec402c82a705aa0b3c0a086eb005a15b435285f90cf2076c131825f06f23fe419141db88360e0c0d781db049209041238599014e111430e4059806201cc0d7805886df00fc7dc8f4b03c9043e7068dcd001e387c018810f07960f4470c907d1c5e057c6f3836f1bfa0ebe0f790bc86df00c402482f580e6024a087c031021e057c6f342d983de0b447f085fe83b306bc16d8f70821f38346e68e1f006203d41628e3103b237f4039810e83b3003c0f781d8821f387c2f5810e858b0e0443d410f835e078c0f082a71eee043c41442c3a12a17f20ecc00f00623d7c85e87d91c5e203c83e88751c32168481a4139801e172c1c08829076d016e28c84de8063003c675803103f2383402d80610fba387a02dcceb001e00c40f88dfd00b606bc04085ed208d016e0078ceb006207c46fe81af03f238340ec800f1c3e172c1c08ceb07be016c25983b9104e22a440d813919d6003c0188e1f0b960e041ef805b09660ee441488810f6607c46fe909b096606bc12381dd03fb0a9c09e4139801e33ac01881f1027237f20eccde7059201f40ee82471f3904e600980791e9e0b1202dc05b001e33ac01881f11bfa01f40d781f91c1a0b2484581dc80b733ac007803103e237f416c8de7001e33ac70f83df006207c46fe81f91c1a17c40198e31097e016c2098b6a810f105c22c405b99d6003c01881f91c1a016c0b38dcc80b7003c675803103e237f416c8ceb01ea003c70f83df070200c40f88dfd035e07e470680331c6241bc25f882911021ecc09d82a700b33f3c0f14033835e15ea018cceb001e00c41e583eb07be0fcc70c8e1f1c4e0e0c019805900be01746fe8de70bda415a019cceb001e00c41f98e270066059c0198ceb001e00c41f98e2702c233ac6e68033001e00c41f58e1907060fcc71383df1c3e379c07a805b0966132c2638e31110a04ec3d988810faa41746fe81af010217b47ab81e10586091c12481011b62117406f841f1ac6013c016405b801e33ac01883f31c4e0f7c70f83eb1c320f2c02d800f19d600c41ef8e1f07960fac70c83f31c4e021c718888507060f242f68dfd20f21f54087c8810f6604da043c383001e17a41e4805b80f642ec6d88e2f0b3e188c06f85bb0ae6358a019cceb001e00c41f58e1907060fcc71383df1c3e0f2c019849d00a60ebc2be805b1bce1334418405b99d6003c01883eb1c320e0c1f98e27006612741e58053075e16fc7178fad07be387c7068c4100b612cc26584c71c62172415686a70dd6226445188a7101e1fec3da841705e604ec28f827501e6) (ReplayFast.packedGroup 6 0xeec402800d00ea0b943cf87a10fde18040b480e91b4e36ac6de8db51b5236e4034874c8fbb117420b87d58142031a300c805077620d43008db2877700341dd87d5001a03a440347d98d2a181a3eac0750f3e03a43ec43bb900a003441a8da70faa0eec3ee47d580ea1e7c3d087d51b6a36a40b2816920fa36946d583af1b750a3e2ee828e906b03a400648338a8e0622418c53f09521464224482d80e61ea2415c00d0aae0fd45b4482580d612ec2e58821877220a47bc86038aae13b2300cda705ca36f425e8b6a8ad3180c2b48600894b1294791481b8d42183a40bc0750f3d0eee2da83bb08bd203e20d80a6901730ec28f48098f5e0032403cdaf079a36b2402c00d0132010c3d748019e961fc23ffc7f10b4200fc4368f59072d1fc62d085fc8fdf179412247dd9b6a0f5c6d747d99b6a0f8c6d647d59b660fb46da47d1a16212d23e2c42b1f7d078e0f184808f83146422d47b5883e00b23d9c55714891ec629e81888f5f03a40778d5883c720b40f181d48f571a543074095812a15823d4c2490f4b179c0f047a386d606623a6c6810e991e862f682448f3f177c12243f587ea15823ccc5e321651e2e79b90328f1317ac80247878b9a413a3a6c5cd20b51d2e1ef906c8e8f1c1c78b474180be3e4239fc33520711cf63888f0c8e770cd479843bb8bb60eea2b7c0690add1cc61c190828e5b0e04837424d8d3209320d2c1a51f4d14263838508887310e47db472b8a8e3d0a390c7070e4106ee0d281ba830305dc0c0439186fe0e421c9c37f07250e661bf83988e530bac79543b987020ee20eac1a703a9074e0d381d28e3f1c2439d471d8e121d02373c7090e791b2e383871c8d6f1c1c38f46a58e121cfa2b9c3e70ae51a0e40b87c08cff217c42e467590be20da311c80f0f41187642a882a8baf21543e245d1911a20d22e7c8a50fdd132645784c88af722bc41944eb917613aa2bcc8bb0fe1144644f883a8023229c00844eb90a21442186c80706191356404830c8993201418640118f0e004225bc07f20b112d603690c685cb0e1417244b187ba440a251c70f1ff906e62d481b889430e2426444958e1a4112240c06d1fe1110e3858fb2879307d47dd43b587063eb21d8c70d1f690eb61c18f8887570e0c7d443a980fa3e921b7c70f0d6d08360d8820c85ef1c343a342db8e1a1d2a16cc70d0e9907860d781e083bf06bc0ef41cd835a07320e5c1ad0395071e0d681c6839306b40e441dd835e0772167c38307550ac61c183b0855f1c4430e428b8e161cb2139c70b0e5509c63858728848b0e141e4422b836609ca114c389090107160d681c483cb1c2c398419b866e3ca20bfc383075905f61c183a8829b17a42eb413d80fa431209dc1b1202904de03c8f9a82170d9436540cf8e1a033a07ec0811ec901c61c18f8080b3151479e403180ce01b46d4400f8b960e0484c83b4801b003c70f805900da37f40d780671b6200c40068071048e051c0ee40d3827e00b204cc0710125003e0068099006201c41c2800f0bda0f240d79086801f0264069800f1c1a00c40ae800c801f003c6fe406387ce0dba007c28b001a13347138031001e31040ab814d01fa04dc70c83e700c503f66e682e91c5e0a841408aea81a700c400680d302be389a069c099006200340388385079217942be800f1bfa034c1f38e1900920eb420b845d006200340388385079215f402483ad082e3f5429f858d188204dc28f84a31c5e03f46e6802d013a358c0ae8e0d05424394140817b1379034e04c8031001a0e141728e31001e17340858db100ca057470680d305b1042e04c8031001a01c41c283c90afa0b94718800f0b9a114c069815d1c1a0aac16c800f03de0034018815700c6373470c8f8b1fa9034e018800f1882167c2d08e2f026e386204cc031001a055c01884011c4e02646fe85ed01a6003c1fe8e19079637342438573103622a442484eb0966042c7138e191b9a121c0068031001e17242e38e311c5a00cc7cb82db0cea08a435587028217003c2b9882110aa21cc2f681af0b4200c40068071188217e47ab81e1059e09247bf822b1c59034e221809980620ff470c84011c4e0f2c031c00f0b9a0034018815702ba373470681ef06dd003601880991bce003403580631c3e36c42f6809780e606bc12381e0812b145422e400d80b202642f6803100e60e14069800d07960f242598e0d035e379c007810b1c4e134c26381651c6237342e482ad01ea04ec3d887b51152203c3c588a3027a1bac2bc86a71c5e41f470c803f002202540be802d0086358c0f08097048e36c20bec10104e243ea09bc049070a16fc7ea83ad0942125484f410b8062034c006800f07ce3864024809907960bd2069c0312182026401881af1bce034c0358e1f1eae0a9c039800b006638c425e81631b9a0794049800f0b9200c41e583fd109a3862069c099006206bc02c8f57054e01cc0198e311bce12f400781631b9a066c8448e188133379c6fe80d3001e01a402c8031048a0ff470c837f0796135471381a7187e30f40b180911b9a03d42438573007e208440c881f10aa229c44088730f0e1ebc3d5801121e2042c04a8d6302f205fc0be80c5013236c409b822d1c5504de0348059001e1734007803107fa38642d083cb08ae38b404dc67b0bf1026603490650136026409b84b7096a)))) (q (q (q (ReplayFast.packedGroup 6 0xc8a3a2cfc91e9617f2374c0690552075a344c5c10395120602083d1090206ea288c143020112ee2db81c889031f24436903488e701042d7839904fa113e411878f03750e6624383968727176c3ec42d58b86072a164c5c30391088e11281c8840b0b5c25d90d681eb011c0e2401180223b72056c0750806024a008c01101d2371a008c06f00223aac34484731de5004605683cb002239ec1118e6302c605a40ae8de31dda37dc164882701ea207c7b090f11b3e081477984031d8e176416b40f5802239ec0b18de302d23bb4243803f015a0f2c2b983971de616bc07a8e3c8593004473d815d1bee05a477681631bc602b41e58f591f060e4c8788d9e8447004473d80ad079601bc09b8097048e3bcc2f681dd0b423b1c15382c91bee01ac1bf816302d2378c77684bb1fe9004605683cb002201bc66183991c7a011c07a8ef3040a1ba40f78d9f1cc6025c123857d0bda07740e481cb1d8e09ac111821b06460b546fb806b0e8a213476e40f5808e16dc76e81c9044a1442056c01100de024c0178047008a010c71e8de31b3e16bc05680f51cf60e660fa81e71de604dc73140f582d205747768df7090e43c47b18396815b01bc0088093008e38f40568ef3026e398c0f38e7b02d23bb41f08edc815b07d41f38e7b02d23bb2008c06f002202b47558049080e024a056c011089e00bc0238045008638f46f18d9f0b5e05a40af8e7b1bee09f40bd80f51f4606ea008c06f1dda12046f184731de604dc73186891d5600fc243844f008e010c71e8d9f0b5e004473d827d03761f2c7b0817b022100462d78487007e0dfc0d3815d1bee03d403490f10f4e1eb47b080110f9a207c7e180ad0731113e03780930796113a344c0490812024a240c06f008a024c1e58157089e37dc75583fd08123b7476388251de5113e03784731de604dc73180930806102c7638eed089e120440c83931bc6055c6fb84dd09761a2417482e3055228d21c9c03f090e0e4c1cb84210b5e419c1128e3c8dd317142e680971cc511ce102844f8a223b72102c2051dba113c04e804300de024c1e587af1c7a168c2398eab0706101c1fe8eed1d8e172c2fe886b1f8e120416b8e631bee06bc123814f03b911ce3d78e3d00de010c04983cb040a3b7422784730dd2398c2e280968f5f01bc02180930796081476e809d044a03240e4857d073a025c75584731cc5081604e8043040a38f41129041019203143d2c1210686151c0c5420580de07d40f58e7b1cc6057412382048dd301042d185fd10da3d643e48fc91f86108410790668d13058c73d444f8d021a2477b8efd049e20b473186e903de113a374c06f0d023bdc3448efd0cf202740218cc30dd23aac1c18fef06ea0de40cb8f4101a51ba63408ef7105a398c22b8ec707ae212a239c5cd08e60e2c04987a50dd21fc23d2c86d10d63d6440a84811d8e100477685731bc6058c0ab8e7b03fa37da374c5f10cf21a043448ef71dfa3fbc1ba819708ae180e0af840c8a2303bc6cf4473808e01140218e3d1bc6367c3e2818310461a04344878f1dee3bf41e4824f089f219c73d444b8b9a07c40ea42e58fe60aea163c44b0a2a113a129c5a1058e1f12120c2530f4908160ee8363032d053e0a7802c830720043e24031801a0b941e5803100e620d460088391b5e100420183fd0bda36cc6da8dad0b4208146d390fb03c208cc3d785570f5209046dc885d0b8e1a040b785f90a2211cc438842108523de46db8603045a12f406581831b7908161fe8dad080636d42008db30796155c10242d780d61ba2102cdb302ae08146d242218442186416b48818fca135243fc26b053521ee2f581e090ef146422e48759e9615a242fc1010059212643685f8907300c403987a90766117a2b5c5870c9914462e3851085af027c106418383060b5a288c8390a2221f443786630ad617e2423c35f033120862ed85b10d1e1822277c547106d0eee2148fbe80630b941dd8403106a36a46d780310bb20b942018daf081636cc1e5800d09de369c25d882089df0034172840b1b66155c2048dad080636bc1e581571b4a00fc24384ef1092211c7ac8fc71fc60e5a429c6971f991e66119825e8e9b14e42af43bb85ca003442f874d106a36a46da8db31b5e0eec2038dad0b420f2c3d788530f3121a61b283228f3321942fc90351b6e19e434481ef045a36fc3cc8daa90cf0dec34c82628f330dec132474d90be20d46d48db51b5e0eec01882e5079600342ab87991b4e12ec3a64799801a0b941e5815d1b5607bc3cc48658b3a1a142fc485f90be218e00680e91b51217e17283fd08020f2c00688351b6a36cc6d6885f1b5621760b1885d1b49217e2e681ef1f72018c4358da5102a055c6d381fd80d207f242ec557040b08142b948558a6e12a2161c7450d020b0a3ccd0cd0f32214e43584819f8e12023ccc8671b7a15a433c86810d1236e43cc8dbe90a3172c3a285a12131213e2d085fe909b42dc3e2484b890216847e3886b20691f1601d87c4907716ac1cb4809893a43b2403c049100b16d40bf43bb8b9a176471143958bba1832172c807106a0b9440283bb1012010c17a8da71b5236bc0b48dab072a36d4867845e872b0aa40f78394906f0cf40c5482b86be064a403c2e5106a36bc4028da71b6612ec1dd882a8e9b0ee44148f7909d918061b1819285cb) (ReplayFast.packedGroup 6 0x420e28c84469cc7189c7315081863a08c235dc6bb21f9085e0598216a0ff199c3348598a0f70d0c0c54db586b636d283ac3cd028141be836906e85870f5c161444f8b5a113a80dc69f20353fc62e68ff09f770f747dd44818b5e1202129c3d704a5060e1f1818290a30f44428478780d21e1a7bfc5bf1efd389e1ad8e269e671534799409b8b8e026a839c59f1f9d40b62d6902c9e7b11dc79e4dc78686371a6e6c3491b990e6601f83989ac70d646b150718a72076a413c041104d071e2e081c68a1b14b42864eab867e3aaa41dc03f107538b619a8e2c825f150c097480980a62022396c06b0e593d5e19e8f0a8593015416447a18a923d5a324c0810f4118ee385834b03ca192431d851f08fa1662837c0cf20aa1cbc2f186fea0db0d7c7c0506b89fe158a832c18d1f4a03226b1c5511ac53dfe0be85471efd41861b380dd0325417622c851f20b717a426882449c1b0d1c70650598a2e063a300c1550c01415e22e85150abd192e20b85450c961132799c4e31e6541561b582daa0a7051c1b182dca0a319ac067504f8c96110a823c361166d411680b8ca688830dac0c943078876110428f42bf806e16843a542bd857e0c1c15e503b806a168c3a5444b80be112a04dc59d0135201e40b84030b6a3f5440390398a7e105c7c650338b72423a816c2830375409e13a8656858701b416141d983b2075280fc48516cd3d462d78f5083c701b40f14f5180823d42227c83b0506113a7e1c0410b5e3f0a7a8cfc91ea23f0a0f1c5d903c508be026822ea0371c8c80ac37b0ef9404e15a84bd1651401e02888b6912f015445b469d912e41c2305c69d0bc2182a802c13708b908be2de822f03913ff6123845c90031a742d88800916f089c45b4ff581a2116a441c88303960a442554ff18b3a07c42fe4fef8f4e11627f1c5f91e961f127f0c535066e1ada3d3c0810f4d182e2d8860a9fbf0e1422c4fcf8b9217fa7ddc06116c707cc04647358e6a2d8a7dac75716213ece1558a2095cb12e45724fad8cf617ea7d4c4cb05c13e9e1c284608c7f12e486b8e54838f0a4c0e346378c6e18fc2cc4fa59e92012c7884153873e10520a8c15102a600b27d1c383070e111a7cec63d0c6a16627cdc6c70d9a16627ccc3631f2f05540cb4f918a9a153c5a54f8b8b1215f436c4f8986c6051c0c94f87829206527c0c149032d3dfe2df84a521da02fc0c74f778a32136a79ec4f51e793dc61af836b0f053d960cf88d29ec73a3c69983d31d613d7e1f283e31a913aa674b8d2107e23aa27abc34b051538ae2a48e2a9e2315247884f4fa0be0a6a7a2ccf11c7207c47014f178a923c5a7a1c12321c93a7e1a18e9e9e7f01ec122466d8d5a08a21b4c66d06d13cf609184a89e631d442b24f2b829605ca1b4c36905b13ca629e8f2c9e2f048478847698a761da42b24f118696062a786c53b20753bf61b087711d8d3bde3bc85668e7f080439f4ef388fe0402776c4db1dbb144c2b04ec786720bfc1be4b6180f20772458c14d0f420b7a247c48f1161173e3158b60850f173c1434eab86c21dac1be4e9f8242061a45bc5bd03911a0e199852b0d7a1a0c45b8e2c915316e445486509cf716248544e638a621ada320c6b104510a1629e87710ac908563ce87df04290866196826905da06dc1428641043138f62de81c69c671fd41864239839e08e2718c53d0ac938be10082169c5b18b429887209c570d2c7ad45098a621422444c417088d1f8e1a58f0a8c83173c3f1448f907a123a31cc6410c721662443c3550dcd143619886bd0d9510de443868b0a1a10dc4444de38692378a714c1cf1c91389e32d86a49c4716ec8764e1f9e761b2a70cc3711e5e1ada706c53d0f7e062c02580b7022600b26f1c53b1bc537f62df817e83bf077c07e867308bd37de2f381de9bcf11ec0804de38ee636b26e6cf490a9208b47ad4dc782420a7a6dfc3c30b310ae60e782b89b7b14ec2b24dbb89f2158a6dcc4f90ac136de27f85609b6b196c4434db388d61d1a6d8c7ed0fed36be29e8da89b5b19147ad4dab916a19fc2ad4887910e1a9221bc57b086d36a63bc8564901b1c2437282691019369e35686d89b4b1b945d1412f825e062a6cfcf450d9535de1c684e51d3d2036406871c9ac71b943734d5984d21e72295c32d0a5602d46a7c1050301210e42188c299d717040e34cc3893e195a620c051038930fe05a862d19ae35940f98d76987b16dc0e34c01838e07142be801303c12da629e818c86bb0d7417e837c95cb017c1ee85d9011a3f7c1dc48178806205a521c041104a3d448464185809604cc0c2851e946b01dc78d42c588ea0b1245dc5cd00be112c0eb826906ae135611e87ed09a920ee245883a848301e412048538b6e214a457c5cd0bfd22a62c786d8914f1e743ef8216914b01340e448678b86219a451c3230d5f1abc11548a180a2170414c81ca913f013c167480987f2202244dc5c300aa0ac244cc20d0645186e30d820c911b00dc04648858a3e03e4114457f8b1e15fc36c48838526072a433c05521d921767a58fc8909b131c28f484b893a0ed2161c5c70585129602984a49073114c28f48358522072a412c27f1049209e2d78fc8904b16b40dd441988320aba400c5df0c151f6607b81968f5f16d4202860c8f5b0aa451840119dba00440788d4e8f4f17b40f0478f8436)) (q (ReplayFast.packedGroup 6 0x4d406882bb0fee1fb456b865b0476073c532423d867e0d7c1be82e906ba41b476382550e1609cc0cb8199026a04fc06886af064607fc58487b7165609a435f82bb0fee1fb411e8ad686133da418482629ccf151c08f90c48f2f1e5c6b14df79b2a03ac69d4aad86560bac2868f2f1f951c7e7b4826086132ebc5d58309230e095417e835f0ea60ba417f906d0dfa1c7c5748a29155a1afc0e7865b1cce37dc780471f95ae1edc3a98b2b0d7e09a438f88bf0fea4262184d187067644c213cc201061109de0bb827704f206028c3cf6904bd46161788b4ca3070d7c0cb5181935e073c4e3513599d638f41395053a0a6091c7c450c5817e06227e9c32b0d6d2eb6811913500592e1e2f48fd29707080419684c88e430cc43904aa184022a7a54eca9d170e2a843158bac953b2a7431390c4953b2e0c54e517f9e82151c39584171e72440a827c349209d45f61a483228e87057c0cb46ef8b7a193220cc74308321bba6acc3571ab10c365a6830d165535de3728d768e3b154438e517b877a104a8bcc3311cc52e7e02180c68e3f0d6c373871f0aa2196c5cf51778c8609c2186c2eb16110a1e143830ca29b010c0b8500b8d561bea55ac5df0b3122062a28643082e4532406c76720a109e613e82791102084a13bc32d04ed1ef63558f8b0df51ede8938ab506b22b6a185d1511699094623d84790455028e12880a286130d5c32d8551101909de3db87bd0f3a1f941858277042508fe1ac86e52016358a11dc23f061208ea8bac13f04550b5602a82d4a2e716cc36a4689809a1a228b8c0270032031a30dc3450c360df2361cb2b0d7f2ec43728ba08adb1b0c2b686bea2df007400980c8a2db15140ed516b868a1b3c2a081e4a2d3010c17a5037868622927b6d169008e0a6a452c121114a3a7a5c1c62d17053dae06e84171ed51cee2db85b30541161e2c785870dfd0e6e1cd8f6c8e370cd4314873b206e1c6a8b4c29b22b6072238ec6e50e39429638790a4a2cf012c02682a0965b2cb45a651658a7e3e328b1c41f215d44ee2a2864303b5186e89d87a08147028c30d5161a2c22eba592c5491c562c9430b80cea0bb4224386905ca2c32ec43ab8b4ca2bf1aac30886d2a2073cdc881515d853e456c35686d29b7f117422f841d1b7d22968ad88a50535456e14d85c1053d450e20b845d0cce450a7aac0a91ea945661008e2ca2af151432181e4a2ab1d448285153823a408a8a8c361227d453e1008212a29b076c223804f2055452e1b0876f1d8d44f689e8b4ca293065c33584172112053422c48278852209a11ec65b0479451e29f844699ff0d7c67f4e2d866a38b481b8216a28b17a437d512786ae0d6c5974cff81a2066203cc14704d6449c03c82e099ef424419140a58a3a029420e889899cb33dc67281f519fd450e22e86690b3218dc2df8446a283146c28b84a8a27f1dbc872513da1fe2ec282cc5db20b144ee14a8f10a13342640cb443788d60d6c32d8436a2730d047888295226544de2a48f11052a079289ac145032944ce2a48f49045a0792437c87910dd2c963859055019e178c592513186be0df2897c5e70ced44b68118194a2570efc22f46398c72430c2cc507b8a2e41ea894c3d11a45449e13582dca24b065c03b8198a2470d0409580bd030d4486455911f9e26358a88ec1e914c9064e8118192a2371b4c14e51199f9a182482cc5dd0e9d34161de845899eb33d4682428986820a24112829120b1078663b8cbb03ea313a03cc5eb00f2078288ac24108813d363048fcd0bba3d32889c5dd0df54446114851ea21f408c1368322a21b09ac885c1472216414a3dad023032611740a287b4a1e3065c8788198a2170b842f581e100f2064a039c07321e92b1e56381cf164144262a88e26a11704d40cb47c18f82136267accf503d63522596d08b175d2b6656c8b2ca20f19ac3a746758fce119433a5105862e09b4881d023033143fe3ad8baaa1f305240b750f782520a82840c34121020a6a878c13f204543ae0f28f9b0417082c86150bda17a1362874c7251e6e3e6a592cf371f612b2e56581cf1649439633582d88887190c2214ad994ce073c56c50e380de01dc0b6411182c2065a086c38d0869000e08880030219437633790dc9bcf04a41368de6a1bb03743a450c18366430286dc14920c119d61c686750869034e0a280d2a1af01bc0494de7827e379a811c0db204543560ba8099813205ba824c4f508ee412282ec749082e036c82e40d9915a1ada06bc0d901ad433e0de81250541431e8298147218e07820efcb6103bd4336369829e908b21143194119823204ac01650938a7e424a865c39b058d432624587fea18f01e42204fa7870e3e9a1b7c26f06dd1a7634e883aa18b18a454850c3883a0aba860c26d0059420e29f839b2106129a377c6f50ddd42f628c8458a17717a437f50b7809e1052857c18b215e0632859c04d097542c6026902aa15f012c06450ad831a062c0259018a15307dc00650a782b20a8a852c26f0645428e2c0857d0dfd3f7e84082a28f1f0e1c7ef428986820a243c750a1809e0ac284ec6b10b31426e03981dca13304d415d50938736111a848c0a30419423e1448322a1171d845d5508986d61d3a377c6ef0b31085e31682168833082420c5087859a065a111c04d044504be1a1812e8d1b189c235868d1cc5) (ReplayFast.packedGroup 6 0x296c5278a51146611d46b1884309810026078800d03761f2c3e68f6120d20234004805f0212373a095c3430256013c0c3419181aa034c0c88f408cdb1514223426d84da19b2364c63d0c860ac20a9c01702a6014c02a854b053619b618f826f222114462a3844689473d3c15043ff8efe0ffc2a4866d03c90ffe3bf90170a92147a1ced147089a0e9c8154365882e451c8778458851309b428841318d92128a08ec36b033219ac3c7836b073a1c341ff813121ae012414484590e860472144c3ff1c0104c6335876f19a20e741ff8de701b603741b2908906d61c347008459082e0a240388131093a126c08882a082633e04098829709ce261e4ff819d16910a5e0d0819f139d04c63988e1b02610a260cb84590a2a146406e878f023a133c094872f02c212bc364825d0dfe163487881bd19ca2612098c19f130d047628a85190952129c098811d052e0a2270dc46d10f5380633587b5a1120dac3da4de78f1e42241b590590c1a161436885b50f6a116428c8515095e04c48a947b5829a065a1ffc66b0f1e42241b5839d07fe379c7c0872f01221ed42cb858d0dfd0ffe1ce83ff1c02384628084129c030ffc1ce866b0f1e42241b584530a021cbc20a8e2f0742165c87843ff86d60e740cb866b211218141ff8459201a14647c081290a0205d47ca84aa87ff19ac844845321de0ffc3978e2f0d9204a42564df98a4e14a429189f890f73abc76583df1a610d960ef887b06ca1d3a6eec5bb02f933be2dd90a099cf0c5c18782a286530ca41958a1099c7049402b49c180ea21a60238092873b0e743d14733808e435a146c28d211d1346386826b10d1113e8518f5c8833067c4e0439f82da0a440b9439d8d421a7c3b3876f073a10643358459082e03741b5878f0e1a0974268839f059e05f42df86b0873f1c34335878f06d6037412e84d106823d0420c90890e6619e41cf81df089e34141508ce320be3e048514ce599de377467381eb03ee33926eeccef03f207bc6724ce799ce07c46fc4cef99de37740f381f319c9377672481e91a1933be7088e0103da33ba682c125022a408a227c78f01ba097426883411e823c1413a8fbd0222065c8788f8102b200bc02b90a3217209bc82f85990b8a113c669c1a11e79113e398844f19a6168c0dd87c70f9221f443685fd08da3b3c8738ecc99a7003471b8e1b1bfe38842d082c2889f3b2c71a8d3d1bba3a642278eea8e631cc466981eb03ee33f2669cced03e237fa398ce351a7a07a472e44d186823d0410d81bd221d106606e866b08b2105c28c8f05211209741a084191136134439886ab0b7e1b4a398c89b0d620ac480e90a28d630d0402780531fbd1346386836b1e8209ac84386f50e620a7220cc70d06d60d047a0866b0f1e104404890f0873f19ac844836b04d6421c37a90c6873b19ac844836b19a21d9c38684d101ba0dac3b7825d22921c341b583411e82114c33590890d3e1e3c68286b1073a0e7c20c90231c5e402413686ab04364272358c3411e820b1c78080c119a5134622985530a9620e426886b11e7208a284ec115054526160cf81a1130942661228589045113462688838a03b052427d84d8a0131d3c85290ba9fcf16242be86d29f4306b40d985970b0a446a7a6c3430b1e42448524f3d968a13a459b4e2f9a0a42ec22c42b986ae0ae2227c3e5089d36c629385250a462df26bac5130201118628c846099c70a7c3558cd5a2b64332669c26d2045334639787a301aa0d0c386836b22fe065c7b4866b21123d046689123029243c42ca858b0dfd33461b5819721120d0c3868f41215e052474f8f0921460324106801b214a16642f4900c969f007c00981328fc338bc3f08e26964b3f342ed901c95b309a45c14acba08231040c34ac79e161b6250fc36105b5237e2e086d48613150c79e42d381f60c8a144cf41204508f61b5870d06963d04592415182a2237a103c0bd023e061a07dc2d301f5054611e9055019e178c1b582070e1a0cf47a091310f46065c49e83090512448c06a896b059a054488287cf214d24f682a833d22620dac0cb82cd0f46033c38680fb0646028c85c8159030d081e10388df847a3d9c13146af8d5e03bc0788cd28d6703ac69b46af9aea03ac68444d591be067449e4207847a1abc19d836106fa1acc7638206857b073c11d8db10579081e11e86af09aa415419d836106fa065c16680cf0bc61c347a087a3169e095407d90b9064641b483781111f7a04fc0ac820704363e542c08595175a115c02b8f4d08262b1c5338a1f16112b1e07890a91fcd299e67d80ef19a1287e8c08ad916da022c50f8acb074e2b1c058846519a9287e35e810519c5135682a833b06c20df40cb82cd0f460344067865904aa28dc4c58a1f0d663b1c7d0817706ae299c51481ff0e0e0cdc13484d49f7b05740cb4fa186c21c34869906e8d670d8416d83b10bc60cec386819720da41bc7ca86b31f7a09ca797cf37213a147a780d0b9058d353e22b840c969f3e8488a4a079376067457940fb81f61c723dbca07033a2d3a38ec6b304551abe11e83099ece097a11ecbb106121abc6e6823d0e3d1abe357819d14091afe1ac86e50e3a402415c42bb865e0aea357c23d16990aee2978d4e847b0c2419f835d230e09543db8bab0e160d7c836837d05d208f410f832304ce2cac35f81970332))) (q (q (ReplayFast.packedGroup 6 0x2232705c59d1f59380664483d317bd379e387870d2225379663683db18d1127e24f86d29ba7374c1f383ed18f5374e63e83e31935373e6e783d707c631e26e7cc8b07a231ea6e1c3d7193535de2cf8ca299df17043694ce398ae01b46454cdf8ac2405a669c7110e1e06b41c185c30b3116962d2848508520e42668c5a10b3e32125a7c5a107a240d2533c33d030d1ff624285ab0d8107662e681d88ff714e42b246e9882e3e12344c2930d1115be15482f30ff61ba440a856e8dd31ff43fd8891102a1ba2528cf250969276e13e827f1bc923ce47988f505d623c24e7c225059126a611290b28bb317647f546e98d8215c437449979fd206ea4c2c00d1ce6260e1418dd29303385470584851c1d259668384851a212566898833b04bd253e236846916b9252e5a7843c917722ec6788d0f03ce340245dc8bb03e607b470148bb9c2607a47254273867e09ca458c53709e23c62452c33f0eea110a442c2eb06e11f2e3398458891f143435e848e8e870d2489947318eba43fa392c1f720751b2601a8fba8c770cf489846398a6e41aa01ec03d205918060f888ba829f152431d407780ee053a146c29120f60a322aac5830c1913a6266820888bf34641f18d3c888b11144a784e31295111627384e912c90a2608a8288883f149c2948a1087ff03c40748cde873f34e40728dc2873b147422e420980fe09120b8c01d0026031208cc5ed0b310426027817e81fb111467740098d320022017c599041218e2004c0090d9204742a9802f01fa211c08c839c81fb0024364811d0aa603f4084860081fb0024423800908be00243a4802f073e1b242a9811d0efe19147d386a104ae117407e8515053214641258f8902e233941ff83c32016412a1ffc6fd14c6297c5248a6f147235dc52b4171835a06f40b8439f8012117c3648553023a1dfc322802f00120d0422e85150532095c14980fd0d4244dc2aa402f80121d24364811d0aa644ac22e85150a3a107420f884706821dfc322839f005e0ffc78b80c68d9b15f41224601908e1dfa14cc34503c903f607e86010c9105c61a28515083e0794069829902e10e7e1a2839e8d93002442386b19ed209721cfd0e903c90e767c38504852f009400b80c880131a64004426f8a920792052c51d08b10026004811d0aa6029414b853f082e04bc34f839c814b002409780dd073e1d4413783390eea0d7c350825b01963c9c28080a516c21ac2363cdd702f63632358c6af033e1ac436386c9131226044c1873f13211b260458d3303de299a363c9e1132e276c39f89a88d6311a423689da814b065c06d80dd04d63e6405288b108b109be004811d0aa609ba1ffc1ad036204e21cfc009023a154c17f826f8efe1a7c8b5413184de04c214bc10904b61dfa14ac3eb1d1904663bf81098c8a45aa004c10904b604241a08009023a154c3bf86450232105c2a291570cda1134366804f21d9046608482570d42154c08e877f0c8a0d0400480d50f1e0464282872f1e2e3e045b08319052a04e4063804f07fe0f0c14b898508da00347b181eb03ee33ea14ac78f01b603540d681bd052a0a2401641198f1e036c06a81190e5e2d841cf8555930a334c398439f835a06f4069839e82330d0489c91331e22046414c81af19ca240a251c3890b2a162c37d84de86df14942918b38856316f432a428988fe0a22084c2b10eea0422158c009023a154c3bf855305fe0ce47d082b120da1412158c175052b1e3c682424b80e205f41da85bf0541090e2a48f49013a4192105c5b30b6e0a72095c12b059d070e2da90ec83231b945a441538a52149429189e28013064412d81910682054c004900d023a154c3bf864503ca1b343508411010e0ac20dfc5250a4625620c8c69f0aa60474004900d02a6064481586a1082206fc3bf833905920e0c0ed837b05623e842df9105053906fe1a286c903ca076c36682b0832300248068f2c82a700240a98341037a1a842088413009e014c09c831d0632044414d415380121a8420883a300a6015408483390eea0dec251402f8032006c1a28f9b03c9002600486a10d3e0e14017837b04b20ce43ba83751f4243c43ba87a706720ef42298553032e054c1fc815b0322152c163804d19ca067c4c7419184da45720a9c153082900be2a9811d070a114c1df83bd0d3e1a84004877f202e0d1401780dd04ba070c1fc866d1ffe06fc11881910632065a0dfc553023a1dfc1a2869f035a06fc10d86390d8e0794289836f0e5e1bf20e1c69f0d4200242a9811d077a1dfc01780dd082a154c08e877f068a405c34f807b08a60e1412e81c301aa4304105829b053a1c9435688848417154c08e877f068a405c0c8819702da0c6414a8d050272455c8b841c3844a45b444d402f868a0efc2298385003200bc20a866d07fe092c12b82430416032c67190a5038616621ffc12500320d1412e81bd00ae08748618f9b219e0a8c18b8110805f006402a802f0213037412e402f868a013c358823104123e6a004c3430d3e0ef41df8453070a04742a980090eea15241ff81e500563e6c87582af04120972004c34302f21a841de83bf07660f2c08e875104ea154c3bf837b04b2096c1ba87a71e9a1be409088a50f4a3a7c0ba816b04d640648b384e1026a00bc02686d30b363394004810919f634e468484c1855628e2084c55508d2) (ReplayFast.packedGroup 6 0x3f741298e2f0aea16dc12985a7071e00fc0818fdd06ca06b42d58ecf090645041cb881910463f1c311862117a2102c0af839518521cb4652462180c202322d5c1030e221c3c28b870b0a3612bc6518a490916295c53089010c4e16643028a5c8aeb094c1c7803f02063f741b285170e16146c2ba85c1095e16ac2e586211946122c5308a4f0c4e1ffa310c3bb1e963df22d5cc9d196e10a42458a4e8aeb094c2d3838f007e3f741c083650e221c3c385870d035a15d42d58c9d0852296447e88fb14b63f2452a86210b32206433e85c5102a32d44308fe50bc6316c65c86e1096916ae2ba82531fba16ac214868514a916ae12985a706ca088c5f885ab007515d612985a7071e00fc1b2870f0e1619e441085cb0bfa1ffc436848309163d641dd8574904319e412985a7071e00fc7ee83b306ca1c3c0d68c9d085228fc47e8fc90822207402388790392083c044907f1969094e1c78fdd06ca1c44387870b035a094c64f85bd0c9a19e42338c9d0b961ffc241848b0aeb1b4c65144678e221c3c8358a4884a7094c2ba838f0206094c8a083b306ca119c2f8840d1482121c2458cac88cf0e3c081825322823f741d983651042401c2458a4112021034523907a84a70e3c7ee836508ce21441298821200e122c5208901148e41ec6594a478e221c3c38581ad045e16f45f985990c0a1932410c42b149e122c660904b104232da129c38f08ce21441b28253169e3e1480348518e1e1c2c6774467871e040c7ee83650a2e146c25788510a3a0ecc22c81ad0e1e147438883650766170423388df08b6090418d870d063e3fdc5318a6f0dbe1b9416f8a3888cf13cc27888f9147e29142cc8467148e19a422c4ff78b821c443858ff7203b089c32a4ff78e1a32cc147801090a3120c01f85a1072e16ae7ac886d169d0e3e2d580ef0b5640b41c78fdd1c5e21427bec5cb0d0a1fc2428cff709060d9480e822f17e6172c7be8850a03b40746595007998208bc5fc4ff780a24164717c42914ad16ae81688a10a36145c1c784a700a23f741b281ad194616ac64e85b7116e327c717843304462fc2717c7110e1e1c2c3868a3f14b223f427e87150b32329c302877a8b5740b44508ca30a36145c1c784a706ca172c8038c9f0b562fc40b28e2e8b5716ac01d8f5910da3fda835c60520d538be7ee83b306ca1c2c11182250b6e10445258a3f0c5a28621c7c38f205a01447ee8e2f17e2423e11281c520eb04840654e2f871e40b48038c9f086640ea01dc03b1c5d0e3e816903b085210ac83a838ea10f193434780a4a0f716dc1118bf4a0eb014482cc5b704464162835c9050b31416645b8bf4871f10ac214836520b241ac520838f20ee41ec5f98bbf00c241d45a7507b845e31c4659874b17ad41de18d8157032d41ae1d9840d02ca1042428c85117e5416645083b306ca1c2c41a82910b7a33047f581630821412e1d980a4a05b3064816903b9fba295a816c429085630741178be2a03f17743e8501d8b963df442850098e1e1c342f582cb0df5334666885cb212d3fae5258a410d7a288a7f4c31b032d3f7e436809a8aeb17042ba4fbb8dc243f242ec7110e1a0924897483580a220d2427c85d109d1d2e0fc80370e9521a60f690de8aeb1c3c38588a122821b4a1b2c3cb10d20d9403885751f760f641e98c7a9f772f441e68bcc8aeb21a41e5836500e215d45e78c7907ca322a1b2cfbb07963f741648cd310ce176c307864706c93f7628e8517089208bc2234fbb9f7621a42ba8f199e322f527ddc8690aea3eb67ee8bd107be322a434c86900de15d4710c51d08b5370e6478c7f079a3272434c3cb10d135de1f683d5191d15de6468dc3195115d61e58577138215d22bbce211f520f2c2bb8c7f112701c4319c51d0a2e225c4e7844c8aef38841e583f107e615dc31981f118f606b42e1811918ad18ce63d8cd30bca328466985c50c66382c2f9463380e21084164820f10da42ac2f985f58c2619ec31945f3912e327a2bbce21070a0f2c388851d0a2e06b42cd85f502322e1c62b8c7b06360c7c16a88671aee0a4c24d82df18da130465745759c423ea41e58bd5179a0b2403885750bea16742f98bd70c8e29aa2bace21179a334c2f28bd90796219c241807108420b5413a82c9041e3ea45ea8fbb0aea15dc5e883ed0d022f4c24d8bdb0d82224c43c86331f593eee0d68e21179a170c08c8bc919a617945ec83850a2e1c4428e8b8717ba3ea45ea8bd1034e0f2c433848319a6171416a827507da2f4c24d8bdb0d4e1b0444788610c263eb644b8bd69c4338841f183eb079627045e84e219f5238845ea83cb13813ea60d685b715693e9e87d8fa90c91223602e888c9f0b3d2c41d4f6198de319c63a8c130d0a432235dc03707750466388870f070a0462317d0ab0d7618ba7a7c4a7203d132e387870d09953d36387870d22893cf65e883ed17a5132e2f484cb0df13c9e1f58c7a91bf1c3c38588de9e4b3d2c45748df8526237a78ccf19191d1f46387870d0df21bec25982a70fa13c661ec8c9c8fa31f442ec4ab58e221c3c1c28ab49e0b0134112901882830f7c03081409e030e145c34ecf8e1e1c2c3694e5d8b861c3c3858e1a9c9303c462b4e37a0ee437a71ac681193d078e388870d0cee08cc0f14e2f88663f22710c3e51939386e24d86d29c2b03b464e488d87d6)) (q (ReplayFast.packedGroup 6 0x70402381c9044a011c0e4820f0b3a01341b281e317da10bc04d886f0be9078e02381c9041e171c2ce804d06ca10a42fa90ab038f21b443241c1808e013433e861306ca31fc2d3842903820724111820f0c3a2fca0e0c5c1038210044e041c1996e013463f84291fba145c28d8ca9094e12145bd41ab8b8a176c2ee85e11926325c62a86130d4e069c43041a99eb23f7a039c4cb0021019e8468f4b1f7101367ee804d0482327a026c04d18f600fc6458fa9193a16841b2824f00ce31ac01f8c8b1f5232740268c7b0b420d94388870d0bca078c03986790cee08941248bf118ae3c9401d4073809a00fc6458fa9193a019c63581e318f616841b281c70ad1019e01f8c8b1f5232740338ca3009a083c63d8bbb06ca1c140398c5721f6020415382cb194a06a43d48ca08353172435385a106fe184c33d809b208621b443587390e6e42ac7ac90fd21e617d431881a9000a06ac375842308621c5c162839680e700fc64580671946013463d81c100e5093e65081c7013507067d48c9d0b420d940e081c790da3d6401d85aa838322bc0f8816317a101ce03981c11f5232742d0838506ca0c8428e831f0a3606b460c883b1eb221b404d88af194207c45e88457044a01d4053815d10bd01ce7d48c9d0b9a069c2d0837f070a0d94388851d0e1e145c0d68b87106a16646528c190bca1a9c41d89511941019e01f8c8b1f5232741c28c7b06ca1c4428e870f0a2e06b42e088a102322e1c2cc8c190b8a1794650867b11be329462b85a106360c7c63582df03de0aac71b8a3100c62f442008c9a809b31ec01f8c8b1f5232742d08fdd06ca0c54385831f035a01345f88073193e10cc01d8f5910da019c65185c111420bcc0e38ceb0232296450d8f6d18ae18a47f88bd083c707e40f78bd1105a315a039c7110e160ac2033cc7b0e1610cc5c68c7b0b4200ec7ac886d013632842198715194e2a4c31486991715013601f8c8b1f52327463d8fdd06ca08bc0269041193e072413a85c1194601cc1488c19091620ec033881f112a15b43138629152501ce7ee807280cf168441d869d1eb215c4424403f9fba019c01f8bf1076614743104073809a07248208315063e41d48ad403f9fba00fc0f18067049e32741d9828d048201cc64f85a10b960d9428e803b1eb221b43118c41052231ac0f78c570136102c65046238b4200ec7ac886d0866328c28b870b0a363064257848b151a2df431485f880e7083c0f18067049e32742d08365193e01cc65086130cf608945f884330c3b211401d407380ce01cc2d5c22517e101ce033824f193a00fc1d9851d0816315c0f881ef17a231ac03980e118110a362d083650a3a17041208223193e2fc4219803b103a21e4179820f0bea32842058c5703e207bc14642f38b8207240e3804718d607e45e8428d97a23ebc635424f8766214c0524067a096214c03341cb8e221c2c347864c80cf078c0e584290856093c33c8fdd06ca09046598bf504463c142e08c0d19a2019a127cfdd076614741c7862117e9072e82581e31fba0a340e5838f1966169c1b2885d18b60bcc782861d17e5072e146904b1fba0ecc1b287110e1e0c54385870d063e16ac5ae840d0822011c179824f00e619dc2be850102ca33540e545aba0960a3442e8fdd071e00fc1d9851d0d0a31740f881ef17ae31c4039845a851b16ac825803f1fba0ecc28e840b0c4618941468f0517d207c40f78bbf00e62faa146c3210636300c5f081ef044a3014820828d019518961d9851d1fe9188e1d9851d17e6188602682252032116a2d5c6792096078c1d983650a3a16f420585ab1966316c2d3861da1a200ea2d5c1e306ca16aa2decfdd048116ae2e585a11fc515d611281c51e5a032a1c7c7110e161bba0f1cfdd07661c4438581e318fe16dc1c7908719010e3e0f18c7f18f60ecc388851d0e1a0e3c33c867d1906176c33b8467849e116a1c7d04b03c631fc2db8c7b1fba1c4438781ad0bb616641c78bed085e1a5c4ad438f83c626a463f42f3876638820f1cc7b1fba0d942e581e3180e019c30e88730482219464042418e221c2c17941e3807e0ecc1208c6703de078a120c5f1007e0ecc0398bcd03e2078e6298241014901ce023806f012605a4206406780ce227201fc03f03c62fb40398c1500a23f7484741e3807e078c63f8073182a2284642805118f63f741d9870b116e3204217868514b2295438a8c890d3202920f1c03f1fba0d94388870b035a16dc0f18c8108ce1932039c03f1fba1c44385807319020bce2de901c80e700fc63d8fdd06ca1c2c0398a4b147e18b42178a19044a2fb2039c03f03c631fc2e5836518f60ecc208838f0afa17042ba8c8700e61f446294073990a31fc2ce86850bfa21c47c78103006601cc7b082a705020bca2bac03f03c631fc2ce85cb06ca31ec34285fd10d63f741d9851d0e161c341c0904b18a6102e120845a871f078c01f8c7f0b3a172c1b28c7b0d0a17f44358fdd0e221c3c385870d071e321c825838118a624147f243819f8e20541c081a7096a176437186e510c229c43128a5a871f00fc0f18c7f0b3a31ec388870f035a24142cc85eb0bc6314c1618c8283c70d940d685b703c60ecc388870f11f21664129c5db0149078e2db803f18f60d94388870f035a119c129867d1906176c42e81e318a5094e8358a6a807f) (ReplayFast.packedGroup 6 0x8941e783e707c23ac2112c3850706089474383ed1d0508961ed83d51d1d08161e5858b0b060e1410282250c1a3aea112c385040a0e0c74283e31d5d08161e5858b0b0618341c182051d1a0f44765420587ae0f3474c41e38796162c2aa41cb8a723e8a0e3c3eb225107062ae8f3683571eec41e848c81db19ac22c40e38e1a3cda04dc043216d02062d68041132e1ff202ec05d010102162d185fc810300d45b14055866a18a429386b6809b29945d585f716d90016020839680070014040804d00aa326c0028cd306ca000c64e8fa90bba17840424003809a015464d800519a60d940018ca10bca179c2f180859916338c31f8ca48007013404288a11832001416a827506ca273c44b8bf1193e026c4368f8302f6000a042c04d00aa326c0028cd305aa09d41b28ca30b3e021465081ab009a0d940028cd305aa09d402a8c9b1946167c18a80e3063e0a7c2f885c510da224436086a7194a17a464582051852055c209889281c7015400282d50b86145c28d8293106a12ac07140858bca179c2f18c8b19c60214652407385ae308a02ac04d00e6015465140739cba001202ac055000a0b5418a831f0d720a7c24e80e280ab013400285c307060d94388870f00aa3f940398ca101da06ae04d85f281db013400282d50526328c0398cd300aa17ac652859f0d4e09d443688910d82020624180e280e7001466980550bc201ca02ac055000a0b54149808100e6001444b804d19a6171416a827506ca1c2c3868ca318ae224c3198c9f194a167c353840707f2226c5e88c8b090607c43608381111d02060028405112501ce0268c9c80ab001466985dd0bd200144498633080e384444d404d800a01540268407112501360028cd3009a17a40d5404d800a334c1b2851b01da01345318a490782135a026c00500aa013444983fd014901360398081009a001466985e7112e31740f78c7081db01340028cd301da071c2f288970381071e0e3804d000a225c65e40ed800a013444b8caa80e703b402a80050b86145c28d8faf00e5071e0e38055000a0ff44e041c78cb202920e0cc9109720042076c00501c718cc44d40858d4e39547fd86c08103015402680050102102444b8cb280ab013400289cf112e2f5c0768bf4809b00146698085000a18cc44d88930a2e1b5c002863300aa1c2c386877b009a2eac044c4691715015600286331136224c28080050592096c02a861f0a3a145c071840b0111038e002805519a6038c0d5c5e3014906a628b8cde81c7001402a8cd30b860e0c38781ad20fe17ba02ac0050c66226c4e7889301e2170c0d6811907f20ff45e48055177e2f545e5842f0381022666f86a2810b3ea412940819126001202ac0050b86015428b851b110501ce41a84aa809b1a143438cba807f1a1433e8cb4800b00fc00287a701020892002c073007e3ea4002804d1fba039c0768c0b1e0a2fca039c073000a01347ee808518a607c481d842f17da3c140738c06810b01340398685007e00147ee836508521aec7ac886d1fe202140fc8c5111be21942e485c718c6317c26581c6810b0d940028073009a1a1443a86ba80e716f40268073190210ac5fa80051fba039c7828c0c80e73f74127803f1f523f740f18005006e021401f8fa9009a022420a8fbf1eb221b42de85a101c60d9403988af18b901ce2d080e3007e0d940d681190b823304839807281c700fc002804d1fba0d940f8824118ba132c04087a9002232f42e486810bf1022601f8fa9000a3f741b2851d147e090465981f118ba1e9c04087a91ff900fe7ee803f011209046484089807e31e40448c8f009a001404284111fba0d9428e84290d7628fc7ac81f110da3154205809b19250226002803f18f200dc0268fdd06ca06b42db80e31922169c2148fc9103a21e40d5820f011206a464940898cfa02220d5c03f18f201340718c910852001401b83650b4e3f2440c88150b6e0dfc388870f035a30f425d801b0b3217742f081ab192e315464a8869052631a2002c04d1fba00fc0d680050b6e3ea463c80e3192210a405281a98e221c3c2ed895f0b31038e01f8fa918f216dc0268fdd06ca1c44387870d035a08bc1c781cb17de1a6c649842b1932257c2cc85dd0c0a1cd464b4005809a00fc0028bcf035203bc5f740059fba001412480e304822f5a071c5bd01c62fd40d4c0471fba145c2ba40e3835216f465e804d08ae038c60641a99fba06a4127c241190106a61b285c7009a1a042d085f910da3d643e28075008e0e147ee81ad04820c5428b8bf5035203a46064249800a3f740f1c2411965001600281e2844b1ea4111c2470739078e0f1804d1fba03a40778c0f1e0a2fda0f1c31b08ae06620e3cc610a2e1c2c28d84a718b212145bc8b7d0d321c5463241c183de295a002c04d06ca00145ea8bcd0b8e07045df82230f89070632c8fdd1e0a0e720d4c09d1ffe00b4089818a800b07042e3804d0cfa184c7ee83651382001404d886b10fa06a46038f0501de2fb20d4c663046608dc3d38c52800b0d9402681e30b8207042e38401038e0d940268005035210a42ce80470cfa3f7418f90ab1eb202243e28573041e2fe460f81c502c6371c06541a983521692002c04d0852171c2ce8365195a00141c882239eb2071a002c42906fe171c2ce867d0c260d9404d886d1eb218bc00283ba83c7))))) (q (q (q (ReplayFast.packedGroup 6 0x3192190c2f5199e02b45ef8c77051e32c41058003189e06bc63282ab0e8224cc13e83e91842129464442f58416379a147c20b051e379c667428f803631dc1ac820b015a000c388870f062a0c7c190829d15f62bac49682ab055a319461885e109d2166464c85b51c01082e147820b1932192418d8f968417006c14781af0e221c3c17a8cbb0bc2082c2cc42f58006313c056872517bd0a3e1538c770006313c0568bdf03e600d418d870d063e319416f82dd029a326425a87d30fae1f2483488250d92333465882f5099e06ec14785a31975082e63b8003189e02b45ef81f3062a0c7c2d985b504163334700827f14450e067a68c988643000c38783150e160c7c19043598006313c387870b04ea09fc8b98ccc864316cc211917285eb000c627870b04ea09fc13e8ccd19863082170ccbb04630fb465341fd87aa329a0f0c86d115d060e2be86f8815b31dc0018c4f015a0b840f08cbb0b46060c66785c90bfe21b43e483c91842059417a41838036329c388870f03fa31940d79169105a17ac2cc8bff0462332c2dd85c70d02060c64441fd8006313c2d185cd0bfe21b443587c9102a0f240fe8c2102ae30c218ec5e30fa10bd665385170abe1ecc65842e1803602b463b8003189e1c4438783150a2e1c2c18f851b05ea31940f388f706260b8466785dd0b3216cc10585b5199a129c7f542e198ca31dc1708c990626407c667431386360c7c36f82df1f890bd68b4860b04610b8663b831b063e197c2698c3105c2333c1568a30815b329c63b8003189e147418d8517063e0bd463281e7062602b464483e1079a32c464c865f09a6200461882e1199e331422382ad085228ca056cca705ea0c4c63b8003189e31940f38049063a32c41ea80ad19310c762da8c770006313c18a831b063e200c83e815f072a0a6c4ed8c3105c2333c1568a208627319463b8003189e0c5418d831f19760f5c1f683e3193232c464484d320fa333c16f8ccd053a0aac13f8aea85eb329c18d831f105a0bd465d83d707da3264658815f1f4d0bd628e900485ab000c62782d518ee07cc0f38bdf18ca011417a42f387c2329a16ac003189e058c5ef81f703d232ec632813d1fd108c66628ca70006313c190851d062a145c2268bff046210bc1088a8881f303e479c830f0315094e23b84f1094d093e335905c845f0c74189829a840b194c2dd844883c71c2c386877c839b07340f18d8b085236020f1c42f08663a320e6cecd1b2e10ac74d41cb897e333a0e4c53d1e61070628b8564837f044489840ed8a9e389a071c76b0761033667a81e903ee398202acdab00a902d60b4815d09b900a669d81e91cb5008e1eb83f11a29006e3c780ed12d6006c29e85650d32038a00dc0ed12d6006c29c80e303961a442b2401b92be038c102825b01da25ac472824f0a6e08bc07185830046006c1c18029019a1a5c3d481c9016202d40e0842903c606fa05ac01b0b0607242c88655005203341c18d8f039a02d2127c0e301da25ac6d48204845f038c076896b040a1de46de4205845e25120f1cd831ad207ac6b041cd839a078c0f58e1d085635920f1cea30856366a0e6ce53085635ba05ac01b005203342c181c9070a0e0c47e88c91202241c4768683016a366c6c28d65090236220e0c01b0b0607240068383037e07041088911086639440f58e8e838335ac0f58d8c837f23f4483862d11d903b60d081cd040a073407180ed070e06fc17981231e220e3a0dfc0e301da0e040e081bf039a068449c81cd091a10d42a783891276138c2ad41cd81c619bc071835904a60704014801b018e0d642c580e3091a008c1af825b0e5e065c7b78559039a0e740f141cd8ea2038c12d801b0b063b1c0e680ed02c2057c1be8697067e339416a41e383c6093c6c54359891a10d42a781c10cb20e441cb872f06b21a94461867f0ab613840f1840d073b0d7c2338196872319640e0848d086a038c2a783911eae0e741af906d0e5e065c24f84670889127e2ad88571e261a941acc35b06b22462246c4690382257a233c0e3070a0e0c34b86030821094e07683870722094a211c49f05350e26071865910ae3c4c21142f387060e2409182f2870f25143ae897c85ab242c3aa890683830e1c1c182d50a22070221ac0e301da25f2211c6a506aa0d6c337891c85ab1a4c071425392fa1d544bb4205833e23520e0c19f11c9038e211825306c20704071870d040a162c2c1838507063cdc2a181971f02057c28286090821094e21181c101c6094c16a41c18846081421a870d03820b5221ac8e5033e25aa218cf5f1d51108e2c585910cee0e141c3846684a7094c3c2440d833e235a205c471129d10061ef8d1685ab415439782d487f3190c715439d8a4e14944b040ed870a0e1c07643978a52149446d43918eea38ac32288a50a920d2c0149064871f160c2ca86d5025e1b4a1c0c38502923e6425141e58f421a7c0f2437f8a920d2c715844306fd0d261a48dac86ff191483243658696063a179c543095d0b562c585950dfe1bec165c36b1f010b1673186271166174421a42b18f060542148c32b1c3d0a361988f3b0a19094e38585491e6d093e46b8949016a2432124cc89079a329a120cfab0ab508be0ce88e4840b160c102858b0c1108963b8856681c714f4071420583c60e141c1840d12ad078e102838503c6) (q (ReplayFast.packedGroup 6 0x21487e40e7800e255203bc0a5000e06a4000806900ee00e2042c00f014a072c00381a9000201a4724870d149a173400187050bfe21ac40a844b0cba080c6508c49177a00d40dd81a501ce0cb430040778e1a1b845ba4069800607c40fb8c34807300040d48007001e02940e580030e161c3401c8c4918be0dec2e6805f03ae20543be886b0cf2021201cc0010352001c00780030e161c342e3806900be075c01c8815001a21ac1bd86811fe21df434f8c4680d3029462b80f1000100e62e381d7102a21ac385870d010a002e33c90148003006c0f181a9000e003c05281cb05d2000c3828bd117922f645e28bb906f6069c2e686810b4607ac04282c310da21ac5e78f590f92205443e81d9178201ec01c80a9013a06e4005800100d206ec0d28bc3065a083c0a68bdd03a2074c11a81fd046609840aa869f048a2f5c2c6882700ee013c5e641fd8e0a1c3458e8b130e7219741b890fd10221aa43ce41d1865a002c0d381d1056609a40fe8fbb0cc107f630a8613114d06e60018bc503d61734042886b102a075c1538f4d17ba41e45e1837b0a2e405c0b085608073000c5e287110a3a145c3858bbf007206e40d28bd7041e1a7c102864e83b308dc03281d883c70c6c7de41a980663274007837b03fa06a2003c033000e32740f181fd82d203c45ea41e3993a32a41f083ef1aee31fc5ea80752109020604083f107c62f32040cf2717a1001e052800718ae02041f881691791001e007837b0636001c822811103c5001e007803306f6405c0f18007099605a40564007801e0dec80b81e307e2001c0b48bdc83c7145c2b04007801e1c341bd870b0efa1a7c1f183f105d2000c28e8517000e1ae40ea8447190230e40f58a3d14de29b452b8355085a0a420eac70f0e1616fc70d4007801e1c341bd870b0efa1a7c0e582e9031e05a45ed86a70b9a069c00187050e161c345ec8bc517722f5c0f586131c1621b443587c921fa2054003800b12f6250c4ba81a50376075439c832b06e209ec5c1881283970dec34c81e2831f000c2d1859f1895050679e83f107e6326a052c00f014a1a6442e413d9b9e370a052c097014902b67d68f18812f088c3d3408398b631541eb8c568103315c1f68c5880db120c32b406b8376120c81340339036003e0018c4f012e32640078cbb031e0b54610806b191216bc1188cb1079e0e6440c8fc70066319403685d91caa12cc0a08cce8067020404b8c99001e32ec0c7823119620b546108003189e01ac64485af079e0e6440c8fc701062f7c243851b0a2e12a409e80ad006630c40e58b648107000c62781e9096231948048cce80d7063c0078cbb0102000c627806b0f5e178463281e9051d01ae00d80971932003c65d818f010216d41ca8ccf0baa0b546108003189e1c44387851b1962135c25c81fd00d625344148599054a178463281e900da2f7c0ae8c31056a020a0feccb1012e07f464c418f9492003c65d80971932020428d818f0bba379c0a082cd09b21ebc124418f9492025c64c851b031e135c26f815f0415063e0c78a6284172f7c1ec8ca6831f003c65d8097193202042598141199e12e425f8cb102c230c20a0c70f0e1a177437c40ad8a3602b2035c5d907723194035813d186102b609e900909bd003e04b8c990006313c2d180ad19620f6c0a08ccf0972003c0a080ad012e32646588ccf09720f6c28d84d70006313c18a851705aa07ac0fb8c2118ca2f7c8b48bff031e05ec4ee41418102000c627814103d607dc632803317bd0506040900918ca025c64c81411996000c62785a30586329a0a0c097193202b4658870f0e1a146c0a08c650f12025c64c80ad19620f6c28d8ccf09ae1e320a0c3db0006313c2d181eb00da05046678fcf212a39520a0c003189e07ac1ed831c815b025c64c820b17be0f7c0018c4f015a168c0a09034815b02040018c4f03ee0a3a04bc003189e147405682e1197607ac0fb8c6517be20b42f6809708b90b8605682d51842000c62783150a2e0c7c28d85df20c63334151828305c23224257848b16050b8600d8c210006313c6668283063e0c5415187110e1e145c28d85b50f5e166465884ab091224a2147c16917bd02b60568cb10463020418d8110841705a404040ad815a333c18d831f0a3613841058c89046230c426d84bd0c92319417382b516320f9c1f48cbb102e2f7a118c20b19120bcc00d80ad199e082c1188cbb0bbe1c44387828f12a61662147cc8909c2145c28d85b31e9e3332118cc890102172403181591841082e10585df197608c4056820b0bda177c17a8c6505c20a3c5ef42f5999e3194270831b063e146c61884db05ce404a105c4e1015a333c0018c4f0a3643bc65d85a304163f3c435881505ea30c426d90790c92319217ac0ad21de082c040828f17be0b841d48c6485c3000c6278ccf1976168c7e7803510e641a402f808c851f0574040420ba1de0b82056c14d1fd102060568bdf0416020465d828f0702000c3928c4e851f333c0408cbb041602b45ef8003189e1c9464c90fb18ee000c6278bdf03e61304632408198ee000c62780ad17be07cc18a831f051e32c417a8ccf0642333414e827f0d4e2bec496874101020f746328c89193216d408c432180360bd466780ad17be31dc1478cb10006313c0f980350e221c3c2d983210b322ad42f08c9915ca) (ReplayFast.packedGroup 6 0x12c423414f86be45fa09ec3bd09b1046e3b88a1e823319cc3388024822f0244047800680970274025801a81ef0664187818c81cf14ec1a5818b16d23e940cc8197013a006a06bc5e31eb6185c01640d387fe0e7a056c6ff09a21be200dc01b146900be00d802e814b006c682409780362eb2049c01b01a5021600d912c8107006c8a14081803636fa03bc01b20fd01ce00d819280db006c878406b8036408a034c01b01ad019e00d8e0c80c7006c0a740618036045a02ec01b1f39010600d86368077006c7cd40378036046a01ac01b1ff100ce00d86c48063006c21c402d80363ec2012c01b0b31001e00d802c800b1dec0a840018002001c00280a5004a017c001831506361c3418f80311fd2053427484cd05be15f40af808110120a6c0ea8035144200cc5178a2707e21b94652403180060c7c18a8fad0be204f483e829d01060c6c0af82dd0062059403b803507ae2bac6348c97055a309a018c70f0e1a1bec37e857d09ea3f5a012c001000e0294035400f8a5a123a005c049059d0016002800100061c3c18a870b063e01a400d80050002024c001831f062a0a7457d803500a600c40d7800b1fd201f478d400b800a00040498003063e0c5414e8afb006a014c018801d035e147418d87a91fde006c01280d7033100160498031035e001c0008003001e310c6368c7d000a046401b879b10da00ec0a68c2b00ba002c5e9403b8006310c63681f50b463f3c65740378006310c0208c6d03ea168c7ac87c9037600dc03040058006310c0208c6d03ea168c387870b191a120481a827500c221b47ac800509061b6c01bc5b90109003e0498031000e000400780370b4600ec6338c7903ea172c81a886d10d621cc3e48fc720d20f2416b86c9182a30940ab8bcc8077168c01d8c690b96018c0fb8bcb105a31cc03385f90d0231aa033c5cb10da21ac7ac8fc70ae60b5c60981571845018e2e585a3057e40d40318bcb10d6304c0ab8fc700e500ee2d1870f0e1a146c0fa8a430076019c15f8c95012e01042d1870f0e163d643e480050376120c13a86db0b7232441dd8c8a80cf168c3858bcf17b6120481a827510da3d640368004807707d401d8066812f21b47e78789192d019e2399077182d00ee0fa84731486168c240903504ea21b47ac8005090641dc8b4870f0e16307c5f186db007616e460e40378006147428b851b1872202c2d08003186e0c6c0cc874b048e2f14397909a801f024c01880070002000c0078c39000630dc32484b3035e04642cd800b178a07e401b80670ad221b44388f591ef23f2427684690019019e001867910ba31242e3867b00ce311c2dc8c4a801f00c40d781190126001c000800f001602b404b867910ba039c641868118f5039e0fa859b0082290c0738fc30f9a1f24834886d1f723f3c2e38bd9199222340a68c2e81cf19e42cd870b041e039c2dc8653198e10842e3884e81cf147428b870b088e039c71a8cbc81cf18a42e7409796de1a6404b40ad8b36319c5e5804103ee02b4073869f0d3231c46358c730852171c3a240e7808202b42cd870b16e2217463985c700ce1fc43a28c7510da16e43e48c710c5a3f0a056c67910ba31cc2e3867b00ce31c42dc8c748127001c01880ad012617c42bb40ad87b60fb4645809380160502018c00700620504003800100d7017c52440318002001c02f83150a2e15840188fe902ae062c7e8405f8006017c0358c3680bf000c0fa81ef186900c66e980490132055c25280930006146c03a806f09b2017c018409980920262046c70f0a2e1c2c28d86d50cae16fc254408599560eec64d4077994631ac61483af183101ae0fa81eb18a1017e28d84d906360c7c16e8003062a0a746f281f500be01ac62c8c8d18560aa4528406b87b6325462a8c270ade0aa42728ae680bf01841ed805e80c331b413f8cac80bf325413f8c688073000c63a8c4b03ce3182019cbdd00062f145e5831b063e2f2416f81e71f65001e0198006806b000c01a8c3718960a0460840359fb609fc1418c12800f000c622800118de001c5ea81f3006a00e462d805f00c202b40358cb905a21f4c3e48825196e32741f783e51952075463f406b8e1e0c6c386831f029a17a416e86fa80c30004003803918b6000c6378c4517aa07cc18d831f062632e4030814d185a0b743d64061800231bc003803918b6000c6228bd503e6017c01a9117191d00e618d8197035e2f5403e80610c9204642668ca900720fbc64e403998de32a40018c45062a0c7c01c8c7f0b7e0a7465b827f15f500e600d8003188a07cc18d8473007101860018c4517aa00d463781f30e16323c03080ad011a1e6c7ac87c9104a32dc03b8c7f0b5e01ac86c407780061c3c18a870b063e01a625285bf05361b5201ccc1b01ee38545f9804b005a02740cc400b905a025a003c001193a000c6228c6f062a0c6c28b831f1fd2055c0af829b1836062c654856104fa155c57c89bb1aee05ec0a68bf3197245a462d82df05562ba2000c00f00061c340d480010b4616740c7901b188d0006000800f014a001c0d480690072392402f82a7000601dc005886b10e63f1c83480e7010a3132073c05f00061c347a686fd0966176461d8085806a0232005c5cd0e161c3400585fc80ef06a40528007000201a472481e101ce01dc0d480a5000239242e681a70f92))) (q (q (ReplayFast.packedGroup 6 0x1af45d7401b882e151c03580f906360c540cb801b031503e607c851e829f0cf40a741d7966e411c89f41d58696090a001c361067e151400140d781ae342c0f48e0e81af079c0f68cec8007000c06b404b8006012a08bc003022d04660018118831b000c0c641938006064a0aac00302a9063e001818e8037000c00d41d380062ad2017c003005d072e0018f2e814b000c05241bb80063c0204bc003012d024e0018092810b000c04240838006020a040c003010101de001807680e7000c039406d800601b20d8c003220501ae001806a80d3000c03440638006018a030c00300c10176001805c8083000c020403b800600ea01bc003006d019e00180668067000c0194031800600c2016c003005900960018024800f000c00341afa2020a2a0d6d0930a320e6a0b3c187061e065a099c54522ed047629e90b4819b0d6c78f40c5823a4142055cf450156397c0f48d42815707dc0f58d0080bf3aa42188edb07d634ea01cc1e71cc1009e73c8e4f03d6385a010c0cd19ea38240f88e3a803319ac3a4400383b216140d78597004e000c010825b00be1d441bd837906ea1a7c00c8f410a2e147400090af21263e8436d81fd0072240a00cc00300be1a7c010837506f20dec12d81af0032009c0628f410a2e147422681d317d62fa413c81e71205017e010835f000607642c68597035a45440cb805f033e02ac09988e7118e23a43aa906d0e5e3b1c46e870311a2233c37281b71c8104ce1af833d0c763d0428b8159031502ae02f819f000600840ec825b22a20d7c48a88eb122e232c3aa833d05a218ea02fc0030042096c489805f1c6225a202fc02106be0764001825b032e45442c98585003206b401380c500be25fc4b7890911d21fec2b389630caa057c0888c3e80bf000c010825b0032009c06281d904b202ac02f892081570d7c7a085170aca25a202fc3770672238c10080af00be02ac497892b0c721fec0f18e2d124d02ae100835b0e1206b413b8d5f036e240a02fc5210a6a15944b6402b8a4e36ac2864021804225a40d08940804307644b980211e520aca010c5850b2e076436a803f03fa00842b085390a7a00ac8b88235125a234c49b8935020a02c46ad402180061cbc2c6859709f21bfc123894103b208d40dd8020807f14dc6db40218e5e000c2c680210a7a36dc2b0850309f209142b286a10d32017c043803e80bf06bc0d6815b02ce05940cb8ce5069e072c47a88ff051a075201fc53d0032009c0c581d70f61000e4b8800303b225ca001c0ab00be000c0ec803f033a238c1a3820b0ef902ae00182bf01560ab411a88d3066e3da40d88659026506c606782a9026736cc3fd893481570764001805f057e164c2c283470186193405581510342054449a8627198a0aac7a040ab8b0a164c3268f290156189c4ae40ab8b0a165c36a8efb1e1607f202fc00304c900fe4a0800383b2000c1bc8f69007e165c837403f86760064013833d018a0ad42c285930c9e017c01f815080bf1fec0e983131b4100fe2c9858d0cee161432781331df2067c14140039ed2097c17a835f1e8200042c9858d1ed206c433b820f00062424477865b007e32f41168bf701de328201fc2d5079614743138f511906116465080ab007d000e7b4835f1e820bd40d880010a3a145c2c9858d0cee07640d782d100be0bcc18e80030c4e19f418f89630cb6247a18fc51d0a2e116422380ab19390c762c98585035e06b4326822d0892116405583fd19c90b461bd82d08007000c62e81e718e10c4e314891285eb1d4c0d8897885a306bc7a08c6505a2065c0f4815d17bd0bce16a8c7303ce317a178c2c900a212b2173c5f701160fda170c72320650b7e2c7865085bb11e4374426f869609ba16cc2fd0df907460818180838f0f8c0e341cb83a223ca076c75901d906a63b381a881cf072c07342538a6e094a16bc5b32051000e0018c4685ab000c62442d18006313a13cc00317c909de1998276842f0cb413c402f80ee00ba097c335042d04ae097812a836729ac3ac8a6e827b11dc279813c81af1dac06b80e2836306c40d9870d06c20c8a161c70b22f90afe3b08940856b1d4c4bc42b3846a2502157c5030ac108de281856683b3076411b8940855724fc238836706d60aaa11bc237034225a2156c4d503423d92155c947123624fc14ec54f1b6907961a5854903c907460e8892505de248a11bc0270a760a741a582371bc61dcc2219064851f13dc2b04237851e0db414e834b039608dc1b3874304c108de2c285971e522b1a0e9c23703a50aa649f891b0cb6251a152c4f921f10a76471819d051f25040ecc70b03b10a0e46688e10cb623a213dc15d02d2136a124c7551ac5091e3b69054837706ec4bc4237815e02c44874235833a238a118c76d20a1088e27b856684171c341b58f40840b15241b242038ea6389a099c19f026507f64b981e3925a1af44b341e18ef21fea0ecc35f03b107560d781ad03a9076619f8f4083af0d1c064413391ce18a4465402b803200ac29b853d0265075667288f083a7232c05988d883a30bb4178893083971c2c1a58f4083771d5c4b941b98a0640420d4c63505b20c3c18c8f5b0a2a0aba063c01d0026031a0d3c3bd207d06961b3819883270dac3d1806b082e3ce206bc0d705b5063e19e853d16d205540c5418d8de61bb40124155a306) (ReplayFast.packedGroup 6 0x142453c44858ea23d9c215c55308561cc43b28bb488c31d6450543458e16111c356851f068a01dc1e1846089032ed43af8bb688ff1d643aa8bb286b70d6c3848ad888f302cc05889a088e7458c22e41a789e6069a181c753060509de08f827685cf11bc17343718ec211ca0a1c14306e10b7638782dc853b1d6414e442d885a2cb21fec53d055d0e8e33c83a285a30ff41684345868a00ec14544738c4e3f4a07bc62b0d15029e0cc8319014e03da223c4471b4d119e1b28606889b2b843aa8ade889729bc3aa8a6c83d307a426e44498782182213fc27f1305111e38585411f191116386851e87830f042ee84dc886b104c20785b51f9907ce2c0861083d311f437d40d78092011425440398072035c21a81e903ce33e42428d0283d333cc2428ce881af07cc0f68e051bfe12146fd4039930200e406b81e912c900e67268e47090a390a013c027007207bc0fa8e088883003422081f503ce395a220ce6f03d6391201cc0391c7510e62be856a886b035c67e443388e211a4564443187e60f9c68b442d885a1d943b18bb2885b2d4c3af8b5688572d643ac8b5288470d0478a44218e660a6a20dc5df09b90a76238829c881b0d441a98ab6880311c423489e887ff11a44f540bb967a02c44ea403588d22e3a003c06b006a02ec00343f780e216d467243cba1121a6482a43c9857e1e12044c47101110f1657a8b570d7a2d121dfc3091bfa412201ac035000d0ef67b181c708023a0a01ac035101d029e28a80a6873b11f482640bd82960e7205bc0b701790ee60a584d900ea05b21d4cb3f16721434576439d8286001a1cdc143022605ba1cac4fb000e045c795438f88e200aa182c305040e025e7c083171f0e052406a809704ee3bca182d06d20050bce07380590eee09e408e8ba085bf160416f427980b21524073870b06be20dc7d281b18fb206c2073c98700b20ee413c80e7057e3d241a5853b0e163c3417981d5215e0a5c8b780a10a3e1f8c1578229213239ec2304279930e09e402c40e786ce039a105c01f0489020e20b86ad010506b68659093035a05c410540bd817a001a148c0c10c9504760cf89fe80b32e9c7b48059023a0a4429c8da900b20a4429c811d06be460c8928305027e0e540dc8001082e404428f84ff045242641c4ce7b010d0a461c48059023a1de4148817906be460c12d86391d8e032c1d483870cae36442b380f102be33621c4cba300b2047442380d1052205e41c4839517522e041818ad28713460c1af877102363bf483786390d560e1c2b3811102be44c419d80cb07520ab66c880f119b10a4602c811d031e27fa08ecf69169206745a482ad00b204744ff838f0e5e3ca4718801b118a1d4427f838707120a4403383bd05d62ca21c4c52d0a622dda08ec059023a27fa04dc09b1ffd0ab64c382ad07120e6c5a3875316950e2615680590efa0e743fd8388873b0164033c53d040e0d1c033818b003a09da156c2ad073a2d22156c3b5055a0e221decaab15fa1cfc53a405987720db47b4805887730ee45d0438f86aa0e3a1dcc1a116910ed61b5806d040f0d1c10342058e1a0b74102405996922e840cf805913fd0ec6048841480b30e7c12f805900360e2656983891701064e2a3870d0325040605b8513012e024c0804387960a1af45c84059a2a20e1a00dce670a8e006c0ca805901ed0ebe29f85e30e1a105c33881cb074a22221d4c3a9016602c44ce43a9951e02bc4f2439f86be0e7c03643a38ea21d7c0a8439f823e02f4533439d8ec22e8a1cdc7570ec22e921ccc4930dd10e5e29686bd0e410c163b887fa8607196c313846b0e8e1a2c18283031e3904be100812e872b2e8c3a98ba88723227c1da87b0871f0d4c56a42b984d20ae2056d0a501590e2639f8a9a870f1d545d4422d845a1b2a1c2c36b0e160cfc071876b20de028c8699054870709ac829438196c2077403e882a834b0d9c0d28197027e01a2025cf1100963d22178d1231d3e02740494121a2463cb474f81210a2602dc0498197062e040404b41bf86be0cfc3bb81bf0569053e1af870b029e07540cc40598172024a017c6450e1601642a2913b082e19b435685bf1f3e030403b802f21da0efc04341c5838a33ac1784315a112115c22042d58b7e05f2138c541006609c20d4c665035108161d283a702320b543a441a788ee069c20b839b00961bda07ec34b062a3dfc07e820486e3052c7a480bf817202fc00343658b6616c41374359878a13621a7cf0b061e3e02199cfd909210c861df8040863f02740b690e30086001a18ec2010199006e06a801a862b014c2528e2304dd03f607e826e851f1d9c71586350c7a0a3a16dc2db0e9e19ac3c243139cce0bd61af806c85e73c447a48fa5017209da16ac6e908f601aa168c0750d9a3f5215fd0bf1e923c4402587a2856b14ec3bb856285671e8c22b87b4855b399c1b5806c85571db4335849520ae157c80685e91e7d0aa629d87730abd0a3e0c6849485070b3c0be80130d9909e67a480b71f4a3c4413bc113012d099627b828f0ace091e29d877c848714f41a387bf0096062a11ac3bd09b242f43e0847d08fe1a546a78077074601aa116c6b90d6e187c841420b883601820fec6271fc107de8b081f70ec61d745db41f7a2c22d5c3aa8b58806f150c01b84ae83c70d5c11c41d980f61e7a07ccb091726)) (q (ReplayFast.packedGroup 6 0x13b41c280590a9a054c234838e82a727b401591510801031600180cb018a108c0cf815313c627ec20c80b320da09044f889f51ed226b439f89f90e5e1dd424386fd1b4503160cf80c5039a13b2062c35b0006054c06283a30e5e0d7c2a68197026a11a40d343a386be27bc39781970976270a062c4e309ae2744234872f01890d6e1b684ec842f0bac1aa41cda0da27fa0d3c4e30ab6215c41f8f3300ab121c5094003883e000c28585290a4637e44dc899b083241b41c288a513e227ec0e68f69034e085c39789c48007067c1ad82cb000627c420c854d070a27e4279899b00aa45444fa405588e20152001c35b05960e7c001915109d9000e165800300b20e8c1c7c54d083e26f40158a108007000c276435b871e27ec20c906d13e213cc4cd906d13e20d7c2a7841f13723da43978197135a271409a8d630dca22f445f835b0f22123a120d06d13e213cc83689f104823da44d6438f89da41b41cf838f0e5e41b4452805906be284c7b48009032e04d42438f3310821e4445688bf0a1a13644e5438f89da41b44ff872f0a9a13b483684f71ed200241c784430a1a22ac78984cf1ac62692221ca0d048226d21c7c443071e285227bc4ed20da0d7c20f870b0a8a0cfc7b482f5082e3ce428f80150452089c2c7889889db06844ea44d99402358c50a4419833e06844e940c58a9a031420c441f84ea107a20cc1a10831135e0cf81a113b1121e37289c88887067c5074423833e266a20fcf6900110ed617f8eaa874711c4505439f89e627fa1b7ca9b09c62a521a1c4e109ce13cc20f8a1113be08b44f54341809e37f202dc05b0a210c9e0af90be863b282c3af8a1086270f6475d42c18a921e2c13741e983d21362120c54d08e20904884426d8e1a427a11ccb350eaa2cca10fc2010471086e0548326839b14a429189f4834f14a429189ac818b09046b14009834200245578abd018a048408c40c5833e031427689b2818b0d7c062412d9ac62aca08cc19f136502b632d831c8053121c580400980520c1400481a1015a1d4408c870d06d6033c82a85e3025a069c19d872f217e1f3c07d821b0646087c1398b0e825b002401481a1015a455408cc1df04b62bd2056c029001202b41da8118815b002408c802903420024182839f15ee2bc47c880ad033e26da061c6e515d502b6061812d06de030c0968aed15de11a4271855b0e5e215c88f8ae28053097c004811900521d4400481cd22a20cf431d80ad08863c440ea8159105500a6014825e844f1ad41154029801200a408cc19f137900a60e6835f067a00a47888775226205640cb4029839a002408c802908d22c02014c72f067a09b4565822707020a441bd8028852305748c1402980520032136c33d0c761a84565822707021102113ca17145a1cfc512421b8aa60e8c5864193867a1cac0c941df96221d6458641cd8012069e0d08af4823300240d0831315e902b65888755161d028e3d1836b2122028c78490888013002416580ad039a0dac76390bf026a1e8c3a8872f03be0bfc0908eab04b60d042a982f5014a06f4867821b05361ae485281a70da2446408c90890dbe067c1a081bd0536099c4e48a11131e0d5c0e78ce50582010c3f99081115a187c38c41a7a0be428c2dc9089084611540d341cd815a06840909000815b00241b580ad018b3b1c3b7825e815b00240d080c5033e154c16589d506d63c5c1a1872f015903160628008834f152c13640098342067c004407986c63e2417d80788013135c2768a1309da0d7c763906d05e615343a882ff0aa6002412d877b034e230c33f822709e60bd414881cc844f1b3c8b5822721ed13ce27189f680130d7c76380090eea097a0e6c1530112156a004c4ed06be3b1c17f85530ef61a7c350910d07020bd4004819702be01240238043058e27ac0e685570882263a276c35f1d8e154c78b87a51d3e04843bd884720ce002226bc9d50242097226ac0f101d2355c8338dc889a30d7c30d429d8c520a720d3c0ed141504f681c8001034e04f21d2c75d162101de334841705ba01dc02083a5228d0c9e193914e899f03b45988d6313f9132e2a2808322ad1306021902a815b0b6c3c28587015912f60cf8a10897704d43728d6310863cca172c2ef06a90b4e32c902e83e31c341b580cf20aa1e8c0f890be84e309a41ab8b8305c907e6218827083e3028c16941eb83d607c40fa81e71cbd07c671c81ef1c0507ae73b8e1303d6392a0f6c1f103da07bc0fc8d0083db397c0f68d42886312ec218849489770f841f683ef1a3507c673b8d0f03e2392a22fcd3310f60f6c691427188be34c20d4c7670352415406785e304e112d66728a6489632b6c59781cf14d10e161c287a288c7118c58444af836e28da255c363221502b63d1836b20aa033c84880ac86ab0d543cb44a78f06129a231d18514c90436231810c8953152479687e3094f38ac45487a0894b222c15d443788aa4222070c5310c4e0c0c070843687930ac41e481508947076422e449f816618ac3f08507086d12567478ecb07d234ca207c4150bbe103a1b8c53106e112462a981f688c31184509448f8a1e130a17cca110eaa284a117c2f910fd086e10d822e815b178c05641b18e1615247d281b11e2106460c88b16891b1a4c34c8e2a89032aa43ac8aa488ff11fc240448995521d545534487961e) (ReplayFast.packedGroup 6 0x33c13a844d047241b412d80590dfa2b2c244844b07020cb40db81cf1c0e30cc37280e1176d0056067812d002a096c0cf89a0802b04cc0a3833f0ea20d740cf820f01961564067827513d602cc00a835f20da44c44ff86fd0222121c6cc4015867e41b450186fd00aa44d400a8d6682671d440a38133209e020a0a3c0cf033e0be2096c19f025904f67c380970292069a041c5451102020a096c9d50eba284a093c05513fd04765e380f51865033e8aa87510aa6033c216823d033e282c3b289d4819f455438682750ea20d8449e9055019e178c85f87a301f6047419f8eab03e20c8c09d83051f2a09ca08ec19f063903fe17682b881ef2cd43ac8b3081c306dc100870706ae09a417682150e2a0a1a062c0c516b1024e049819481bb04141c681ab0a55005600a89a2806b09a401a40d985f60e0a066c75301c103162598190806f0c9401b40ad86ae087a051c42b2279022607f822680e71c3c0d7406189c210c202bcb45071a2cda020c6bd171900de1a888848033358c35c8d9e802b26fc0db89928007107c0018015003200dc7ab915105ea032c03980570816010202bc1270122015a020c019002a00dc7b480031eae41b4062841f0f4601cc02082b301120de4030408981963c3c6c38d930972362a039c0371ed200548a880a300060bd400b80191eae032c3d1872f083e0c9c280840b00e601841bc8df680e70acc20587a306d61c3420f905521120de422a832304a208ac28f858109320e4c1de819f13bd00de00a836b0e1a000c20f871f101a441c039834f0a861cbc3d191251e8601b478490a301aa013c81480370a32072c0dd87ca80e700541b5871f220e203420f834d0f460374030c36b1f020dac38690bf0e5e04fc0444057874212b467580568083032c7878d948033006400a800305ba3dac837836b0e1a107c397853f04da0944051837906450066001801b027a000c29f801506d61c3420f85531ed6081413682dd08f601841a680ad05b600643c280cf0ce60ebc7b986ff0442051c810807280331c3400c808911121bd402040ad8a7e3dac280824f04c1018600a8f6b0006018413040898b0e1c7467b4077828e45d2030c64303510056001801500c23d5c836811c80c3000c00a80e709ea11dc0a48359083e3e1c06a80611f320c040b74015811201dc00a80031e863d5c3f184b30aa61dfc39786fd015a06840c884d4815b12cc37e85530efe06840c88ee6811300540018f5703422d6203bc01b002b067c03b83ff033e01dc00a84ed142602b40a788bd115a022425e40ad89661dd419f835d090e1bf47734077833e26840cf80cd002a400c4528003025a11b407b832d015a1cbc293835f0a7e15342438557082e01dc22c82f5032e0ecc1d381351112131430f80d9108102b603b80ac825b03348018003002a107c4de832d025a149c0c289df0a0208b40a988aa830b1534273855b10ae054e789814f9ac61cbc4e4412d914a2842056c9e1082e0b7422c8321015903de86e8008819b067c509407380e6049c1d3914d106102b628081ac802b000c2a98015015a1f8c7ab86530f02033407b81a1150503de32980cd171611a476f81a10c5a2d52066c4711dbe06840668a7f0c4e2a12066c4711dbe18ac2388edf034218a459f40ad833e3da4004872f002a032c2598a130e1202b44f4899f13622cc47bd832d06ae133c10086e504d222f426486fd17f502b650980151ed2002439780ad13420cb424f89b2815b00242a689991356270c32d82010056033467f89d0802b006c0cf80150a9a13b41af8f690e5e06644e689951662269406880ac802b067c15380030a7e107c7b482dd09da0d7c17a8015002e0e9c11580f70e160cfc191820d0c323c1a07bca1314162684508829d136502264f58509134100d617686be80570c9410b4003800600d415f82cb003600ac6d882790a9a3da45cc8b7b011222d433f8469159a156c39f836e8113142454a402b800600d400d90bf026a1e8c068872f06d60b2c15f870d083e3da400480a304f21534271812d029e0cf48a8832301f6422432c80f7011200aa07bc4e30a9a148c5c684690ab6215c42d87e90f262a9c81780f706ae2cc20a7c4e30a9a148c2a982db0dbe3ccc4208791115a21642ad81a108d20ea2096c4e30a9a002409a812d22a22b7c219802a825b00241b5855305b61b7c7998841115a14340d08abe806b00d40a9814f025a2e645bd873f152904b601a8f6902a6053c0018185039a04b40f2d06d04f104b65398ac5159e1424455872f1e2604b20e6c1a1157106165ce8a9716fe1cfc56840358006107c01a81531ed2053c0c2827920da059e0a48f99012e047c0b38043060205aa0d3c017023e0c7c0b3418580121cbc0c28469171a14344558f131ac62c8a0c2c4e30a9e148c2ad802b10ae3c4c6b18b32829f000c0a981d51f0e3d241a58549215e028478881131f4a1c2c20f8553029e02143c582c1030a129c3d0869110ed00d60018153034200d48368f8721b62d045438ac103aa1cfc5ad403582a6000c13c854d09c63da400481a7176e00d401541a78006054c7b4870b1e2215247d28f490696044c85780a1029e02143c581e504c1054e00d8002818b039c1c280588007067c7b481530846031400189e3135a106439f838513f1054e0cf8f69001203141658003073e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce1f88294823f000c08f412d80e60da412e411f8cae03e473f41198db211f435584da820f1814201840909ba0c2480586f10db10406001846281f7000c5b640f7800a079202fc00300be008452240ed8a7a00146dc8278812f025c07687610eae2ed2076cb530ea62d6204bcbb3176e1d6c5ab406781e239ca014c00314c9006e0018b2a800b3da4002401180062a7a002c011031e004479480050e5e025c07b871301da3ed458885510186221c03388bd115a006c01440f7802200147948b0f020203ea076c011000a3ca457a402ba2421b2a008c00315ae000c002872f00561c4c00880ed06be003c3d28e9f1d8e0bfc3bd8121108e1a845b090671e0a12d2076c003000a1cbc008802b0e2607dc07687a500e62a7c39f8b8481db000c38981f715d22c2c1868af3006f0cac1aa40118056001485f87a3006e454400882f104bd00468a88f5700e624f43a88010806f1e8c85f803705e2097201bc003000a2c22015c003000a003c78b8bae8023000c3898a7701f22c1c100873f0e363d5457f400f80062c22002c011001e001446284ff1599004600281c9000a00dc039802b001e1cbc008402b831e08c413040118a1a22ac570911f156d003e01b800501ee004400780ed0a7a00aa076c7510c720462015c72f0ac213fc5cd802b164d003e01b801100e6001439781c908ea14f42b084e1001e143445987e506a62ab414680ed14f9004600280110a7a063c6db8b4480230014397818f096600dc07b80c50dfa01cc23a800304ea1c4c24186570d7a05e40d187c31eb2006c1fe83911d5a1af429e818f04c223142b284e10ea21a7c3508ee3001e004477a8107077504663ab8b9a81ef063c04bc23100e60982002c00315ae000c01b871304ea12cc04b836d000a07dc3bf872f0dfa038c18683011d01001604b8005006e455400190bf026a0db413a872f061a0dac19887131f9620442bc82db0dbe1ca459540978006001401b871304ea12cc04b80f70ea207dc12d863b067a3d5c16c82fd0522195c07c80e307022b2c6a98e65223a38fa07bc003006e025c00286790e2609d4259817900120cf47ab865701f21cbc37e80e31e06068c2eb887304b61a7c34c86a106f60e0456580111dfe3bd473e8e651c7e16a42e981e70bf5025e001830b000b000c01b8713000a000c01b83310e261c1c13a872f02a204643a881931eae195c07c809700e62a743298fc1197e22ac5508d58812f000c0a8875116421cfc0398a7a806f00dc56f8097031e1cbc01b82bf02022af41928ae1156e2b74175875b06a9025e0018ad7006f025c07b811f0e5e00dc59981c9005500de04b8037176e047e00d8f11022604047a487e306961c2c29e84b300ce075485781950142147c16082df045103de04b818f01ee2d5c080c7731c6103de07b809681f7019c1304037812e03ec85f87a30486034409a82bf0e5e07245998353006e20443f485790e521b7c84482d3154d03ee15f818f16ad025e001810101f62ebc38585491e221f8c7a48fa5023e1d4404b411f80060db4192827509661cbc071830d1f96204478980350aa2221a08cc0030791040608c8100812f025c3d0411980062ebc039801b1e220d2c2a490ad00120d7c3ba882b02b20df2080c00302a23dc407d81b1000903ee00182bf175d03de033818f04c103b6081827d04360622051c0030145038e00186c2819f14b435e8425084e0ccc1cb40a780062b5a051c4af14f501560018150806b000c5d8401580062eba004cb4d000706840cf8f6901ee00540018035014e096c4d980cf0e5e002400a80030e260c1402c8055131a2cc412486e5117e1fd407f4055802a000c389830500b200242a680cf0146080c45f87f500aa272407f898e806b00d400a800304b603da01ac0e3002a03b405389d7000609548368059132228344da80090cb600d439789ca81db038c07d8f691416002400a8003060a26cc4ff898f01da22fc39787f51392121c07f40fb81ee3e9417a40f7814e2752071c0a7019d03860178881204a132a067c0a31425029e00a80730005028e05180732006029c00a82550005029e00480a70ed60d8419f827501c641542f18eab217e1e8c0f882cd01f60c143e782c3027609ca053c0a300e604648a88009002a1cbc85f813520da01642a680a7033e11c45088527066227244c7826906ae073c17682b70fe61fe4456867f22f20d0c2ad40a7833e282a051c003002b028c0538015090a0022051c0a3019e3c5c07040a38146029c09640e181460382067c0a3019d03860538015074a2bd2067c491014f040406780f7014e1d4426880e08203033c1da80f6819f029c067847e81ef029c00a81df019f1d4400a8f670011029e00a82590011028e00a875106d2002200ac553019e005405380a2812f044c0428277012e02843c540a7814e040400a80cf0ea203dc6e6848081ef0054053833f0ea204041ae80cf01ee3d240548f11020638ac30f82190365040600a80cf01c3067c23040a7802a033c23f4073814e044c13b8073003a02da053c20700da0c5c1a381870202062a039c11f022609dc03580a6802b01cc00a80cf04ea1d442a981f70a921e84715837f0fc63d242dc86d901421ab2039c015067a1d44785825904ea03842a487a11c563d242dc86d904420d7c03940e1802a0cf43a8835d04b2) (ReplayFast.packedGroup 6 0xd2c0258f53215a42bc2468062814704140658121014600b20c3c18d030d028e3ba833f04b2080c89a913120da0e040f882d901c635c46b381cf0146067a082c1050eea03861af8ec6805f048c00a88a5005e012c070402f8c86151478b802f053106360ce89a0829f06340ce814e8313019440a8106824311e40908188816f0ee405b41d1841a086c10c821f1a4906a65da8da51661060e0a48a6c82db40f4508416b8b02060a0a4ca5f0d7a28aa09ec539213d04ae74f804a824302cc057814e806700cc06d40978e16025a083c5d31fe5036e12980531161020e29b8f8c80d740342b2405f941606745a9405d855a03bc359403b84020042010d06d010613e4016906d21b6020c27c82cb035200847c0830f062e3e1c14480a5054601ac0de825c80433e0418783171f0e036c165808309f613d427c814920da00ec0fb877f0cae3f9c14480a51e6a01ac831805d00be05a4149802102a5017e210816a80bb1e940908e9f025640dc021868900bd00ee7c0831b06323e1c836808309f201741e184c708ae20e439390c3007600b202ec1071f020c3c0a484df0a26146423e84590cce19a402e824d1eb5041e7cc82cb010613d427c906d0f7a457c082cf170179020e0828083059605248368265046a088a082c083007e04f47c382cb0e5e052483685611dda0744082853b03e63d740b680a50602041a0b6cf81061e0c5c397814920da05b415289c105460c02041d06d010600b601680bc8107020c0a48f87014a05b2041cf87051241b403580431d3e02f2017c02f010504be059862d0cea04ba110c609081e183a10fc21b07ae34f210dc20d04320fb41ea8d2684330fc41f78312812f1c3404b8000841b117c43d83f307ba3ac20e3cdd102f635b2011c20d077a071c01141e7885e10a46b48d6103ce35ca080c10100e1085e4269098842b2ddc58f86e516fd083e21a900c841b0ef410683e5079a349a106cd1b07b23a1a103c5150ac9081628a85608323013c40240c5832203145a541d18ace091c2b0402b8a6a358c01588bd0d721ee40e882a084073da405341f980360bb400741ed802206dc00741e981ee04ea0f2cc011c7a30f407a81ec83bf0d7417e83110955075629c8888839b09641bd8054828f0cf42a487751eb618d414585b9114a00147a4814704f1072e12d8054808b01140218a668393335c0778d348377001413c41b386d6439402a41b1833a02d206cc26b01b212aa0a9c153033a04ea0d7c32b1c3106b629a80b48357102402490ec8007000c25840f9800603e20d4c00305610136001804c834f000c89341a380062e120d0c003138d067e0018ae88327000c5a1418f80062e520c6c0031675062e0018a7a8313000c548418780062a020c2c0031451059e0018a1c82b3000c51b4153800628ea0a8c0031411053e00189e68297000c4f94143800629a209dc003131504ce0018a52825b000c4d7412380062eaa08fc00316a104660018b888227000c56d410b80062a8a083c94b02e504160f486692179040627e889a813b02745cf40fd8a7a3cb402540258e1e1c4401240f1894a0e5a06bc003157606744d740cf8006271c0ce8b14817f000c50340bd800628140ce8b4c8173000c3db40b580062812050c4531099016e29a870702ee016a046c00314f61b9454c40679156447c4d2405b820a11d428688ab116a13ac3ca80cf0575012e002816704f100b6002827900b600b403380a1009607dc04680031f320c34180811e811b048c82484f50612023416b8409100e02d405f404b8096028602d802d017a019e039800504f23c447a483650fc605940ab80670f4203f409d81070891019e1b280670d360464137406786ca1124099402d800a09e401680a101ae02e4001865701f2019c0fb8d55000603e432b80f080cf000c085830d0602000c07c865700cd035e016805b017b1a843c240a1800a09e427d8f9902920c040b9404b825a0152016c05b00e6001413c85491e920d943f1802d00961e847c5857f029e119a025c05b000a09e4025826f0d360b2c3c1406381421172025c05b005a1f8c7c586a108cd00b63f1805b06ca0d2c2a4800504f213ec02587a11f1615fc016404b800a09e427d805b06ca012c3c1869b0c0a1cf4137802508fa1aac826404b800a09e427d8f110fc6016c1b28f4900e602f4137804b02b20f0406b826f087e018a06bc26f069615240ea903108e5012e002827909f63c440898fa51e9205cc1ca814300960284818845c817b13ec2bf86d9031a0e7205cc12320923d0c27a83090682399c0b68833017202f202dc05b000a09e47cc8300817f150c09184771e8613d406b83bf073605bc0a580be80b7054402d800504f20404165834f03ee047a078c0f11dc9019e0338d1082a3016c002827905961dfa02dc00504f201cc02d87a11c5616e43f1857f1e92152402a814f87f2051e1bf81d501420d1207ec7e30f4238ac2dc86d908fa15241478445082e12a202dc7e3028e03f4788811300e63d241a5800504f20b2c7cc8f8702921e0c0ea864322ae02fc3de807b00b500b6016839d0db1051e002827909f63c440a38f491e22044c7d2800504f20e5404e8f86828f058c8bd413b86ca38ac3d0834b0a92001413c83b706123e2c2bf802d1eee111a099c4671e8e106a030c1f900c204cc24a83e51d31)) (q (ReplayFast.packedGroup 6 0x80c12d80ec805f010412c8679005e03243ba81de800f010412d800680ef010412d8007016e01dc020820300c6029c12d8259019201e4076c7510e7e004203cc479019641b428081c503be02cc1bb81f105b2038c03c8d66816700a40f681f901650326020801480ef010433c8076816f010433c80b700ef1dd403b40b78082080c12d80a70cf2001c07c801122b203b2031c0631b5e080a031c33d04b636bc7ab80a700c60d740a3875100221cfc00a406384b6001c0538679005e018c07c91590021029e0d180419b5e3bdc01f8f0d04b6032c7879183014e057c32b80410559027e2f2820881130cdc19a89a0809716d41c9400585220012022c76d046d00b608f81151d25002675280dd1dd500160b1816902ba0014004816902ba00140cb836706320c3c023804304c6097409c85668013065c18b85611aea0212002c00505f60bf40164005800a012c004400585fe000c07a8089000a006c0148163039a080c84d81cf1b9601146ae817b01690116021902b10c5001617f800302c60cf45338045106e001427785130a2e09e414b80c904f61c7404f83730645022617f80888097058c0b481b106da04ac02580051e5a1e940738513000e0a2405b403187d200c20a8c5f70061053e1f5803082970f9c018408b811600c20a4c465006105062378030826b0f94018413387c600c2097c3ef006104b61ef8030824b0f74018412387b600c2090c3d90061047e1eb803082330f54018411787a600c208ac3d10061044e1e78030821b0f34018410787e600c207dc3f1006102e61f6803080cb101405c404b86da012a02ac065020d01362da81aa804b00c4029817f21da125c3748001093a1d443a68055004a19a404381d3009a435c3a440f18eda0bda070cb8f0eae2e3206ec3e1006103062968535029502e627f83aa814f1de40704007814e001c002802100b1029e0538187014e030400380a70172053c39f8751000e06cc0fb40a785fe0044053867901da03740d140ed8e5e00ba06ec33922621d4439f820281af0884030c061082a00c2050c8390142426206ac48b137103462dd8fd680ab1d4402a40cf8826074401840238822008c01840078e5e001c10140c19ed2035a003cf17017a08cc389802f0cf2001c12f40a78f32080a044c00300f307b40144069819e09ac08a8125095601a47c440778e260cfc1ae802e806300c403b8b36806303ec0188b6f00f236bc4ef407980622dbc03c825b151501e60188b6f01f601e40f08b5e80f301e45b980fb00622dbc3bc835f1b5214dc5b386831d8e2bea03cc03116de3c3407d403181f600c40df8b72806300c45ba80fb0ea603dc8c189df026a1cbc8368b1b16d615443728d63117a22fc456879103fa2d7c80884e109fe130c23a8b66806303ec03b8b37050a277c0188b730ee201e454580af01122dbc31486391dfa2d9c0788afa811301dc0eb407981f601dc59b884701a2460c09a8fb70cb2046c36f877106d60cec12a837d15860ba41668a49057a2c6a03bc0fb06da067407e89de809b050464e8ca907de2f52001c0290e5e013406e8f6900ee01e402681cb20da0bcc1af8073000e1d4419d82f5002e065c0cc813501a2006c13482ed018208fc08c811302a2000c058853306ae0cbc15b87f30fee1ee43f681810576078c081818f03fe14041d084ad2282228a03bc01b00f20bb43d181cb0ede42fc3b5804d06be01cc00382f501220304053813f0e1a022438e80770e9e160422b84552232147c708854a814f01340e5835f0e1a0cec191821d05ea024405340c18182029e1bd86ae80f3001c007404d800e003c0e5872f1ed20e04053804d04b6048a026c6790c1e013400d837b05da38a2003c00700260bd2003c25500f203540e5906d05e6080c003875104b6048c884803481ab09540ee801b05fe01cc1af825b0f4603b485f813f040600a405a81cf04b60bfc17a80a501aa06f46728117008601340e340eda232029439d400784aa01e445e88ad00e60bfc0e5875101da1dbc3b58123016a005485f819b03fa04fc35c81a3219e001a076c03511821fb4101825b0246196c00d8029039e33fc11d40dd81220bd2067c339045d010602080f90ef208dc5b3906d0e5e03b412d81e117222c9c5bd80cb1e1e11948a886fd17361b946c9404181f21de411b80c30d7a2dcc0678a110a5e41b412d81e100b22a9c020847509ca0372067c53d000a36ec5d340c39ed203e45878aaf019e41b41c3810d160206e457d81e1161a11bc20b8539230604fc8368aaf0e5e1fec3a8877100022c4437e851f0cb6030c1148e7b1dc1043606780f7137a03e4587906d070e211c0688b030162047c57d838d09ca04bc53c825b02922c341738627105e15ec086411f8a063bdc1128b0d06062c42082c779046d033e067804b1379033e0ce83c4817f2c345d986bd172d02ce6be8d5f19d6079438a8d78814706840e7812c805f0054091802f00c6096c0918015005e018c039814f005e048c00a810500c601cc05f8123002a00bc031807302a6095c06780b5016201cc0ce80d7101a008408f80e70dca03fc3f987f50f7222fc15d8d6303261d442a0834880c704140318185005a1dd410180a302f207a2051c167067e04cc0598159019604ec0bb913120da0d7c1c282e901c61bf45fe908b04e1018e08280a30a92) (ReplayFast.packedGroup 6 0x20141d580810066036c35581310d4222e200dc0b91a3a350c2da801b02fa05fc0ac80130f3e059c07c401b8b6a2f5c20b8101027a013c876849322ca076400d40b9820e34740a58d3f017234d20a5c1b50296131c5eb813c82972f5c2f881bd0c9234045eb807110960a0c67880ab19c2056424d84931072353428f8cdd007a11443e381891a95041e0a580fb020e3b3407d81b5193e06fc263813c837f06d464f81bd873206e608081b7827a013c87685810afa082c11441b582c60574141414b81f63a420a1c4070015042e6ea811f1bb500ee0858d2d01f63ada01ac035007604d40908e8a821f3b240858ef481e73b1407d8d2e804b15f401240df82b2047444f402d8d3e00b406f80f3028610e430784e902be008c2dd810f0c9903ce34f802d01be058c0af8ddd01e60456307802281e7058c6ee815f02ba13a432f814d087202b40c280d4805b1a7c01640d583761cbc01440bf80523ab477a81331dc501ee37e80290159016608f8dec805b037c01681631bb900b60ca80c900f6037c307802300de10f4399805902ba058c0dd8169001a0b8415080f3005a02fc13f8dd71d1e1b1c06a402d9dae00b475a40f382863da413140939d6e3b6408a8e9480f7037c0958751000201ec21c85e90bda0f1c2ef83c3030a050c0648195032e20e4229836302c6377410b80f301fa00a476c8df51cb202b43c381691ce901ee06f815d048a007600e801300f6024a06fc69f0c1e1a7c06f80610196008403a82450872049c07c4119942606745ac40df82463772065c0cb0369036606c80df01b2046468c810d1a49048e0ac80f8809b070c026805302e9046606c8121026a3a12089c27d018501a613f80688197044c05c80ca8227044c08c80dd1d0d044e74781131d61032e0da812302963a0a004c0cb001202e40998e9c836b06d47468e85023e3a620dac1b51d5e045476541b5821a04cc75d40038552000a0d9c1d5000501de03b8002808b011400140118022000a082c1050005006e00d80028363215400141ad856a000a032c065000503c607880028357403c00140338066000a06dc0db0005020e0418002827b04f4001406b80d6000a0d3c2070005068e76e800283430814001403f807e000a0cfc2250005066e11b800281fb03f40014193855e000a0c7c2ab0005063678680028237046c001418b8ff6000a0c3c74d000506163b48002830342d40014095812a000a0bdc3f5000505e636e800282ef3dd4001416789e2000a0b1c4ff0005057627c800282b314dc00141538a06000a0a8c7730005053e3b68002828f1de400141438eee000a0a0c771000504ee2b380028273157c001412b8aba000a094c53d0005049e29d8002823b14e40014117825e3ba2088d011000502b608880ad1a7204cc6a340ad829e02b2088cea71a3e03ec74a410b823e04b469c4103976e1b945994101a0e2000a07fc00300021d440e040f98ac2000a07bc565000503d66f68ea7097e3a1a076cdeb1bde04546f9401980320a7a05ec79f00262012001c0030179038e7f68cda81c305f401140cb9dae3a4c0a58ed08007000c06540bf8306054405f40df825e046406e8d148197080c0038798817b01cc05e40c5818a032a039c07301ee1ac2064c1410191036606c8e8d1a2e049474140d981b200c408b8eae81b3348c0898d3081973a4475981171a6903260a48b8a818b031408681211a39031674481351a51030607d80a907563ba205bc0c1016e04d40998d0c818339a4684814f1cdd02de68380fb1cd502d669f81211d7902ce76a81351a8502be099814f1a6902b609a8ed8815304d40978e9a814f1a8406740778046033c1258077022100ae0158a6281470bbc4e4408d9cea344c0908e6c811302247508ed3026a3502044c0891d2e04bc690408981ba00c469d407981c22cf203bc10102fa212c2df8ce680d309f46ec40638292295a02cc04321ad01066bf8d8d0296362a01dcd1f021a34b201ace951d6e045c69c402f805e1fbc3ee402fa07e1f5422d401589a60052015ca390dca29ba014c0c5033a049a00dc74900961d3200ac64905c500461b6819d01fa2682007cd451dae04847604007801e0784003400f8406096c01d872f00520044007827504b6096407b8381002a05dc051811d186603ac8208be6802b41b40148015001e0cc4383820304b6006c0c5802b06ae09a471980fe803703dc0148011002a003c19887070406096400d80a303420d5c13482ed1ab22e0c3ed87df0fd607ec8a780df0159006e00780150662080c3838011015e084c3ef8d5900350046008802880571b7c04683cb0215004600781b704b60042007c02b000e1e94007402b801e0d7c8a582ff002a096c0448203000e229412c8ec70ea21a8434f8011040200bc0da804100563b1c3a882ff06720224383906d01b2065c02c80e3034e0e0401a8ce50aa2055c37382a1053622f435c8267115a132428586ca80570bfc09d8069028641b40ac802b00b101060778211015e3b5473881f5027500be01780a901de0b1c164800c805f022410082130fca00bc0d688b301121b2c35c82a105920b1c8588198805f1f9c3ca8103025203040c080b4802b001c4528014800f001c05380770292010412d806308f2032c12c906d005e01e40ef80b306ee07c416c80e31b2501e601780a70082))) (q (q (ReplayFast.packedGroup 6 0x66c08280fd01aa000c0778e751cb21a8476c80bb03de0062001c009000e0084082804501aa054c001811102f2064c290819b0ea2004c0078091034a0054047872f03ba1bf407e8d711af61a846ce81ef147a00660ce898e802b1cbc07e809d204a06540cc8157062e00544c7811913aa28444e480a3006d005639780fd033a2d1459e8b570232154419b805b02322bd400c8b16801f001c02280210e5e1bf40a98111033604140074013800e066c02280210e5e1bf40a98111020a0014007c6a101fa054c06a80d30136002e03c80e28013001c010810501cd001e003800b0276002400280a68013002c0038021001e0014004400f827607643d580948013008400580610222048c1414007800e002c00980210012003c00a818f02ee000c019801d003605dc0198649037601844e08027005a07ac0f389eb033a2cf200ec00f002605dc03180088037205c3508088802b003c00e400d82ee19240308041138211044c780b114ad0026010800b0276068c0a8800f002a006c0b781b121aa011c006801d0412205c7f38009054201a4061401d801604ec06587ab0355006e21e807500de05ea00ac0d900c205cc03f879e801f0084005800f00a6007400a801b02e5007600581a10276004c02688050d363e4a00dc0cf004a082200ac05302ae0162007c09902e9002e3978021037600540b1800b028e053c37e800f004603440108013002a06ec005800f029e1bf4095814702c6008c0ed8142801f053c37e81470d4200a401d400b8042007437e801502c603dc0038127023a039c011800b075a019416a801b006200ec01e800e8047008406a8021002a008c0af806b00e5007602e8015803a00843cf87ef000e09142f480f1005e058c0dd8035015a05a40af8165002a06347f380bf032e0c5c187829f078a030c0ce816c806b00843f78007048a17a407880d4805f00840b1828301fe005a007c00f005e04b408f8d36805f34ac07d8eb48047035439786fd0069004e009806b0045004e011807102c600843cf81bb0026031c0b881c300ed008e07f807102c60084011802f036e06d2017c02f00460084003804383761cbc159807a805f008c07f807102c600840218075000e03f4017809d023a0152011c07102c6008403e802301be013c876818102d6020401d800701a90206027815f00b3435c0ca40238042008c0af800700b2039c25f872f217e1bf4039407d80e200840dd807d0046057c003872f217e1bf4014807380e6024a03ec02100e2058c06f804f1e4643b4433818102d603dc010816302a2051c06a803b1d863b24712816502d2042c15081131cd901c60888071008600840dd80c7013a00ba038c02100fa020406780710275020606c8191019d01f601081bb0222031c122879f0afa0424030809d008600ba03cc0ef01d634e203bc647036501ae350869700d501c63d5807080e7039c06a807280ab01d43f782d100aa3dcc3a48647098101ce039811f021a03d2039ce8b02663b0a02ec66b00d5005e08e81b9060e388c02e80170026085a038c4170946021a02cc0ed00e201646f4406980d22612038c133021a37c202cc05901d9012e397804a807700ec76c8d4702423b0a025c15d0095017621d8ddc8097012c0b1807700ba01c420b82d480e301cc025816300e20b3c711810080e3058c025886702b60584150807700ba057c0098417034e219c141817d0afa428c87a8ce500f200ac038803b02a2032476c4079886e1e8a03bc04b02be058c093811d02560a0c167817d05aa004c2c0857d02c201dc37f90f507ee4154038405d81fe058c3c5804b01fe058403c815b02be058c43382a100ba061437e802b028a04fc28f9099011a00ec5158ef50502378202ec16102c6012c433815b054203fc03c807302be060c02e407982be058c4338ce500fa43d42c484a10a3d01ce0258163009e227c8768581094203fc3804071830600ac087404b82be058c01184b70942012c07f813c8097008c266809f029a422403980ad0096032439780070051012e01184cd013e053484480ad00e2022c02540718046133404f814d211202b43248d3319f6058405b81ef00971cbc015403d8e2a040a018c03d01e600c40908d48807b3b6c75c812d1a7500c608f80f2803700c400d80c5007a0eac0e1804f020100f601e8071024204947668c9f00360314249804b006101c601e8031003603147598c91025e02d4249804b827a019201ec01b018a00c401e80711aa2012c04340718ea2062c01ec01b018a00c4402804f039100c600d80311a5234d408f8d42806300c407d81211d7d00c676a812d1d65006e018801b015e02ca018c01b006234d406e8d3f01d233740ae81d88063006c01881351d9a05740ec80e51b8100ce0a48078803702e400d803d0066047420b81010366013c02a81870102070c7c687ab094501560d98417023a0e6442681b8806702e4019803d996632042da81d2806700cc00d8e910152057400d8e9101723a8c3cf8013003e02a432f80848067006c05c8033007a020c1d58ed5025e06d4060403d850602f40ac8ed50a3e04bc2498ee8806701c400d80b908a611440198649050602f476a80ab025e3ba424d884b1c7237147778e5f1de2377c02a8f21007900ce20e845108a6145400d80b9078606d40198081822e3b52019c1390b6a) (ReplayFast.packedGroup 4 0x3e0048129024e2842006c19d06e20334033400b8012049c08e8f69167a0084397800d01ce002c5ab400d8252049c4eb80cd134d002e06681fd22422ac2004c00501f1001e3a8813b000b054c001860f000a054c025400582a6001c004800502a60574000872f217e035437e803a801300140a9815d000200240da80428013054c0018001012e00140b1815d002e04f400480ad062a0352002c15f0009002682d801f0c81001683080010006098a000cf69000a054c0b1802100061cbc8c18847028a04fc0af800b00121d440958001001a028400780650095003e002918302be054c0018114801b105c28f84a1042e0e22004c0031ed200244ac400b8282046c30782b32146062c0704009800a05848c14005822204ec1ba819f004200240dd80050006211c7b4806d013a0244024800b01920034065400b902e2c940d540098012002c0cd806106f605d402982f48017002c07c8021022200240ac828300c1002e06780098012001c001820f01f100260108003000e0fec0cf800902d6035a004c5df000643840038021001200fc088817502760bcc08d81ad07f6000c397884705ea02940aa813700a2195c00581a90056040c45d80390c4e0852004c37b0275001e3078003800e003c047872f012206940ee8013008a008437e81530222)) (q (ReplayFast.packedGroup 2 0x27dc5088f6906d600843978db30c4e26cc206806d1392196439f81af155a422400882e9137a113c8674005801600240ac8129024e0474006846b017627545ab8b59000a0dac19b806d0d1a0b142f8838b0762015a006c11d1679002e004811d001606740948f6900421cbc073800f065600344e182e51311) (ReplayFast.packedGroup 1 0x1c0008003000a0024094805e800b002408e8005033a002c0ac85210252049c19489eb0232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27675 : (runProg 6 (evenMask 217) (s27675,get4 s27675 0) p27675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h76 h79 h80 h84 h88 h103 h104 h111 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s27675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z5181,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,Z6116,Z1853,Z1853⟩,⟨(R Z2653 u60 60),Z7495,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,Z5459,Z1323,Z1323⟩,⟨Z2133,Z6552,Z2133,Z2133⟩,⟨Z2846,Z7732,Z2846,Z2846⟩⟩,⟨⟨(R Z455 u77 77),(R Z4288 u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5622 u60 60) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u76 Z2283 76),Z6813,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3050 u124 124),Z7851,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z696,(R Z5073 u84 84),Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5804 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6994,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1131,(R Z5340 u84 84),Z1131,Z1131⟩,⟨Z1924,Z6232,Z1924,Z1924⟩,⟨Z2736,Z7532,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z227 65),Z3856,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,Z5501,Z1357,Z1357⟩,⟨Z2179,(R Z6616 u104 104),Z2179,Z2179⟩,⟨(R u88 Z2884 88),Z7753,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4410 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1497 93),Z5675,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6847,Z2329,Z2329⟩,Z3183⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5099 u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1753,(R (R Z5854 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z7030,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1175 88),(R Z5375 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1967,(R Z6372 u104 104),Z1967,Z1967⟩,⟨Z2773,Z7566,Z2773,Z2773⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨Z1386,Z5541,Z1386,Z1386⟩,⟨Z2211,Z6680,Z2211,Z2211⟩,⟨(R Z2970 u60 60),Z7784,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4542 u60 60) u124 124),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1531 93),Z5724,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z6868,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3237⟩,⟨⟨Z928,Z5127,Z928,Z928⟩,⟨Z1799,Z5960,Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R Z7147 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5401 u84 84),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6440,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2809,Z7622,Z2809,Z2809⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4174,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1409,(R (R Z5585 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2242,Z6759,Z2242,Z2242⟩,⟨Z3012,(R Z7813 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z601 76),Z4616,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1583 93),Z5759,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6949,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3279⟩,⟨⟨(R Z985 u84 84),Z5155,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1829,Z6032,Z1829,Z1829⟩,⟨(R u113 Z2605 113),Z7281,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),Z5186,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R Z6140 u104 104),Z1860,Z1860⟩,⟨(R (R Z2676 u84 84) u124 124),Z7500,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z153 8),Z3827,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1335,Z5464,Z1335,Z1335⟩,⟨Z2152,Z6568,Z2152,Z2152⟩,⟨Z2857,Z7736,Z2857,Z2857⟩⟩,⟨⟨(R Z480 u12 12),(R Z4310 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1474 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R Z6831 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5079 u84 84),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5810,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z7004,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1135 88),(R Z5347 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1936,(R Z6264 u104 104),Z1936,Z1936⟩,⟨Z2749,(R Z7540 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1368,(R (R Z5507 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2184,Z6632,Z2184,Z2184⟩,⟨(R u49 Z2908 49),Z7758,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z501 76),Z4442,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1503 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6851,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3205⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5105,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1759,(R (R Z5861 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2529 49),Z7082,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1181 88),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1972 u104 104),Z6388,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2777,Z7582,Z2777,Z2777⟩⟩,⟨⟨(R Z296 u72 72),(R Z4128 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1394,Z5555,Z1394,Z1394⟩,⟨Z2219,Z6696,Z2219,Z2219⟩,⟨Z2982,Z7794,Z2982,Z2982⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4556,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u93 Z1535 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z6873,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3259⟩,⟨⟨(R Z932 u84 84),(R (R Z5135 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1815,Z5980,Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z7172,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),(R Z5411 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2045 8),Z6500,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2819 103),(R Z7689 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4186,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1413,Z5593,Z1413,Z1413⟩,⟨Z2253,Z6796,Z2253,Z2253⟩,⟨(R Z3021 u60 60),Z7818,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4698 u60 60) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1594 93),Z5774,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6961,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3293⟩,⟨⟨Z992,Z5161,Z992,Z992⟩,⟨Z1833,Z6052,Z1833,Z1833⟩,⟨(R u113 Z2615 113),Z7353,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z5190 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1867 u104 104),Z6180,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7516,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z182 76),Z3843,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1347,Z5476,Z1347,Z1347⟩,⟨Z2161,Z6584,Z2161,Z2161⟩,⟨Z2868,(R Z7743 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z485 u12 12),Z4336,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6836,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u79 Z767 79),(R Z5086 u84 84),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1733,(R (R Z5840 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2516 113),(R Z7013 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R Z5353 u84 84),Z1146,Z1146⟩,⟨Z1941,Z6292,Z1941,Z1941⟩,⟨Z2756,(R Z7544 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u8 Z262 8),Z3876,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1377,Z5521,Z1377,Z1377⟩,⟨Z2188,Z6652,Z2188,Z2188⟩,⟨(R u113 Z2933 113),(R Z7770 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z505,Z4470,Z505,Z505⟩,⟨(R u29 Z1507 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z6856 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3209⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5111,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,(R (R Z5867 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R Z7087 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,(R Z5384 u84 84),Z1190,Z1190⟩,⟨(R u103 Z2015 103),Z6408,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2783,(R Z7589 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,⟨Z1401,Z5571,Z1401,Z1401⟩,⟨Z2229,Z6718,Z2229,Z2229⟩,⟨Z2992,(R Z7800 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4577 u60 60) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1554 29),Z5746,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6877,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3264⟩,⟨⟨Z953,Z5139,Z953,Z953⟩,⟨Z1821,(R Z6000 u104 104),Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z7221,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),(R Z5417 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2050 8),Z6516,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u103 Z2827 103),(R Z7707 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4262 u84 84),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1424,Z5602,Z1424,Z1424⟩,⟨Z2269,Z6801,Z2269,Z2269⟩,⟨Z3041,Z7834,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4710 u60 60) u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1628 u24 24),Z5784,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2496 49),Z6969,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3300⟩,⟨⟨Z999,Z5172,Z999,Z999⟩,⟨Z1837,(R Z6072 u104 104),Z1837,Z1837⟩,⟨Z2628,Z7364,Z2628,Z2628⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),(R Z5317 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),(R Z6204 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R Z7523 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3850,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1353,Z5494,Z1353,Z1353⟩,⟨Z2173,Z6600,Z2173,Z2173⟩,⟨(R u88 Z2875 88),Z7748,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z491,Z4376,Z491,Z491⟩,⟨(R u93 Z1490 93),Z5666,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6841,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3179⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z5093,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1737,(R (R Z5850 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2521 113),Z7020,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z5360 u60 60) u84 84) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1950,Z6364,Z1950,Z1950⟩,⟨Z2764,Z7552,Z2764,Z2764⟩⟩,⟨⟨Z282,Z3880,Z282,Z282⟩,⟨Z1382,Z5535,Z1382,Z1382⟩,⟨Z2197,Z6668,Z2197,Z2197⟩,⟨Z2946,(R Z7775 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4528,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1527 93),Z5718,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R Z6861 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3229⟩,⟨⟨Z906,Z5120,Z906,Z906⟩,⟨Z1789,Z5874,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z7091,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3452⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨(R u88 Z1236 88),(R Z5388 u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6424,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2787,(R Z7610 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z343 79),Z4154,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1405,Z5579,Z1405,Z1405⟩,⟨(R Z2237 u111 111),Z6728,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z2996 u124 124),(R Z7806 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4596,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1566 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2454 16),Z6887,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3272⟩,⟨⟨Z962,Z5147,Z962,Z962⟩,⟨Z1825,Z6016,Z1825,Z1825⟩,⟨(R u49 Z2591 49),(R Z7269 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1310,(R (R Z5440 u60 60) u124 124),Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z6536,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z7722,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),(R Z4276 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,Z5612,Z1440,Z1440⟩,⟨(R u76 Z2275 76),Z6808,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3046 u124 124),Z7845,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4726 u60 60) u124 124),Z671,Z671⟩,⟨(R u88 Z1647 88),Z5798,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2503 49),Z6989,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3310⟩,⟨⟨Z1009,Z5176,Z1009,Z1009⟩,⟨Z1846,Z6092,Z1846,Z1846⟩,⟨(R Z2649 u60 60),Z7490,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1057 29),Z5182,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1854,Z6120,Z1854,Z1854⟩,⟨(R Z2654 u60 60),Z7496,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z139,Z3824,Z139,Z139⟩,⟨Z1327,Z5460,Z1327,Z1327⟩,⟨Z2136,Z6556,Z2136,Z2136⟩,⟨Z2851,(R Z7733 u104 104),Z2851,Z2851⟩⟩,⟨⟨Z459,(R (R (R Z4302 u60 60) u84 84) u124 124),Z459,Z459⟩,⟨(R u29 Z1468 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u76 Z2286 76),Z6815,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3051,Z7852,Z3051,Z3051⟩⟩,⟨⟨Z714,(R Z5074 u84 84),Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5807,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6995,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1132 88),(R Z5342 u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1930,Z6252,Z1930,Z1930⟩,⟨Z2737,Z7533,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,Z5502,Z1358,Z1358⟩,⟨Z2180,(R Z6620 u104 104),Z2180,Z2180⟩,⟨(R Z2887 u104 104),Z7754,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u76 Z498 76),Z4422,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5677 u60 60) u124 124),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2330 45),(R Z6848 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3195⟩,⟨⟨(R u16 (R (R Z800 u12 12) u15 15) 16),Z5101,(R u16 (R (R Z800 u12 12) u15 15) 16),(R u16 (R (R Z800 u12 12) u15 15) 16)⟩,⟨Z1754,(R (R Z5857 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z7036,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1177 88),(R Z5376 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1968,Z6376,Z1968,Z1968⟩,⟨Z2774,Z7578,Z2774,Z2774⟩⟩,⟨⟨Z293,Z3885,Z293,Z293⟩,⟨Z1388,(R (R Z5548 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2212,Z6684,Z2212,Z2212⟩,⟨(R Z2972 u60 60),Z7785,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4543 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1532 93),Z5733,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),Z6869,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3242⟩,⟨⟨Z929,Z5129,Z929,Z929⟩,⟨(R u103 Z1808 103),Z5968,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2558 113),(R Z7150 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z2042,Z6444,Z2042,Z2042⟩,⟨(R Z2810 u39 39),Z7625,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4178 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1410,Z5587,Z1410,Z1410⟩,⟨Z2243,Z6761,Z2243,Z2243⟩,⟨Z3015,(R Z7815 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u76 Z605 76),Z4618,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5760,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6951 u104 104),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3280⟩,⟨⟨(R Z986 u84 84),Z5158,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,Z6036,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z7285,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z6148,Z1864,Z1864⟩,⟨(R Z2677 u84 84),Z7512,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z160 8),Z3829,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1336,(R (R Z5470 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2156,(R Z6572 u104 104),Z2156,Z2156⟩,⟨(R Z2864 u24 24),Z7739,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4312 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1477 29),Z5646,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6832,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5083 u84 84),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1712,(R (R Z5811 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z7009 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1136 88),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1937,Z6268,Z1937,Z1937⟩,⟨Z2750,(R Z7541 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z250 8),Z3873,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1369,Z5515,Z1369,Z1369⟩,⟨Z2185,Z6636,Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z7761,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,Z4450,Z502,Z502⟩,⟨(R u29 Z1504 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z6853,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3206⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5106,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1760,(R (R Z5863 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2530 49),Z7084,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1182 88),(R Z5380 u84 84),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1973 u104 104),Z6392,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2780,Z7583,Z2780,Z2780⟩⟩,⟨⟨(R Z297 u72 72),Z4130,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1395,Z5567,Z1395,Z1395⟩,⟨Z2223,Z6700,Z2223,Z2223⟩,⟨Z2989,(R Z7797 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z547 76),Z4564,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1536 93),Z5742,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2381,Z6874,Z2381,Z2381⟩,(R Z3260 u111 111)⟩,⟨⟨(R Z933 u84 84),Z5136,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1818,Z5988,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z7202,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2046 8),(R Z6504 u104 104),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2821 103),Z7691,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4254 u84 84),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1414,(R (R Z5595 u60 60) u124 124),Z1414,Z1414⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6798 u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3023 u60 60),Z7820,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4700 u60 60) u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5776 u60 60) u124 124),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2491 49),(R Z6963 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3294⟩,⟨⟨Z993,(R (R Z5162 u60 60) u124 124),Z993,Z993⟩,⟨Z1834,Z6060,Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z7354 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1116 u24 24),(R (R Z5191 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1869 u104 104),Z6192,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2682 49),Z7517,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3845,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1348,(R (R Z5478 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2164,Z6588,Z2164,Z2164⟩,⟨(R u88 Z2870 88),(R Z7745 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4358 u60 60) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1486 93),Z5653,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6837,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z5087 u84 84),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1734,(R (R Z5844 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2517 113),(R Z7014 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,(R Z5354 u84 84),Z1148,Z1148⟩,⟨Z1943,Z6349,Z1943,Z1943⟩,⟨Z2757,(R Z7545 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z263 8),Z3877,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1378,Z5525,Z1378,Z1378⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R Z7771 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z510,Z4474,Z510,Z510⟩,⟨(R u29 Z1508 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R Z6857 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5112 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R (R Z5869 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z7088,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R Z5385 u84 84),Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z6412,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2784,Z7592,Z2784,Z2784⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4146,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1402,(R (R Z5574 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2230,Z6720,Z2230,Z2230⟩,⟨(R Z2993 u124 124),(R Z7802 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4578 u60 60) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1555 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6881,Z2435,Z2435⟩,Z3266⟩,⟨⟨Z958,Z5141,Z958,Z958⟩,⟨Z1822,Z6004,Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R Z7240 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,Z5424,Z1304,Z1304⟩,⟨(R Z2051 u39 39),Z6520,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2830 103),(R Z7709 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z406,(R Z4266 u84 84),Z406,Z406⟩,⟨(R (R Z1437 u12 12) u60 60),Z5603,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2270,Z6803,Z2270,Z2270⟩,⟨Z3042,Z7835,Z3042,Z3042⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4722 u60 60) u124 124),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u88 Z1637 88),(R (R Z5786 u60 60) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2497 49),Z6982,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3304⟩,⟨⟨Z1003,Z5173,Z1003,Z1003⟩,⟨Z1838,Z6080,Z1838,Z1838⟩,⟨Z2640,(R Z7371 u104 104),Z2640,Z2640⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1122 88),(R Z5318 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1906 109),Z6212,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7524,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3852,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1354,(R (R Z5496 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2176,(R Z6604 u104 104),Z2176,Z2176⟩,⟨Z2877,Z7749,Z2877,Z2877⟩⟩,⟨⟨Z492,Z4378,Z492,Z492⟩,⟨(R u93 Z1492 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6842,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3180⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5095,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1749,(R (R Z5851 u60 60) u124 124),Z1749,Z1749⟩,⟨Z2522,Z7022,Z2522,Z2522⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1171 u24 24),(R Z5368 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1956,Z6368,Z1956,Z1956⟩,⟨Z2768,Z7556,Z2768,Z2768⟩⟩,⟨⟨Z283,Z3881,Z283,Z283⟩,⟨Z1383,Z5537,Z1383,Z1383⟩,⟨Z2198,Z6672,Z2198,Z2198⟩,⟨Z2952,Z7776,Z2952,Z2952⟩⟩,⟨⟨(R Z536 u12 12),Z4532,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),Z5720,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),(R Z6862 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3233⟩,⟨⟨Z907,Z5122,Z907,Z907⟩,⟨(R Z1791 u39 39),(R Z5922 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),Z7092,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1242 88),(R Z5389 u84 84),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6428,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2796,(R Z7611 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4156,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1406,Z5580,Z1406,Z1406⟩,⟨(R Z2238 u111 111),Z6729,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2997,(R Z7807 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z595 76),Z4608,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1568 29),Z5752,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2456,Z6914,Z2456,Z2456⟩,Z3273⟩,⟨⟨Z980,Z5148,Z980,Z980⟩,⟨Z1826,Z6020,Z1826,Z1826⟩,⟨(R u113 Z2602 113),(R Z7270 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,Z5449,Z1316,Z1316⟩,⟨(R u109 Z2116 109),(R Z6540 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,Z7725,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),(R Z4277 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1442 76),(R (R Z5614 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2277 76),(R Z6810 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3047 u124 124),Z7847,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4727 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u88 Z1650 88),(R (R Z5799 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2505 49),Z6990,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z1010 u24 24),Z5177,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1847,Z6093,Z1847,Z1847⟩,⟨(R Z2650 u60 60),Z7491,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1070 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z6128,Z1858,Z1858⟩,⟨Z2660,Z7498,Z2660,Z2660⟩⟩,⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z1328,Z5462,Z1328,Z1328⟩,⟨Z2150,Z6560,Z2150,Z2150⟩,⟨Z2852,Z7734,Z2852,Z2852⟩⟩,⟨⟨Z478,(R (R (R Z4304 u60 60) u84 84) u124 124),Z478,Z478⟩,⟨(R u29 Z1470 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2289 u124 124),Z6817,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3105⟩,⟨⟨Z715,(R Z5077 u84 84),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5808 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6996,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1133 88),(R Z5343 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1931,Z6256,Z1931,Z1931⟩,⟨Z2742,Z7537,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,(R (R Z5503 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2182,(R Z6624 u104 104),Z2182,Z2182⟩,⟨Z2893,Z7756,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),Z4426,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1501 29),Z5688,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6849,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3196⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5103,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5859,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z7039,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1179 88),(R Z5377 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1969,Z6380,Z1969,Z1969⟩,⟨Z2775,(R Z7580 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R Z294 u72 72),Z3886,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1390,Z5552,Z1390,Z1390⟩,⟨Z2214,Z6688,Z2214,Z2214⟩,⟨Z2978,Z7786,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4544 u60 60) u124 124),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1533 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6871,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3246⟩,⟨⟨(R Z930 u84 84),Z5131,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1809 103),Z5976,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,Z7158,Z2575,Z2575⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R u8 Z2043 8),Z6448,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2815,Z7630,Z2815,Z2815⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4180 u60 60) u124 124),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1411,Z5591,Z1411,Z1411⟩,⟨Z2244,Z6793,Z2244,Z2244⟩,⟨Z3018,(R Z7816 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z606 76),Z4652,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1592 93),Z5768,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6954,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3284⟩,⟨⟨Z988,Z5159,Z988,Z988⟩,⟨Z1831,Z6048,Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z7291,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1091,Z5188,Z1091,Z1091⟩,⟨(R Z1865 u104 104),Z6152,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7514 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z165 u12 12),Z3830,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1344,Z5474,Z1344,Z1344⟩,⟨Z2158,Z6576,Z2158,Z2158⟩,⟨(R Z2866 u24 24),(R Z7741 u104 104),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R Z482 u12 12),Z4332,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u29 Z1483 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z6833,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z5084 u84 84),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1723,(R (R Z5814 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R Z7010 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1137 88),(R Z5350 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1938,Z6272,Z1938,Z1938⟩,⟨Z2754,(R Z7542 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z257,Z3874,Z257,Z257⟩,⟨Z1370,Z5516,Z1370,Z1370⟩,⟨Z2186,Z6644,Z2186,Z2186⟩,⟨(R u113 Z2927 113),Z7766,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z503,(R (R Z4458 u60 60) u124 124),Z503,Z503⟩,⟨(R u29 Z1505 29),Z5700,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6854,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3207⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5108,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,Z5864,Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z7085,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3730,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1183 88),(R Z5381 u84 84),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1974 u104 104),Z6396,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,Z7585,Z2781,Z2781⟩⟩,⟨⟨Z298,Z4134,Z298,Z298⟩,⟨Z1396,(R (R Z5569 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2224,Z6708,Z2224,Z2224⟩,⟨Z2990,(R Z7798 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z548 76),Z4566,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1552,(R (R Z5744 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u45 Z2383 45),Z6875,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3261 u111 111)⟩,⟨⟨Z934,Z5137,Z934,Z934⟩,⟨Z1819,Z5992,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R Z7207 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2048 8),Z6508,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2822,Z7703,Z2822,Z2822⟩⟩,⟨⟨(R u8 Z366 8),(R Z4256 u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1415,Z5599,Z1415,Z1415⟩,⟨(R (R Z2267 u12 12) u60 60),Z6799,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3037,Z7825,Z3037,Z3037⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4702,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1606,(R (R Z5780 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6965,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3298⟩,⟨⟨Z997,Z5163,Z997,Z997⟩,⟨Z1835,Z6064,Z1835,Z1835⟩,⟨(R u113 Z2617 113),Z7356,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1117 u24 24),Z5192,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1870 u104 104),Z6196,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2694 49),Z7519,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨Z1349,(R (R Z5491 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2170,Z6592,Z2170,Z2170⟩,⟨Z2871,(R Z7746 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z488 76),Z4362,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),Z5658,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6839,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3169⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z5090,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨Z1735,Z5846,Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z7015 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1161,(R Z5357 u84 84),Z1161,Z1161⟩,⟨Z1947,Z6352,Z1947,Z1947⟩,⟨Z2762,Z7546,Z2762,Z2762⟩⟩,⟨⟨Z267,Z3878,Z267,Z267⟩,⟨Z1380,Z5527,Z1380,Z1380⟩,⟨Z2193,Z6660,Z2193,Z2193⟩,⟨(R u113 Z2939 113),(R Z7773 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,Z4518,Z512,Z512⟩,⟨(R u29 Z1509 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),(R Z6858 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3216⟩,⟨⟨Z883,Z5113,Z883,Z883⟩,⟨(R Z1786 u39 39),(R (R Z5870 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),Z7089,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1229 88),(R Z5386 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2019 103),Z6416,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2785,(R Z7597 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4148,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1403,Z5576,Z1403,Z1403⟩,⟨Z2235,(R Z6723 u104 104),Z2235,Z2235⟩,⟨(R Z2994 u124 124),(R Z7803 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4579 u60 60) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1557 29),Z5748,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2444 16),Z6882,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3267⟩,⟨⟨Z959,(R (R Z5145 u60 60) u124 124),Z959,Z959⟩,⟨Z1823,Z6008,Z1823,Z1823⟩,⟨(R u49 Z2589 49),Z7263,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5437,Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6524,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2833 103),(R Z7710 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4270 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5605 u60 60) u124 124),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u76 Z2272 76),Z6805,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3043,Z7840,Z3043,Z3043⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z4723 u60 60) u124 124),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u88 Z1641 88),(R (R Z5787 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2500 49),(R Z6984 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3305⟩,⟨⟨Z1004,Z5174,Z1004,Z1004⟩,⟨Z1843,Z6084,Z1843,Z1843⟩,⟨Z2644,(R Z7375 u104 104),Z2644,Z2644⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1124 88),(R Z5322 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6216,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,Z7526,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3853,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,Z5499,Z1355,Z1355⟩,⟨Z2177,(R Z6608 u104 104),Z2177,Z2177⟩,⟨(R u88 Z2879 88),Z7751,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z495,Z4380,Z495,Z495⟩,⟨(R u93 Z1493 93),Z5671,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3181⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5096,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1750,Z5852,Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z7025,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z5370 u60 60) u84 84) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1957,(R Z6369 u104 104),Z1957,Z1957⟩,⟨Z2771,Z7559,Z2771,Z2771⟩⟩,⟨⟨Z290,Z3882,Z290,Z290⟩,⟨Z1384,(R (R Z5539 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2199,Z6676,Z2199,Z2199⟩,⟨Z2965,Z7777,Z2965,Z2965⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4534,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 Z1529 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z6863,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3234⟩,⟨⟨Z926,(R (R Z5124 u60 60) u124 124),Z926,Z926⟩,⟨(R u103 Z1796 103),Z5938,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),Z7093,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5399 u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6432,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2802,Z7612,Z2802,Z2802⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4166,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1407,(R (R Z5581 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2240 u111 111),Z6743,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z2998 u124 124),(R Z7810 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4610 u60 60) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1580 93),Z5757,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,Z6946,Z2473,Z2473⟩,Z3274⟩,⟨⟨(R Z983 u84 84),Z5151,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,Z6024,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z7272,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,(R (R Z5451 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6544,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z7730,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),(R Z4280 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1445 76),Z5619,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2279,Z6811,Z2279,Z2279⟩,⟨(R Z3048 u124 124),Z7848,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4728 u60 60) u124 124),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1655 u80 80),Z5800,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6991,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z1015 u24 24),Z5179,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1848,Z6095,Z1848,Z1848⟩,⟨Z2651,(R Z7493 u104 104),Z2651,Z2651⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1076 93),Z5185,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z6132,Z1859,Z1859⟩,⟨(R Z2675 u124 124),Z7499,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z147 8),Z3826,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1329,Z5463,Z1329,Z1329⟩,⟨Z2151,Z6564,Z2151,Z2151⟩,⟨Z2854,Z7735,Z2854,Z2854⟩⟩,⟨⟨Z479,(R Z4308 u84 84),Z479,Z479⟩,⟨(R u29 Z1473 29),Z5643,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6829,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5078 u84 84),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5809,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7001 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1134 88),(R Z5346 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1934,Z6260,Z1934,Z1934⟩,⟨Z2748,(R Z7539 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R Z244 u77 77),Z3866,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1360,(R (R Z5506 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2183,(R Z6628 u104 104),Z2183,Z2183⟩,⟨(R u49 Z2895 49),Z7757,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4434,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1502 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6850,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3201⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5104,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R (R Z5860 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z7054,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1180 88),(R Z5378 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1971 u104 104),Z6384,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2776,Z7581,Z2776,Z2776⟩⟩,⟨⟨(R Z295 u72 72),(R Z4126 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1393,Z5554,Z1393,Z1393⟩,⟨Z2217,Z6692,Z2217,Z2217⟩,⟨Z2979,Z7789,Z2979,Z2979⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4550,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 Z1534 93),Z5739,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z6872,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z931 u84 84),Z5133,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1810 103),Z5977,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2576 49),Z7165,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,(R Z5410 u84 84),Z1254,Z1254⟩,⟨Z2044,Z6496,Z2044,Z2044⟩,⟨(R u103 Z2816 103),Z7632,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u8 Z360 8),Z4182,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1412,Z5592,Z1412,Z1412⟩,⟨Z2247,Z6795,Z2247,Z2247⟩,⟨(R Z3020 u60 60),(R Z7817 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4662 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5771 u60 60) u124 124),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6957,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3292⟩,⟨⟨Z991,Z5160,Z991,Z991⟩,⟨Z1832,Z6049,Z1832,Z1832⟩,⟨(R u113 Z2614 113),(R Z7312 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,Z5189,Z1095,Z1095⟩,⟨(R Z1866 u104 104),Z6156,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7515,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z176 76),Z3842,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1346,Z5475,Z1346,Z1346⟩,⟨Z2159,Z6580,Z2159,Z2159⟩,⟨Z2867,(R Z7742 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z483 u12 12),Z4334,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2308 45),Z6834,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z722 u77 77),(R (R (R Z5085 u60 60) u84 84) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1729,(R (R Z5815 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2515 113),(R Z7011 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3328⟩⟩,⟨⟨⟨Z35,Z3653,Z35,Z35⟩,⟨Z1140,(R Z5351 u84 84),Z1140,Z1140⟩,⟨Z1940,Z6280,Z1940,Z1940⟩,⟨Z2755,(R Z7543 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u8 Z261 8),Z3875,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1374,(R (R Z5518 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2187,Z6648,Z2187,Z2187⟩,⟨(R u113 Z2928 113),(R Z7769 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z504,Z4462,Z504,Z504⟩,⟨(R u29 Z1506 29),Z5701,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6855,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3208⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5110,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,(R (R Z5866 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z7086,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3732,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1184 88),(R Z5383 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1976 u104 104),Z6400,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2782,Z7587,Z2782,Z2782⟩⟩,⟨⟨(R Z299 u72 72),Z4138,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1400,Z5570,Z1400,Z1400⟩,⟨Z2225,Z6712,Z2225,Z2225⟩,⟨Z2991,(R Z7799 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z550 79),Z4568,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z6876,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3263 u111 111)⟩,⟨⟨Z941,Z5138,Z941,Z941⟩,⟨Z1820,Z5996,Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R Z7219 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2049 8),Z6512,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2823 103),(R Z7706 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4258 u84 84),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1418,Z5601,Z1418,Z1418⟩,⟨(R (R Z2268 u12 12) u60 60),Z6800,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3038,Z7833,Z3038,Z3038⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4706,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u16 Z1625 16),(R (R Z5783 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2494 49),Z6966,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3299⟩,⟨⟨Z998,Z5164,Z998,Z998⟩,⟨Z1836,Z6068,Z1836,Z1836⟩,⟨Z2626,(R Z7362 u104 104),Z2626,Z2626⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),(R Z5314 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6200,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z7521,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,Z5493,Z1352,Z1352⟩,⟨Z2171,Z6596,Z2171,Z2171⟩,⟨(R u88 Z2873 88),(R Z7747 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u76 Z489 76),Z4366,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z6840 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3176⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z5092,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1736,(R (R Z5847 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z7017,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R Z5358 u84 84),Z1167,Z1167⟩,⟨Z1948,Z6360,Z1948,Z1948⟩,⟨Z2763,Z7548,Z2763,Z2763⟩⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨Z1381,(R (R Z5529 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2196,Z6664,Z2196,Z2196⟩,⟨Z2942,(R Z7774 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4526,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1510 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),(R Z6860 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3228⟩,⟨⟨Z894,Z5116,Z894,Z894⟩,⟨(R Z1788 u39 39),(R (R Z5872 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),Z7090,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3451⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,⟨(R u88 Z1231 88),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 Z2022 103),(R Z6420 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2786,(R Z7606 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u103 Z342 103),Z4152,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1404,(R (R Z5578 u60 60) u124 124),Z1404,Z1404⟩,⟨(R Z2236 u111 111),Z6726,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2995 u124 124),(R Z7805 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4580 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1564 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2453 16),Z6883,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3268⟩,⟨⟨Z960,Z5146,Z960,Z960⟩,⟨Z1824,Z6012,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R Z7266 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1309,Z5438,Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z6532,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2835,Z7718,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),(R Z4274 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5607,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2273,Z6807,Z2273,Z2273⟩,⟨Z3044,Z7844,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4724 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u88 Z1643 88),Z5796,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2502 49),Z6987,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3306⟩,⟨⟨Z1005,(R (R Z5175 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1844,Z6088,Z1844,Z1844⟩,⟨Z2647,Z7390,Z2647,Z2647⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1125 88),(R Z5335 u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6224,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,(R Z7531 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R (R Z5500 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2178,(R Z6612 u104 104),Z2178,Z2178⟩,⟨(R u88 Z2881 88),Z7752,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u76 Z496 76),Z4386,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1495 93),Z5673,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6846,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3182⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5098,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1751,Z5853,Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z7029,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1173 u24 24),(R Z5373 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1960,(R Z6371 u104 104),Z1960,Z1960⟩,⟨Z2772,Z7564,Z2772,Z2772⟩⟩,⟨⟨Z291,Z3883,Z291,Z291⟩,⟨Z1385,Z5540,Z1385,Z1385⟩,⟨Z2209,Z6677,Z2209,Z2209⟩,⟨(R Z2969 u60 60),Z7782,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4538,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u93 Z1530 93),Z5723,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),Z6864,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3235⟩,⟨⟨Z927,Z5126,Z927,Z927⟩,⟨(R u103 Z1797 103),Z5956,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2556 113),Z7094,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6436,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R Z2808 u39 39),Z7618,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u8 Z354 8),Z4170,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1408,(R (R Z5584 u60 60) u124 124),Z1408,Z1408⟩,⟨(R Z2241 u111 111),Z6746,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2999,(R Z7811 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4612 u60 60) u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5758 u60 60) u124 124),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6948,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3278⟩,⟨⟨(R Z984 u84 84),(R (R Z5154 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,Z6028,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z7278,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1322,Z5455,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6548,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2845,Z7731,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z452 65),(R Z4286 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1451 76),Z5620,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u76 Z2281 76),Z6812,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3049 u124 124),Z7849,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z684 16),Z4730,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5801,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6993 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3313 u124 124)⟩,⟨⟨Z1042,(R (R Z5180 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1852,Z6100,Z1852,Z1852⟩,⟨(R Z2652 u60 60),Z7494,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27675 ok27675)
