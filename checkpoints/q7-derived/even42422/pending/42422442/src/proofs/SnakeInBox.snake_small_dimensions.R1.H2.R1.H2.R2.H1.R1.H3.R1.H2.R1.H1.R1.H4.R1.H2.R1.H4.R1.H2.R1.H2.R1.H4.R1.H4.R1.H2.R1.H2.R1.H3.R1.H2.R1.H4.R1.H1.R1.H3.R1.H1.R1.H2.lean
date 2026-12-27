import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s25233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213927071788) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 136350985207852) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254355) (lf 1130534362313244752) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310421719) (lf 936856480538820676) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9740205152082650513412) (lf 16644374568) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564861) (lf 954868679756595264) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 936823495189987336) (lf 8523604055) (lf 8523604055)) (lf 3195139)) (node (node (lf 47832447049751) (lf 116561923440716) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926681115943860034904130) (lf 891797947766325260) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 738668410120208398) (lf 7449927719) (lf 7449927719)) (lf 3260743)) (node (node (lf 8412526037914533249156) (lf 7379472340983537303592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 1130517866685792292) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 747687701855387684) (lf 16040911023) (lf 16040911023)) (lf 11274838056))) (node (node (node (lf 1204363) (lf 136352529563702) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 7527136368864564609070) (lf 16308953267) (lf 16308953267)) (node (lf 1108003719927611542) (lf 1130537662727225452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249018101) (lf 8707800060372300988486) (lf 17249018101) (lf 17249018101))) (node (node (lf 112711552835723) (lf 98967723868206) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548349) (lf 136353132691532) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 7674485122781442850828) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457297)) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (node (lf 47834058006599) (lf 85221681070094) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892521) (lf 9076689875064563744782) (lf 1892521) (lf 1892521)) (lf 3359067)) (node (node (lf 8486322021408760414342) (lf 1116988376374165544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806791) (lf 1130517866820010022) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986913395) (lf 9076689887159191650340) (lf 7986913395) (lf 7986913395)) (lf 639043))) (node (node (node (lf 10000343173) (lf 116553870327875) (lf 10000343173) (lf 10000343173)) (node (lf 1098981675319574692) (lf 9371909855430677545006) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 639585917635510280) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 1098992666073038928) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86871016292486) (lf 12080234548) (lf 86871016292486) (lf 86871016292486)) (node (lf 8523358271) (lf 1130481580922486792) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 7674593209172499939340) (lf 942147) (lf 942147)) (lf 3195173)) (node (node (lf 10671546511) (lf 6420241643651337650206) (lf 10671546511) (lf 10671546511)) (node (lf 44535120453641) (lf 1130494775867523092) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 7674737328758622568468) (lf 16040943819) (lf 16040943819)) (lf 3244397)) (node (node (lf 11342749833) (lf 7896107275837910876200) (lf 11342749833) (lf 11342749833)) (node (lf 6510223437) (lf 10402594872) (lf 6510223437) (lf 6510223437)) (node (lf 134706483601589) (lf 7674728331454972461094) (lf 134706483601589) (lf 134706483601589)) (lf 774708756708950046))) (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (node (lf 1107989974220161190) (lf 900819986267308086) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820749) (lf 7674593206973476683784) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002305) (lf 1153056760375722092) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1543675923) (lf 112163071557696) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 1130533257969762312) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1153035863212032012) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 1351717) (lf 9371810767442782191646) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 137998776074262) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676909) (lf 7305793441184017317910) (lf 15906676909) (lf 15906676909)) (lf 3219847)) (node (node (lf 130303739076749) (lf 7895990184446622285868) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 1130537660042870852) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040562678857908) (lf 108857557303352) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 900827139132686376)))) (node (node (node (node (lf 286739) (lf 810743601377476654) (lf 286739) (lf 286739)) (node (lf 4362461229) (lf 1117015864433705004) (lf 4362461229) (lf 4362461229)) (node (lf 65426780905495) (lf 140754334384208) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 9076734940747651481668) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13490004101) (lf 98967589650476) (lf 13490004101) (lf 13490004101)) (node (lf 2056381) (lf 1117010368217661504) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 1062924286098604040) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 10671546515) (lf 138552156323916) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115943859833552900) (lf 1130533258238197772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1958119) (lf 747675609374965774) (lf 1958119) (lf 1958119)) (lf 3391821)) (node (node (lf 88858040197222780681601030) (lf 7895981175048344272936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 1071946881670430756) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 1153012775078117412) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 11678277678))) (node (node (node (lf 1089541) (lf 109956397858883) (lf 1089541) (lf 1089541)) (node (lf 64325255864357) (lf 1116998272381616174) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603593) (lf 1130537662861443182) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072827) (lf 1153035867104346182) (lf 2072827) (lf 2072827))) (node (node (lf 918828891447050372) (lf 112161863598126) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107765) (lf 1135043459230433356) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 8707529812508821061644) (lf 15101305041) (lf 15101305041)) (lf 3211543)) (node (node (lf 10134659209) (lf 16644833376) (lf 10134659209) (lf 10134659209)) (node (lf 127008023060679) (lf 891797947900542990) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876169) (lf 1153035863346249742) (lf 1876169) (lf 1876169)) (lf 3318163)) (node (node (lf 31338833174565) (lf 7822230227550390878248) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197523471) (lf 1130533259983028262) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 8781587017975575740452) (lf 16577880275) (lf 16577880275)) (lf 14362001443))) (node (node (node (lf 11074117765) (lf 963886879429279828) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319459988) (lf 7822239241346715402292) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 639585919782993928) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 1153052360450097232) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 783713206178758790) (lf 138550545711156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8523341871) (lf 1130494775062216712) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 140746884055052) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 1581215) (lf 9371720695450234617886) (lf 1581215) (lf 1581215)) (node (lf 48933166948361) (lf 1130517865612050452) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478765) (lf 9002947938064399990804) (lf 68726792478765) (lf 68726792478765)) (lf 3211631)) (node (node (lf 11745468587) (lf 1117004869048827944) (lf 11745468587) (lf 11745468587)) (node (lf 15101206729) (lf 138005084799032) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205973) (lf 891803991590617126) (lf 136905641205973) (lf 136905641205973)) (lf 900806791725080606))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 74772696727560) (lf 15101305037) (lf 15101305037)) (lf 17249067201)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441922748) (lf 1130538755527983112) (lf 140750441922748) (lf 140750441922748)) (node (lf 2007269) (lf 9076861010750892507148) (lf 2007269) (lf 2007269)) (lf 3506497)) (node (node (lf 88255274378863047984037892) (lf 136350045683742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 137998776336406) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1153029266813255702) (lf 139104127590605) (lf 139104127590605)) (lf 3506557)) (node (node (lf 1062952877763674252) (lf 9371756731943835041836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470319301) (lf 936857584546742342) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 17180590136) (lf 69826975031351) (lf 69826975031351)) (lf 963877533915988008)))) (node (node (node (node (lf 1138821) (lf 1008913530592428078) (lf 1138821) (lf 1138821)) (node (lf 368681) (lf 810743595673223214) (lf 368681) (lf 368681)) (node (lf 103367511432038389123694614) (lf 138005084799064) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372063017957968363702) (lf 1098986069003272260) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1006739467) (lf 112161729380396) (lf 1006739467) (lf 1006739467)) (node (lf 2056383) (lf 1144050657679884352) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 140746615881736) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 12282224791) (lf 15033172046) (lf 12282224791) (lf 12282224791)) (node (lf 125908377247941) (lf 140747891376140) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 78071231610894) (lf 16577847527) (lf 16577847527)) (lf 3539279)) (node (node (lf 127005338443943) (lf 6715398561528040243240) (lf 127005338443943) (lf 127005338443943)) (node (lf 121509793800333) (lf 140748495478820) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105583) (lf 140748494667812) (lf 2105583) (lf 2105583)) (lf 12080144436))) (node (node (node (lf 4630585349) (lf 963880284506996808) (lf 4630585349) (lf 4630585349)) (node (lf 99517816152213) (lf 7896107279136445759534) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549287205854937160) (lf 140754334695542) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2072701) (lf 140750776631366) (lf 2072701) (lf 2072701))) (node (node (lf 2080497675) (lf 123156980039726) (lf 2080497675) (lf 2080497675)) (node (lf 16980123837) (lf 139654620758094) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 675616915825278988) (lf 843877) (lf 843877)) (lf 3326231)) (node (node (lf 253979) (lf 17047683198) (lf 253979) (lf 253979)) (node (lf 1035937878814244998) (lf 1062934733740933134) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2040009) (lf 9076861011850404134926) (lf 2040009) (lf 2040009)) (lf 3490145)) (node (node (lf 31338833174537) (lf 7896026211044618059816) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 1130538757541249062) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329300533) (lf 1062939679261392932) (lf 68727329300533) (lf 68727329300533)) (lf 15033983072))) (node (node (node (lf 13221798021) (lf 94568603549726) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508503) (lf 1116998272784269364) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 675614716802023432) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 140753326932056) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 122889) (lf 112162400469046) (lf 122889) (lf 122889)) (node (lf 12953575583) (lf 1130511267736879112) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 1153029266142167052) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 303139) (lf 783713201815928862) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 1130534358286712852) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 1153055654958497812) (lf 16980484331) (lf 16980484331)) (lf 3342703)) (node (node (lf 15772016811) (lf 1117010366607048744) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 1130512371275055172) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 1071947978161979430) (lf 139104664461493) (lf 139104664461493)) (lf 963857187447791646))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (node (lf 35737953542185) (lf 1117015865104793654) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353229) (lf 882780299661443080) (lf 16980353229) (lf 16980353229)) (lf 17249050817)) (node (node (lf 14295408787) (lf 112163608428616) (lf 14295408787) (lf 14295408787)) (node (lf 680003) (lf 698139315498287116) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 7674521152677973508110) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 125905692598437) (lf 9298113863140357341214) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 140754333909014) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1153030366324899862) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 3154436111) (lf 1116998272247398444) (lf 3154436111) (lf 3154436111)) (node (lf 134704470204565) (lf 1130533262130511942) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538391) (lf 140753863868472) (lf 136905775538391) (lf 136905775538391)) (lf 783720904101576748)))) (node (node (node (node (lf 1138823) (lf 136351522775092) (lf 1138823) (lf 1138823)) (node (lf 12282405043) (lf 7527091332868290822190) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 17181925464) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 1153051260133146692) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13624270987) (lf 123156845821996) (lf 13624270987) (lf 13624270987)) (node (lf 1400987) (lf 136352864256072) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 1153055654153191432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260681)) (node (node (lf 14429905047) (lf 123159530176596) (lf 14429905047) (lf 14429905047)) (node (lf 8412634141899923931268) (lf 1130485979371716622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 882783598196326414) (lf 16577781927) (lf 16577781927)) (lf 3490135)) (node (node (lf 127005338427527) (lf 783718699374067752) (lf 127005338427527) (lf 127005338427527)) (node (lf 8707800064226900869260) (lf 882796796832153638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941713) (lf 1153029267752779812) (lf 1941713) (lf 1941713)) (lf 12885450816))) (node (node (node (lf 2483200005) (lf 1144024264971190339) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460773) (lf 136351119425582) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608356753915930) (lf 7674476113383164837896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 9076897071433748742214) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 43433863667727) (lf 100067638165556) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564735) (lf 1135043460572610656) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 7674584201973245181964) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 1302559) (lf 7084306415907579953182) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 140754333843470) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117019166727536808) (lf 140747420925972) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3195235)) (node (node (lf 3825541129) (lf 1116998271978962984) (lf 3825541129) (lf 3825541129)) (node (lf 53331750412361) (lf 108862053597240) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641320661) (lf 936839987327336486) (lf 136905641320661) (lf 136905641320661)) (lf 2031811))) (node (node (node (lf 2617319431) (lf 105563719991326) (lf 2617319431) (lf 2617319431)) (node (lf 135801968418983) (lf 918833285265195060) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 7674584199774221926408) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 140753998102616) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 663565) (lf 16644489270) (lf 663565) (lf 663565)) (node (lf 17114325175) (lf 1130517864806744072) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 9076689873965052117004) (lf 1876069) (lf 1876069)) (lf 3178809)) (node (node (lf 1351843) (lf 7084360459103108497438) (lf 1351843) (lf 1351843)) (node (lf 14027399365) (lf 1130493676490096662) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639725) (lf 8707601875600417259542) (lf 139104127639725) (lf 139104127639725)) (lf 3309943)) (node (node (lf 7315234853) (lf 1144050656069271592) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 1062957274601717828) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513076) (lf 936856480001851448) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878297596123529256))) (node (node (node (lf 13356032135) (lf 11274928168) (lf 13356032135) (lf 13356032135)) (node (lf 1007677) (lf 918839882334961728) (lf 1007677) (lf 1007677)) (node (lf 6510338127) (lf 7674737322161552801800) (lf 6510338127) (lf 6510338127)) (lf 17248821441)) (node (node (lf 14295670933) (lf 16644636744) (lf 14295670933) (lf 14295670933)) (node (lf 1728707) (lf 747682759690207244) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 738668407972724750) (lf 15369543845) (lf 15369543845)) (lf 3342661)) (node (node (lf 125906229502117) (lf 6420241649148895789096) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 882795697320525860) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 1098960780235833366) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539327)) (node (node (lf 131403384938639) (lf 7822338316140471222316) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 140754334302278) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672183) (lf 8781541999571487998020) (lf 140204444672183) (lf 140204444672183)) (lf 864785697394393132))))) (node (node (node (node (node (lf 155653) (lf 1008900885470511148) (lf 155653) (lf 155653)) (node (lf 1071961176664227982) (lf 1117009267363840044) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 1130537660848177232) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 8707800059272789360708) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11342520455) (lf 138549740404776) (lf 11342520455) (lf 11342520455)) (node (lf 1548467) (lf 136352327385152) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 9002947931467330224136) (lf 6376054815) (lf 6376054815)) (lf 3219847)) (node (node (lf 10256632915856606773254) (lf 117661435084876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926090784102505085681668) (lf 936833944040112140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 8781388847497343172622) (lf 7986798663) (lf 7986798663)) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 7527046293573482151976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 137999715860516) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718383) (lf 7674593222366639472676) (lf 17114718383) (lf 17114718383)) (lf 11544059948))) (node (node (node (lf 1335435) (lf 900827140743299136) (lf 1335435) (lf 1335435)) (node (lf 8929043885775664726162) (lf 864786791201767470) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 1108015261108060268) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477940) (lf 8781587036667273412678) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 112711552835717) (lf 100067235512366) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575925) (lf 1144026463994495052) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401323098192) (lf 639588118806249484) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195157)) (node (node (lf 118209782145159) (lf 16644751446) (lf 118209782145159) (lf 118209782145159)) (node (lf 98530627489893313900199942) (lf 137998239203342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999689) (lf 1153030365788028942) (lf 16711999689) (lf 16711999689)) (lf 3391835)) (node (node (lf 8486322024707295297670) (lf 9371729708147047514152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523106831) (lf 91269867700262) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577896691) (lf 1153030367264423972) (lf 16577896691) (lf 16577896691)) (lf 14227767331))) (node (node (node (lf 11074084997) (lf 16643637315) (lf 11074084997) (lf 11074084997)) (node (lf 1098981675319574676) (lf 1117015864567922734) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 7231763262812585050120) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 1107999865461997648) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 95667109314694) (lf 117659824472116) (lf 95667109314694) (lf 95667109314694)) (node (lf 4228309023) (lf 698140414741495816) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 8707610877302113878028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941)) (node (node (lf 14966579351) (lf 7084324430306089467934) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 85222083723284) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 891794095985967124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260781)) (node (node (lf 92919873962120) (lf 9298059825442386935848) (lf 92919873962120) (lf 92919873962120)) (node (lf 6510223433) (lf 16845045816) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028069) (lf 882796792335859750) (lf 139104933028069) (lf 139104933028069)) (lf 774706001822973982))) (node (node (node (lf 4764917767) (lf 123155906297886) (lf 4764917767) (lf 4764917767)) (node (lf 1107989974220161174) (lf 7896107283534492270646) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369941) (lf 747672310840082440) (lf 8389369941) (lf 8389369941)) (lf 17249067257)) (node (node (lf 12013707411) (lf 12885540928) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047702584) (lf 1071941932593037320) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 1062926485121859596) (lf 7852564517) (lf 7852564517)) (lf 3375425)) (node (node (lf 29140078370853) (lf 900806792127774750) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1130511268676403222) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 7674728322658879438870) (lf 16980484301) (lf 16980484301)) (lf 3375485)) (node (node (lf 846771849111306380) (lf 8264925065921484406828) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 1130538759554515012) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 140750776483896) (lf 2023543) (lf 2023543)) (lf 918841537642201128)))) (node (node (node (node (lf 548883) (lf 900827139535339566) (lf 548883) (lf 548883)) (node (lf 385069) (lf 1144050656337707052) (lf 385069) (lf 385069)) (node (lf 103367511432038939215151174) (lf 129752774836312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 1153035866970128452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13490266249) (lf 100067101294636) (lf 13490266249) (lf 13490266249)) (node (lf 1564851) (lf 9371909865326282195008) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1071931485487562760) (lf 15101321431) (lf 15101321431)) (lf 3416479)) (node (node (lf 12282159251) (lf 139651667968076) (lf 12282159251) (lf 12282159251)) (node (lf 117111747322053) (lf 1071941932861472780) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023655) (lf 1153012773601722382) (lf 2023655) (lf 2023655)) (lf 3457357)) (node (node (lf 88859811084653856798556166) (lf 1116987276862521384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 1130534359360454692) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 936838887815708708) (lf 1958125) (lf 1958125)) (lf 11677491246))) (node (node (node (lf 872488965) (lf 109964249645128) (lf 872488965) (lf 872488965)) (node (lf 64325255864341) (lf 9298023799943902789678) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 1130538762373087342) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089211) (lf 1062958370959065158) (lf 2089211) (lf 2089211))) (node (node (lf 112161729912970) (lf 11677581358) (lf 112161729912970) (lf 112161729912970)) (node (lf 8389107757) (lf 136353669611598) (lf 8389107757) (lf 8389107757)) (node (lf 17248821469) (lf 6051207673089068548108) (lf 17248821469) (lf 17248821469)) (lf 3227927)) (node (node (lf 1237129) (lf 138553498501216) (lf 1237129) (lf 1237129)) (node (lf 118210990497927) (lf 1130512367651176462) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876137) (lf 1071934784022446094) (lf 1876137) (lf 1876137)) (lf 3375457)) (node (node (lf 22542605918217) (lf 1116991674909098024) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465414) (lf 1071947981182058534) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 9002947946860493013028) (lf 16577880243) (lf 16577880243)) (lf 14362001475))) (node (node (node (lf 13221601413) (lf 963886881576763476) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 8781289765007005958152) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 1153055658985029712) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1006739465) (lf 139650057355316) (lf 1006739465) (lf 1006739465)) (node (lf 8523341855) (lf 85221278416904) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 7305793435686459179020) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 1843359) (lf 6715398556030482104350) (lf 1843359) (lf 1843359)) (node (lf 48933703852041) (lf 137998642118676) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429613) (lf 1153035863748902932) (lf 68726792429613) (lf 68726792429613)) (lf 3244399)) (node (node (lf 11611234443) (lf 136350716772392) (lf 11611234443) (lf 11611234443)) (node (lf 123159329734856) (lf 138005219033144) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641205941) (lf 1153030367398641702) (lf 136905641205941) (lf 136905641205941)) (lf 918821190502998046))) (node (node (node (lf 11208302727) (lf 94569274638376) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558581) (lf 1117004869988352054) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 140746615619592) (lf 16980386013) (lf 16980386013)) (lf 17249050873)) (node (node (lf 1220629) (lf 16644571200) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 140747891343368) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 6051198666989325418510) (lf 1876165) (lf 1876165)) (lf 3522881)) (node (node (lf 88255274414891845003001860) (lf 1134993975838097438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 1062934734277804054) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 7674737329858134196246) (lf 139104127590573) (lf 139104127590573)) (lf 3539325)) (node (node (lf 8707709974640019669132) (lf 7822239236948668891180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 1130517868967493702) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386390070) (lf 1108015258624950328) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 1008898686447255592)))) (node (node (node (node (lf 1204357) (lf 1135014320159031342) (lf 1204357) (lf 1204357)) (node (lf 532525) (lf 7822230230848925761582) (lf 532525) (lf 532525)) (node (lf 135804116164807) (lf 138005219033176) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957968232630) (lf 1107993268392230980) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 9597722763) (lf 11543363628) (lf 9597722763) (lf 9597722763)) (node (lf 1466539) (lf 918844280381472840) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 9076861008551869251592) (lf 14967038111) (lf 14967038111)) (lf 3383707)) (node (node (lf 14429708439) (lf 2031694) (lf 14429708439) (lf 14429708439)) (node (lf 117111747289221) (lf 140754333827084) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 140747018272782) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 100616656707719) (lf 7084333443002902364200) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886822541) (lf 140754334023716) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958097) (lf 7305793448880598712356) (lf 1958097) (lf 1958097)) (lf 12215148598))) (node (node (node (lf 1409392645) (lf 136352864952392) (lf 1409392645) (lf 1409392645)) (node (lf 134702322573477) (lf 9298059828740921819182) (lf 134702322573477) (lf 134702322573477)) (node (lf 778333) (lf 5239505895649074839560) (lf 778333) (lf 778333)) (node (lf 14020088513050675347516) (lf 9076861042636729712710) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3154370575) (lf 16644423726) (lf 3154370575) (lf 3154370575)) (node (lf 12685058221) (lf 1117010369559838804) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 8707538819708075819020) (lf 942181) (lf 942181)) (lf 3359007)) (node (node (lf 1302683) (lf 139654889193596) (lf 1302683) (lf 1302683)) (node (lf 8486466154191170060422) (lf 1071941932995690510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2039977) (lf 7674521155976508391444) (lf 2039977) (lf 2039977)) (lf 3514795)) (node (node (lf 3825541157) (lf 1116992774420742184) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 140754334040102) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 1107975676206186532) (lf 68727329169461) (lf 68727329169461)) (lf 2031651))) (node (node (node (lf 1105927) (lf 95668115193886) (lf 1105927) (lf 1105927)) (node (lf 65424633258007) (lf 900818886755680308) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056395) (lf 1153003977105915912) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 140753461166168) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 663567) (lf 116560447045686) (lf 663567) (lf 663567)) (node (lf 17114341567) (lf 891797947497889800) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 7674737324360576057356) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 319523) (lf 7895990176750040891422) (lf 319523) (lf 319523)) (node (lf 14027399367) (lf 1130537656821645332) (lf 14027399367) (lf 14027399367)) (node (lf 15906726093) (lf 7305649325995941199894) (lf 15906726093) (lf 15906726093)) (lf 3482023)) (node (node (lf 15771984011) (lf 1117015864165269544) (lf 15771984011) (lf 15771984011)) (node (lf 16309199059) (lf 936856485035114564) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 140748629147686) (lf 139104664330421) (lf 139104664330421)) (lf 136350045593630))) (node (node (node (lf 13355835527) (lf 105564391079976) (lf 13355835527) (lf 13355835527)) (node (lf 11511056563710617616424) (lf 1144050657008795702) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1135030266232471756) (lf 9002893888271801679880) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304224555201)) (node (node (lf 117110136283283) (lf 13422411848) (lf 117110136283283) (lf 117110136283283)) (node (lf 1614019) (lf 698140415009931276) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 675618015336906766) (lf 15906676901) (lf 15906676901)) (lf 3227973)) (node (node (lf 99517145063557) (lf 9371909846634584522782) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162629) (lf 747687708499165220) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 936831191771381782) (lf 69826438291503) (lf 69826438291503)) (lf 3441023)) (node (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364932) (lf 1130534361642156102) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538359) (lf 7674737355146901635140) (lf 136905775538359) (lf 136905775538359)) (lf 878297596391964716)))) (node (node (node (node (lf 1204359) (lf 900819991971561526) (lf 1204359) (lf 1204359)) (node (lf 12148170899) (lf 819750794927980590) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 1071986464089030764) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956300021) (lf 1153052359644790852) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 7453250302387237781643) (lf 16644407340) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056363) (lf 1135017065582280776) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 6051171644292049518604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293449)) (node (node (lf 118208171532435) (lf 16644735060) (lf 118208171532435) (lf 118208171532435)) (node (lf 8412670170696942895236) (lf 738675560569667598) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 1153029266276384782) (lf 15503777959) (lf 15503777959)) (lf 3211609)) (node (node (lf 6715398561535624495238) (lf 7822203205952626606120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854109071898132620) (lf 1130511269750145062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105553) (lf 7674737337554715590692) (lf 2105553) (lf 2105553)) (lf 13422362691))) (node (node (node (lf 4630683653) (lf 1144024269602144328) (lf 4630683653) (lf 4630683653)) (node (lf 134702859460757) (lf 1144009971320078382) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 630578720528236552) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 1153055658313941062) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 96217938911371) (lf 105565196386356) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362592311) (lf 698134917183275016) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 738667310608580620) (lf 843843) (lf 843843)) (lf 3490079)) (node (node (lf 10551960965571011592206) (lf 756691604051656734) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933166964805) (lf 1130485979774369812) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 7305793440084505690132) (lf 7449976939) (lf 7449976939)) (lf 3228003)) (node (node (lf 92919941079177) (lf 7527172394363048755240) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465225) (lf 138001997414456) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320629) (lf 91265371144230) (lf 136905641320629) (lf 136905641320629)) (lf 16912449603))) (node (node (node (lf 4764803079) (lf 109961766567966) (lf 4764803079) (lf 4764803079)) (node (lf 135802505322663) (lf 954862082686828596) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 738665111585325064) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 9076870070726705397868) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 663561) (lf 138550679928886) (lf 663561) (lf 663561)) (node (lf 12819226783) (lf 85221278679048) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1153030365653811212) (lf 7852630117) (lf 7852630117)) (lf 3211577)) (node (node (lf 1368227) (lf 1116991674238009374) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 747682760361295894) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 9076536757075279380502) (lf 130307900154029) (lf 130307900154029)) (lf 3342711)) (node (node (lf 7315234829) (lf 6641611587432091074604) (lf 7315234829) (lf 7315234829)) (node (lf 16309182611) (lf 1130533261996294212) (lf 16309182611) (lf 16309182611)) (node (lf 9298276040563618382004) (lf 107758045659192) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 819747495654899752))) (node (node (node (lf 7305658333200028598407) (lf 116559507521576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516123) (lf 7822338327135587500096) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 891787498916200456) (lf 8523620447) (lf 8523620447)) (lf 9482770506747171569856)) (node (node (lf 117110136283269) (lf 138551887888456) (lf 117110136283269) (lf 117110136283269)) (node (lf 1613893) (lf 85221546852364) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7231862345302922264590) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 125906229436549) (lf 6641602578033813061672) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344237589254090412032012) (lf 1130511269615927332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718443) (lf 140747555405846) (lf 17114718443) (lf 17114718443)) (lf 10940039198)) (node (node (lf 855780147877691534) (lf 1117004869317263404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 138002668650576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775440087) (lf 9002902928456405270596) (lf 136905775440087) (lf 136905775440087)) (lf 918828892922937388))))) (node (node (node (node (node (lf 155655) (lf 136350985904172) (lf 155655) (lf 155655)) (node (lf 8781505959233624260750) (lf 9371900847131911159852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 1130538760359821392) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805995245751) (lf 8781587035567761784900) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13490004103) (lf 139649252048936) (lf 13490004103) (lf 13490004103)) (node (lf 1548459) (lf 1135012667535769664) (lf 1548459) (lf 1548459)) (node (lf 8523604047) (lf 9076734907762302648328) (lf 8523604047) (lf 8523604047)) (lf 3260675)) (node (node (lf 10256777031044682629126) (lf 123158993305676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97926681079912863791333380) (lf 85221547114508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 9076536752677232869390) (lf 7986798631) (lf 7986798631)) (lf 3342663)) (node (node (lf 1368103) (lf 774711500119310376) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1062939682415673380) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 747687704002871332) (lf 140203773485231) (lf 140203773485231)) (lf 11543273516))) (node (node (node (lf 1597587) (lf 136352328081472) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 7822284274044454305838) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1130538762238869612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 9002947965552190685254) (lf 1024123) (lf 1024123))) (node (node (lf 94567463469188) (lf 105564793733166) (lf 94567463469188) (lf 94567463469188)) (node (lf 8389140541) (lf 1117009269511323724) (lf 8389140541) (lf 8389140541)) (node (lf 15101321425) (lf 1152999579327774732) (lf 15101321425) (lf 15101321425)) (lf 3277077)) (node (node (lf 7896026205551422750854) (lf 138552827412566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 98531217785703672605851654) (lf 882790748645785614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999657) (lf 936826793724870670) (lf 16711999657) (lf 16711999657)) (lf 3473755)) (node (node (lf 1384489) (lf 7084360464600666636328) (lf 1384489) (lf 1384489)) (node (lf 61028331806735) (lf 137999850078246) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662547) (lf 936838888352776228) (lf 16443662547) (lf 16443662547)) (lf 14227767363))) (node (node (node (lf 13221568645) (lf 16644595790) (lf 13221568645) (lf 13221568645)) (node (lf 1098977826827436180) (lf 9298167915131978907694) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 7305550239107557474312) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 140751447720016) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 95668115988618) (lf 123157382692916) (lf 95668115988618) (lf 95668115988618)) (node (lf 8523341879) (lf 1130493675550572552) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 936825693676175372) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 14966579343) (lf 774706002561171486) (lf 14966579343) (lf 14966579343)) (node (lf 48933703852101) (lf 137998641856532) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 1153030366190682132) (lf 1941613) (lf 1941613)) (lf 3309933)) (node (node (lf 1400875) (lf 918826688195428392) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 129752774836280) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 1153029267886997542) (lf 139104933028053) (lf 139104933028053)) (lf 878296495940796446))) (node (node (node (lf 4765048839) (lf 16644292638) (lf 4765048839) (lf 4765048839)) (node (lf 1107986125593821334) (lf 9371846809433940754486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369933) (lf 1153012773199069192) (lf 8389369933) (lf 8389369933)) (lf 141304358969537)) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (node (lf 17248559295) (lf 1130534357481406472) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 1107962482066653196) (lf 6778560549) (lf 6778560549)) (lf 3408193)) (node (node (lf 88253503491431971867082756) (lf 9371846796239801221150) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 891795194289283094) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 882787996242837526) (lf 16980484269) (lf 16980484269)) (lf 3391869)) (node (node (lf 1062952877763674276) (lf 7379508371979579588652) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 140750642962500) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975260759) (lf 114355115524152) (lf 69826975260759) (lf 69826975260759)) (lf 107213658636328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841538044854318) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 385065) (lf 7084360467899201519662) (lf 385065) (lf 385065)) (node (lf 103366625961301253300994070) (lf 138004547862616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805189939383) (lf 1062957271447437380) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 900812293645844612) (lf 105564659515436) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564843) (lf 1117015865775882304) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 1098953083654438920) (lf 17114603743) (lf 17114603743)) (lf 3449251)) (node (node (lf 14429642899) (lf 14227767374) (lf 14429642899) (lf 14429642899)) (node (lf 112713432342661) (lf 1130537656284774412) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892551) (lf 891790796243009550) (lf 1892551) (lf 1892551)) (lf 3359055)) (node (node (lf 88859811120682653817520134) (lf 9297933724652820332584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323533) (lf 1130537657895387172) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248936173) (lf 90165859516452) (lf 17248936173) (lf 17248936173)) (lf 13087653934))) (node (node (node (lf 1409359877) (lf 954873077803057219) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 900815588220796974) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332425) (lf 140754334629998) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056435) (lf 1071965570348023878) (lf 2056435) (lf 2056435))) (node (node (lf 112161729912964) (lf 116559910174766) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953559221) (lf 1144031961552699470) (lf 12953559221) (lf 12953559221)) (node (lf 17248821457) (lf 7305586270103599759372) (lf 17248821457) (lf 17248821457)) (lf 3277079)) (node (node (lf 1220745) (lf 139653010145376) (lf 1220745) (lf 1220745)) (node (lf 1035945575462789314) (lf 936833944174329870) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16711983305) (lf 1107963581578280974) (lf 16711983305) (lf 16711983305)) (lf 3408225)) (node (node (lf 3825541159) (lf 7379517376979811090472) (lf 3825541159) (lf 3825541159)) (node (lf 100948774286038799349235726) (lf 1130534359494672422) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224480056519836713138) (lf 9076734923155465437220) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 15033720928))) (node (node (node (lf 11074183301) (lf 136354475565152) (lf 11074183301) (lf 11074183301)) (node (lf 31339772698647) (lf 7527136372163099492404) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 1152999579059339272) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 1153056758496673872) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122893) (lf 105565330604086) (lf 122893) (lf 122893)) (node (lf 12953575607) (lf 137997836550152) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 7674728317161321299980) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 1843393) (lf 7084333437505344225310) (lf 1843393) (lf 1843393)) (node (lf 114912455614661) (lf 1062934734143586324) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792233005) (lf 140747421188116) (lf 68726792233005) (lf 68726792233005)) (lf 3285391)) (node (node (lf 15772000427) (lf 1117009267095404584) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 17181925432) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 936839987864404006) (lf 136905641074869) (lf 136905641074869)) (lf 86866653634590))) (node (node (node (lf 13355786375) (lf 95668786282536) (lf 13355786375) (lf 13355786375)) (node (lf 31339772813353) (lf 1117009268034928694) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804045) (lf 7305793433487435923464) (lf 14832804045) (lf 14832804045)) (lf 141304224751809)) (node (node (lf 10182981059645083369476) (lf 138551351017536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 581699) (lf 140754333794312) (lf 581699) (lf 581699)) (node (lf 1876133) (lf 6051207674188580175886) (lf 1876133) (lf 1876133)) (lf 3547567)) (node (node (lf 99517413531813) (lf 1144001175227056158) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772246155) (lf 1130534358420930582) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 891795195497594902) (lf 130307497500845) (lf 130307497500845)) (lf 3359103)) (node (node (lf 1062952877763625100) (lf 1116992774689177644) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134705007206597) (lf 138001997561926) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798700558169410289718) (lf 140753326932024) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 1008913530189774888)))) (node (node (node (node (lf 1335429) (lf 819754099167117364) (lf 1335429) (lf 1335429)) (node (lf 532521) (lf 7084369475098456277038) (lf 532521) (lf 532521)) (node (lf 135804116164759) (lf 17181139032) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 140750642413636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476770955) (lf 116559775957036) (lf 11476770955) (lf 11476770955)) (node (lf 1466523) (lf 7896125307828606435400) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 1153051256106614792) (lf 17114587295) (lf 17114587295)) (lf 3178761)) (node (node (lf 12282159239) (lf 16912449614) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172896167502018) (lf 698139315632504846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 7305793436785970806798) (lf 16040911015) (lf 16040911015)) (lf 3408215)) (node (node (lf 100617059360903) (lf 7379481348182792060968) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854109071898132676) (lf 91269867438118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936145) (lf 7674728330355460833316) (lf 17248936145) (lf 17248936145)) (lf 12214362166))) (node (node (node (lf 2483134469) (lf 136352864206915) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573461) (lf 1117004869451481134) (lf 134702322573461) (lf 134702322573461)) (node (lf 761931) (lf 7231754255613330292744) (lf 761931) (lf 761931)) (node (lf 14020088513050675216444) (lf 1153051260267364422) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5301854223) (lf 138550143057966) (lf 5301854223) (lf 5301854223)) (node (lf 16980091061) (lf 1117015867118059604) (lf 16980091061) (lf 16980091061)) (node (lf 827459) (lf 6125057699778824273932) (lf 827459) (lf 827459)) (lf 3408159)) (node (node (lf 1269907) (lf 6346436652957855711262) (lf 1269907) (lf 1269907)) (node (lf 1035945575395639430) (lf 1130534357884059662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1646761) (lf 7674584206371291693076) (lf 1646761) (lf 1646761)) (lf 3539297)) (node (node (lf 2751766537) (lf 7822284270745919422504) (lf 2751766537) (lf 2751766537)) (node (lf 53331750412365) (lf 107762541953080) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724904574675183108148) (lf 140748494929956) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 2031779))) (node (node (node (lf 1006706695) (lf 98966650126366) (lf 1006706695) (lf 1006706695)) (node (lf 65424633159703) (lf 7896107282434980642868) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 6125057697579801018376) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 1108019656671527000) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 106505) (lf 117659958689846) (lf 106505) (lf 106505)) (node (lf 12819292335) (lf 1130512367248523272) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 891789697939456012) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 352291) (lf 1116988375703076894) (lf 352291) (lf 352291)) (node (lf 114912455614601) (lf 1130538756333289492) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726061) (lf 7674584207470803320854) (lf 15906726061) (lf 15906726061)) (lf 3277173)) (node (node (lf 1417261) (lf 9298167911833444024360) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1130517868833275972) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 9076861025044543668262) (lf 134705544077493) (lf 134705544077493)) (lf 774711505823563816))) (node (node (node (lf 11208417415) (lf 109962437656616) (lf 11208417415) (lf 11208417415)) (node (lf 1405154423445291048) (lf 7822320312737077985344) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1826911) (lf 9076680864566774104072) (lf 1826911) (lf 1826911)) (lf 17249018081)) (node (node (lf 12147925125) (lf 116561655005256) (lf 12147925125) (lf 12147925125)) (node (lf 1630403) (lf 738675560435449868) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 9076473702282449567758) (lf 16443547845) (lf 16443547845)) (lf 3260741)) (node (node (lf 125906229469349) (lf 1144050655398182942) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 1130494776941264932) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 9076734915458884042774) (lf 69826438094895) (lf 69826438094895)) (lf 3473791)) (node (node (lf 7449468943) (lf 1117002670293975084) (lf 7449468943) (lf 7449468943)) (node (lf 990909030104334484) (lf 1130537660177088582) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204444672231) (lf 891820484265033796) (lf 140204444672231) (lf 140204444672231)) (lf 810742501865848876)))) (node (node (node (node (lf 1335431) (lf 900827140072210486) (lf 1335431) (lf 1335431)) (node (lf 16308936883) (lf 7896026214343152943150) (lf 16308936883) (lf 16308936883)) (node (lf 999917328870719638) (lf 1130534364192292972) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130805) (lf 1153055658179723332) (lf 16712130805) (lf 16712130805))) (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (node (lf 2056347) (lf 1144024264971239496) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 7231763265011608305676) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326217)) (node (node (lf 118209782145171) (lf 138552693194836) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670172895966150788) (lf 747682759824424974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 7674737325460087685134) (lf 2040039) (lf 2040039)) (lf 3277145)) (node (node (lf 8486322024707362447522) (lf 7895990182247599030312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8707854107422429315212) (lf 891803996086911014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753462198480) (lf 891802892078989348) (lf 140753462198480) (lf 140753462198480)) (lf 13423370312))) (node (node (node (lf 4630814725) (lf 112155421147203) (lf 4630814725) (lf 4630814725)) (node (lf 134702322458773) (lf 1117009267498057774) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 1152998479547695112) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 1062963868517204048) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 96217938911367) (lf 109963242962996) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362592303) (lf 1130480481410842632) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 8707601870102859120652) (lf 942187) (lf 942187)) (lf 3522847)) (node (node (lf 10551960982613777399830) (lf 1116985077168144414) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 1130493676355878932) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 7674728321559367811092) (lf 7449960523) (lf 7449960523)) (lf 3309923)) (node (node (lf 11342766245) (lf 900812289685913640) (lf 11342766245) (lf 11342766245)) (node (lf 6510223439) (lf 114359611818040) (lf 6510223439) (lf 6510223439)) (node (lf 139104664576213) (lf 140748628885542) (lf 139104664576213) (lf 139104664576213)) (lf 17046986878))) (node (node (node (lf 1543626759) (lf 10603839518) (lf 1543626759) (lf 1543626759)) (node (lf 135801968320663) (lf 1117015864970575924) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 1153011673687425032) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002361) (lf 9076897092324469669996) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1225023080049508360) (lf 139650191573046) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 17114325167) (lf 137997836812296) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 936825694213242892) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 1400995) (lf 864777995108745246) (lf 1400995) (lf 1400995)) (node (lf 13490495625) (lf 1130494776001740822) (lf 13490495625) (lf 13490495625)) (node (lf 16980484325) (lf 936831191234314262) (lf 16980484325) (lf 16980484325)) (lf 3449251)) (node (node (lf 59926403915789) (lf 7084333445201925619756) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 1071964473856475204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150688575524852891828) (lf 140750642249784) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 864783498371137576))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (node (lf 1007679) (lf 1117004870659440704) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 9076689871766028861448) (lf 6510338079) (lf 6510338079)) (lf 3162371)) (node (node (lf 954862087049461892) (lf 139651399532616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 46734412161093) (lf 882790748511567884) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 7305649321597894688782) (lf 7986864231) (lf 7986864231)) (lf 3211591)) (node (node (lf 8412526040113757855906) (lf 6715389554328785485864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724082885) (lf 1130512369127571492) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943791) (lf 9076861016248450646038) (lf 16040943791) (lf 16040943791)) (lf 10603749406)) (node (node (lf 1071961176664260774) (lf 9371864818334892130348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653250196) (lf 1062963871671484496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775440055) (lf 9076689904751377694788) (lf 136905775440055) (lf 136905775440055)) (lf 918841537910636588))))) (node (node (node (node (node (lf 548871) (lf 1135001675037114412) (lf 548871) (lf 548871)) (node (lf 3154485289) (lf 9371909854331165917228) (lf 3154485289) (lf 3154485289)) (node (lf 65426915254295) (lf 140751448268880) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323415) (lf 9002947964452679057476) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11342520453) (lf 95669054717996) (lf 11342520453) (lf 11342520453)) (node (lf 1548443) (lf 1117009268706017344) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 1153035862943596552) (lf 6375989279) (lf 6375989279)) (lf 3285391)) (node (node (lf 10256777044238822162438) (lf 16644669516) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926681115941660810297348) (lf 1062934733606715404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 7305658328797149446158) (lf 6912794663) (lf 6912794663)) (lf 3293515)) (node (node (lf 30239724216359) (lf 7822194198753371848744) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323589) (lf 1130533259848810532) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 8707610890496253411364) (lf 140203773452463) (lf 140203773452463)) (lf 13087637548))) (node (node (node (lf 7158066364012550996100) (lf 918844280247222339) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 8265006131814288850990) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 140754334613612) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 9076734941847163109446) (lf 1040507) (lf 1040507))) (node (node (lf 112159649513604) (lf 109962840309806) (lf 112159649513604) (lf 112159649513604)) (node (lf 4094074925) (lf 9298113888429124780108) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 7674512144379207122956) (lf 17248821471) (lf 17248821471)) (lf 3162391)) (node (node (lf 1237141) (lf 139652339056726) (lf 1237141) (lf 1237141)) (node (lf 98531217821732469624815622) (lf 1130511268139532302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2040037) (lf 9076734911060837531662) (lf 2040037) (lf 2040037)) (lf 3539291)) (node (node (lf 2751782949) (lf 7379508369780556333096) (lf 2751782949) (lf 2751782949)) (node (lf 61028197556295) (lf 1062940781927301158) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 8707800041680603316260) (lf 16443662515) (lf 16443662515)) (lf 14228676692))) (node (node (node (lf 10000375941) (lf 138551552344142) (lf 10000375941) (lf 10000375941)) (node (lf 9002857884217955877012) (lf 1144050656471924782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 7674485120582419595272) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 9076861048134287851600) (lf 2089087) (lf 2089087))) (node (node (lf 95668115988614) (lf 16644472884) (lf 95668115988614) (lf 95668115988614)) (node (lf 4228243487) (lf 747682759421771784) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1062926485121597452) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 8191210140077751713934) (lf 1116987276191432734) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 1130511268542185492) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 936830092259754004) (lf 68726792478797) (lf 68726792478797)) (lf 3342701)) (node (node (lf 3154485291) (lf 7822338313941447966760) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 138004682096696) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028021) (lf 7674737338654227218470) (lf 139104933028021) (lf 139104933028021)) (lf 783713201077731358))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974220062870) (lf 918834384776822838) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305045) (lf 936823494652919816) (lf 15101305045) (lf 15101305045)) (lf 17249067233)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (node (lf 17248559293) (lf 1130537656016338952) (lf 17248559293) (lf 17248559293)) (node (lf 1941733) (lf 140746884317196) (lf 1941733) (lf 1941733)) (lf 3440961)) (node (node (lf 88255274414894044227608610) (lf 963857187447881758) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99740291179273090748661770) (lf 1130512368188047382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 9076680872263355498518) (lf 15906480301) (lf 15906480301)) (lf 3416479)) (node (node (lf 1062944631225090188) (lf 7822230229749414133804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 140754334285892) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162455) (lf 140751447654456) (lf 69826975162455) (lf 69826975162455)) (lf 954870334661230632)))) (node (node (node (node (lf 1106053) (lf 954870335063883822) (lf 1106053) (lf 1106053)) (node (lf 532527) (lf 7379508373079091216430) (lf 532527) (lf 532527)) (node (lf 103367511432038939215151126) (lf 138004682096728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372063017957968363734) (lf 1071964470836396100) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1138699) (lf 109962706092076) (lf 1138699) (lf 1138699)) (node (lf 1564827) (lf 1135043458425126976) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1107960283043397640) (lf 15101321375) (lf 15101321375)) (lf 3482023)) (node (node (lf 10671546503) (lf 14362001486) (lf 10671546503) (lf 10671546503)) (node (lf 117111478853765) (lf 1107970729880502284) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892519) (lf 936826793187803150) (lf 1892519) (lf 1892519)) (lf 3457359)) (node (node (lf 100617059377319) (lf 9371720700947792756776) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629957) (lf 1130538757407031332) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960209) (lf 1062939679261130788) (lf 16040960209) (lf 16040960209)) (lf 12080021539))) (node (node (node (lf 2483101701) (lf 954873085252239432) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 7822320302841473335342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054346977364) (lf 140754334679156) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056427) (lf 1098987168514900038) (lf 2056427) (lf 2056427))) (node (node (lf 1171471) (lf 117659421818926) (lf 1171471) (lf 1171471)) (node (lf 12953559213) (lf 138555109113934) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 7674521151578461880332) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293463)) (node (node (lf 10067542152) (lf 16913465468) (lf 10067542152) (lf 10067542152)) (node (lf 963880284776317062) (lf 85221681332238) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16711983273) (lf 140747018534926) (lf 16711983273) (lf 16711983273)) (lf 3473761)) (node (node (lf 2751782921) (lf 819747496393097256) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929465358) (lf 1130537658029604902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 1153035864822644772) (lf 2007157) (lf 2007157)) (lf 15033172035))) (node (node (node (lf 13221666949) (lf 92369580261406) (lf 13221666949) (lf 13221666949)) (node (lf 65424767508519) (lf 864790089736650804) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 7674521149379438624776) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 1108015258624950360) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5435940877) (lf 109963377180726) (lf 5435940877) (lf 5435940877)) (node (lf 12953575599) (lf 882790748243132424) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 882782498684698636) (lf 1990887) (lf 1990887)) (lf 3260711)) (node (node (lf 15033958558) (lf 7379481342685233922078) (lf 15033958558) (lf 15033958558)) (node (lf 13490512069) (lf 1130533258775068692) (lf 13490512069) (lf 13490512069)) (node (lf 13429720636300764741676) (lf 9076861015148939018260) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3309935)) (node (node (lf 11745452171) (lf 9371900844932887904296) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 891820488761327684) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 1153035864956862502) (lf 139104664461525) (lf 139104664461525)) (lf 954849988058832926))) (node (node (node (lf 10134610055) (lf 98967321215016) (lf 10134610055) (lf 10134610055)) (node (lf 35737953558569) (lf 9298113876334496874550) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 7674728314962298044424) (lf 16980353237) (lf 16980353237)) (lf 17249050849)) (node (node (lf 12147925139) (lf 139650862661696) (lf 12147925139) (lf 12147925139)) (node (lf 614467) (lf 698136016963354636) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 7305586271203111387150) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 95119098552453) (lf 1117009266424315934) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053954476615417994) (lf 1130538756467507222) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 9002902903167637831702) (lf 139104127393965) (lf 139104127393965)) (lf 3383707)) (node (node (lf 1433647) (lf 7527136367765052981292) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1062958374113345606) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672243) (lf 140753461166136) (lf 140204444672243) (lf 140204444672243)) (lf 136352529449000)))) (node (node (node (node (lf 1597573) (lf 900818892459933748) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 7379517380278345973806) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 17180876888) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957162926262) (lf 9076861041537218084932) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 13624254603) (lf 117659287601196) (lf 13624254603) (lf 13624254603)) (node (lf 2056371) (lf 963880277192065096) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1153052355618258952) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 14429642887) (lf 17046683726) (lf 14429642887) (lf 14429642887)) (node (lf 7822338331541218279556) (lf 698140415144149006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 7674728318260832927758) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 127005875364007) (lf 7527055300772736909352) (lf 127005875364007) (lf 127005875364007)) (node (lf 8117504253868195217548) (lf 137999849816102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105581) (lf 882795692824231972) (lf 2105581) (lf 2105581)) (lf 12886237248))) (node (node (node (lf 4630618117) (lf 136352865214536) (lf 4630618117) (lf 4630618117)) (node (lf 103915996881045) (lf 963865983540903982) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 7305541231908302716936) (lf 680011) (lf 680011)) (node (lf 14020088513050138345532) (lf 1153052359779008582) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5301985295) (lf 139649654702126) (lf 5301985295) (lf 5301985295)) (node (lf 16980091053) (lf 9372081013107238862932) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 7305649320498383061004) (lf 827427) (lf 827427)) (lf 3440927)) (node (node (lf 1269899) (lf 6420223629252828135454) (lf 1269899) (lf 1269899)) (node (lf 1646665) (lf 1130538755930636302) (lf 1646665) (lf 1646665)) (node (lf 16711753897) (lf 936830091722686484) (lf 16711753897) (lf 16711753897)) (lf 3162467)) (node (node (lf 31338833158153) (lf 8265006128515753967656) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465229) (lf 138001863180344) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028083) (lf 9076861023945032040484) (lf 139104933028083) (lf 139104933028083)) (lf 2031683))) (node (node (node (lf 1543577607) (lf 100066161770526) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407855654) (lf 1117002670830846004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956932425629850) (lf 738665109437841416) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 140753863868504) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5435924489) (lf 123157516910646) (lf 5435924489) (lf 5435924489)) (node (lf 12819292319) (lf 936833943771676680) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 8707754992490189996044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 417827) (lf 9371729702649489375262) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 140754333892628) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639757) (lf 738672808166719510) (lf 139104127639757) (lf 139104127639757)) (lf 3252619)) (node (node (lf 3020201997) (lf 1135043456814514216) (lf 3020201997) (lf 3020201997)) (node (lf 16309215443) (lf 138001863344196) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618513108) (lf 891820483057057848) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 783718705078321192))) (node (node (node (lf 13355901063) (lf 112161460944936) (lf 13355901063) (lf 13355901063)) (node (lf 499739) (lf 1117002671636152384) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 1153029265873731592) (lf 6510338135) (lf 6510338135)) (lf 17249018049)) (node (node (lf 14295408773) (lf 123158724870216) (lf 14295408773) (lf 14295408773)) (node (lf 1663171) (lf 1130493675819008012) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 6125057700878335901710) (lf 16443547813) (lf 16443547813)) (lf 3293509)) (node (node (lf 99517413499013) (lf 9372080983420424912926) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 137999715598372) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503584176538450182190) (lf 1153035863883120662) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3506559)) (node (node (lf 61026049777679) (lf 918828887218683948) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364884) (lf 1130538759688732742) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672215) (lf 8707755023276515573828) (lf 140204444672215) (lf 140204444672215)) (lf 810742495423397932)))) (node (node (node (node (lf 1597575) (lf 963877534855512118) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 1116992774823395374) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 1099008061853302892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018103) (lf 936857580050448454) (lf 17249018103) (lf 17249018103))) (node (node (lf 5167751181) (lf 139649520484396) (lf 5167751181) (lf 5167751181)) (node (lf 9224227824150015983770) (lf 7896161336625625464904) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 7305550241306580729868) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377)) (node (node (lf 118208171532423) (lf 139652204838996) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630279) (lf 1130494775464869902) (lf 1630279) (lf 1630279)) (node (lf 1892553) (lf 891790797451083790) (lf 1892553) (lf 1892553)) (lf 3342681)) (node (node (lf 8486285992611741450374) (lf 8264925063722461151272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898083468) (lf 1130512369261789222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 8707755005684329529380) (lf 1990771) (lf 1990771)) (lf 13690830915))) (node (node (node (lf 9463472261) (lf 112163272900684) (lf 9463472261) (lf 9463472261)) (node (lf 846776247694688404) (lf 9371900848231422787630) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 6124958618387998687240) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 1071971067906162768) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 783713206178758790) (lf 112162266251316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362592287) (lf 698136016694919176) (lf 4362592287) (lf 4362592287)) (node (lf 876611) (lf 1153011673955860492) (lf 876611) (lf 876611)) (lf 3178789)) (node (node (lf 10551960982613777399822) (lf 9371702681051725103134) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933703852103) (lf 747682760227078164) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 1153029266679037972) (lf 16040960235) (lf 16040960235)) (lf 3195245)) (node (node (lf 11342766217) (lf 7822320299542938452008) (lf 11342766217) (lf 11342766217)) (node (lf 5436448841) (lf 138002668585016) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 7305793449980110340134) (lf 139104664576181) (lf 139104664576181)) (lf 17046683715))) (node (node (node (lf 4764852231) (lf 116558836432926) (lf 4764852231) (lf 4764852231)) (node (lf 855784546461073558) (lf 1116998272918487094) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389402717) (lf 747672308692598792) (lf 8389402717) (lf 8389402717)) (node (lf 17249067261) (lf 1153055660864077932) (lf 17249067261) (lf 17249067261))) (node (node (lf 1204243) (lf 109964048269376) (lf 1204243) (lf 1204243)) (node (lf 17114325151) (lf 1062934733338279944) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 8707800028486463782924) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 1466531) (lf 1116998271307874334) (lf 1466531) (lf 1466531)) (node (lf 14027399305) (lf 85222217941014) (lf 14027399305) (lf 14027399305)) (node (lf 15906676941) (lf 140747555143702) (lf 15906676941) (lf 15906676941)) (lf 3187075)) (node (node (lf 95119232770189) (lf 7527055302971760164908) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1130534361507938372) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 936857579513495608) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 878307491728326696))) (node (node (node (lf 4899282953) (lf 123156577386536) (lf 4899282953) (lf 4899282953)) (node (lf 94905178124558540946620442) (lf 9298077853035035983936) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054863) (lf 1153030365385375752) (lf 6376054863) (lf 6376054863)) (lf 3187075)) (node (node (lf 1237015) (lf 13690847308) (lf 1237015) (lf 1237015)) (node (lf 42336097181701) (lf 1130511268005314572) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449927751) (lf 7674584203072756809742) (lf 7449927751) (lf 7449927751)) (lf 3227975)) (node (node (lf 8412490009117514285188) (lf 7084324435803647606824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323595) (lf 936838892849070116) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718439) (lf 9076897045045469675542) (lf 17114718439) (lf 17114718439)) (lf 11275624488)) (node (node (lf 1071952929991475342) (lf 954857684640317484) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 1130533262801600592) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 1153030369411907652) (lf 136905775308983) (lf 136905775308983)) (lf 94568939372588))))))
set_option maxRecDepth 524288 in
private def p25233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32e4182830706e20f8c7c78d348aef13ac1a78f888013056c6d3850b05da016c7c6819f0342092c12e8d55001202040018da5080a041c356874d0e020c9c27f80d11b5207e467f400983de016c176850b0d2e1a7434a87610dc21d7c39c87050ea21a9c06880d519fe32e40fc8da90a7613fc2bb83270c8e0ffc792860f0272167c081800909853e3e02380d11e5633fa7c6c05b05da2e045bf80d101aa33fc65c80931b4a14ac29a8f891b2a00c404086970ec21bc4182830706e20f8c69a8f8b808e029a7c4c09302b60bcc02583190636009c1c8838507aa115c0a280c09f0f13747bc8da69eef17bc26b425b80b63d8a12cc25904b60a7a7b4cdab0b4612d4258869d0d361b8439487050da20c9c7b483ff080a3ddc6c14f8582b606826d7cdab0c4236ba7c1c50d069e3e0627585389eff06e46c54ecd8e0615e4394874e8ecb0bd41998ecd07be1d92790c15300b214162828f209efb07cc2bc4f7b849e1ca43688f6a9ef3165c6d74f778c2a09746aa4f75883235523b2c3e107ca36543b28d349ee7074414f4f719b2a0d3c1984f119e221bc27b7c50d05ea17fc30e83331b560d3c6ca8f6d80623d4a7b5c1530a0e06327b4c2ed02a6141c0c6832704960ffc30a4f6783de03227b2c7031eba062a7b1c2ed0a06100c1934f61809e04ba7afc61f1b5d3d7639486d09eb7111c1ca4f5989aa16227abc02d024e34d27aac1f303153d4e17584e107c20c1a34cc0d119fe0504211c0d1084500ae17681390e021a641918081016a00ac211cf2519fd1086210844508453ade03c8eb69ea30f4420f4f4f8b4613d426b4f4d825a34d239bc2f30e6d3d2e0238f2a805700bc0158cb8820b0bb419381051e933ce43804f478a0610241934f4581023d0e394869a84cf145c036833284cb099414582669e83175c10e85da9e7f162433186569e27054c0d8818b1e260202196c2f506593cf60a980e1049a063479dc1070d9e3ce63a686ac9e6f01cc198424982e603ec122c2490506091274ec0791d3917860898493083d0fb62fc83ec8bb7178426485da830713e40c143eb87d6115a79ac09301493cce2d185d88c2f168c27a85d883bb0b5412f416982a200d40ee81688c27184c26786169e63056c0d1c51903451d761678eb283d7030c0e5809303d51b5e3ae86d69e5f07940f681cb014d3cb6308860f04ba1072795c093014d3ca609b80a69e4f0f4c2d64f2581260302791c15d0396009a790c24f03193c7e00e84d69e3b141c192c2ed06493c6e1768065064d3c6636287558e9a1d5278bc219053d3c560ad851509ad3c4e06386948d831b04788c7610d2d3c3e37d875f0d293b8600d8ee09e1b2f241138b528ecb013c18d468b8eca1a2c396849c9e170bac1824f098ebe1bea4d6c24f13593c1e0a881688c6718943194f058c5a169422b4f0382a60184126818b0d9709d4365875f0db13c062e986409dff044c2498146815b125416f8658815702ac00880ac9dfb18ac248860b0cad3bee09882c7017204fa77cc5cf0b7a135a77bc2ab0a9a18da77ac7310e661ba2779c62908de17143224ef185a61962207c40f0d1a1ada321c4710c851a0e31486410c86168c27784d68d03013c18b402587b2009400d841f083a145c1984381801a1a0c34040a9812e0e04054433580ee0cd2777c62b0bde195c22285ac9ddb127c3268eeb8eda1caa19ac2f50832145c19a4ee985ba196a773c4eb06290fb616c865487d30fa41f684569dcb125c0a74ee38a1e0682770c02101813b7e110829e9dbb11b41cd471d9d9e1b6a343c6870e3a10c276dc907013e226a32dc62b0cb53b66179815900a2009a76bc3d108ad1c6e278838f062900161a786c880030014000871a9dab0ab40a74ed3966a2ccc22b4ed189f2014418c46f78e521bda38dc0ed0e3610c2767c7610d813b361ff84309d9705040624ec986a61b262868ec281c7038c14f46898d121b2204dc13701353b1e3a6871c9d8b0264060432f85ea0cba761c2f506613af6289851b03f93ade17a8ebc8d673adc3594ec18ae2080275fc3ad1ce31a3c35c46938d261aca387ce710e1d3af628d83309d7714640d04eb982b6068a75bc76f0e553ad607880f7004d3ace0e482009d6311b41fa4eaf85ea0cd2756c719093d3aae17a851b06693aa60ad851b03451c363b7870c8d4b1d3435247418eae1d02753c5a30bad3a9623483968e371c6c3514ea388d60ad4750c6290c853a7e3b086f09d3b146c0d047138ede1c4a347c68f0e1d1a4e349872b093d1c66736872c8e2f1ccc38c468d8d1a1c5a74dc869029223ba74cc6f70e521b1a74bc2af1d0d3a5621886f10e371d8438d46558c561952749c133026e0302748c1c903f93a3e26286109d1b14443084e8b84d20a4c1024e8982ba057c14f4e87839207a2742c36b08ad3a0e14281fc9d0318a415b856f0c8939fe033808d0022030273ec06f018139ee0b682b303c51b563b386d49cf30bdc17c84569cef08647394e75854a23ea739c1c905660a7a39bc4f506351bae35f80c78ebe1b2a062c0c50032031a348c6910dd519fe33f8737098539c63a987749cdf0f441fb4e6d8ece1d92735c067018139a63b786b29ccf1ddc35dc7330d751db63b7876c9ccb0acc0f246e38eda1dbc37144a388f2127a250c369072910ce25184330941398e2a1829908ad) (q (ReplayFast.packedGroup 6 0xbcc7684d3588e23a0267fc05f00ca33da65cc38906313166149828d04c12e061e8841a83db042401341e783ce0a140f64b7f86a23b0a4adc06d1d851d962898ec2820b13c408246e185aa39da369c6e10da51d861b5839a8eb71244774475782b6097475d438187021bf237dc2ed0df5039e782845701ce0f721f7c02101f90396072845687d70fbc1f5430785d60c1a0c6c15303191d260a9869b03ee3d920d1c07502b609740d1402d805a020237dc405064d0cc60a98f54860b01e47554009860a143417a8009066e1bec1988c588c8f105c323441985ea01dc20c83328df70c1437d80731e8d1ce62bc84c30e921d8439c475180c23cf23a6c46d07ed0cc603683308df70c1400483370d9117b623d8eec860b362c2f68c591b4a0c140358d8300d2355437d8d9a8e7f14ec2bc45ed9b3600241a18da489b31d8439f430589b2366c0048da50676365419b834318b2362c3a58d8300ca141c0d68f5f1b5a100c12783050da61b843ad85ed0b4236ba3a5c045037e023238fc1b10d97093c365830489bb1d5c3a5439183b613741bc83908aef09542048f3b1ed513666cd80091b4a362c2bb8d830686316426c86fb835a141c03284051e7a3d3236ec5790da61b843a845779b4a00241a1833b18b2108c6ca43fd8ede1b7413f400980120ff40398cff00da15da297c52f09ad0ff61fe80088d4f03841f1803b01d91a8e2d1860e8aef034462c43fd9b360ff4035806900a6360c2838d8b1aaa0bb42bb44b7880a12da34dc4ff07520c921fecc591b16366c02983fd00ea01bc0878117022a360c0d88da501be36b47af8d8b18b206c467f8da501be36b428586150b46049c6d585071b1634d4122802d0456256c0598f1287fb31646c58d9b00a635546d28405096e0ff46c144b785da12da1fec3fd18b112de0d885070d3606821fec0711e8d06861268f6a8013002462c86f1001231640958d8b1b3606840458d5507fa3694202806306ba365417684b71e990ff6125824d07f912de7c38144834313646c58063096e023400a80450082365469a86a31b4a360c202850f0342092c35344b780c612da378c2f50a1a0d5c19846b182b63a72356c5ff04c90ff66c1815b1dc50fe61fc843d07f9037e03280de8d4f03841f1810708621ac4370871e8d47362c126850700c60bb46d28405064e1c043a686ad020e03847a6469d8bfe108218dc2f306351a6e7ae83268d331134223841a8aef09346d28405064e1c0c39486d1035a3daa282c29303f512de17681a5037e360c0a98507049a12dc0c644d98256355225bc6d30dc21c1419384051b4912ce264860e8847143c0df830386ba3e020a2c03b07c6038418381070dde00ae3af86a680133e446c581b9060600ac7b8850d05ea002425b84b10846360c02c80810d361ca43688305031a36b40a2861d066636ac1a784e11b29108e181802b0012136425984b108463dc402b80810d3a1b843ad85051b5a09442f684071b49141634e86e10e3e1a5c3b086f102b6143430e8da51b563dbc3b285371d390c0e0dc8f910606108e34c8d54860700240158da51ee212cc258805701021a5c34e869b0ec21b8439486f10d461d6c36884231b060c0c6d6840704a217b2211c4b7096209340c6430381a233fc0158f710a1a0bd400484d9096a2e045bf815b0aee365426e84e11b4e36ac2d184d7084634d41f180e1060603b41b88225015615642ec442381a233fc0238f8f0ab63cd2015cd8b0372362c6d28d9b001212cc258802b0df636b2015cf5f00550416179804b1ef100ae7bf802a81bf3d8c7ae83048057362c0048d9b01a233fc06a8cb91b4a024c02d84d9096612c403e86fb1b5a142c0158d8302b614140d0853904ba0d846aa82f30096101421180270272037c08246fb80b63d8c20187030df61ca43af87590d2a17b404082511f1914162878da500b613645c08b7f0a6a3e246ca803109c23da404040099efe0022182c1530a090516127824d1eea36b2004c0091b363dc40a28d5500ae0c14040414581aa1a6465c400980123d7c6d68d8b01aa32e40688cff00b605147cc8d831ef61c0a7c8c0d519710e4629d854e80ab038408340099efe002402b805501aa355467f8f97197100260048d9b07223dc628682f51f213d5e0a080c09e8f034467f4391810200246cd83058d2e1d84378850d05ea36941828f708013016c0048dad0722360c7a38d551eae002402d8f9b01013d1e17682551e8e3dac7aecf5d0e053e6e6d6869d0dc21c1412d8da4872300246d6814582b6016c5c08b7f01a2035467f8cb901263e6437d875f0d2a3e6c0148031005a365469a82f31f1e009c1c8838501ca115c0a284229f37016c0404f9985da3d1c6aa8f9782823c927cac6f10ec21a5c0404f9385ea139c025834f1ef30e4c18c40099ef200226d4c391070a115a004cda91b360bd428580091f2300c47b846478826115a004cda91b3636940048d8300b201f40e18f830102191c6ca4da98012360c6d28d8b0057035465c80d119fe00ac28380591b5207bc789402b800600ac7c6cf571aa900ae2838059049a101408381050d5a1d340154da98126030a19ac1ef0185002600483351b35191e34b87610de20c1219acda517022dfc06880d519fe32e42bb8d9500620c1437887610d2e020402b83351aa90c1601882eb01aa) (ReplayFast.packedGroup 6 0x391a02ac05501b6324a6a7c59b1cc134c601a81d71e0d340e01d822702d50636030824d031933a627b81809957086416a8262936310ec20f470585663a1a367c10d01d112c60e0804300d633f219ac4ed02fd06261f1830680ab04ac6be89b119d200fc19a8d3100ba12c4719806d06ae2a54197808d1baa0ffc0d281f11bd609340c486cf1e72015465544b19afa0cd469889b119d200fc72784b11a9e017401f85070e0a10141938d010676391c70b84eb0e5112c6698835f01a6391a19ac9b119d200fc6be8e4f00ce0cd404683370962375403083571c66101428383270e0b1c143698eed1bd512c603389b119d200fc19a809302b612c471982f50a361ac4013819f05aa309610f82628963019c19a81f91cb626c4674803f011a0cdc6be8e4f184a308c031840509fe0c9c37e8e9f06ba33f470b8db709ca00f478583711e550cd64d88ce91afa393c19a8d03066e12c41ab8e32896301840d2809300ce101428383270e0a1b4c2584335936233a419a8dea9a03101419f8326866b019c01f8d7d038206940498d010db2031c6ab81bf1baa018419a81889aaf09346a7ca951ba934066db81a51a020934681c1bf1ba9340613a8227195526c66be8e4f019a34c46808d03034a26c470b8045025a37ac6a780e10066355c0e08db7044e059436286a501da0f7c1f2831b09ea39724d8cd0300ce00dc4d88d5b1aaf075c6ab4d5b834a04b46a783e31a0a355e0e08db69a0b13947838e99060d340e033809d011a01140218e171b6e079c0eb89b1130206cc6f549b1868a0cec4d88e469a0303641af8e4699fb143c27686e19f0a067c0c086e102fd33ee27c818099f30a340f44cf789f205fa378c06d0de11c0637d84050d0f1a1c380438181c2024401982ed07021bea676c06d0d9133ae0368357011932ae0968d4e93633b24719475f808a0d74046439f84ca09344d84399873210fc1cf47538a0e01940f983a10ebd12c619a818a83f307e43a943db9aae10146ad426787b616ac074414599ee01ac65581451d5633f20a2ccab19ee099c19b808b1a02051468184ff025633b403184050df61c0479c806b025a33ac67c8055049609447c285191a090516680808b05da01ac19b85151f0a092c096812b19d633b4031840500aa3ce438086fb096205141ae8cfa8df7018c37d4efd8e56127277dc2cd05d13bde24e86850e593bc610c823e9b4314640cf4d5383a2135a67fcda11aa533de6558d01195604ac6768cf704ce0d5c67e850719fe0cdc20283270e0a1b4c67c8eed835a0682774c1ad01bd3b9e235863c9dc7119c1fa40f381e603a2768c18d1eba0c9a75dc1f103153aa60228e6389d60c626d9c0c70311099e74e8e6304ce00fc0958cab19da340467e840500c604b46758a9519f233dc126850700aa3d241934d5b881236ca6abcd570806356a73bc4050ea1398e0048ea91957034c0044c9b946e040450d4a95837e01ac046474b8a16187435142678e9604ac0048e631956326c67d8ced1a020dd41338cfd080a2a540968ceb07c62a7c23683f5089a0e5a6d0c405080e3682731ce9d0e911d2e0958cab19da340474e8cfd080a04b46758cf90e9633dc531c507035a1d42133cced00da099c1998d0519ee0954203826514c51d2e035874a99573a7473b812b001232ac1d18e6299572a5c73180cf1956101465d43f187e21cda73bc0091cee3aa674e8cfd067e340274ec06d065d39de74e806d1ced3a761978e769d17185430782d71d0312540a3457781c215da73bc0091cc60cfc0678cba9cc7033c65b4d9786d6026a6c9c2d51d1532e614982688edf369c3b3cf5d1b5d1d7e6d387050da6062a3a9c515033d1d263a48d9d0672365a3a4c345067e364a006c6a500190cce28d833281cf39e4073473d8a323cb239dc0591e251cce27f87488e3f016438f457780ca15da25bc065096d1cc63178e628e530bcc65c472785e63d3a0d0c06503411c963128ef68ddb18a4780413f826204fa31cc6250c71059e0a8816682cb05440b2416b82a205aa180c2eb06010c261758308827b04c409e413b826204ea0c4c15303110c9e17683268317054c0c5464f8c4e193a325c6270c95192631386488c6b189431a432385da0c8a31bc6250c6d1936313864c8d7b1bb435e47238e661cc21b3c72906cd1c0e39487028d5f1ca4357470b8ea61c2a350c7530d411a163b3868484ff1d9c13f47098ece1c2236fc76f0dbd19f63af867c89871cf426147218e76130a21cc72708711c1e39284388dbf1c8421c46858e4610e21b3c70706cd09fe36f827e801b1a14006467d8cfa003234dc05f0d3536be0328f6a84cf0bd4133425b8686096a6d6c2f51e6d060e0ac81829b5718b4793416989be05a26d3c0651e3936960998efe8c8718a43214d9b890e3bea340c2f30d0136563158ef08e370bcc38d465985e63b9a074c13501d116b631685ac8ca718ac32946578c56195a1b7c62b0cb1067e0ad819e833b056c0ce42f785ee0dba0c0c159030105f60ac817c82ff05640bf419b82b6066a18bc2f3062d0c76179831c8a8718bc2a146418c52190231fc6290c7d18f6314863c86670bd4199422382be088a1eec2f907b9051e09981468c8b18a4322431985e60c6218ac2f306291d5e03a87568833145c20c4d8b85b23bf2056c62b0159360e03c8ea89aab))) (q (q (ReplayFast.packedGroup 6 0x1afc0a88015002e143c75c857315fa1ff4175818b0cfe167c29584d6831713fc5808d57031515ce57d8af502a2005400b8287052a013c2758af1047e135c113859f0fee276c33f84fd0ae62c3c30189e88fe70a1c14c81e9026e04cc40689788f0f0a1c14c81e9019216543e288010f0e2bd43f981a5034e1e3457c47f38ff62bbc0fa808712f11e1e2218455019201141ce8287053207a42ca87c5100204dc09987870fe605a436187410722033405f8b248fe7011409b813316f20de44ef81f5017e2c6a3c3c045034a1fcc5bc837913be07cc3c38b728fe7069402281a70fe60de43c68b988fe708344ef47c5900211542218b0b17121fcc3ff8ae3008a0e745ee83791306069c3e247ff81aa2c2a3f9cb0b01aa021c57147c597561e36287819e8b2b110c22a8137026a3b641ce80c9050e0a640f485948f0f277c225828f033e146432d89fd0aea27da2cac043026e04d476c8fe30b2a0354567459583b6132e1bc88908317034457740c9850e0a640f48135051e04dc0c580c902b2058476c84cb004e0bd42ca878703b63f9c5858afd16022be40fe81f3038214d455d833d10151e1e14c828f160e306c7f681fd174e07cc3c64595850e0a640f480c9026e04d40ac8787004d03260c58287053207a409a828f026e165406481fd02b6009c40087868193200409b81330fe6032460d81f5017e2cc2064c7f3026e04cc0648135026e1ffc0ad802705e61f12406c1f501922bba400c8011fca2c1a2cac18b050e0a640f48455026a0a3c2218137073a0bcc013815b03fa1fec3ff87f310021654583480183ae076c5c247ff8ffe07d40f88baa8fff1154225844308a22c740f98ed28ff704dc09980c88b2b2be45778af503e207643f944cb826a04dc265454d834e00220c5c18b050e0a640f48be508aa04d422181370ff607640ed8af502b23b64013839d05ea2c042a687fd160620fc1d18f628a9b076c09b813503b22bd476c844308aa0e7457c8299051e3a4c0fd8aef0b2a07c42a6880c8b2b2be414c8287051e110c0fd8aef03e216547508812899705fc0ac84cb004d1fee143829903d22f940c58ebb088611541ce8e930ff51ff63fe837706e62bf23fecb0306f22f4a3fdc299026a0a3c09b813303f61fcc3e280270ffe1f047b387fa8f8b04cc40087fd0f8a3d9e05c8b2506f22bba75dc287053207a409a813705e61e0c013418b826a04dc583818b004e05645c281d7050e0a640f4878283170a1c14c81e917ca2e9c583813702660bcc17a8bd917de00dc28380651d762e140eb84e5034e3c1c0c586be9d77132c0bf81c11fd5062e0638ebb03163d9c5984be5826a04dc0ad802709962f945838fe9170a05fc7f6c1bb1fd7035456f4fe983ae1e1a5f2cfe708861154179839d03b21ff45f28afd06e6164c5814be585e60de41bb8bd305e616545f24fe789963f9c0ed87869fcf2bd40de817e8fe704d409b87f30fe2009a7f2c1d915e93f8e0218abb1fc304dc09980d101822bba7b1ce9315dd1bb623782b50dd91a1e20186871ec5157e07c812e8aa7154c2af84d69fbf0be417a841c9fbb13c427783f28dcf124c2ff8121083d1b5e36b86e69fb718bc2a0c54108ad047e0ae815b03f5046e08d811f004d3f661e2856308e20f44185851f07e6128477c4fd78aba154426b4fd58b7e174426b4fd3899e13142ee4fd186c214347574fcf816a0ef409f86b308653f362268447083d3f2e09f86b309393f260c781fe9f8f064c0e142038bee124432b41ff84060a340ff4fc5831e09927e1c6671f7f160c7df4fc1831e316662c81fc9f7f0b741b747738ee6192a7dec51903393eee1ec80e89f730ac47504fb7887a107a7dac2cb091219327d9c4911b293b060578ec082fb13cc0be472588ca1c927d8c6630b060fb27d7c5c70c813eb60ca81dc9f5715842aa84d69f530b043254fa7855216cc31a4f95856e3e527d2c1c905ba08027d1c21904853e86223839a9f3f11341cd4f9588d63e527cec4f506313e6e2c182dd03fa01c41004f998eda19327cbc3d501d13e563378f7a9f23078c7c7c4f3030118ee0b68f8d0c7607927c6c16d04813e261e8841c9f0f0d941d74f7f80e2009a7bdc5651d413de63b48723093139c673883ae9eeb0b2c3258e67027d3dc628b832c9edf15d43264f6b8c9a1c3c1d74f69852607927b2c28d03c93d7e16782009eaf17a432547178e2e1dda7aac51712b53d3e27b817c9e9b0bdc22b4f4981fe178c1314f47831e07ea79ec4ed02f93c3e03b832e9d3301641a1850701023c3c1934e9583663a6201dc3e300763a541834f3b89da3ce6021817e9a6306cc6984e9d86ae3a7279bce17045235f274cc03d1c2e3a647a94f2d80e61d92793c0311f2a3d4a768c3ff04963b420fcc07103f1059611381649cbb13e472e4f1d8b4e088a789c4f900a21b82782c04d09ee08f40c047158e2a102a780c04b062d3bfe27c805106393aae26a84c70bb9398602c83309cbb014418d4e5b80220bda1a6c34d0e51393e0378f569c8f13ac1ac872887e3013c1f8472980961ca267ec1bd19f9353e2758d4e86631404198400580f2001270bc2291c2d38ce03b86c89aaf14346ab4e1789c605aa6f5c0f9048537561b485429b6f08641314d7d8e3a09d26adc0730d91355e1a98dac9a9f0d3c18c4c938a36067a02ac0551a9e) (ReplayFast.packedGroup 6 0x772592c4811ead2c8623483c7095d2c762448e690eda04f4128864a963711ec24e4b178b9a0fda58acb0f09ae18b410e8e72961f06442c08e909617160c207c66301590246207813c80670a3414081e4801b0244019800c960f3a0c1744b05893a3bac3254b0385aa3d1a580c49505be195a57ec11105ae097a57dc5c70c7d2be6149828302da079257ac1fd0402024c7bf4af385663da41204af1856605b47b48f8c95df0a341408aeb8ace07a256fc40319e52b6e2fb862295a715bc3214ac785ba160c32a4ac3890e195c32982b90ae239c409f4a9f8bea3dda4c1c2df092a02b432b857f1eed0e3e16f8e8087070e0c1c7845686ab0d5455d484b86ba33b23fec5191f091bee37d8f5d03191fde03585191e25062e09a8137109506260078ec281931714320402d80de0492014c029031600b456b80c901a62afa016c5990059032625b802d1d26003c0c4802903163a4c0398ad315b601c456380c9005a2b5c19f87530ff9062e25b818b0fed2126095841e8fef1fdc016473380ca1cca406c03d09ca3c1a3fbc137014a1a5e2b380a6805300a401684b70312260a34ac0711e49115606d880c8897007c78f408186b21fda014c00f100201240258029019200b454f8adf15861154575805b15e21a5c424808115de1a54784844a8d2f003c40080470d2d2bc60688b2095df25447a286c695d703445944adf8b1600b2561c00f1002012c2cc8ac3067a0d1c5f44ac3979e0d045e94a9f801e3b244c1c02d01b6260a4a8c4e51a05212e0ac8049004d21260688b24901b0344596469781a22c5222ac00f1d25112e58d869b17110e067568636819300b406481a5096e0d4e02483528193032440681b50b2e2e421a9c4f303c205fa064c12b025a0322183c50b060503260c581a5060e11541ae835706a601ac09b880101923ca21a9c44b08a210741c081ad08a2110c1fa8135026e2cfc5d18b9d06a62e6222ac1a503160c1c54a81ad09ce06940d98b7302fe078425b4381835a2d6a183c381152a0c1c5ca438197822d0c5af81350896110c228813706ba0d5c1fa8bb5083a2ee41a9c3e3080a212c4248085004d0c1e5af806102a62f045a1844b08a20234033806d164210745dc84050a0e0c1c1ad8105177a2bec19f8380860f2f045a1844308a20fd45da83e306762a7a0c5c00f007e20020c4c38d1e51033e0fb83a919362542064c567014900b60678bfd031600b41af8ade805b302c1a98bef00b611545ec80c9170a00f40c58337089611440168b6b083a06240da80808313062c1a9845517de2f640648b8509ca00f419b828708861a5c34a8e9f1e123db4183825b0df6307c1ef8c2309fe13a42d1861d0e96306c2eb86511d4100b601680c9170a06dc5e2402d86a62fbc02d845517b203245c284e5007a062c19b8127169a0624788802c86a7062c067835317f90326561800f00920322561c0cf17fa062c09b83c5014e12da0c5c18b17b211560678bfd15d612da0c5c455031601c40358b3101a22b7a0c5c45503162b7c0188ac3174e2b7c5f78aef18152b0e0c58adf08aa01cc5614aef835e27f45b5806f1585062e5d3818b08aa0a64225828f08a2019c0368069166207ec5f78b6b181610740f884051461062e0c58adf0692302a0c5c45500da062c5f74aeb80960e247944ae385320a1c09b80a701562b2e02481e488ab115456f8e9315870344598445588aa032455dc03f0119115614c8287026e070440081e5007e0292067cabb019e2c1c1d98299050e079422a8443026e02ac052804b07292aee0678b070766115409a8443026e012455d8ac301a62cc2561c06701b62b7a55dced9072a3ca2067c0cf01ae2b7a067c0cf1662027403380c894c7122409f499180ce3a4a3ffc07919251fce170814e81db06b41268990801b003407644b78fe612dc06680d1157512de3f988010ffe2aec577807300e201bc5808af915e62bec5828343096d27f62028e988fff1fcc06a8abf0fe6035456d80d50fe620040398ad300e201bc2258451083a03543f98ac3080a2b1c14782951596097c12688d48fe72004034806b00da019c4fe87ff0fe610140968ae3019a2c8458e8a6316292b8e57d8af914c62bc2567c5070ea11fce3f98b0093fb2bcc0668b168fff1ffc58249e992a602dc4b347f3819a2ca21adc4f1008a0d6c3f94801900227a24fcc65d0c8127a64f48e9313f2034c57749f981b227a658180cd1d262cb24edc22912f5260e2cb8c0690270464097480d8b2e2baa400c59901911ffe0668b2e8ffb2b8c2c68aea864f016c19347fb8a7e3c523fbc4f10fe70e1c18c47c580b61e1e0db80808d8706c4040467f88063a62265c50f0a71062e19d8c0a8193032458380cd1d262cc2064c0c9050e0a640f4818b0cfe1e1c221804508aa0e7436181db099601142c980d917a51e1e064818b0cfe0a1c14c81e90d863a4c0668abe8d8711542218abb008a010c020839d1002164c3fe8af115fa110c2288b0507ea0f8c4fc467f81aa3f822cac7450dee3c2a0c5c299051e062c74982008ae71c0c3a744df88fa3f2a0c5c18b0f0e04dc09980cd09be02fc55f44df81aa062e3c38287053207a406485950f8a2004221844b08aa1144398802915ea2aec26f81b51e0e1afc06387f30316398457c418b8a762bd426f8029036a3c1c36187410a9e)) (q (ReplayFast.packedGroup 6 0x1a56100869503f9047e060811ea04b08fc80d817ea047019c7924f73832207fa57cc62f1ee5094e1e8846d06160fca0e2c76d15f2189c16181311cd21db45318253015e0ff40e28200a003145403a81fa89a3134480050218432291280fc2c31815094e16284891662094c09e4e618c5a3982268c2ad09a20b3c17486771251145610081fb0a2a3e124fcc2b50b8e27e276bc46d1dad40762d18e8f0bad1c5e38b840a9e9312241658e690eda3d2280dc23f09ee090a5e7c219179d406612084f31209193e3bb864ea02f11c42b186449fcf03d47f344d189a2226410588b0a02b012c79a47ed84321fb2809c4930242051a808c5170c21403e28c861097230b4c5c8500d88760fd2804c44f08820fd27ffc565171102461e7848301213dae2428f6a936f04547d6499f933e26da7b2cf6505d13fe6167867105d13f1e15981771ff13e9633082e89cf7178c07f8fa489a3402426882cf1f8d1ff6210806b0ff92be62b88fb489a313444749009059a2be4146828b05663ffc0b68e7b03ca08fc2b38f8b0032143c75c4af9a0120a2c1598af91ffd402e1eb85f10b763ab257cc16d15f2070a804d00112520acc803c67705d1401610c825e984701a461146978d2e078a801c12b0385400626888e89fff21fc10688b09ffb05240624fed9fda33227fdc50b0c213e8624182cb164a04047d0423184620a7a6c4cdbd18ca06dc6c44ff9807e078a7fbc2cf17213fd67408fe58a1e07f27dec20103f614547a5c06b1f092e4633482e895f304b411f44d185c213424f1c5f9160127561f08ddc93a715845c8481185b6160c2c38e808fdb048413147eb9f7a360c0cd8075084118ee15286348c67182c32d44d19e9608544ea82b50c5218cc2b2863b15a618fc4f18fe50b7e17443f687eb0afa3f1c268463b842a18ec7f2887e8c77159410782b51a6a274c0b68af903ca18ec0ae81cd102214847ea49d39fd2274a57cc56515f13fce2e68feb81f209124eacfeb0c6627527f8c5110c31275610a853313a93fbe2f185710c9d3fb60658c6a9fd718cc55c4fe98cd6159457d4983815a15ec4c1463b83920ad431d4fe782e609122c3c2dd0b0e07f428c8bee948b063c57e49e3841e267c4f18a450566190c7f2c2b502da15947978af91fc703d411f46438ac6190a4e9c21513a53dbe2428f6e9f8f0b6c0a74bd9857e302a3bccbd90ef13e9e08b832b08413e965988fa19cce04f27a4cb311e9204f2319c6331e97084c44c4f459cba3c4621e844d07393b060a0812e9d270b6c6d2410981f2086c0844e7382560e3c0a74b1583920b742c18ac71d021464748475b8b0602b2319c6331f4e08543ad47ad85823f1a3adc2b30eb6086443f816d031e2ca411f812903851dae7da8ec114c51d6e16081c905660a9443f816d03ca15142b385550ac200a43ad86370ec61dac34888d705c61ec43d68b1d162a0b6c4314a7188763e82319c92d1f4e085474986330576235a319c58305ba3a440ad8f1103920acc15286330ed61a441718a7102da07942a285550ac200a43d88b148c673d142c182dd1d223e9431581c902662fbc73985191d0218cc73d8af90ace3d2a7f0c62f039a0a7a7e7c2b302f2172c1204d05891234127e3c7630ed62c745ec41ed821e07b27d3c20f11613e6e033808c8c670acc0b686329f1b087411f4f7f843a16ec1214f778cc60fb2084c1091f2d3dd61e5859c8c6708fc1228af90b5e18ca7b6c2c7027d3da609a821b1ce53aee05e8eba9ecf373c6bb824d1bcd29c64e9826f14e13d8e0bb8f2a9eaf01d40cf4f478bae090a7a2c58303923e947cd8f251cf621fa78fc2451e272d0c1fc4e938432160c16e862b039239cc7d28f9b1d2518ce2a286329e23198c56385f50b060fb458582dd03923e947408f9b1e4a39ea785c53f03c93bae15982930462078a6a9c293050a0a646a94ed385260a141204ebb8176009a756c21d0b593aa610e89058482090c026817e8eb7119448246e18bee1d6a268c1c905663a44100870503ca056c049807115c605b40bb86e11ce6134410d80269d330acc7398e89043a135a741c46d06162eac1f94be58c122f92740c1fd144e08026a9ce891aa60a7a4f1c20f0426278a513c0711f0926de513820d136d398610e829e9a0b02cc09f4d038992131430a4d01853e3a2467bc1cd09ad326e1078a42933f0854107899e992716a426b4c2380ce0e3a60fc06b0335306e1858394981702d4243813e97fb05b45c44bef892a0b7c32d4be98b0e135a5f2c60309ad2f760e68dd497b31a441714bd38b0a37525e7c2d7053d2f160b68af9047d2f060e68542977b0404241813c97730acc0b68af9048d2ed61858ba6975711341ca4ba781f20fe25d1c5f30af92e7610c811104c52e6618583f8972b135c2fe819704c117f62f985fd09ad2e461598179171307240f2457d8afa160426b45ed8c4e17b2583c2cf160d1bee28386fa8fef06ec3fb46c388f23f3a02cc0590d851f161a187c4970b020c7e34b7989123dd25b9c2b31f19059601c816496d7018c6804b5f807a34121b3c2ef06cd2cc62448b30964b0b145924afb856a2bea1aac06d06a92d6e2318fa6969b0d247b6473f875213fc0fa873e9687014467b4b3f83823cea199c35d1d5101e603c8332830701440c14b318596192a597c2b501f2174c1214b29831e) (ReplayFast.packedGroup 6 0x1a9c69c44bd9be212e48898d90897307041a943018c3e15cc6f3911f0c3a37c46ee84e11bd227541b983010de61bd43a087550b2a153c25e85b5044a12e46c881c120a512e630f861d1bd227546f88ddd09c2447c2b98de706e60c0437987410b2a153c25c86ef1e12142c5af81a5034e36f43ab8f4b1abe17fc5b590ae8b2b07540ec8b3f1b2115ce88f861d0c3e37c46ee84e106be14cc2cc85931bda37bc2ca8573199116561bc80370b2a0e422b9c03f06aa3e6c6f18d130d3615cc39f511f8c3e37746f4850b066e447a893cde306763772892cddf06763762891ce0b067638a2890c1d910193c6678c816aa15f3a746f149d593aa37c27d4c47b215e3ea288fc33b069231ac4ad8de29b8b372c19d8dc4a23b002464081b71bc9446e21d83f2a233122c7c44e5f888a12ba70cce191cbd445e09683f8a22b43bc55d43098dee0c22889c22d025a34e2888c46d07e5443e0048e4b0452379a03cc0790bfe1ac2886cde91b6a06dc6484f65855e3d9270cce5107c238627adc4691eb612ba6cccda306763662885c2b10c7d19ce3398640a213119c7374deb843237aa883c5632201441615886710c8539ee3368e7aa207143419651018cd6418a2abc5571ba915a62b485cf0c8939c605c8e708f8b00bc3e245c3856e170a5e9c1d117a53dbe1648f6ea1ff0a640148545050e07a257ad02915e90e7e07f839e8703117c1c050fd9206109c4804a15858a28527ccc47b1f32127287dc24107e208fa695cdd11a1207cc69550f9855618d234ec1190d393c4e07c85cd1e263fca367c0ef0d9d43de23d847d08ee25ca851c0b321453db60598f6ca1eb42f429c50f381a203340698c38a1e3036c06c8c32a1df006400780a4827b04f424f50ed8a36135a873d0e71892035465150eb83a6150a4eec9dd21d2036c62450e993ba3492873c0cd01a230ea872c44d087e0fda857d0af0eed3e667cc872aa1c711ec7d450e185160a04120493982b224e27b1c2b303ca3d8c0f450df858217b286ec45f11f5436e14982191d0143661e083c311e103ce1ea80f29b570f540924bcf843a36aa3efc133179d1f663ef820f0fb124e60ae81e4926b24e410a89348d9f0f6436749df841e277a86bc1192009337e0ec81d719bd427e1e1909e9d73148475c50d589d213b412050d389d60c6a868c5e91511433e38c8634a19b117422d8900a1971f5410987dca1930ad47ea8644960b11ec58250bd82b242f2863c47d0d2604ea079c21b01e51b3e10d86cea18b1754120490988be11744844dab8b8236aa861c28b1b5534061598d00a1831f5c10487d4a17f117c22d891ca17b056c0e150bb89e20c52301c2d90c06420285cc06d0086023209ec6b3027942de0218f9aa16b13d42eb49439282250a859c17909d22bca84ed09d151142c6089841c926b084c49a4aa988be1174554499392f2264a857c723093d277606880d31901250e4a1820b1299264e4c9820d041625fa4c9c9dd0422264a6e8c1f503e23742856c4cf098a175a855c06f00ce04ba854c16d03852506109820f1281429e23e82bf027f127c359813e927324e41088942a14b2a1c2168a76a1470b1c26f50a18a021d4284fc3c113752a9e22f845d08b62a9a84ec427150d3f2e23e82bf1f95426e12185a31e8f406c7a349798426083c10a8978a13311dc20550978036003c07e45c98b721722831c46f20c5045608a819504c93fb67f68d12a0c300448304e798022003c0604c939cf2324c22b45c38ad6170c31f509582e6021c0e144858b56088a1d7c485016e0eba82ec10b20b9424e2e68dea87df0fbc7c54d0585923412827c4931ea13d3e16a904e82fb3d3c0be863e9cf70ac40644ad3854a18da13fc5f10bf63eaa0e3c1c7054e09fa1d7c575075d18e615486388daf0b540c782cb09122ca473d826085770adc5694257842e0aec82286d704ad421e0b79086823f008c00e811ea1230adc14f46519a6a15bc328860717ba3be2847c0210036030a369c6d30e8d42362fb8f50a1170abc17450898b4e1762843c0a303c5421615b856f207a34d2841c565207a18fa840c22104c108be10b822ea0ff063c83ec2d51d211de61608778a0f741dc06c80db187941e669480d1190d41de67080d5190d41d60108013014d1dae734876d0ed541ce2e28d34819311bc06443af86ca0edc1d7507182de028c0f3506f807e029a836c2850d2941ae2e28622a0d304441c750678b461842319c2d90c65419628684d6a0c7171431e5061801e030a809c2d72025417e0fe82931651278e33189e2a0bb087c594505b815e2c0a82cc1c91d0e415e0f290558092414e2768180a0a316e46d5504f9cd21db47a482930ed541362ff81190d5a1ffc210504b89da079a824c043025d411e2878a26a08b0aec171476b85961daa5dec2c31779410e2b88e8099f7014467d504189d2176281fc2cf05d117262e484d6a07b07a40f2804919d11cc6398844aa0770124023823e97d3197c3ad45858b0a2fa281cc243009a09027f1c1731fc540de24482cb027940d615a85d308de191258ec2cb163940c6096903094c70b2c531503388da0e7422683faa0634094021823ea05f13b427482449cd707f40ff81cf1cd540b62b880af03fd0c2e1e8830b1d6105ee0bd8244a05701d40ff47798ef21932814c15d02b607f2813c1cf0181)))) (q (q (ReplayFast.packedGroup 6 0x12c65f3833d15d9037e0ac82970522097c0e084ed096218bc316839309ae0bd414b829104be069425e84e10a6e037c5668b9716c22f0c5dd8573176d037e224844f05ea109406f8b5d173e2e945d8840304a2207a06fc2f5097a16545b78b6901be2d9a2cac24d104115ce01889fc89c3112422782f5084a0a5c148825f0c562074418883b0bd22f2c5d8824d16dd12f625e8add17da0cf45eb44bd897a2b441a18bd0897b0cec1a48ad4896318bc31684490c56142c30c8fdf09ad10c60f98a1e872718bc316815905e613e426b4381856219ca1a6c1d9197506ee035804303760232184c4f522110c0633b903e84eb0f8427085b4833f1874799416b89120b246cd85750d76193a0a9c5670b3904a623e8380820f02d41de90a681db06a437d408187f20f4409483f308763e22001c53300050036006827518fd01e63608e1680830a54147825e800b093440a4003866e149c30e850b0c3e000c00b800f002a00140278045008201e40cf8f8501ae17f42cc859303a237542a190e50cb1010630f816b0006001402780450c3a0144122804b001e0cdc01b80ed0b32079c0408041020e326464a822903b225ea083c3010686041a076c33701ae106409740d781ae03b471883411c8903b61a1834b1c51035e6488c87067e31fa020cc5d1b6a0d0c6d140379b1206c40d48c5c800b000c007850b066e187c0028ec3006b00dc7148dff068a38c2002c003000a00fc19b85990086079c30e8041048a0fe4007816b0c3e020401a81b301ae089c1148d5081af26a44bd81d91c3102062858ec2800b142c19b8003001e187c00680ed1d8609d2001c5270a160cdc30f8003000a035c30e816b010203b413a8d5701a2054a13acdff069238c20a9cd2f0692346a076c59302d6187c63f8d57192e31340fa841918a63dc475b85ff18ca07fc07640d781ae31dc6488345190d035e06b834b0692382a06bce15068e3912002c61f0a161874293816b0006020419b831902a6324471880d7000a0ecc2ce8f2d01a234ba06bc3870726391406b8ce682a70cdc29383190c3e142c30e816b000602040a9834b000a0e1c1c9907a800b149c18d831908da05ac30e861f000a391c2c9837d04ea0c0606a8cda84eb149c2858f710d9217c420984170e61001671483010b3a106400281b91e5a35dc7b38dcf04ea34a402b86d903e236ca0a9c61f18fe187c293831902a60e1c7c9907a82a7187c29381531e5a164c62680d3190d054e2ce834d1aae30f40668c4c81030cdc00682f306360c641ef837102a60cfc1a18c99190e391c0408593187a325464b81db09b614ec2a787430e8e1d543448d3118ba0564829817f044a0acc2da81e90b3e33da0a9c00d19220d047228e47020f0354673400d801a324419e8e14801b0cec1a18c76800705ac30e861f0006003401b8593063e041c19d8e1b1c3a0cdc54a8f9b1b8a04b40ff81ad03e60fe469f83e51335041e19b8e571ca612c427f8a950256374c0968d7b03e635341158f02806f00dc70a83391c8900de18f833f224500d66cc8db4801b000c0b5861d0c3e003467583371bfe38c471d834507c2448c2c98abb00ce01ac69181ff1b9607c40d6911713350036001861d0c3e00346ff8e311c76336c270834507c200dc89185990b2638d471b839106f20c243a2400d8a160cdc4ad4003866e000c2188527063605ac30e861f19d62a543af8f9b1b96348c71d8cdb00a601a46b8824d001a2cfc083803503523cda006c16b049a054c30f8cdb0a4e18740d68e3b001a060408380351e6d00361ef8225056603e46f58d450fb60384006443180060cdc30f8e4719d63e6c69180d31c51059e1268d7c820f212c6d14003866e149c0b5861d0c3e041c7238167067e30246038e4b060210c400487f71b9e06b400144319c8e06cc001ca950ebe01a46bb8f67080a000a0b3c52706320e4c0b5861d0c3e395c72884db086236d411481d9152a1d7c6e98069035235ec0b386eb034110c660a8c190fee414c6e982250ebe3e6c28381ad00d234bc6bd81f11e05041e30f8337020e10c467344b1982a30640d681b31ba612c46da44319f3603346974107866e149c18c831b0a16187430f833f02562a543af8f9b003a00ac1ad859306fa12dc096846d0e9a39bc222844f07a6324c6ea8293051a097c1b78618805733840668d288007018c6038c0904ea1b6c36c8ecf018e00ac0d081071b9e000c2588e1700110c061128181221d05ae293861f1bd205ac18083370a6610c425e8c6b1096378c19f8de71c8e33247cd80cd1a2512f61a583431bce378c1a684bc886337a4007804518d60d2c1a18de71d92378a180c61f0ae631ac180861f02d615cc635884b1bc6149c6f4861d1be20d7421882f30a161a94353806b0b291a9e380850709fe36f46f7815b1e962e8c6d046a5837e16566de85070e0115ce30f857301aa33222b9c61f02d6391c06d8de6897b01f46648fed01ae355c6f3443187be0f9418d804f1a7105ae30e861f1be237a46ee89d5223e05ac6358b4d0dea3b1c06a80d101b633246898de70126355c6f184311c9e357a218c405086105ae30f85731bce05ac06c8cc88973141c78d43018256357a0b5c61f223e18746ee8de9007e0c046f685331be212e46c8803d1ea61be434486f50d4a138425e816b034e36f43ab812d1abe) (q (ReplayFast.packedGroup 6 0x20ac298860e81d7137439f8bdf0b222f9a02cc059019e0e74018815909da03ac5ea862f0c5a1f8426b850917be0e844de40eb97aa18bc316851f17ce135c2c88bdf07421f9202cc0cf09c20e74018862f0c5a056433984ed0a4613b402c80eb019e0e74018815907f6402431686290bae177c30e822517f630141f1800087f703ac317862d0882113c1fd8c030db60f9c3f386ea8ce7033c33986d917fd19ce1ce803102b21a1c27b86730c5e18b428e85310fc2135a343c05901d6402406784e1073a00c434386ef07ce26fc3f386a70c5e18b40ac84f30dd51a1e0188375138e0f9c610858b0d490156315874b00a901660188441089e016478283f30d0d1bbe0188c2106a62c32291c3730a4626ea375c51f09ad148e3f185228db726fc1f08bfa8d0f1a1c02c80cf00623c14601839d17f60f844df853113991b662cb8c088d0f00c402c8f050d0e0dcc1ba86a70d830d4c2cb8b128d4f13b41ce80310c5e18b40ac8c210d4e135c287850917521d4c60e46a78fce0f8460646a598520e844e246878062033c27087e3073a26ec317862d02b213b4291c4d70a46272202ccb4b019e0e74018815909da0c7c317862d0892113c02c841b16aa100c3f489c113a2148c26b40598d0e402418f862f0c5a112422786a5083a1d5c5a0862f0c5a142c26b80590fce18741f08b528d4b1fa428584d68d0f18b431583ff080a2cec3ab8b410d0e1dbc125850b0c311a1e5a4862f0c5a18ac1d08b510a22135c30785310fc119ce27b86728003100c0008686874f0e9c36f45b5938626fc2d989a684b709840d889ac819f16d406784ed063e00c4317862d08920a443158297089e056435285e3083614c412d8bc3037227644e887ef0bd2135c4d9850f04c1096e2da86a5019e14c4224831f089e178c20d80310806096c37e8e9f0d4e1b045a68bb68d8300c406786a508920c7c2da844f0bc6106c29884ed0ce6100c5e486a783722742352c5b50a62033c1ce86a5063e18b4224862b089e2f8c285873d0db22e6a352c44f088213b433983f3019e0c7c1ce80310c5e0a6c316828908920a4431581590d4a142c39e84d70b26166c0fe82e90d821a9c5d786d9835e0162360cba5035e1f62353c3e10fce083440746a58b3630c21cfc44f08820fcc224831f083630845ed8c0d073e0152339c0310c5a18a478290090bad16d606785b5006213b42c9839d0c5e0a6c316829102b2166c33987e109ae143c0fe83a9176519ce2cd86730a1e06bc5d9467389da0e74317862d05120a440ac84d705d2085441145b58b26166c61643a983e62652067c5b509da0c7c018862f053618b42248291089e010c1af8593216e023403481bb040a112c28580ce873f0f842018ab2873b0cdc1cf839d1aaa0ea4339859b096119ce3398341067a2f52339cad906722b421d4c39f066e0e746aa857315aa19cc5e8439d873e15cc19b839d1cba0ea4270c03108a611041cb835307290e761ce8031009a03e482944318d4e2b545f5834b17d90e76352839d09c2391c19b803109da14e4284850b0a1e0e7c2b98291052e09843538bf708622eea353c6a715b20cfc56e46a786820d0c5fd44e180620e741a9839f0ae6114c22083950753166c270439d8062114c22083a916860e5c2cc839c8d4b0e7c2b980310d4a33ec25e46a58882113c58b43a985360a24575439f85221a94033844900d2051c035801f0ae618bc14d862d052e05641cf8b2b173e2d9c27684d703f6142c0f8826917ee095450d80b512950e7e352829100ce1124034806b0ae600c414d844f03f61a9c2858509019f1094148829704d211240a380cf16ba2db45b08b1903e20ea40d68998819f033c58f8b23073e2cda067c0cf172e2ec45d6840904a207d450e40cf819e2f1c615839f835a10241cf46a78d4a007c317862d02b213b426b46a58062010c19b808c8d131a243528bed06722fea352c34506762faa344cbd117aa0cfc5eb45958c5e18b417a90ec806306f4018425d8c5a18ac28c825d0c3112e6316862b0a32183a193c62d0c56404217dc0730185037e317829b052218ac2898f2d03f6162202cc62d0c56183c30883ff049612e2018c52102b213b42cf82fb0b2a037c0e0862f0c5a0e4c26b832717a200c402c8673868e2fac327c59b17f101660d2862d0c560164327861f17f101665cf8bf71e421b447a18058864f1124148862b052e113c1938031067a19cc13086890d4a14dc41d881d0bd2106c41846a58a6a20da344cbb10a0e1cec61881f30b2230aa339c327067a110422786730c3e187429b83f3105e30641f08c2e8ce718b4315864f8c1e046430844b98ece12e2193c1a50c5a18ac5cd85070c9e2f8c339860f0c220ffc12584bd1b5e3d7419346738c3e2f9a327cb9b034a3c84368870304b62f5a17dc59503820564276852107262b4417d859f15aa2b24317862d09ae193c57484bd0a0e01940d2862d0c5619cc3078ed10c2119ce30f8aec8c9f2b2414882970bc6093c130864f0a6a2072327cad506722b642dac59b15d9167e317862d05ea41922cac595176e14841c9459583822b342b98bbb067a05642768521172e18bc14d862d0522135c2cf81fd178e07cc2ca459f8b222f322cac535101515ce317862d02b20bd4276906481bf148406f443185360a440fe8b9f17e6093c21844e197f2) (ReplayFast.packedGroup 6 0x1bae0da8ae48dbb0b641b7466d8cda0aea281c2d30a051b6e1678e908db311ec06346c18cc23652353c45f21f11a961648575016e3daa34dc00117062dec1f08b8c8d0f1a2c31b46739b0206bc62b464f83b232fa2b9c2c50bd906060c081e48a8f0ad47d7452380020a6c14481e48a070ac47d24501855a0ba224dc49b0e161cba1c3c2dd070d13fe77a82e289f70ab45c844e385be080a270c68f0e5e126a225ce6917790fee801825e87bf0b5c5ce43a5856e159431f43a3856e3dea1cec46f072719c42b28fb8870f160c10043818ce21bb21acc17f04890c8e1568fa285f310246bc42f582da0912179c2c1160907e6156818d85a60ba20b3c72d1cda2d6a063c3c1093d014e2e68ba6802f005c29887b8807b07040c04017802e1e7200fc48b0839005e063805305f20cfc01e816705e6164470284ff00a60be419f803d02ce0bcc17a833703f2449400f8017011a2a540d2812b025a37046b18d3d031a1d4217cc2f3007a0bd419b81f9018e375c00f80170b2237e40468a95034a04ac0968dbf1ac234ec0c690a0807b014c0fc8337003e005c19d834502ce00f404641678b36031e0fc8337003e005c0468053018e0be40d2805303f20bd417983231bfe04ac0968d711a8a07040df8d991b8a089c0b389508647069417a82f3067604ac09681bf1ad234fc5678dc485f30bd41799126831b0be402940c780a607e409682f880a707e417a82f3070206940c68387037e031c6e180351c0216442cb83231c1a0e8429d805286a711ac0d0c48b095d031e0c68339070e031c71e82f305ea0d62063c18d070e07e41c082f3037e0ce46e6839303820d4c0d291210d7e031c0d0812b1ae50e4e6ed83391bc90e1e2cd838103f207046da818d070e01942cd83810b3206941798e151ca2448435f80c70662164c72943878b3607e41c081bf1ba5014e27f805284e733942048cb0831b0bd40fc8381031a06fc6e4418d85ea37841c3838103f20bd46ce82f31bea069413982131c6220342c8812b0d7e38b46b680c70a020632139c12b025a35b46a1824d12a2089c38e8272870f0e040e081f8870307e419b801f002e02321acc59700690d4e17a82f30e9200221a8c1b31bc90c960eb8ce2864738fc19c8e0e83f307e42cd82f305ea00320fcc1f905ea0bcc1918c7118f60ce4640432385ea0bcc19182f505e6380419e8e1e85f30bcc17c842b08521ec477187a6827b11f4161813c80a701940f986dd066100f60fc82f505e600d40d28df3038206fc6ef80091b8e00f427283251c4614042cb8e2100a61afc063818d025635aa192c2f505e6164401a41f983f20bd4179832518da0cfc6374325868a0cec63c4323868e0d046fa41f9869207e213ac2ad060109a605a8a6284b7124c85841f985ea0bcc1a583431be507de271803d1e3209d202bc057005e1e1a075d0bd0fb9033e1e8900d1f1101661fa8f9d07ed0156235838080a707640d98f068063145c3934001806200040298bbf17f60e4c1ce85730a16143c5f58c051dd22e82018c03100a62d0c02a805306b2355202ac389070e0162028c32908350006075805306ba03ac067805100a60e4c0188cfb16860e746aa8e5d0002159c5f8400181f20f7c112828908920a5c22782430a16106c2b38055169e000460640eb81b601440188ae106a6036455e40cf8062014c1a890b880a300c402980db072613ec028839d08920a4431582970ae61424285850f01d60d7472e808d216e01a47a8814704d207dc06783a307422cd20fbca97153a29847d0896281d72b545728ac90a760e840f98ecd1b4d018e20e861280b30a6c14481e880a7014c06d805880a701641d984e100a60e74317829b0c5a0a240ac84ed0ae62f4456a8b3f03f22fc40f4837304b62fcc075806303ed096e2c88bf883f3014c2b9859717f107de1d28b2a819f033c5f9405980b215cc029864e81bf2eec14882970a16143c5fb825b173d033e0218571073a00c414d8449052206ec7cd808d173e2cac102806903ee28b40a380b5129d017e75b80de80b3014c2b98bea80a7033c02986d909da014c02c80cf0c5e18b40ac805f09ae143c5d081ad177d017e0188017066a014c067805f00b2138414d828903d22efc018801f05360a440dc81ad15b22e8403182010f19017e02980cf0b223022029c0590062014c2c880d3167207e45d981ad1799014e02f8053183a165c616405380be014c06d8ae480a7014c1b9854500be033c270839d0c5e0a6c316828902b213b459f80eb07462cd40f4806380863caa02fc0cf09c2014c1d0839d0c5e18b40ac84ed00be135c41585311089017e1d0850f09da0e74317829b0c5a0a440ac851f01d60dcc1ba805f175207f40f98a2c80bf00c4360405380a62f6c2cb8be680a7033c5ea83fb17be0e841fd8bdf09fe033c02f84ed17aa13841ce80310c5e18b40ac80eb06460ddc3a78aff0e06024c6d383251736014c031850f144e2d8c08880c087f7017c01881f9173601640d68bb6864713b406784e1073a00c4317862d02b203ac19184fb0a12143c5ef8b9b0a763df2191c62f0c5a18a426b844b108e151c5f3859117be13fc2bc81ef03e61e345cd40eb952620fc375405f89da033c5ea839d164e0e8c02f80eb0dfd017e02f862f0c5a18ac6d3832506461a6c5cd84fb0a060ffc5ef8f1517c6))) (q (q (ReplayFast.packedGroup 6 0xa0c1408eef0caa15fc21245fd88b612722efc2970c520a24000823f0bbd17262458b808b6b168c30d8614802f005c6804595802e43222c2c0170b9115f600b865083db005c0f6427f802e09fa2bbc0170b09154e00b8eba8a5f005c74c4525802e354a283c0171305135e00b8be489a7005c57a44bd802e2a7a258c0170ff5114e00b8faa889f005c5ca4449802e15f2220c0170bf9046e00b811a8863005c75a4425802e3f5a1d0c0171fb10e7e00b855286b7005c7ea4327802e3c8a12ec0171df1093e00b86828497005c26b4027802e009a116cec3099a0bda103c4910bee194a0fbc06d16fd00f6021803c8337117c23d8686830b011418b40eb9b42098c0cd40df84d64112031c4490c56113c193806280cf18b42208629089e17642ed84f507e9018630d85db0c2e0fd202dc0610c5218b4033818508320004317829b0512016c06f80eb09d6139c0f2844f08820fcc000862903ee08b4103824b17062e345bd83490b69081e227844107e618a45e482070b69092e12581d9181a2f6c61083491d29092e4c0897b04522f841a48c10845b07dc0008acd158a093c4ed8ae683ef00040fb8acd03662b12075c62d0c5e037c000829b05120a442c8822d02b640a42cb867703ca03ac1d081f7158903ae86080ea845b005c316862f0a3a135a0fbc001036a06e45bb40df802e42f41ad405b80ce037c29586290c5a061420c80df09d6139c2c8859b00b63adc0fb420797862edc1a48acc80b7000414d828903ca18b4224862b089e12f40fb873d00b62eec5f68b7d17a23a545fa405b80020e7c1258b77158a2e0c5c68b7b0372016c79340df802e18bc31680de830b005c000862f0c5a0a2414b824121aa188406fc2070b3e135c287850b0b3610c4290818501be2b52103c4d321e9018603380010c5a0a2422482910c520a5c227812b025a08fc103803f152a097c12e841f1d3a018411684198c424102030c44f0892107c0008297051208fc030845308322e0c5f68b69174a1094609445380022ddc5b08b9717962eec212c3a10aed1066148829704be000420c8b5916ce2d745b783a100ca1b2a20cc00108322ec45c78bf70742141c73b441984a2101c525406180022d145a08b3d16762d540d980610d95081e0008297051208fc033829b08a6110422781e30b2e081c20c842506660fd425884e9045a27944f382fd17ae2f841f28b46845b000411644b1889e11041fa862900020a5c144823f0c5a177c2cd84b1045b08b45bb8b8d04562cf2258c9e50fea167c344422d9e1a08a41168b44884b1104229829b051200040f18067040e224420cc59b07350ea628781bf1e950e860d981a7172d0d6e292852e84bb187c0b4424f80022b140ec8ae0840f00041278207170d093e0ec81d71611092e0ec89f4840f076c57b41f785360a440fe800105120794125820703ee093c5fd834715b9093e1a4834515b107de127825d03b207dc1d48ba884bb113c22083f300022dd434d81f3145d093e227844107e626044f981f70d35081e000829b051207945c586eb15ca303c600820706962602125cbd501b62b420fbc1a7036a2b220c2c44f0892106c000829b05120a442c885970b3607f40f2818517422e945d88bad067e0e842018a96830b06140fb820703e626544cc83211339081e0008b8b03b230720fbc001034e081c5c18009171e100c19f8a30830b00040c281a717062e2c5c7840303e627820c2c98513020c844c440ed8a16183a033cbcd00022e4c0338aed036e0a2414b8c19030a30c40768c2f0482188c11485a114ae206438f81f706862ecc5f38bf909d61652076c017030a30c40338aed179a30640008b93036e00bc317862d09d203b426b859f0a1e2fe433f8bb281db0614618806715da2f3460c80ed00022e4c0ad8bb3049e1c7c40d822706922d5c1f88be6830b005c0768bcd00022e4c317862d05120a5c28581690a4e187400184d7185e0904114881681db03b40ad818517f216545e680011726019c57681b7005e13a42758c2f17ce385c36386f7169a30620c2c01701da056c0338bcd00022e4c317829b0c5a0a2414b850f09ae13a427584e721aa30bc2588c2703ca08a40ec89e481db092c5e680011726019c57681b705220a5c5d9826104be10645fc8daf0da23d0c3e28c1880cf2f3414d844905220a5c22780ed00ce01ac0368069167207ec5d98bf916e2097c0f8824d0dfa30c42128409143905a6316862b1ff503b60768bb31d6e3064224844f17f205a40c2825d083606fc3ab425d98322fe40b4818500022e4c5e681b304ba30c420181bf138106165fc8c19179a00045c9828908920a5c2278b71083a10140968b57047e089c52a4169802e056c317862d06762f9c28784eb09ad03b660c800117262f340d9812b16e206145fc8eed01da1b347678168830b005c5b88bcd049a0a4414b818504be18bc316835b064e145c00185271036135a1adc449089e107c197416980022e4c19f833b18122f9c723835b162605a461346fd8c5a18ac50b80031ff51bee262860e89470ef425146f987a20fca37ac293050a08fa0c5c017031620021bac3750dea33741b98cce8deb0ddc1bc8e0086eb38f467183751c191bce7b78e671b35102e0958420874f120431383cf08b61264395876d0e26192c324840b04f60e9a377c66b0c85) (ReplayFast.packedGroup 6 0x1c1e0a587a705d60bc417787bb0c4a11943df877d0f3604c424483bf0d0a1c1c35a870b0f8d1ee641c87c910520b0405a83b70f710afe15f876e8f9f145c6d64461829611823e3ca63019a0dea230c7bf058211843e787a7105a0efc420876f816a1ee2230c7bf08c20bc431382ef0efa04c424486850d6a09a43d042bd857a0afc3e347158ede1c523eac01106311f1605c87b88f83123c33784ae82430484305904e8f7b16bc31b85451d051ed63da82bf0f421ee617682ef090e3afc60547b5816a1e823d8c24d1b911e9e3db85370f3a08543c0479d829a1e623cbc4931f111e4e1568f1683ef145c0fb478da0263a2a3c4c5c104951e1e2a981468d830724141821f03ca3a1c02480268d4b1b0442a44358da610d4352478383921dfe299903c8ef7119436c476f85de0bc4342476785aa3f023aad0e120091d4e52e8ab50b662ae23a8c49f08f611f44ba46d385920ef42ba85ec8723159c74b433188ba1b620d8c5650b3906ae0d88c69035636320d8c1a90362316a0dbcd85036e36ea026c04d20a5032619886d30721001600280c889ff001427f4643800a190a344c0050d111b4600286d08d0700143414031800a00c22cfc0050b3d165600285948e9300146494585800a16122bec0050af907b600281ec84ff001413f4577800a15da2a9c0050aa5141e002850689af001426b44bd800a12f2229c00508a5113e002844e889300142244441800a110208dc005023510c60028430884b001421243a1800a0e821cfc005073d0d6e002835a8e4f0014393425d800a0972127c005049d092e002824a804f00140134747835a06cc62a4745856a177201bc0371b7a36440d58c6a8e87122c0e3474188be128a39fc45f1ef22d6a398c171171119f65a1804d07f1038633b8b0680bb038402e867c80f3087c7dd405780ae06dc03c45f38be6088413146f98006188a36dc4e909ce18f2360c86716b6217a2f7c1e719f60e622e2c66b20d5032632e85ef0b8a032212bc2a304ad005623680148bbf18b42ef469b800233f20d0c4670341196e32f865a82bf057c34d4697855e40fa297c2dd0a5d19fe23386f88ad311c42b4419f89d2067a292c28d0a4900f6276803c8ce7156c5ee444f85aa113a2bec57d0575095e13582568caf0a2c86d464f89ce42ca292c29b0a49141e33185068c871244368865689ff0ac416984fe8c7708842d644ff8cc219fc36043fb8cbe190a173c21313150b4622f888284070b4c3328202854313fc24e415d8c524242002c15d0f2e1a5c00241a78ce6069c0da8c5e803b0adc7ff4005803a001486582150e61085e7db84ae82b712340ad41f5891a3f0a0e3c6751641057639f87b482b7199c590415988be18ea094ca63205a3ed208fc45f09390076299801d0426201200ec533104a00160af8159000a0a0400e823f025204b485e402383ea07cc685401d800a0b3c16682d305a20ae43c187bd003a082c404401d8ef61e4c3c486270262085c0e386b51a0900561e28c1a800b1ed40028289200d00160ae815f000a0ac408f400582b6001440285330a620052002c00507f5005600a801d011900161738005004605640ed864e8047005401180a482b7001485e815b05421f520add0bd002a008c3bf81db014a056c0ac81d90ce606b465a43fb82ba057c08fc741053d00160148e89000a42f408f82a182921b6a08fc7d504161f5c0a4811e800b0014094c1490db61dfa002c743055a0a840ac800501b200240eb814d029204a2002c015004602940ad815f02b2022c1fd814d025604b400287450a6621323a2c3c30a6620ca002c15b02b200246608cc5195e00146534743802a008c05282ad0542056c0af815907661664095812d07f605340a48743197a330c6638cb3000a32a23a1c15b02b204a40eb8d871b1e356412687928253201c40181290f81001611380048e83005400e8023014a200234bc2af002a05740ac80230d2e24e239fc2150a661dfa39dc467095d1cc610887f887b70f6c67f8d9c8d5b0464356471f89224232381c28104bd1b6e1088215041a1fe43f882cf023d17be2fa85ef084a440232dc5510cb60dbc21d84471d420a142a1465b85020a34750843f0a8514fe043816f038514be2c1865a89df43cc8788c4701aa328214ac4ef21fe1c0c1678f6903920ab414a903b09a6164417444ef8e060b3c7b481c9055a3a24730852f09de39940bc80490892134a277c2cf055a0ba438f852f03c209140e48e6109de12c42c6873102923c92258c201096207ea297c70303920ab438281e30e7605dc27982cf19fa1b6c29f85090a5d1cf61de83c111fd1cee15682cf0e0a0ba42c687318eba01c436d471f83921c0c15682cf0e3e3bac87f829e8e3f1c0c1678f6903920ab417480470b22134a381c2cf055a0ba433b87028e3b080481485528e070ab414b8001047e0904316862901f243542eb47018032003c05346ff80a635547f946fd84323eb223fc47f07760c841d8455783a2155a37bc42b078610ca375c4e91d4d1ace13486b3094519fe33f86568bfb11dc2fe46d18c0e180412546cd88fa3db2345c47b08b61a2c5ad46cb8922194a363ce711b351a6e28585ab04951a260448085004d1a1e320843b0886195c74484bc8d07133410c84cf098a113a33fc5111d4214fc127465180e60cba064c0c92202)) (q (ReplayFast.packedGroup 6 0x92a02ec92500ba05341f6c92311ce0854299887c80bb2484491869300ba153c0a4847507da07bc2fa83bd121d153e44b820b115d01764908693055e0174180892280bb1a4c0a4854f08be0abc5c886a90b5a1aec3bb805d115d1aa64b389530da625ca349c14f0d261aa44738213112d1aa647382150d52248422f82a5121e21f449383bd0e820b042f6872d0e6a15c4736869120fe056456982e311aa16bc2a2826b15e2230a354cb0b12451a4e473820f115d031e3668e690e5611f422e80c68d0f1c04792465b878e29c231cc723094517d643088970f52136c49343ed8cee0fb223ac47521ee19a47df44c386ce130a2f8c45f093e1c64392454f8a9e27a22e7c47d0d261b3226ec57909ba173a2f5c62d1dbd01764938f6f121d0016002805c8b9f001439044c3800a130a2d6ca631482366c556449b855e126a231c4630b6618e22d0c2db0266159c15981c913a61c147308523014611247b4871c8a9f02cc05a8a368a83036465244ff895a385227ec1c905b604cc3158495161614bc2c18587053e3a442d582590c290ebe1d7870f1edd13e61de843489c31ef431a44db800a0aac165845f093e17b4395872d1cd21db47368269166243e431b85a109fa136c2a4873889b30b6c08885f3032e098c260c4530d810fb61698583158e0fb417485f5050a14cc74044bf8892080225dc2190dad12d613a814e893719dc77d44818cbe0e8a186c30d1fa10c3e1878fd0881f0f5c12542ed8cba0bb2206c49105020a1c1b78fdb0c850ee624883d108de18a431e8ea10b9e0a0414386430a820dba1d5c4f506290c8e28e842485e3173419142efa0162bec2e384250bf6188a176c62913f22bec15a85c7087a10ec2ae85510d0e12f414585ad0ca615fc21242bd80a63fcc2e684f90c4614c425e86ff0a6615ec3398b4284f717ec2f8824a84f30ac4330864084ef15ec32d4005857a00143d74147880e37f2061c4930236051a005c1cd03963d32002c00b0009001e2e68bb4800b1e841de87b708f2127c395870d04ee15c400287ab000e1efc3318206800f11e424f872b0e1a09e4057876d05e20bbc3138f6f0dbe1e2c0988e930ef9001623c849f0e561c3413b857104f202bc3b6800705da0ffc21387a5000a09ec098877d081e1efc7b78b250c961e2c3ca85e3080e04446c98197032a3abc5b240058e5a1cac17882ef0d0a1e7431287bf000a1eea04cc38f0f2e01cc04c855301850e8616f860b0fd909f62fb8663160109de17682ef08f20eaa128c57f040d001e15e87af0016001c13b8798800f0af43d7800708f60b04128877d16363e6439585710e1a084c10787850f16072416d82010f4202bc1de827884ef09f4098827684fb0af43d7800708f61ed2003c0070f560af43d782f105de1efc248827d0efa04c423e83a10f320ee420687bb0cc2305c77b440d8f7e001c3d5849107421e641dc82bd0f5e09f43be847d0e290ee615e87af08b2117c27f87ba87430af43d787bf04fa1df400387ab092210343dd865f1f7e1e2c3d082bd0f5e10343dd80070f5602e43d38fcb076a0ee422d879f0f360e843d2440d88fa138213ec7a104fa0af41de87ae84fb001c3d582bd0f5e10cc395870d04fa0bae16f8da484fb02bc3d0827985da0bbc081c4790759001e0038799020609de0a4877c8207040c15e87af08ee04c413b87bf0f3a3bf213bc131000e1e6408182bd0f5e11dc17882ed05de127477b872b0c4a1c4c3dd90990cc2178c003879905a6040c15e87af08ee19542b887a1077a126a003c2bd0f5e11dc003810304a21efc38a87bb04fa1edc32e8c1684a3189c13e400782060af43d7877d000e1efc12886e90e462c6a003c103057a1ebc00387bb08ee0bc4176849d0e561c4c84c85e3160219743db42518efa040c15e87af0f7e189c16082790902178c3ca811105ae36dc3c882a305c609c410787811f8a1e2a081c2bd0f5e002e22d87a508ba1e7c22f87bb220e1eda003c4770982002c00382f1097612d425f82ed05de0a9438a8213023e09dc395872d0e1a1c4c7369099081a18dc107825102061aa435586af09b213743ac854f0bd60f0417590df019a0eb42bc448189020bc417685e90e2e2c9238ac62504f9138609882ef05e2189422f86850e5a047a24dc2ed05de13841d5427d85e20bbc0988ef684f311dc17882ed21321c54346827b0ee509de17882ef093a09f4395827904ee1b7a13ec2f105de0a8413d827d1ded0bae17582ef08ba0f0424d47c38b0641fa3dac62705e20bbc77b449b89360dea3cec2f105de189c24086de8e2b0bc41768714857b0af43ce47a7858e1f123b7c36904951c2e2458f50857f10c4013831307e90af63d3876f057a20d40a5870a857b19d415e83c7038e123c3d382bf0f361ed41dd87a08f83101c59842bf8f4e0bb43e487cd0fa20eec7148e451ee23c3c3e342bd8f4e0af4413814b107a1f2c1dd82be8edf0af43b747b98cde2c823b7c48b0f6e071c3cf470b90860eec3e982bf10851c1e196832f098a003c18c42bd82960af2230c3190cfd0af6230848d0cce3efc3d382bd0f360efc3b7877c88c31efc230870b0e0e19bc0d087c10f4e0bb43dc83bf1c8a38a43e18f711e1e1f443e3ce4d080e35da3e0c70708c2119c3e0470b82960ecc3838f950e161f0e160876f8ede1e82385c2130f85) (ReplayFast.packedGroup 6 0x244a12dc2b707f5048624b8121029d057630583b10c65048609987730ab20574090825b056e11bc0898565072a0974322425b87a217842f1825b05bf117c497425b89461cac3b690e3126104860ae83d10f06156423c8493026618ac1758121015e0b7c237845706c6096c2f0831f0afa0eb4388868f0d221cbc06f84a308ba234216fc2eb015e000c0ae812107a21e0c2ac84790ee60b7c2b0825b063e0eb41b18365002a241a16fc7110d1e1a4439780df0e82236a0aec7830ab21dcc3c8815d126210d41ca88b282bb1dcc24985590f061e44099800305d60b7c5f4865f211e418458087191b163b2c242841d02ba0cac1934791a17e128c3968e6d12362d6c49747838ee6231a081c31f020515663b9891286270adc089855880a311642498133217e24241e882530efa0c4c02885848ee714c400143b1884215c418f83b08e2b25a44ba843512a91b5e486842d11e517ee22f88ec8007125c001814e823702cc5114025883e106c08b87648007016c099849300060f442fd83b3077a43641e1846d0ace1df4012845706d6046c54c8313209d17ee00183d1092604cc02d84970ee617ec08987cf0bc21e5c17590130a2e3d5433d8ec320ce006400787150f0517ee00183d1092604cc08987cf0bc21e5c2fd8f551d86006400786d70f07125c1e580a709dd1dce099856508de0adc3e283a30c8a197c089839504b91c56236911108ae36a41be80ca8daf11b43be83138bf61dca012c31301460e62001c003004a1a761de83c315310096012800311d5009601283950d391ab622d891a89ab319c0688d0e872b0adc16d84f7003a1c5c3e88da4804b000c2ed8497004a42942c68e571c820e5433d40258006125c26a83cb004a1f321cac3cb004a0bac3e7908f20c203f42b38395014242ac01344d58006044c24b86ad0d3a0b6c6d287cf017a02ec36b844d07b2009c21080d709aa19ea356c113217e1a7416d8da50f9e1b5c22684210bc613547d488fc89ab07242b084d50b0620442a1852b0da11a7600187cc89ab182c26a4003800606061de83c311e5000e24b81810796000c2f7c66b05750ebe28e85931d01000e85f827d0302125c1e5800311de11ec24f872b0eda00942b383af07b20e5405080a3004e03f42f7847b02261e4432585e3084201b409742e38f8e2892001c27d00060b8a012c1130ace124c16d8da50f9e00941ca80a305f5000e293851d0006164c2f08673081d17be356819320990ebe08984930bc210742fd8f551d86425c09743959e8a079a0c0c1810cd60e8c1d2843d0c3a17820c0c5ef030217bc85f827d11de11ec24f872b0eda36943e7843d089a0e540e486d70fb21a7429985e30e290e5685f88ef08f6127c3968e6d20c20ebc2b390d30729060685f827d11de11ec24f872d1cda0b6c0c083ae8bdf09f424985ef02260b8c3c18da50f9e0f643e582fb0dae035a3c1c4930bde044c3c1827d05b61ed42b8859c8bdf17bc3e582db0dae187c3ec45ef9b4a0b6c3e541818ace0a3414085330a4e17bc0c042e3822642fc47e8e7508f60b0486f849f041e15c439587350eda1a4432582e30bc6108475b86ad0fb60b6c74847db942e09ac5074719856e10f41eb86410e323a823e7c113092617843e7841c89c7197427140d781ae011401a47d9828210823ebc45d120d1f4e5ad88fa8fa3012479547cd841e22ca3e2c56522011ed685f87b508f60b042f6864d07861db43e247b58f6a23f41e1842d1c89095e1e085ce830f061c12b47cb841e1f26299821510d91f1e10689b48bdf028c83885ee8f8b1d8c47d88bd16b623d23dfc28119f11ef62168a6d027a25ba3ddc965027a29923dbcf8b025d1ed61078a3e8eb31d64050802684ab35cc2108e4304aa3adc6e647ab98ce06bc6dc413f88fa04fa26ac7ab0841088e26a82231e7d1ebe0e681e889ab133c26a8f3e8f572fbc796838e8f53320406a8cdc8f4f339c06a8c908f4b05b4732458d94a22a3c2d98a868ac30b7c2aa85610da2190c2c68bee8f4315ec2a1479f8d3a3adc356479d887a26c22b6c5430495156e2b6855b04951d663ac80268f37034c0668ce08f33171c69a47339a52392471487331b9d1e560398420846300041184791859228523c5c32701351e1e1e183bd15391e161de83c115451e0e13f841f07ae1e0628e845285f70b6c3c3422384463f8212ec62909260f4482787970b7a115c28b861104ba404c1b682fa8ab3413c2ac8ef28197321c69480cb19c11df67ed86728ee70f442c2827b062244423acc3271b2d15662b5855904f51c562fd90430c911b5e75b8f2d1d210ebe36b83af09f21c54540473988ba116c5524721841e28e206fc2a301bd043608b810c8e3b083c50847198ad6177238bc5651d0d1c565ad8a848daf2a9c5158a0d144a1b5c51044cd85ee135426686108e270a2c7dd470f877a0f0453c46ff877a0f0455046df947a13e455546d796b61c6436c46c18b061b82086c10d004d0ebe5268a0d075e293a357c9230d5601741d283ed0aca0ac47f482e9051a1dfa355c05d0ce20fb2354c449032e07fa34dc0c509dd1a4e66e80cd1a4917d60c790808b5b19ac15b85650f060e922d3c69b03fd12f62e184bc89ef34d400e84f7056e158c7438049039204cc2d082db19d2057458785a7089219cc125454f88ba240a23ac56b0ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a40368f88814f000c17280a70186159c2959071023a0374302860d0496164433940c38b36030a0b7c4f912ed030e0018023014e05bc33882e509de028406185350d3a22cc16f85cf10c9029e00180a70cd219c4809802312121cf413fc8b30b9e1c52053c535092e0f2c295800302de0c6402d807907a20b9415784ef1e521c0405385970042072c3d2829f090a1b2478e911b083505be007816f1d72070a134c293039a098c0dbc6050495068e1eb827e80f3166c03c40e38346107206ec26504c6087c0c9875880f3000c1728023055e19c406e856720e206dc050810d01c609a4041807884d314d4011869d0571038e2b39071014204340718083025a1d6413e8fbb052600f40f240e3a0e20284086812f01c6425c0b690a915e6360c3758420836f13bc0f383990116397206ec0030ce219a41728023055e2a9c279809d0292037408c81b700fa00fc045906f1e52072c04b85eb21b21d44134872b08f61db412a84210bc6183432484530a5615c42b642559d6e3d5413241b78b2e06da06ec4f300061c040a4809d0ce22a9c33482e500460abc1f7807d007e022c095812d20de3ca402d8f010042072c295829f1e8243643a8872f0d42037412a842105ea121212ac2c901163d543b2831f1ba2095450f43ef89e60fbc29a84e287df1c04164812f0a7e42a41f744e3800605243388aa70cd2008c07f90d921d21d443de872b0f76138c73490370da625a2279c02309de022c86c80510d250c7e041808b1d8642b449883e10dbd077e21e843b0f3a3d5420e40e381461d6416481c30002077c07142b9804601448744079825a01e43ac427f8c0a18ea0dbc2af023204bc0238f8b1e5e00840b680fc80c301841fb402380060abc2b0903f004500de74b87d103c9008e2b08003055e008c174828d1fd215943bf83a48047158400182af092e0ba4145828d0a66149c28e80370046424c0db85551eca41540f440378a4e14cc29882af05d20a342cc859307963d940f4831f20164152011d0bf000615841578149018a3bec29987eb0a620ba415c828d0516080c01b827f0c3a3d942ce81e920aa15c4121812d00460f8e1de83c3137a083451640378a62158431184f3217e000c2b082af0292031477d85330fd6147429882e905720a34145820309de00dc80586cf2076114c1758f650ae23c1409781170eb24364011c27b004500de81e856709de41e401b909e84d3040c06e869f1cd209a2081c3e30166040a1f1c96d016e255a011c0230bda268a1cad05703d109ee3d581b9072907ae316855b0a4506de13d85850c4506ae0f581ab036d0f862be83e107c604b46a4457d9c0e04b41f28d3c8ae738cc20d45618cee000a2acc0c50a33052400144f3825633b421044e3929e04f450b40e3826a038a164cd831e621082011c5cf127e0b2401185ec886b10d462680d5194910d606880cd18790e560d68c6083d706ac6314179835a31920aec1e909e6078a01bd055006d040e05a8a3a817309dc368824b0afe1b2a04cc0b7016625a2029c2a911d900c61b280b91585000e0818003092e00c424b814f02060f4400182b30266124c0f580530132040a029c00300a6040e08188eb02f20574001417980063fa4081849702f20e521fdc51f08a5057624b815d029d0ec6249811305f50e5647790bf114a1b4c471411b872a046c4ae4395816a02dc4a6417783920acc38281e51ec61c040bb85a6863f19cc189c51d04950bae3c0859c824710f45d5411d824604743ac42c581f20c2a13ec2b3178905e613e814e8207000c24b8103006205e2123c6d10d9507de1e8841b00ee3d42018c46d07a200c40a74179892e053c001810307a20acc099849302f207ae0e489d305b63984224820103fa3d8c22985190a36106a0bcc103058a026600183d101f2044c2f0879703ee1ffc04c817904322bf20bcc51705661844833821d048e0fe40bb8d4e81330f442f081130f2e145c36782b305d61584300906100e607ac193809902f21e8412540318266124c3be83d101f2044c2f08eb10e9a00c43cb41f78abe022c7aa405387a203e402981130bc21e5c0fb812e8207125c0a78103000616843e685a10f95040e24b814f058a040c86684a30e5a39b400182b302660c4c0e482db13a6398422482011ec615142b28ad3125d0c4e3e682c5892e053c00187cb02bb0b6c0e486cf022636942a980f51f8e04ba081c9130206000c0ae8799217e000c3cc872d1cda0acc48a820f15a60854455854517fa21e2134c8690d9a22da0aec5310006125c48687cb13a61b5c47988ff0796436418a82fd1c01040e4898003020642fc3cc90cc8207125c0a78003020623fc2d08121841e22aa081c6d904fa245a028c8f9085a246a001c12102ba000c471885911d602d423c80510e5639a4134813b11de03fc38f405189461d0422e88ed20e62382001c559000605743c1812111d611e41de849307a20c4c37388ed00a223343a082a90e561cb43b6870d1cda18d42d7825311c20d9413e88ef086a0b142b988a50c9615c40e482db0bc6080420d80af02050576090831f11c611e41de88e510b2116c05a86b3094604fc86388ef0e560b0c07f84910e1a0574466431f863e0484475431f82421e0c47183bd11ca116c251872d1cda2d6c47684e311de10d42d688a482431dcc090825d877a) (q (ReplayFast.packedGroup 6 0xb5e159813305ae08641ef8fcf1fc211022d3c45f10da14d445188a70bd20f0c7d4457d8a6625e22b5c5cd212637ac311821d0a3a1862283c5270a0d158633584710a8d156e3348583160d0afe23682be8ab3042c612455187323b74188876e8a9b004c00781248a83013c18c453f8a1214e2075c0eb04bd148e23785bd035d0e8e08085e90745146623c8ec285070a0c381421f843e03c47cb431f859639a43b68a63206e02bc07f8fc91fde0b5418f43fd84ee2b1c7df843b049d0656335822282af19ac0ca40b984ee197c0ab80b90c861b442de90c2872303bc07a802682af0f441c8415582aa055c1fe451385fa3342288c51d08a60e52280c46707ed13ce0b18cbe897b12f419644f1884a3a82271c2af1ff1130615b856b0e6112f632884798a26110e75b81fe874710a4048431d88be2b4a131c27707460e942e1831d087611e2111c2b50b8e2bec10c8533203106561319062810b126c1d285b704fe3fa41d1844308760adc2b28629032a14cc7f89083010a142414680130445121602484d288f316dc329857f0495115633185830a663ddc58a4431839e0d52205c293050a090a1fdc66b0dd90fbe45c88a120fe21ba1f2d0d114bd0f8e82981e687732c9442b42638b8a15742a8844084c3098c13085330a3a3d5a1daca2915223dbc54143a788ee11e4556439392aa15d44b4439188de3f741dc438d8a620f2a1c5c4f109ea442a1c4c3c10be10db62c08f7286ab0b5478b4329813e222a0ccc19903fd0c7e0c78cb916050476000811c82f711e423d896c81f7175407d817a85cb19c415885c715f63fa4280828b2031038e071841a846f0ed417240b98cbe02e2118c23704610c7632e84bc85df0b542fa42bd8cd60bba15cc4270bf9015e33182bc805f00bc02b40538546014a14fc2b70e2d09fe7f485ac84fb000c35742518cc60942134c1c91605094e30e86ea83c30b5434141b1884e0e9a0d7c2b70aca19120cac66b0361063645180df114105e610589f082e3402c2e5824a82bf0db4875411d83920652014c02904d243fa042c59d0a3a414c14f8588810302046de81af18d502060dc8178806f41343f54023808a0c72001c023000600dc34b402b88da0c441fa402380060524062811d0046000c01b818d055e0224042812b025a1d6438982e8804706340af811d006e008c001802b0ace0ae415782bb025604b41748f6508420a2c14681e9071200f4067909a8057000c01b811d02be06342b382af1df6307c011802b0b3a028c0508ced0a120f8c0868539060613a4327812d010205c20c6c519018a04742b3851902be00dc15d802300060abc21a822107160e240c683d107ea44447828f64831b08841d990bf172209fa0b8cd4b1c8a379c7b38e4b04560f94524415f806e04740118003031a052406282af05d20a3484382d30116052415d8435044202841c683b3021a3d94097817102da057c12984311e663e9a0c6c003055e00dc08e82bb0046052417482d30d3a0b7c13f411d80461bfc0118037031a000c7d9814906aa0abc77d81e104fa04742b2835f0b3909f600182af006e3bec011818d1f6605241aa81e1018a0c7c21a8701023a0e4c1d2843d08763b2428f906708350786062849707960ca42ce8c1f0aca078413e4355818a14d486c81a5092e0f2c19481bf19da0ccc01a873283c316740158dcf03c21532194c49721b20f2c18f40a7814e108218fc22120ee41847954099813228e405a895485cb11e47c3418d8ab20632164c52b0495063601b802300060abc77d85090b16063416485890b2607340f481e500920b941108ceb0815063600182af006e0632172c1c104410b2674685111eb1047638a8aa90b9e047214fc1cd1e15088683c80db01a63132015c79b0a8200aa03ccea10c7e11bc7e94037800601e40e482cf029200dc1c885910d2906560ca822103160a7a01bc00300f20b242cb80368593000c03c85910eb900de0e482af006d09ee01484b704d3151457142218442065c26041cb816e24ea03cc59b0ab201e20cec4e7209503a6194850b084101e6011825d0006052418f86710cd20b9416480790046067409680e90616057e85f827e81d3000c03c82c905ca0c7c0ce812b025a0abc074859720de025c0e582c901123ca400182af0a460a7c1ab84210b2214a42a1815e81d3021404484b706aa03a40f181e91f1e39841fd40e9852603a4193419d833a115456b419d855e13bc13d85290a3e165c7ab819d0a4609a43c99056863f000c334807900460c7a1aac085011211341ec878b0d110c7e4e589d909f22682164c0031ffa0b2217ac4c91d1d0b260018079059204ac17282f500460abc2cb8ced0842142c29c84c909da18440f281e7007e0a4c54a825e85eb19a400142c98b360b2208eca390d660472164c00300f2008c338814905ea1a7416484d485eb09f4168c3bd078626f2164c27b0a1e14e427681b300110ae61aa90b903cd04f6126813c84fb0b444d085cf127904764ba85cf148d01e60018ffd00f103763068264814f0f5c308407981ba029c03c83d10006008c338856720e2020c095812d0eb21d3413e8fbb0a56422206ec0a700f20374045812b07a2021c096811d0876016208ec2551f11037605380790006008c33483d10116021c095812d0a560c641fa83f9019e1e7428b90668187) (ReplayFast.packedGroup 6 0x32e0098089076209240a484970cf602ac16d81b106a218cc2ea85c101e605fc22486f5040a0ea409780cb021e147c7c241b1802602241d8824902920fb41d38492811309240a484970cf6004c05582db01ea113c1f68613074e12c41a886330baa0c3c095808903620e7a187c00f1d820c3c065c4970cf606c406544b184920524249c9090766127c322860a889f124c0898da506b61f3c1e890ad09610d4639e8e44802712fc299801283032cfc122401380260604186c12d1e7609120c0c4bf1e260524009847107da060421584270ba214c410a8a748303060412484bf1e2642fc0098471074e05241f6849d02820cd4886859b0bda44720c0c01301ea16fc0acc2db025e3b0480041418e561db4227898f164a25f2009c4bf0a66092425f85cd217e16bc0a4855d07da004c21381410e561cb43b68e6d03020564472418194de2c9455b414189462a0410989fe8027052412484bf0b9a42fc2ae83a70026172c0bf85af093a05040c08621035337a46da81a90752374a0c0c17f0c4244320a0c72d1cda113c4bf81591319004e0a484bf0aba0fb42e680130856109c47a80890619004e07a800f0026004425f855d02920fb42e981411d821a24021832f0c5206047188d7b08121d2c72c418187da186c1ed859b03020d42314c44f10d5174e07a82db0ba6010c37a8fbc8ba703d409782db21ce012437a9000861b003c1e2830c8ba3113c4c3455d85b6044c6d283b101ea0d6c09787cf222a011421e844d1e2216641cb44bf8c3209240a482db097e3f9c1d8861309962f3c7f580f302ea06f42e843b18d9e0ec225fc61905b615742ea85c10ba603cc25f8109821207b401380830abd12fe0e784be8ba703e416d808702e63b0437a84be89970e9c1f690bf09950b4607c8f1e83630b4424b867b036115761248149217e42b42ae83ed074e132e319863b093906c626582150361132e6f481ad0996374a2aec2db0926044c6d286cf017602f41d8839109630d6c6d680a686b7022409742498c520ad41248219022226dc3ef81dd039e065c1c8835a8493092429984b1029218ac25882491e2605242e3847107da1574213856188ee433424f872b0eda234c5928643139d15762588249092e19ac29883cb1c8912c62b0824888e3124c08986cf05f603d4824824484931864238873d029218643248613049218cc32e424985b640d42e98249179e2cbc2ae80f3052612c232ec6190c9210cc0a483ed0c7718ec498464985b6124c0898da50d9e0bec07a80871d8118ae315870e8c8b1cac3b68643164a085452f4643842a23ba31dc72b0eda2c9446c463387da42742138213140518ae1e083bd042627da30cc1490c16084410a89f08c17262c227c21310e50e7e6bb8e4d080e39120f0c44904320784227839f0a4a3752300c91f1f42234a1aac6b10ff9090610c8355000209022f0c4490bc10e9e23d83a681e703cc2a945fd9c8a35dc2028e288beb323c628840918f517c621e8f9e8ba307fc0fd85090a49170e14982850b6d16fe1498285207116de86a89048b2b35cc2048e1e833316040cc456b852615ac2924557855a16447af81ff0526074428790d5049511c615a8563202e11c42e885bf0892155c290859481f740e407d87888a9f384c2048d6486b70b6c0998af906b6090a27dc0cd01a230da053c0a708390e8e156903e82f30e8c0bc8223000e0174882854f10c2095c48143a38746001c11180c70006082c42843a3844616dc0bc84fb074644142e1820d08fa3db473486bb0e561ddc2be8f6f1225170e88290bf0b86173c2f6c3c3077a14c447945c3a20a42fc12ec25d0b9d16de0bc8223000e170c0018203041616da2e1c4fb0b8517862ce851d073d170e4ba84f912d116de4a284f912910e8e47f86f31215038e6c180e282f30fb42e181790746088c13e85b70bc2082444945e18de6082444f45c382f2088c1d185b711c61bcc47741798446083c111827d02f10e8e1f680070b86001c11183a312ba13e44b085b78cc616da2e1c5c307d9171622f886682df05bc4b545c392be0e8e0018940857b117c22d8970844722840fcc8b3000e141c0fc8223093609f428d88528447088c15e8852841b0ab41069092857b117c45b86b31155088e42988b50cee0af411188b70a9614c445788a305960e8c45341f98a0e22cc33281f88a9722d473d88ac8a9303d409744c388be1acc23e8389059604c43128427079e066c58284df1dee152c2a485e50bce02c426142d9800e250a130c2190bf20b6413045b784a22b6c103857b02e1146e45b8fa11145141e0038ee48883046430682650a361082106c28b200d001e003844102922292003c149000e11045288007088214cc10689a4800f05242208507000d15d610688728a0f141c475456b82ea43120d8ca89085629da003c4410292001a05bc4271235001e47580070ac2238415a866b1fd20af42b58afb0a8e14c444680ab11ca1c6c46f809f0a25001e47788ed0b6e000c16b88e7119a2c943bb8723000e1dec470400785ae233459287750d1e17a44718575077a02dc0d8847f11ca001c46f45b784162232079c14101e516b648784271219110610784411165169e22f88c88afb24cc3a08916888315f4220820f1fd222822bec20f0426221a220c20f114215f416b827d0a0e22d445b82150b4d))) (q (q (ReplayFast.packedGroup 6 0x26e112800d214607e201dc03b220a433201dc225004700340fc817907fe043c851400d801a125c25a80d70136003424b87f3001a125c0a7803b03220174011811301de117c49984bb02533e8446d40ef82260b3c156803b0322017444d802308fa03bc07c81290ec624bc87c85af1fd6090c2058175043a11240de81fc825303e4734812902762ef45394191801a125c0a7803b05be03bc1e881911136008c23e80f9093e06c40da876321f216bc7f583f90e9a14d46aa41b58226008c07780f902521e141858786836300ec49741919136008c01d847d0e561cb47348e6d032201745de813b14be008c01d80ef01f2044c09481b1004600ec07780f9055a044c094893321f216bc6f588dc83231cac44d8023007603bc07c800d092e053c0898129032206c622f8932832303bc1e8872d1cda1cac011803b01f2044c09489330e4a43e42d7874d121504a616782ad0eda39a43b58129032206c209dc21905aa063c82e89b704be425401380ff039e416c09d41b18ad6170420541ab885623e20c5c6631f7d060636189fe82ff109c7d089ea828728142138a06828311f424e82f30e56249c22588dc827f0ad433585c70c8210f431f8ead064503be01d80ee821f02dc49140ef801a125c07784b5021d03be09f80ef0a6a014209fc141217e050c44a8427085a225c447813f02b3227c3598892828705040a190bf0d823ec42d6805d084e03ca0a1c14104ea42fc0a181070d6623ba0a1c21311c504fe805813f0dc1050606b809b84ea026a09fc52d0aed043e85f8023021e0b3c06b847d093a1cac44d8113126224bc25d82ab038a2362089c6690745043e44d8109842623aa011c03b004503d6108884e81970ae444a402381de03e406580f508fa026c0118f1f0b5e042402e892f08be0e2487c87690e46128c24f83c311e60b1447f410985be24bc87c87630896236207ac0cb01de03e40068f1f0b5e171443390f90ed218e442e40cb81ea026c01180ca81f7117c44e40cb85be032a07ac00d10a103be077809b004642fc489807505862362079c0750586234a065c9ed058601d45004023855a032c01140ef801a251c108893c81cf1b0c48a40d7801a2192065c219206102f687c8850805f08540174075877a02d409f4023804600ee24b800d1daa3fe40a740358b5e433a011c09b059e00ec24b800d1daa02f481f8881004603e407a812700ea039c2c880d703fe40743ca803480eb02f4309805d00ea1ac405b80cb066a0f6a03ac335016e06aa01ac2cf0722073c2c88ff480473b5481f82cf025e01d408b80231e3e17542e084490aae0b3c73c80c1204a073c7f28656804700d42c88023204e07fa073c6b10842407480784c91d51035e2e181fc806b00d47c282930b02008a03ac54d204a0a2c10d80748077026c24b800d1daa40fc06b80f9024e00ec655829d0536094c12040d7843226dc16a800d1f463bc4097901b204a2d0c0c581191cf22be406b85c10d5203ea06bd0ad1d5e166c1b08538807708644db803b0721033e037902a819706d42fa40758a9a049481290ab00ea141205ec497001a3b547fb809b892e00340a74035a04a00d41214089a1aa14e201dc137086100d6856800f1f09008e7408201098a42b473c8358801b008c585800c8047003401a8149092e39cc5f4800d006a308c05d839100760e841d880870086008a01dc00d006a308c05d83910026186481080871a0607b42a9810904ce3a9c30a840b0b0d00d60068013006a022401d838f024e026c1b6875b070e16d4205409b801a00ec1c781270112004c01a8d0305b61d5c800840b0b4615dc0ff403b817602f41c88ec0806b086408889b7071e3b0405d8390805f084c43540238dea2042009c4950a5d0036006812d03020924009800d004618741ef402384322914096811103ba065c1ef8023048a010c79c83b10965008e0968219022207740cb83df0b461a8c3c683b106b636b402280cf04a500360098219022226dc16d800d0be604bc07780f507220bec2a981cf088e026c055852703c100360098219022207740cb8a4507be09240a484970cf6022409783050c1e1a8c07c80f5099218cc0bf8de9192235ec72b8db5005e0cdc18d800c8027035c09681810292092400980d7025600ec04580870762032c041832f07da125c1e585cb0b9a008c86c8621006a391421388f481970fb424b83cb0cf6184c06540d7807614cc12480130156052424b867b0112035c07c86330f4d035e00982490292125c33d80ab1d8210d2044c1130a920ec201dc0d7061a035c009808900760e9c0a483ed1e26092416d8133092e14c42e183cb02b208c486c89090ac2127c213911d0281035e0098089007605241f6849701ae04ac079853107961d2c06540d78492004c0448f130076172c2dd849708e60b6c09980d7047608d457c831281af172c2dd84491e260b6c0998ec1025e177c087814301ce035c37a82050a3a3e12079c6210111035e16d8133047208cc0bf8af91cb500ee16d849707fe044c6d28471076202f407a8ec106b6011402183cb0dea03cc86c8e451c1600246a584e500761b2406b40f38c36108475e895a819743641cf40898492052404480cb07620b4426540cb81ea0914021867d025e044c26540898492052424b867b01120ec406580f9025a08f4319910d0c15) (ReplayFast.packedGroup 6 0x1bcc54d40258bee009410340fb82120afa07ac2d518b103ce1ff83e481c3121c36340d78cbe0ff205ec66b04c500de15b9082806b00d40bc80d7017a0384428847d01ea00dc44e800d11120aa41e0849f0e5a39b431a889b0b5e19dc29886f9111d038601a80bd112100de0bc82b1006e11bc07086611d4209e42de82d3084a15fc285865481c303cc0bc80371cf600d405e80e101eb117444840f381ae00d442840e194021acc50540bd806a226c01a80bd113a03ec4498179006a003444482a901ae2144359874100ea227c39682c30cca39b444580f30c6902f68828178806b03d401a80bd01c211f41c4890681c300dc07083c5017a0aac22f84e10ed21c8c09e80f58a620382079c5af0bf2188a070c0e111f20384299821110e9038605e845f006a11f40bc80f301c206c43958e690786173c3d988b3038a24c4489855b203e063c46c40e181c203ce05e845f006a11f40bc86770df216bc87c87690e4606c2070c211110102f607080bd125e05e401b82b10ce211bc3208fb90b7a148421240bd81c202f400680f3042221ba079c179056219c4882800d02fa02ac4408edb09e503860bc80371cf614cc05ec2111105014666f8008806b00d429a80d701e900d606b886502f200d401b80d71cf6219c05e885a806b05e406b866900a2216c153886502f200dc06b8e7b0406219c02e83c30069014606b8050817b05e401b80d71cf6171433b86f901c216bc3b480bc81c3035c2e2872302f606c201bc037112a00dc07080f31136116c0bc810f084e01741018158821f043c23e845b093a1cb47368112821f003444440f3806e226c01b80e102f24414158830108b6224412b888681c300dc06b8850806f038401b891a81c300dc06b80e110be42fc48e8163123e24341de80f30b9e043a0b1c7a3038a0f0c29888f481c300dc0bc80d70c620ac4882830110be433448082570a9500de01b816f01c22d6c3b48723027b1d0448940e181c224bc01bc531006d03860bc803708b6038429891050ce20ac44838257207e22ca07fc2b11ff1038601b80d70a622192028c00d10a900de01b8051006e23e401b80e1078603fc23e816f0e7e24ba07fc0d710c903860bc80e1220a02ac882867111e2027c67340e182f200dc338910501c202ac76d8513120d0386882867107160c5201bc0d7006e10b4213817908b604f402e820311fa216c3598163035239a43b690370d9a2cc47da80ff0bc615c42108eb701c228b20d4c7630fa5058e0068a52827b05e406b8037085a116c15891051ff2216c45390d90b9d00de0bc8677006e04f402e8de90406116c17080d7001a06a40f0847d093a1cac3968e6d16b624cc85188b502c62c7418f817e82c7220c79e816283c33a6c34588668353232445e878f10aa232c1e181c482c7058c6da413d806e0ae43968e6d0e5639a422d80d7001a1a945de813d02ce05fc85188b51f623d3c499413d85721cac7348bbd08b623243c788b90556428c26182231f62232a01bc1790cee116c15891051ff2081429980ab19ce05e46f482b101ae00340be8037209a374c0d481e1109e427c09e420582f20ac47fc867708b60b8406b8efb0a0643dc24e872b0eda07e4851851b115d07e674d83b910c107b6111885504ae22fa0f0c32911a107760ee81db069907761928db0835306a488641c588fa173c26d419188f606420dac427154906c61e1849e832b14f42bc83670e9d059e0b382b883230b041504181850241b2085c10b043d05fe46d8b5b11a505063b886b50e5a050424e417981ae3b920b7c00d118d042609b8108828739a43b681418f8240da089cb5b1139043e7d888ac81cb03f409a80e481e3049c07b80f105f50426236845706d60afa06bc10901ae044a01ac45f08ee10ac37c8035093104260a4810f021104fe475813b81362362087c2130a66043a094cd751c861014713411382922232087c21110e503be1de891681af226c017c533005d032e4778b251199026e59286e301bd024613588d880af0ef4460403b8a4a150a011c04b14e10036112800d000e008c048803b08b2026c4fc80570579026e01d845f08b202440118225001a001c0fc80ef02dd00ee01d8091013500ee011820d044a00340bc803b084e0244003885e80770894006817908ee12743968e6d0076032c0488023000e19dc29888670d4e216c2d786f881970244112800d000e2142048c091044a00340fc802302f2032c22f90bf01f6242407c85cd1732437437c80d7041217ea06bc66505e204a449940cb81960894006820b03f1032e006802301ae0984112800d01ae141c10c8225004600340bc82ad2126032c16682190e563d2444f40d7844a00340fc802302f2035c02b82c72146109c03a89fe81af08940068007092e053c112800d03f2008c0bc820d01ae428a048c02301221164077c66b0a8d024601d8023044a00340fc82c702f20ffc1fd82ed027e06542f18601084e02440a081011199035e1ff817f028500ee011853305c9008e0118225001a001c43240238046089400681f905be0972011c225001a07e41058023044a00340fc820f13e1008e1c08225001a001c4328225007642fc011409b844a003416c403b844a0034003886500760894006817907fe07e404d820f2139026e112800d03f2082c04d845b044a00340fc82c70301)) (q (ReplayFast.packedGroup 6 0xa601a8007093624c200ec013006a072400e847b002a014c16a8029009a0b04042845f023e0bcc7cc872b042a178c2b88f4f0ece03d408a8201109e02ec26c4085810a09c42998882810b1de42b8821520fe220a026c015003a00a423d805311da17ec24e872d1cda18d4026853311c621cc1de8085045606e4056812d0b363202056c59b1a8d02162cd8de4809b16bc6f486f9045608a446f8d4d1b6a14dc0264029802623ac16082df05e63e6410a85e30ae21d9c440401d800e23bc4988533000e08544424015802a02b4014801d00eb00d40bd801304fe04fa024c2b708de012200ec035056e00542378013003a012669a85690b7a1124042401d806a00a400a846f003a055c16082b700261f5c06b8f9880530054003817b00921cac39a80291cd21db434888dd01be2ef4065814910d1012600380ef086500a601480350026001c10a8885098241fc2918448805300d4003839d11dd005600a90bf005211ec24e872d1cda1cac3b6804902fe2c940bd40498052005485f8013006a05ec02482a3058206447cc82710ae241fc0854049a17e11ec24e872b002601244728f4f0292217a024c013000e1a2c4768f4f02920782014c015000e247c0588932802b0054078802902f601d4024801280eb041c03a872a820f0ae488288e480eb004c01a81c907fe001c3b680cb059e1dac0a481f8805305ec0788015005200d403a85ef0d5901d600981c905823e642b8907f210900a60788013002a0ffc014803506e207bc47284f700ea2162078c015006a0adc00386ef126100a61588007006a07243368d350ade3f4c81e87310d460bbc2ee4015802603c4866801500ba11dc24e872b0e5a1db47368029164a00d408382a3058206447cc82710ae2042c83f817e821721ec0b38882820f005486680f100ba11dc24e872d00521cac3b68b251cda042c083817e821703c402e88e502ce23b2083c0f100ba00a473680131e9e05243524029800e24cc0b38106802b4334009801502f6007416082f31f32178c2b88029009300d413f813a8053004c07a819705aa00d42ac82b7039200a42f5847503d212140f2401d806a004c271827f11d500568668013006a05ec23b849d0e6a1a44084801501be043c14f801d0092085479582690215043e00388dc8217001c4424109806a138c00940d78ae20212063c1c905aa17ac22481c905aa17ac7488197023a114c0f240858aca06bc0e4907f2079004e0098149018e02143e488b2818f2294042c0c7010a083c27c88e2810b083c04240c78292004a042c0130292005600388ee8027004c4298013002a13e442e40158026001c4344013810a004c23e803504fa005411180d7059622d422f82a90d66043c0858e6d06621bdc24f83b3115213845164015806a09f4042801308fa04c436680b30d6a39a439586f702aa189c3798fa116f2042422f820f214610043428363018e159c00a81ab119e126c46f40c7818e1b3401a827d1cd21cac37b81590a6223c20acc0c7120d04265578531021105563668e690e56001c2be4141800e24ca087c47d0281042e154862708fa04c4395872d0eda050c0aa8e6d0c9a192c0cd86350bce179429d85b109b902160098085021e22ca056c39d0069021601a8013073a1f1436686bb0eee083c00383b480270214056801302f5035e00388b6815b021485f90a301ae42fc85185cf0d9a041c35d877708fa0b1c3268571015a0ecc01a827d0ace042c2ce8677016d042e10788e4820f001c48f40d7884e05ea058c16702f502b6078805d1f420b2c553847d0d9a031c05890a31cd200d4213872b14d2083c24d80ac810b125c04280bda20a053a042c0f1000e125c01a80bd010a22ca05ed0cd01e2031c87e90a2810b19ac042814e8163031c05981b50e72137a03ac2cb0c4e11f4098845b084e0f3c3598b0509be3e6477b85e701620652009c223116a059c4564007802601d400682b30006041c27e800680eb004c03a8007092a062c4634075802600d403a8455118d01d60098223006a02f4107801302f217ec4ac82c700ea293a05ec0130cbe02f424082bb01ae11640f64013820e004c0bc80350cc6278c58580bd1602014c299810b02b200d413e816708be11dc112817d030e1b943748e6d0e46127c37b874107661cf427088f2830f083c0c6417d841e22b20acc5e3006a004c05e88db1106061c45a410b80262c2c29981790aea2292056c0f107da0ae424f83c114f5004e08580ad006a096c00940ad82f223ac083803502f203c41f684770d5a004c11282b70cbe2fa437f8b01015a127c0ac85710e5641a4489870d015e083c11b8a34821700d4009846f0901041e0bc8ee481e3000c01a4013835224bc0bc803500060fb423b845f02fa004c48383c1093e1cd434880df11b21f0c051c2151101004e0be81a9125e05e401a800307da059c154845f1236244c3a081070e5a1cd44328e6d0d22125400986370c6a037c2a285af11b22f4c088810b09ae03c417d8311014640ca0d4c7cd02fb05e4475417b84fa00d20bcc66905a6422c01a4085871a02120b7cd2719e2102468e41639a4e34942018d1c82b30e942b285a300f21852012c2070af6094424885310a4e103c012402b80561d342dc85e081e703cc54841139cda0c72087c7c50069035e15b85650cbe01e406b41099466) (ReplayFast.packedGroup 6 0x9461e387011c8e310c0e586c91889092608b911882130534024404da21236ac2804049821208f400385330099007600e80488483090406d8c75038a31f2120ce091c4e075c642423f85663e320bec17d047e26e47ca82e6847f05f410a82111f2a27c211ec075029d08ee055907a847307d44c9417d82fa08542c641cf839e07240524049802a3f140248b2882930b8c1078215133501d60a58074822b26cc2f489d880eb042408a821500e904560a48114846f0684085848b070642ea061c48b018508d62458ed68467042c00f42099e8e133c044405584120152118ce210396380a117c7bf1d65082610482f91ca9089602280bc844710f43ce8f55003d087e6a38d33080a350210eccd319ba1014657421b99b2101c656421783fe264a0eec1dd042e381c0e58e40842f076c0e28e1083bb38bc6fd81b11c4901662338058823f01440ee81db023d083624580791f11082620284031afd081e2a78df480a70a34140805281e30d24078407f80fe03c2102c3bb01e1080e1a380f084030bfc07841f9869603c20f7c42901e107b61a180f083c30d0407841db867e03c20ebc33d01e1072e19d80f0838b0ce4078400b8536002a000c289000104fe275813e802f02c400b41b781621d220dac4eb0a8101e6233848b0e160f44884851707ea3b0c007807883630d1407841af9ea20f442b941ab9d6e070a0d4cea10e8a18f20cdc04b21a5065e35583ed1f72017202ace391c5e35bc210840707da015402e4195832a072c49b4195816602d44cc419188fe03c20c7c5f114e20e6c20f8369036d06364fd821314f9061e10989de82d7084410a89ee82c30f4434c8456827b11ac0094133864203c208fc11f196e076466b411f83ae076c6cf40b78be602da089c2fd01e1044624587b8821f159c1e38f5a81df122c74680ee80470c5418d80231641042e21e8e5e820f122c10b40f181e2237c0a6811081ff397487d40f1842a21d429988f881df17240fb876481c30d9407040bd86320c2418b40798e6e13d439383e906d20c6200ac2d50029001e00386770211014e7c887be800f001c08982d32115001e1578efb000e0524009811f02660424180908b01de0a2c1468d050d6a1b5473680790216014c2f1816b01e101e608782a90b66118c2a28f6502c208bc13680758a66041a029d0510a66144201bc66f06a500d6463891b0b6624ba003c13d006a004c02682b7000e19c401b828d05d1001e09e8035009a01d413f8187000d01360178211020d00d609e805300f214cc02684f7006a084c8828533000d01368828533009a045203cc13d017a014e09e818d0026053c33882b101fe140c029839d0aca0e9429980791d56162429a8f7480a714cc029820b0069063609e8149022a0424109820f005e09fc077418b8a4e11241754187842a041a0bec17d13ad05fe26486fa82fb27342d989aa82f711840bcc67f009e44220b3c5210591056628e85270161027e04f802e82af41bc3db4155808a3d82005c2990015050e0258e6281e70f940798a8a823b10542668456805f226c08e802f111904760a6811c828301c40604001852e000411f413f86ba011418d400380061d4a09ec003125504ee001842e8267000c46b411f8006218a08ec0031131045600188e88227000c4964111800623da087c0031189042e00189188213000c4944107800621fa078c003122103be00188b081cf037c47883bb11fd037e1df83b711e5035e049906e81971c0455d40bb8cce362a05bc4490a4a0802058c62d0c5e092a056c86b013e21da051cdad0885026e26a80d301b63102042c597072901d6001899e804b198c01240579782092a029c003148501360018c9a809316ac2c0860e806b000c504401d8b060b740c787670c0607f4304852b0a4900560c7905e8027000c268400d841627ba003ca8d0007001c0248015003a004c00685a103920b6c09982b31cc2274c22482011ec615944848545000600d40bd84770e7a3ea424f85e90e5a044c46d4007802a0074009800d0b42072416d8133056639844e9844904023d8c2b28909000600d40bd8477052a001c387849f0e561db40654049802a0074009800d0b42072416d8133056639844e9844904023d8c2b289090a8a05ec23b80070f0a127c3968e6d00920c740a04049802a004c0068007052a23ba01ac2b305ae1f7c08883df0972401200ec015001a004c14a8ee4802b004c01a8015003a0abc18088c6803b005445d801d0b4e085402b8007002a232c0bd8035002607bc86f8fa90ae217a41f7401d802a00d4009827f118d005600a8035003a004c024817b085614c446f82150a6621d2024c2af06010076024801d002a05ec003892f126204f4395814302922192024c01511d605ec0d580298a6a028a00ec109005201d400e402982f6004c01a827f056e005400e801311d602dc23780490fae241c1e080d721bd00760098007006a09fc4984015802a00740bd8477002600d40e4802900a60b3c026845f093a1cac3b6876b164a052442b404d82920132029c02902f611dc003805308be1274395876d164a032c46c82150a6621c2029c8ed0136236a014c17b08ee001c46e893308be127439587351cd21a445de80df1d35007600e8015002600d40a4817b08ee00a4026845f093a1cac7a7849b10c9013643382cb01cd)))) (q (q (ReplayFast.packedGroup 6 0x3be07782310362076c6fb40ef9c7a38340e28e2a8193032470340d581aa01ee03d81ed01e237fa06acc9109fe03460eb8e30819b03347008c6f03da37ca066c0cd01e2075c70f40cd98f2072c64040c9990603c472040af8a820fac262808500323b0a042c4c706220bda040c081087a119c039814e8103196403bc0771c2a39141018c9080ef01dc70581f918ed01de0d880f1190d01ce3e7901280db07041224013887a046421d841d1d6e004c233843d023210ec20f813d095211a40368253095617fc220821921ae0a040448b73047501b600981190445019610c823d0a720ab486a405788a6015a02fc3c9009101361f490b48087010c692402b8056034c016c1290b2a101c2018d6a805700ac01684070812347a016cadf19dd00ae6908d2d080a33d2011c01b0046085429888808047042400d853111d5006e00d80d301b2008c1d4802b00ea39fc3788ca3025607aa00dc023003600ac024810900ea00b433a810b02561bc400f83ed043a033473f8693008734742028cf0805b008c37880230752006c0158049021201d401680431cfe1a4a021c0751cfe04ac0968075008614e427484e709da06741fc83e100a201cc4c340438a12142c0ff8421032a05bc1f6402d808a1d7c1818f9b033206540364023803600ac084804900ea13bc02687a9004600b40218c79039631bc27585390a16321420183ed09162e0473c90d28087356c277402d81aa03c40f68ccd1f06334a011c02b0036012402687a909de12dc33a81590046035407881ed199a334c3288f2d0085008e29380490cea00ac00d804d0f5213bc03a802d0b163cb463c81cb18de008c39d865b1cf20c62016c159009219d4015801b009a1ea427784b7021201d42ce805f18f2072c637823707da1014770802d189d017e28e80539b5a13ba026c4ef096e036c06c8c3b157a076c0d88c37186a3e0c3288f2d0cea010e11b859c8037006c03a8049021200ac03b8053078e164c2cc859b0086017c066804d00f20314823807b18f631c46318c8b191201941bc80c902d61efc748407b98ee072c63f404d8d62355c0ff8c4b188630fc0f9804c80bf010c06186b11aae07fc0ca8c3280870354068804301e2017c6ab8c9c808703548738ccf1aae010a02fc0d501e207b4665404383ae335200dc0751cfe042400d83a900bd006e0248109005601dc029859900923e541e381e70086023400d84a5095204b40f3803d056607a414981cd0816002c10485a507ba14740b8407780fe01dc1e38d5480bf03bc4c9405380a600ac02f807b00f301e4068808480f70ea402f8053009200ac0848075010207d40ca807b1dc60f441f680af10e6083c4364085a1ce01e40f680d5193d01ee093812d00f6096c03c408181e6017c02484670212020404283ed07ea049c00f40f3878e0122042c10907a20fb402483c70103017c0298049021201d40408085032a03be2c981fe810b01240848075010a02be10a80af0266238a057cd07035a343203cd0e70186033462281cb1885017e02f83d12205017e02481090056014c02f899308ce0fd41f98f0500ef16640f3405f8d62119c25b8519097a11e40ff801900ee122c1e8867f03ee017c7ed80791e0a191c2d1858505ee0dfc07781e70471014e057802b0092042403a83c7018a39e40fa8081010a08541088052818730d461b81cb1875014e1e381f510b200bc47788ed11c6238409881c90c4e1224531846506ca1af421c83cd00b223ac07c8053075d0216439884f110a21dc4388883054a11947d087ad0c6a0fb42d7867e81033e5403fc62900e70844017402b80ea00ac343802b00ea39e402483c700563cd403f8153009200ac0848f3500ea3c9403980c300fe0214037810b003e0fb423484af091a031403880af0b163d6c0c590d30b72188c2f180810bfa0814079893a810b159c087859d09d614fa03fc02b00ea0124792807301863cd400d80c5039201bc2c8818109a60a2c16e812f094e01fc1248421212e187c285808880ff04bc02481c702120fb4309808500fe03e408a90d3048103ce5bc888480ff0fb410a807f01e617d464281db18f9030e01f8f9a805701240848075005600fc88a808d0e020f1c03681950392159c7de8281018608540a48675031604b47bf905882932a0c05a895e8187213c05a887880db01a4035806d1a4a34246888cf3040a0522036c06d00d201ac0f58cf11a3a072c2028d1707da030c09f41eb83b608146778d071a1a05260d6824d135d01360a48113144208544cb402b84a2034c0688049021201d40ca804d0e0243bc0cc83c703d62774015832d0d62122c0ff8591164100ae1e38ad718f2072c637819b09d60e1411a853907da071c33a8405088a313c093802a809b065406980d10a32097412b8ad713ba2b6463c81cb18de012c0cd84eb06320e1411a83ed0266100c2028a83190a313c30e8127009909760ca851901a6034410a825715ae277456c8c79039631bc025819b09d60c641c2823507da04cc43c4257878e09ec05581c90a2a0a042c9859902ee41620cac195042a046a128c04904a2036c12b83c70e02391c12dc25b01e207b43648d1484b734640eb86c91a3d095e69280f103da345c68e804b1a9e3e0c3a1910284a301246248ac1157e094462381db03623114621804b1a9e0e1486982352205) (q (ReplayFast.packedGroup 6 0x1a64228810b07ae01342c8824b0816150a07bc0e5082a094c1228eff026e3b62059c09101ca049c0a984210a16026e07080a68123011c08c801902a5011e094803701c204540238101012204840ab850b0232419a048c0e50a1a0d3c0019067035d011e01b811509d604a42c880e100ea0f44072812d024e03e407b8f5102ae178c28b8d4f069e167c0018dad008e13bc04d8da90206024404c8393166502465bc80b31142024408d41039562040c1028b2c822b03940b68115024e03e40cf8f5082e328041098a82826f019409b8e8482df03947aa884882d705ac09585970de2054a0b6c3d1029d05ae072859701d601d483d86870441057608c8605020d032673c84ee800f03240038c8d040638420adc0ab012a3992027c0e507d10126024815b03b6013a0adcdd90396377a024cde11bca07146ed402f805e012200cc019009105660be804881e303c40244157a23201220a9c2330091043e087804880ab0154024401f803e012202cc0590091053e7718048829b08340244111822201220a5cea50091052628080488217042c02440bd817a012201bc037009104f60bd8048820f041c0244139838e0122098c15b009104a60d080488243172402441158cfe0122080d109009103fe7ad804881d72c8402440e99f2a0122072c48b0091038e233804881c3199c02440dd891e012206ac679009102ee2578048816b12b402440a989560122051c4a900910226253804881031294024407388d60122032c4690091013e0d88dd6808f14340514031834e06e43a3402f87b2007a00cc48b00060464294853501d2165c2c8801908423f34132841f0ffe0f5c292856c803316442cb8003023203a429a85290cde052c30282530496057c00c801f089a0f642a18bc10d120a4c146828503a204bc2db909701d500662cb859102be017c195834f0de2030425584a102ae13ba00ac5290b2e16440af81b6802719d4024400781760322001c049000e12b40014007800e0124001802f02321c2c88c867f0c1a3adc76180410032004c1be805b0469004e33f910902f2122c02d8030800f00bc0d1879f023201242458013016a04b412a84210c1a2c841128007006a395c71d81cb1c39004e0018119002a011c00980d4808f3adc06e8ec2802b000c0a5802f0f3e04640078813212e110437e84a900b6031410c90d301aa3adc132804105061d54323808902da02a421a4007884a3b9a001c11900060424024848b020e08cc2578f5508d20202001c0070005004e0aa90d2800f046400384210b2e1644306802f03460f447c4843b088e0fcc1fb804f09d606d412580570aa2057c05240038232001c21080730b2e164402d802f034603840018167002a01240a5848b003e12ac22680c50a860a1400980e502aa011c03c40038f3e046400384210c1a00bc29c84eb03ba038c0a6867100ca000a071c1190842183429c804902fa193c03f40e1823201cc09740d183f2076c0d88c6c813b19bc02440738232001c01781a300e6021c0418049003e0f6401380858b22165c0af816680e7012408c8007005e1e7c88c80b5029a04fc0be81dc800f046412a81191d6e001c13240318d020c6404283ea800f104c039860d1d8636b420b8eb7006213bc0a7800721dd00c6255879f0b2201cc02d802f0b2e07fc018809d001e434c0a6852b1326193c0be80c913ba02ee0fc81b118e5027600790d3095600bc0d1879f023214e45c2812f013a425a018c11907ee19fc0da84eb008236a40c7402f823200bc02480bb0e1600c4302866f083102ee01780490cde1e7c08c90ad0176256c06840bb8092046409780bb01a3094c210402f80921e7c08c848b01a2038423381a11ea23e24302860d1d6e3b0c00c812f01f20a0c01785d9098e010402d8647078e0bda070c0d10f3e046409780e10176166411940bb9d6e1b242868265212e181405d825281c3122c0708eb70d92099484b8ea304a503862748421083a1814129843d03510346245879f0232088c25782550842446430280d10db616640d440d182320954210911904a502ee15a802e816b04b47d18245050206ec86b40318916046407c8f8904aa204a009c14b0c1a18142ff8219023200c4802828f052214d400980b501f2083205ac02f213603fc04e825321c102760ba816d049604b42568597094202ac34d40318a6a1b3c10c8fe30326009c09b860500b609640e98166805f19bc017400d801a00960fa8048801b042402f83b3001a0fb42418025016a04cc018809d06ca0eb438886bd1b36229204ec031021201241e388e08063042400683ed00be009409980b50906012424683c70cce0ecc5ec86b90d6e1a3c3468191075a15c421b83650ca61b742f184110202083c50c402582120484471400d82120094006872111c5003600680250f9900be23584f0801b042401788a5021201241e3803114fe3e5400640318212012424686670766038401885710c0e0dbc14088ed08d60342017c0b5090e012405d81090272031424683c70cce04c402f83b30c4a22944708d9b06ca119410580e10d6a1ae4342802f0ae21c2434783cd06de0eb407181151a5602740e5837a822b12343338281051a1efc0ae85550b1e1b4432940d184ee093a00bc2b321fe07a4149851d1f9e005a03dc07b1c2a0344648400d830e0032078c4690ec1) (ReplayFast.packedGroup 6 0x112400d850f03fd00de2758127008600b4309850b0a72183c2d58b290131008e098807509d6000404990151e4a01bc016861300e2010414180c70189006605980ec8017000c00f80070096434c03a800d0b22016c00c80a10ce6002c0628141039e1a5483e828f011236a41e981008017000c005402183fe06040e7850f03ca06f429c40198006001c006859100b6035400f81050096434c27590ef202a0294010815f0032092c1e9808901f500662878521042d003600180868017277406d80d303b63112002c0030016001404785332229002e3808007007e14cc04640078286007a002c0130006043c05a80868007440c000c01900020194079807502d6008c00380e5000a03ac06a8047033604c43b085f10192000c072831b021a0bd420f40018032001c00086590032016c07080070046000c07280e304f602540ab812105ea1f5408e4001804600dc0058edb0001002e07183d1000e00646aa802300060394005800d029204f409384c5083a3d440318ec301361c0414381e2801b03941e880e3001604a46aa83f109ea0164394801103c60a1c144840d009e058408e814c800300dc084812900ea02ac2c9804d00be0004012800d1285000600c8023000602bc1e88019000e0fc402c800f002203945c0822d00022c441f4405f800e00641f8802300060394033805f015e2e04588804e815f142c833405f800e008c05c86170d9501361e88007003206d40a4403780321964003c005000e00642cd807b000e03cc76487011aae166c21a400780be008c00c8037000a042402685db006a001a02fc16d01f2038c1e883f30046006400180e5035e067c2d1850b01721842011c019000614cc01140198a6a008c02f80050a3e05ac0848531008e00640ae8529015e10fc00d8075018a088205ac13f008a04ac299808d00d600240968013021618740a440b387a6168c0a440af81ca02ea053c761028213ba04ec243048a0acc59f407380e6027436d40958e0e039404a80bd0022003c761822d098a0c541f4813c809f13d41d583190022003c383822d009d026e28b8f71012a3b0c00780bc812b02bc340409180ba01cc0cb408f8026021e0438e4519220784718408b826a0f546d44087810e07e40f68e28810f31fc0ed8c8680ef038c0328f0080db337466781c519a9014e66981cb199901461038051080610146b34051828e358201dc0ef06e60dd41bb8051199500be4e28a7904de09c45338aa114b20994141861d1f45009e032801f0262018401c803f152a00ec2c88597004e065c017805300ea408c0ff806d1c3e034c68f403b803e018401f8a95007204c403280bb01fe0374072858b204600ec01781ff00a638c4036c1b101323472030c06507320e5c2cb84470175014e0e2813300ca007c095812d009200b410f850b02fe183c3a585390b520fcc0ee806d07ce08ac52d402f803e00e401d802f00a6165c1cc80750256408c0288e0101a63462029c12b1c2a01460ed84051ac500e600981390a66043c2239115029500be01c802e80771aac07f856300b900e600f8dff0b2e048c096814e805f37cc032801f005e02ec22380dd0296408c0698d14805f009c6f98df50d5607bc1028aaa804f001400fc0cd01a2033400f8c71038a31ea00fc0cd03c2080c6fa401b8496112401d40158f6235b2004c2650045001600280090006006a004c357025600bc0048689003e1144226843d08420394285835f002a02ea004c12b003e0f5c226843d0842001403a810901ca000c1aa850b001202ec0758593019639fc0ff80270a4e015c4c94027803e10f40728421001202ec28580a70a7200340ce89348013108428580e50c3e026a002c0050116000c0418087025603940888139026203cc01c80090636131476180a6801305ac002808b02560394091816f083900162998005016a022c0018083010e04ac072852b0a4216642c98ec3005e029c013815f048d0016096808b010e02f40b680050012241a01cc0e501c60f440948109025a21240238b1700c1002604580e5002602ec09581de800b022c1b88185010e06940b580df038206fc004815100720804089805103aa00cc0f3880d20ea41bc06b809502b61afc362808f03f603f476380531a1e34dc09580051ab9014e0298d251b9a351c11381f11425014e1ff813a80a3022c0b581a5010e0dc40c280df038200e4089800907fe02ac1ba8051101a1b14763813a80730dc46ec8039199a079c04f40399c0600240ec815120ea41bc06b815b011e345c07e8d3d0072059409586bf000a358a026c04d0a1a011c029818921a5014e048804d0a1a01dc29c800302d6014c3d290a90392360a029c091009a143403b85390b3e05ac07281ab02e6014c05580a5024604da029c04d0a1a014c048c6f1009901de03b812d205d01de026800300ee0bd4001852b0d6213a427690e11da640bc2958127020e164432781fd132501de27580e100ed0136059902f0166011c0b580e5006e013407080bb021610fc20d82530da2102c3d0404d806e02cc04886cf008e05ac072804d0206142c0b482530c22029c29c83d70256045c7f38bb901ee009c066813701be0632081c03701660244023816b01ca106c34c810b07ae16442eb840b0a8604060b38022809b00dc367816b01ca147c05380b10256045c1b080f70836))) (q (q (ReplayFast.packedGroup 5 0x166c061812b025a020c0df8991003a3b14735861308ae006c145828107a6169404e8ea1006a0152005c22f03fe3b6c0df80c2801302ac3808f25004207240c08aca800f000400191030b3601f403d400595c602ac0e4817703020e52001c003000e02d400280011d3a002c02480390a4e1474299812d025601d408483ed001a02b400485331cfe3a7401e886f028a089c073821e801b000c03a80070a6639fc0018007016a000474e80490a4e147409680050366051401e8b3f00130acc7bf824b08a61eba003c00300260032001c109000600140038009002a39746aa8075037a006400f80f114e203ac2c8802315de3a4434d4023830613bc73e855e802b006400a8007000a070c011811f03ce027c03a89fb00ca029a011c019003f165c0434019802a002400083ed066604fc098812b025a006406c802c802b00240038005003e07042118014803f007c0118cd303da30e2011c1f903b630da00fccdd19aa078461d40158012001c00083ed000a070c199813f026204ac096821d003200541398cd4802b076c10d4009800e00040029103003e0704004800b80da014c0ed81b11995002600f800500c200041f680d91db6079c2cb812b0bf9001e00091030012007c096800b0a1e001a005c009003e04ac00280610092002c00083ed0046099402881b1038a037c00a8a6a8047002c002800900c2081400f812d0256012400083ed0a1614e4273803b005d00260058009004635541998f810a1e00c2004c027008a02340358069060e0022013c075000a3e0c7c0850b0a1e021c2cb80f109de39f4004402381be2722005c00b1f06002c03a800107da00140118f810a16143c284802d0256021c2cb80f11cfa058c0ff8098804701d40008e631f02004400781550a16143c284854d01ea02fc04c8162801700041f69103003e04ac096802d0a16001e29c84e900e640bc1fc803503b90016003803f0006002c8698027000e00fc005800300021c0404680d70382051408480ab01d20174837809720ea0c9c7948005025604b4011802b040a17f2015c03f21a601242958521038203a454a80370b161e9401981fb005500de01f90d3009203a454a81ff00ae08fc015c5db03ba1634114871c804714ac29080e900ba165c054859101122f040db802a8017001c01f800b0e0241bc199808d025a053c08583d30109002e0038005000204c4005812d0031002e003812b02120004001800700ea408c01583ec800f002c0008003003e01dc0828197000e04c402590d300ea13ac1c28005004600dc097801902c6026402084cf0c5a14e417780430b22021a021c59d019e022404581248083) (ReplayFast.packedGroup 3 0x440c2cd80f3000a14cc00380cb00f5001e03a8003000a001c06285330002440c2cc800900f21efc0f3812d007a005c1598f7e801304244c940078a4e147429980750006000488185930b36001c0ff807b02563d2c16a80b6800f39fc03d400580ea042400185930b3203cc47587cd001200140038e79096e01fc0bb83e2800f000c07980010b32164c881800700ea042447587cd0012001401281ff045e143c76d8539018613b4274817f025604b402a83f9048a0562004c52b00ea000c2c9859901e600240058edb03ce1efc0de8e908017000c07980010b32164c881800700ea14ac004800b004a148405880a30102)) (q (ReplayFast.packedGroup 1 0xc00085990122000c07980051cc6004403a800f018235542cc8e4703ce0ccc0009103021201fc2998edb000e04cc0b8400789f6327a002c0010006) (ReplayFast.packedGroup 0 0x42988003021223aa001c0290003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25233 : (runProg 6 (evenMask 217) (s25233,get4 s25233 0) p25233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h60 h64 h76 h78 h80 h92 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s25233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4340 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1198 u88 88),(R (R Z5485 u60 60) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2192,Z6616,Z2192,Z2192⟩,⟨Z3037,(R Z7741 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R Z165 u12 12),(R (R (R Z5085 u14 14) u60 60) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1484 93),(R Z5725 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R Z6856 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3319⟩,⟨⟨Z531,(R (R Z5158 u14 14) u78 78),Z531,Z531⟩,⟨Z1733,Z6066,Z1733,Z1733⟩,⟨(R u49 Z2588 49),(R Z7088 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3647⟩,⟨⟨Z933,Z5317,Z933,Z933⟩,⟨Z1954,Z6372,Z1954,Z1954⟩,⟨(R u120 Z2820 120),(R Z7490 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R (R Z4127 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4504 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1293 93),Z5533,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2239 u108 108),Z6680,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u116 Z3089 116),Z7771,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z283,(R (R Z5102 u14 14) u78 78),Z283,Z283⟩,⟨Z1500,(R (R Z5793 u60 60) u103 103),Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u64 64),Z6893,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3395⟩,⟨⟨Z557,(R (R Z5178 u14 14) u78 78),Z557,Z557⟩,⟨Z1770,(R Z6126 u92 92),Z1770,Z1770⟩,⟨(R u120 (R u116 Z2661 116) 120),Z7143,(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩,Z3733⟩,⟨⟨Z986,(R Z5337 u60 60),Z986,Z986⟩,⟨Z1983,Z6420,Z1983,Z1983⟩,⟨(R u49 Z2895 49),Z7537,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4623 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1355 u92 92),Z5576,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6737 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,(R Z7800 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z5119 u14 14) u78 78) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1557 29),Z5960,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),Z6963,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3489⟩,⟨⟨(R u80 Z755 80),Z5208,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1825,Z6184,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z7257,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3813⟩,⟨⟨(R u116 Z1031 116),Z5376,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u8 Z2045 8),(R (R Z6506 u92 92) u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2982,Z7589,Z2982,Z2982⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5067 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1408 u92 92),(R Z5664 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2334 45),Z6810,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3294,(R Z7848 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5139 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z7015 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3613⟩,⟨⟨Z883,Z5267,Z883,Z883⟩,⟨(R Z1866 u108 108),(R Z6252 u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2773 120),Z7353,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3868⟩,⟨⟨Z1140,Z5425,Z1140,Z1140⟩,⟨Z2150,Z6560,Z2150,Z2150⟩,⟨Z2998,(R (R Z7698 u92 92) u108 108),Z2998,Z2998⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4370,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1203 24),(R Z5500 u60 60),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2209,(R Z6628 u64 64),Z2209,Z2209⟩,⟨Z3043,Z7746,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z5089 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1488 93),(R Z5740 u60 60),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),(R Z6864 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3328⟩,⟨⟨(R u76 Z539 76),(R (R Z5163 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1737,Z6084,Z1737,Z1737⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7100 u108 108),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3672⟩,⟨⟨Z957,Z5321,Z957,Z957⟩,⟨Z1963,Z6386,Z1963,Z1963⟩,⟨(R Z2839 u103 103),(R Z7500 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4559 u103 103),Z35,Z35⟩,⟨Z1322,(R Z5539 u60 60),Z1322,Z1322⟩,⟨Z2244,Z6692,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7775 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z5106 u14 14) u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1507 29),(R Z5814 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2476 80),Z6912,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3424⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5184 u14 14) u60 60) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1799,Z6134,Z1799,Z1799⟩,⟨(R u120 (R u116 Z2666 116) 120),(R Z7151 u64 64),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩,Z3756⟩,⟨⟨Z991,Z5345,Z991,Z991⟩,⟨Z1996,Z6432,Z1996,Z1996⟩,⟨(R u113 Z2933 113),Z7542,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4165 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4650,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1359 u92 92),Z5591,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6741 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),(R Z7814 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5125 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1568 29),Z5980,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5221,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1833,Z6204,Z1833,Z1833⟩,⟨Z2743,Z7269,Z2743,Z2743⟩,Z3820⟩,⟨⟨(R u93 Z1070 93),(R Z5387 u60 60),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u120 Z2073 120),(R Z6524 u92 92),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2986,(R Z7598 u108 108),Z2986,Z2986⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5072 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1412,Z5673,Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R (R Z6832 u92 92) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u120 Z3299 120)⟩,⟨⟨Z455,(R (R Z5143 u14 14) u78 78),Z455,Z455⟩,⟨(R (R Z1654 u88 88) u92 92),Z6024,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7029,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3618⟩,⟨⟨Z906,(R (R Z5289 u60 60) u103 103),Z906,Z906⟩,⟨(R u109 Z1905 109),(R Z6268 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R Z7361 u64 64),Z2777,Z2777⟩,Z3878⟩,⟨⟨(R Z1145 u88 88),Z5442,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2170,Z6570,Z2170,Z2170⟩,⟨Z3018,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3018,Z3018⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4404,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5513 u103 103),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2215,(R Z6644 u108 108),Z2215,Z2215⟩,⟨Z3047,(R Z7751 u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5093 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1492 93),(R Z5751 u60 60),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),(R (R Z6868 u64 64) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3339⟩,⟨⟨(R u76 Z544 76),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1755,(R Z6098 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2612 113),(R (R Z7121 u92 92) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3688⟩,⟨⟨Z969,Z5328,Z969,Z969⟩,⟨Z1968,(R Z6398 u64 64),Z1968,Z1968⟩,⟨(R u120 (R u116 Z2871 116) 120),(R (R Z7521 u64 64) u92 92),(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩,(R (R Z4139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,Z5545,Z1341,Z1341⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6712 u64 64),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3158,(R (R Z7781 u64 64) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z5110 u14 14) u78 78),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1530 93),(R (R Z5836 u60 60) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R Z6925 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3430⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5191 u14 14) u60 60) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1814 u103 103),Z6150,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u116 Z2671 116) 120),Z7165,(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩,Z3762⟩,⟨⟨Z997,Z5357,Z997,Z997⟩,⟨Z2002,Z6444,Z2002,Z2002⟩,⟨Z2964,(R Z7547 u108 108),Z2964,Z2964⟩,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5058 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1370,(R Z5605 u60 60),Z1370,Z1370⟩,⟨(R u109 Z2324 109),(R Z6772 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,(R (R Z7826 u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z5129 u14 14) u78 78),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1582 93),Z5992,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R Z7000 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1848,Z6220,Z1848,Z1848⟩,⟨(R u120 Z2762 120),(R Z7291 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3825⟩,⟨⟨(R u93 Z1083 93),(R Z5405 u60 60),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),Z6536,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,(R Z7614 u108 108),Z2990,Z2990⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5076 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1424,(R Z5699 u60 60),Z1424,Z1424⟩,⟨(R u109 Z2363 109),(R Z6841 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u76 Z489 76),(R (R Z5148 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6034,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z7060,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩,⟨⟨Z922,Z5296,Z922,Z922⟩,⟨Z1924,(R Z6292 u64 64),Z1924,Z1924⟩,⟨Z2787,(R Z7369 u64 64),Z2787,Z2787⟩,Z3882⟩,⟨⟨(R u24 Z1154 24),(R Z5461 u60 60),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2182,Z6584,Z2182,Z2182⟩,⟨Z3028,(R (R Z7731 u64 64) u92 92),Z3028,Z3028⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4458 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1281 93),Z5523,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,(R (R Z6652 u64 64) u108 108),Z2235,Z2235⟩,⟨Z3051,(R Z7762 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5097 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1496 93),(R (R Z5765 u60 60) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),(R Z6882 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3355⟩,⟨⟨(R u76 Z548 76),(R (R Z5173 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1761,Z6108,Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R Z7130 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3722⟩,⟨⟨Z981,(R Z5332 u103 103),Z981,Z981⟩,⟨Z1973,Z6410,Z1973,Z1973⟩,⟨(R u120 (R u116 Z2878 116) 120),(R Z7530 u64 64),(R u120 (R u116 Z2878 116) 120),(R u120 (R u116 Z2878 116) 120)⟩,(R (R Z4147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4587,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1351,(R (R Z5563 u60 60) u103 103),Z1351,Z1351⟩,⟨(R u45 Z2312 45),Z6723,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,Z7794,Z3183,Z3183⟩⟩,⟨⟨Z320,(R (R Z5115 u14 14) u78 78),Z320,Z320⟩,⟨Z1553,(R Z5866 u60 60),Z1553,Z1553⟩,⟨(R u49 Z2495 49),Z6951,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3464⟩,⟨⟨Z724,Z5197,Z724,Z724⟩,⟨Z1819,(R Z6168 u64 64),Z1819,Z1819⟩,⟨(R u116 Z2678 116),(R (R Z7247 u64 64) u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3767⟩,⟨⟨(R u24 Z1006 24),(R Z5370 u60 60),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2035,(R Z6498 u92 92),Z2035,Z2035⟩,⟨Z2975,(R Z7580 u92 92),Z2975,Z2975⟩,(R (R (R Z4180 u14 14) u60 60) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5062 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1401,(R Z5617 u103 103),Z1401,Z1401⟩,⟨Z2329,Z6798,Z2329,Z2329⟩,⟨Z3261,(R (R Z7832 u64 64) u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R (R Z5135 u14 14) u60 60) u78 78),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1592 93),Z6000,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z7007,Z2522,Z2522⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5236,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1856 116),Z6240,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2769,Z7315,Z2769,Z2769⟩,Z3856⟩,⟨⟨(R u24 Z1108 24),(R Z5416 u60 60),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2122 109),Z6550,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2994,(R Z7689 u92 92),Z2994,Z2994⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5080 u14 14) u78 78) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1472 29),(R Z5717 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2384 45),Z6848,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5154 u14 14) u60 60) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6050,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7084 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩,⟨⟨Z927,Z5313,Z927,Z927⟩,⟨Z1943,Z6362,Z1943,Z1943⟩,⟨(R Z2810 u56 56),(R Z7380 u108 108),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3886⟩,⟨⟨Z1193,Z5474,Z1193,Z1193⟩,⟨(R Z2186 u108 108),(R Z6600 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3032,Z7737,Z3032,Z3032⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4350,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1199 u88 88),(R Z5491 u60 60),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,Z6620,Z2197,Z2197⟩,⟨Z3038,Z7743,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z5086 u14 14) u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1485 93),(R (R Z5729 u60 60) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6860,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3320⟩,⟨⟨(R Z533 u12 12),(R (R Z5159 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1734,Z6070,Z1734,Z1734⟩,⟨(R u49 Z2589 49),Z7091,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3649⟩,⟨⟨Z934,Z5318,Z934,Z934⟩,⟨Z1956,(R Z6376 u108 108),Z1956,Z1956⟩,⟨(R u120 Z2822 120),Z7493,(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4516,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1304,(R Z5534 u103 103),Z1304,Z1304⟩,⟨(R Z2240 u108 108),Z6682,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7772,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z292,(R (R Z5103 u14 14) u78 78),Z292,Z292⟩,⟨(R u29 Z1501 29),(R Z5795 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6894 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3413⟩,⟨⟨Z558,(R (R (R Z5180 u14 14) u60 60) u78 78),Z558,Z558⟩,⟨Z1787,(R Z6128 u92 92),Z1787,Z1787⟩,⟨(R u116 Z2662 116),(R Z7144 u64 64),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3735⟩,⟨⟨Z988,Z5339,Z988,Z988⟩,⟨Z1984,(R Z6422 u108 108),Z1984,Z1984⟩,⟨(R u113 Z2921 113),(R Z7538 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4161 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4639 u60 60) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1356 u92 92),(R Z5578 u60 60),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),Z6738,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,(R Z7801 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5121 u14 14) u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1565 29),Z5966,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z6966,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3491⟩,⟨⟨(R u80 Z757 80),Z5211,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1827,(R Z6190 u92 92),Z1827,Z1827⟩,⟨Z2731,(R Z7258 u108 108),Z2731,Z2731⟩,Z3814⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5380,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u8 Z2048 8),(R (R Z6508 u92 92) u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2983,(R Z7590 u108 108),Z2983,Z2983⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5068 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1409 u92 92),Z5666,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2335 45),(R Z6811 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6014,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7017 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3614⟩,⟨⟨Z894,(R Z5269 u103 103),Z894,Z894⟩,⟨Z1871,Z6256,Z1871,Z1871⟩,⟨(R u120 Z2774 120),Z7354,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3873⟩,⟨⟨(R Z1142 u88 88),Z5426,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,Z6564,Z2151,Z2151⟩,⟨Z2999,(R (R Z7704 u64 64) u92 92),Z2999,Z2999⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5507 u60 60),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2210,(R Z6634 u108 108),Z2210,Z2210⟩,⟨Z3044,(R Z7747 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z5090 u14 14) u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1489 93),Z5742,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R Z6865 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3331⟩,⟨⟨(R u76 Z541 76),(R (R Z5164 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1749,Z6086,Z1749,Z1749⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7106 u64 64),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3675⟩,⟨⟨Z959,(R Z5324 u60 60),Z959,Z959⟩,⟨Z1965,Z6388,Z1965,Z1965⟩,⟨(R u120 (R u116 Z2867 116) 120),(R Z7514 u92 92),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩,(R (R Z4135 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4560 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1323,Z5540,Z1323,Z1323⟩,⟨Z2247,Z6696,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7777 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z5107 u14 14) u78 78) u103 103),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1509 29),(R (R Z5820 u60 60) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2477 80),Z6918,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3425⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5185 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1800,Z6136,Z1800,Z1800⟩,⟨(R u120 (R u116 Z2667 116) 120),(R Z7154 u108 108),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩,Z3758⟩,⟨⟨Z992,(R Z5349 u60 60),Z992,Z992⟩,⟨Z1998,Z6434,Z1998,Z1998⟩,⟨(R u113 Z2934 113),Z7543,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4167 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,Z5592,Z1360,Z1360⟩,⟨(R u109 Z2321 109),Z6744,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),(R Z7816 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z5126 u14 14) u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1569 29),(R Z5986 u92 92),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z6992,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5223,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1836,(R Z6208 u108 108),Z1836,Z1836⟩,⟨Z2752,(R Z7271 u64 64),Z2752,Z2752⟩,Z3821⟩,⟨⟨(R u93 Z1076 93),(R (R Z5394 u60 60) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6528 u92 92),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2987,(R Z7604 u64 64),Z2987,Z2987⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5073 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1414,(R Z5677 u60 60),Z1414,Z1414⟩,⟨(R u109 Z2358 109),(R (R Z6838 u64 64) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u120 Z3301 120)⟩,⟨⟨Z459,(R (R (R Z5145 u14 14) u60 60) u78 78),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6026 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7039,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3619⟩,⟨⟨Z907,(R Z5290 u103 103),Z907,Z907⟩,⟨(R u109 Z1906 109),Z6274,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z7362,Z2778,Z2778⟩,Z3879⟩,⟨⟨Z1146,Z5447,Z1146,Z1146⟩,⟨Z2171,Z6572,Z2171,Z2171⟩,⟨(R Z3021 u60 60),(R Z7725 u92 92),(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4416,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5514,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2229,(R Z6648 u108 108),Z2229,Z2229⟩,⟨Z3048,(R Z7752 u108 108),Z3048,Z3048⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1493 93),(R Z5753 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6876,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3341⟩,⟨⟨(R u76 Z545 76),(R (R (R (R Z5169 u14 14) u60 60) u78 78) u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1756,(R Z6100 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2613 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩,⟨⟨Z970,Z5329,Z970,Z970⟩,⟨Z1969,(R Z6400 u64 64),Z1969,Z1969⟩,⟨(R u120 (R u116 Z2872 116) 120),Z7522,(R u120 (R u116 Z2872 116) 120),(R u120 (R u116 Z2872 116) 120)⟩,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4578 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1342,Z5549,Z1342,Z1342⟩,⟨(R u45 Z2297 45),Z6713,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3180 u64 64),Z7789,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u8 Z308 8),(R (R (R Z5112 u14 14) u60 60) u78 78),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1531 93),(R Z5840 u60 60),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6927,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5192 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1815,Z6154,Z1815,Z1815⟩,⟨(R u120 (R u116 Z2672 116) 120),Z7180,(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩,Z3763⟩,⟨⟨(R u24 Z1000 24),(R Z5360 u60 60),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2030,(R Z6448 u64 64),Z2030,Z2030⟩,⟨Z2965,(R Z7550 u108 108),Z2965,Z2965⟩,(R (R (R Z4177 u14 14) u60 60) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5059 u14 14) u78 78),Z88,Z88⟩,⟨Z1376,(R Z5609 u103 103),Z1376,Z1376⟩,⟨(R u109 Z2325 109),(R Z6778 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R (R Z7829 u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z5131 u14 14) u78 78),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1583 93),Z5994,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),Z7001,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5229,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u116 Z1850 116),Z6224,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 Z2763 120),Z7311,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3830⟩,⟨⟨(R u93 Z1088 93),(R Z5409 u60 60),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2115 109),Z6538,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,(R (R Z7617 u64 64) u108 108),Z2991,Z2991⟩,(R Z4243 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5077 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1434 u12 12),(R Z5706 u60 60),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R Z2381 u78 78),Z6845,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3306⟩,⟨⟨Z495,(R (R (R Z5149 u14 14) u78 78) u103 103),Z495,Z495⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6038,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7061 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩,⟨⟨Z923,Z5302,Z923,Z923⟩,⟨Z1936,Z6350,Z1936,Z1936⟩,⟨Z2805,(R Z7370 u108 108),Z2805,Z2805⟩,Z3883⟩,⟨⟨(R u24 Z1155 24),Z5466,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2183 u108 108),Z6588,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3029,Z7733,Z3029,Z3029⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4474,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1286 93),(R Z5524 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2236 u108 108),Z6674,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3079,(R Z7765 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z244,(R (R (R Z5099 u14 14) u60 60) u78 78),Z244,Z244⟩,⟨(R u93 Z1497 93),(R Z5766 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2457 u16 16),Z6887,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3357⟩,⟨⟨Z551,(R (R (R Z5175 u14 14) u60 60) u78 78),Z551,Z551⟩,⟨Z1762,Z6114,Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R Z7136 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3726⟩,⟨⟨Z983,Z5333,Z983,Z983⟩,⟨Z1974,Z6412,Z1974,Z1974⟩,⟨(R u120 (R u116 Z2883 116) 120),Z7531,(R u120 (R u116 Z2883 116) 120),(R u120 (R u116 Z2883 116) 120)⟩,(R (R Z4151 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4588,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1352,(R Z5565 u103 103),Z1352,Z1352⟩,⟨(R u109 Z2313 109),(R Z6724 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,(R Z7795 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z340,(R (R Z5116 u14 14) u78 78),Z340,Z340⟩,⟨(R u29 Z1554 29),Z5954,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R Z6952 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3465⟩,⟨⟨(R Z746 u16 16),(R Z5200 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1820,Z6172,Z1820,Z1820⟩,⟨(R u49 Z2682 49),Z7248,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3769⟩,⟨⟨Z1018,Z5373,Z1018,Z1018⟩,⟨(R u8 Z2037 8),(R Z6500 u92 92),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2976,(R (R Z7581 u92 92) u108 108),Z2976,Z2976⟩,(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5063 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1404,(R Z5625 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2330 45),(R Z6799 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z7844,Z3263,Z3263⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z5136 u14 14) u78 78),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1593 93),(R Z6002 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R Z7008 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3582⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5244 u60 60),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1857,Z6242,Z1857,Z1857⟩,⟨Z2770,Z7318,Z2770,Z2770⟩,Z3857⟩,⟨⟨(R u24 Z1111 24),Z5418,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2128 109),Z6552,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2995,(R (R Z7690 u92 92) u108 108),Z2995,Z2995⟩,Z4267⟩⟩,⟨⟨⟨Z139,(R (R Z5081 u14 14) u78 78),Z139,Z139⟩,⟨(R u29 Z1475 29),Z5718,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),(R Z6849 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3313⟩,⟨⟨Z505,(R (R Z5155 u14 14) u78 78),Z505,Z505⟩,⟨Z1712,(R Z6058 u92 92),Z1712,Z1712⟩,⟨Z2575,Z7085,Z2575,Z2575⟩,Z3642⟩,⟨⟨Z929,Z5314,Z929,Z929⟩,⟨Z1946,Z6364,Z1946,Z1946⟩,⟨(R u120 Z2815 120),(R (R Z7382 u64 64) u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R Z1195 u88 88),(R Z5478 u60 60),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2187,(R Z6604 u108 108),Z2187,Z2187⟩,⟨Z3033,Z7738,Z3033,Z3033⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4358 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1200,Z5493,Z1200,Z1200⟩,⟨Z2198,Z6624,Z2198,Z2198⟩,⟨Z3041,Z7744,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z5087 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1486 93),(R Z5730 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2396 45),Z6861,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3323⟩,⟨⟨(R Z534 u12 12),(R (R Z5160 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1735,(R Z6074 u108 108),Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z7093,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3651⟩,⟨⟨Z936,(R Z5319 u103 103),Z936,Z936⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,⟨Z2828,(R Z7494 u108 108),Z2828,Z2828⟩,(R (R Z4131 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4542 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1307,Z5535,Z1307,Z1307⟩,⟨Z2241,Z6684,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7773,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5104 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1504 29),(R Z5799 u60 60),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2470 80),(R Z6900 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3417⟩,⟨⟨Z564,(R (R Z5181 u14 14) u78 78),Z564,Z564⟩,⟨Z1788,Z6130,Z1788,Z1788⟩,⟨(R u116 Z2663 116),(R Z7145 u108 108),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3738⟩,⟨⟨Z989,Z5341,Z989,Z989⟩,⟨Z1987,(R Z6424 u108 108),Z1987,Z1987⟩,⟨(R u113 Z2927 113),(R Z7539 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4640 u60 60) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1357 u92 92),Z5579,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),Z6739,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,(R (R Z7802 u64 64) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5122 u14 14) u78 78),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1566 29),Z5976,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R Z6984 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3493⟩,⟨⟨(R u80 Z759 80),(R Z5214 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1829,(R Z6192 u92 92),Z1829,Z1829⟩,⟨Z2734,(R Z7264 u64 64),Z2734,Z2734⟩,Z3816⟩,⟨⟨Z1042,(R Z5382 u103 103),Z1042,Z1042⟩,⟨(R u120 Z2068 120),(R Z6514 u92 92),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2984,(R Z7596 u64 64),Z2984,Z2984⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5070 u14 14) u60 60) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1410 u92 92),Z5671,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2337 45),(R Z6817 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3297⟩,⟨⟨(R u65 Z441 65),(R (R Z5141 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u80 Z1642 80),Z6016,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2532 49),(R Z7020 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3615⟩,⟨⟨Z904,Z5276,Z904,Z904⟩,⟨(R u45 Z1873 45),Z6257,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2775 120),(R Z7355 u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3874⟩,⟨⟨(R Z1143 u88 88),Z5433,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,(R Z6566 u64 64),Z2152,Z2152⟩,⟨Z3011,(R (R Z7705 u92 92) u108 108),Z3011,Z3011⟩,(R Z4284 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4388,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5510,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2211,(R Z6636 u108 108),Z2211,Z2211⟩,⟨Z3045,(R Z7749 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z5091 u14 14) u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1490 93),(R Z5744 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),(R Z6866 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3333⟩,⟨⟨(R u76 Z542 76),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1751,Z6092,Z1751,Z1751⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7119 u92 92),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3680⟩,⟨⟨Z960,Z5325,Z960,Z960⟩,⟨Z1966,Z6392,Z1966,Z1966⟩,⟨(R u120 Z2868 120),(R (R Z7515 u92 92) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4563,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,(R Z5543 u103 103),Z1327,Z1327⟩,⟨Z2253,(R Z6700 u64 64),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7778 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5108 u14 14) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1527 93),(R Z5827 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2481 80),Z6923,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5186 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1812 u103 103),Z6138,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 Z2668 116),(R Z7156 u108 108),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3759⟩,⟨⟨(R u24 Z994 24),Z5353,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1999,Z6436,Z1999,Z1999⟩,⟨Z2942,Z7544,Z2942,Z2942⟩,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4698 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1368,Z5599,Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R Z6747 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),(R Z7817 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5127 u14 14) u78 78),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1580 93),(R Z5988 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6993,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5224,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1845,Z6214,Z1845,Z1845⟩,⟨Z2754,(R (R Z7277 u64 64) u108 108),Z2754,Z2754⟩,Z3823⟩,⟨⟨(R u93 Z1077 93),(R Z5400 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,(R (R Z6532 u64 64) u92 92),Z2083,Z2083⟩,⟨Z2988,(R Z7605 u108 108),Z2988,Z2988⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5074 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1415,(R Z5690 u60 60),Z1415,Z1415⟩,⟨(R u109 Z2360 109),Z6839,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3303⟩,⟨⟨(R Z483 u12 12),(R (R Z5146 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7054,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3620⟩,⟨⟨Z920,(R Z5291 u103 103),Z920,Z920⟩,⟨(R u109 Z1917 109),Z6280,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R Z7363 u108 108),Z2779,Z2779⟩,Z3880⟩,⟨⟨(R Z1147 u88 88),(R Z5451 u60 60),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2179,(R Z6576 u108 108),Z2179,Z2179⟩,⟨(R Z3023 u60 60),(R (R Z7726 u64 64) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5521,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2231,(R (R Z6650 u64 64) u108 108),Z2231,Z2231⟩,⟨Z3049,(R (R Z7753 u64 64) u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5095 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1494 93),Z5755,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),(R Z6877 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3351⟩,⟨⟨(R u76 Z546 76),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1759,Z6102,Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z7128,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3718⟩,⟨⟨Z979,Z5330,Z979,Z979⟩,⟨Z1971,(R Z6406 u92 92),Z1971,Z1971⟩,⟨(R u120 Z2874 120),Z7523,(R u120 Z2874 120),(R u120 Z2874 120)⟩,(R (R Z4143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4579 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1343,(R Z5556 u60 60),Z1343,Z1343⟩,⟨(R u45 Z2299 45),Z6721,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3181 u64 64),(R Z7790 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z5113 u14 14) u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 Z1533 93),(R Z5844 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2493 49),Z6946,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5193,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1817 u103 103),Z6156,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u116 Z2673 116) 120),Z7207,(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩,Z3764⟩,⟨⟨(R u24 Z1001 24),Z5366,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2032,(R Z6494 u92 92),Z2032,Z2032⟩,⟨(R Z2970 u60 60),(R (R Z7551 u64 64) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R (R Z4178 u14 14) u60 60) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5060 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1380,Z5611,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z6793,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,(R Z7830 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z5132 u14 14) u78 78),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1590 93),Z5996,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z7002 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5232 u60 60),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1851,Z6228,Z1851,Z1851⟩,⟨(R u120 Z2764 120),Z7312,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3847⟩,⟨⟨Z1095,Z5410,Z1095,Z1095⟩,⟨(R u109 Z2116 109),Z6540,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,Z7625,Z2992,Z2992⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5078 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5710,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2382,Z6846,Z2382,Z2382⟩,(R u120 Z3307 120)⟩,⟨⟨(R u76 Z499 76),(R (R Z5150 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6046,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z7066,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3637⟩,⟨⟨Z924,(R Z5311 u60 60),Z924,Z924⟩,⟨Z1937,Z6352,Z1937,Z1937⟩,⟨Z2807,Z7375,Z2807,Z2807⟩,Z3884⟩,⟨⟨(R u24 Z1158 24),(R Z5470 u60 60),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2184 u108 108),Z6592,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3030,(R Z7734 u108 108),Z3030,Z3030⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4476,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1287 93),Z5526,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2237 u108 108),Z6676,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u116 Z3080 116),(R Z7767 u64 64),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z247,(R (R Z5100 u14 14) u78 78),Z247,Z247⟩,⟨(R u93 Z1498 93),(R Z5767 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6891,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3359⟩,⟨⟨Z554,(R (R Z5176 u14 14) u78 78),Z554,Z554⟩,⟨Z1763,Z6118,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2659 116) 120),Z7137,(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩,Z3729⟩,⟨⟨Z984,Z5334,Z984,Z984⟩,⟨Z1975,Z6414,Z1975,Z1975⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7532 u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4591 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1353,(R Z5569 u60 60),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R Z6730 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R Z7798 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z343,(R (R Z5117 u14 14) u78 78),Z343,Z343⟩,⟨(R u29 Z1555 29),Z5956,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2499 49),Z6954,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3467⟩,⟨⟨(R Z747 u16 16),(R Z5205 u60 60),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1822,Z6180,Z1822,Z1822⟩,⟨(R u49 Z2693 49),Z7249,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3773⟩,⟨⟨(R u116 Z1019 116),(R Z5374 u103 103),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u8 Z2039 8),(R Z6502 u92 92),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2978,(R (R Z7587 u64 64) u92 92),Z2978,Z2978⟩,(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1406,(R Z5644 u60 60),Z1406,Z1406⟩,⟨(R u45 Z2331 45),(R Z6805 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3291,Z7846,Z3291,Z3291⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5137 u14 14) u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1594 93),(R Z6004 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R Z7009 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u116 Z1860 116),Z6244,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 Z2771 120),(R Z7345 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3861⟩,⟨⟨Z1114,Z5420,Z1114,Z1114⟩,⟨Z2133,Z6554,Z2133,Z2133⟩,⟨Z2996,(R (R Z7696 u64 64) u92 92),Z2996,Z2996⟩,Z4270⟩⟩,⟨⟨⟨Z141,(R (R Z5082 u14 14) u78 78),Z141,Z141⟩,⟨(R u29 Z1476 29),(R Z5722 u60 60),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z6854,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩,⟨⟨(R Z510 u78 78),(R (R Z5156 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1723,Z6062,Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z7086,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3644⟩,⟨⟨Z931,Z5315,Z931,Z931⟩,⟨Z1951,Z6368,Z1951,Z1951⟩,⟨(R u120 Z2817 120),Z7390,(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R (R Z4123 u14 14) u78 78)⟩,⟨⟨(R Z1196 u88 88),Z5480,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2188 u108 108),Z6610,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3034,Z7739,Z3034,Z3034⟩,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4362,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1202 24),Z5498,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2199,(R Z6626 u64 64),Z2199,Z2199⟩,⟨Z3042,Z7745,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z5088 u14 14) u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1487 93),(R Z5735 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),(R Z6862 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3324⟩,⟨⟨(R Z536 u12 12),(R (R (R Z5162 u14 14) u60 60) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1736,Z6082,Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z7098,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3668⟩,⟨⟨Z941,Z5320,Z941,Z941⟩,⟨Z1962,Z6384,Z1962,Z1962⟩,⟨Z2831,Z7496,Z2831,Z2831⟩,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1321,Z5537,Z1321,Z1321⟩,⟨Z2243,(R Z6688 u64 64),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7774,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5105 u14 14) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1505 29),Z5800,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2471 80),Z6909,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5182 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1789,Z6132,Z1789,Z1789⟩,⟨(R u120 (R u116 Z2665 116) 120),Z7150,(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩,Z3741⟩,⟨⟨(R u24 Z990 24),Z5342,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1989,Z6430,Z1989,Z1989⟩,⟨(R u113 Z2928 113),Z7541,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4644 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1358,(R Z5585 u60 60),Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z6740,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7810,Z3211,Z3211⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z5124 u14 14) u60 60) u78 78),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1567 29),Z5978,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z6987 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495⟩,⟨⟨Z776,(R Z5219 u60 60),Z776,Z776⟩,⟨Z1831,Z6196,Z1831,Z1831⟩,⟨Z2742,(R Z7265 u108 108),Z2742,Z2742⟩,Z3817⟩,⟨⟨(R u29 Z1044 29),Z5383,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u120 Z2070 120),(R Z6520 u92 92),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2985,Z7597,Z2985,Z2985⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5071 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1411 u92 92),(R Z5672 u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2356 109),(R Z6831 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u65 Z447 65),(R (R Z5142 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u80 Z1648 80),Z6020,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7021 u64 64) u108 108),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3616⟩,⟨⟨Z905,(R Z5286 u103 103),Z905,Z905⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,⟨(R u120 Z2776 120),Z7360,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3875⟩,⟨⟨(R Z1144 u88 88),Z5436,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,(R Z6568 u64 64),Z2156,Z2156⟩,⟨Z3016,(R (R Z7711 u64 64) u92 92),Z3016,Z3016⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4396,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5511,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2212,(R Z6640 u108 108),Z2212,Z2212⟩,⟨Z3046,(R Z7750 u108 108),Z3046,Z3046⟩⟩,⟨⟨Z194,(R (R Z5092 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1491 93),(R Z5750 u60 60),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),(R Z6867 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3335⟩,⟨⟨(R u76 Z543 76),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1753,Z6094,Z1753,Z1753⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7120 u92 92),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3684⟩,⟨⟨Z967,Z5326,Z967,Z967⟩,⟨Z1967,Z6396,Z1967,Z1967⟩,⟨(R u120 Z2869 120),(R Z7517 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (R Z4137 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1329,Z5544,Z1329,Z1329⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6708 u64 64),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7779 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z300,(R (R Z5109 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1528 93),(R (R Z5835 u60 60) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u108 108),Z6924,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3428⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R Z5190 u14 14) u60 60) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1813 u103 103),(R Z6142 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2669 116),(R (R Z7157 u64 64) u108 108),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3761⟩,⟨⟨(R u24 Z995 24),(R Z5355 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2001,Z6440,Z2001,Z2001⟩,⟨Z2946,(R Z7545 u64 64),Z2946,Z2946⟩,(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5057 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R Z5600 u103 103),Z1369,Z1369⟩,⟨(R u109 Z2323 109),Z6771,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,(R Z7825 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z5128 u14 14) u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1581 93),Z5990,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z6994 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3503⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5225,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u116 Z1847 116),Z6216,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2757 u56 56),Z7285,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3824⟩,⟨⟨(R u93 Z1082 93),Z5402,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),Z6534,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R Z7611 u64 64),Z2989,Z2989⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5075 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1418,Z5691,Z1418,Z1418⟩,⟨(R u109 Z2361 109),Z6840,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u76 Z488 76),(R (R Z5147 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6030,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z7059,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨Z921,(R Z5295 u60 60),Z921,Z921⟩,⟨(R Z1920 u103 103),Z6288,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,Z7367,Z2780,Z2780⟩,Z3881⟩,⟨⟨Z1148,Z5455,Z1148,Z1148⟩,⟨Z2180,Z6582,Z2180,Z2180⟩,⟨Z3026,(R (R Z7729 u64 64) u92 92),Z3026,Z3026⟩,(R Z4304 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4430,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1255 29),Z5522,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2232,(R (R Z6651 u64 64) u108 108),Z2232,Z2232⟩,⟨Z3050,Z7761,Z3050,Z3050⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5096 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1495 93),(R Z5762 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z6880 u64 64),Z2435,Z2435⟩,Z3352⟩,⟨⟨(R u76 Z547 76),(R (R (R Z5171 u14 14) u78 78) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1760,Z6106,Z1760,Z1760⟩,⟨(R u113 Z2615 113),Z7129,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3719⟩,⟨⟨Z980,Z5331,Z980,Z980⟩,⟨Z1972,(R Z6408 u92 92),Z1972,Z1972⟩,⟨(R u120 (R u116 Z2877 116) 120),(R Z7524 u108 108),(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩,(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4580 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1350,(R Z5560 u103 103),Z1350,Z1350⟩,⟨(R u45 Z2306 45),Z6722,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3182 u64 64),(R Z7793 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z5114 u14 14) u78 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u93 Z1535 93),Z5852,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),Z6950,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5194,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1818,Z6164,Z1818,Z1818⟩,⟨(R u116 Z2674 116),(R Z7240 u92 92),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3765⟩,⟨⟨Z1003,Z5368,Z1003,Z1003⟩,⟨(R u8 Z2034 8),(R Z6496 u92 92),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2973,Z7559,Z2973,Z2973⟩,(R (R (R Z4179 u14 14) u60 60) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5061 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1382,(R Z5614 u60 60),Z1382,Z1382⟩,⟨(R u109 Z2328 109),(R Z6795 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,(R (R Z7831 u64 64) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z5133 u14 14) u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1591 93),Z5998,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z7004,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5234,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u116 Z1854 116),(R Z6232 u64 64),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2768,(R Z7313 u108 108),Z2768,Z2768⟩,Z3854⟩,⟨⟨(R u24 Z1107 24),(R Z5415 u60 60),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2121 109),(R Z6544 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2993,(R Z7688 u92 92),Z2993,Z2993⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5079 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1471 29),(R Z5714 u60 60),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),(R Z6847 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u120 Z3308 120)⟩,⟨⟨(R u76 Z500 76),(R (R Z5152 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6048,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z7082,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩,⟨⟨Z926,Z5312,Z926,Z926⟩,⟨Z1940,(R Z6360 u92 92),Z1940,Z1940⟩,⟨(R Z2809 u56 56),(R Z7376 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3885⟩,⟨⟨Z1167,(R Z5473 u103 103),Z1167,Z1167⟩,⟨(R Z2185 u108 108),Z6596,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3031,Z7736,Z3031,Z3031⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4492,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1292 93),(R Z5529 u60 60),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2238 u108 108),Z6678,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u116 Z3083 116),(R Z7769 u108 108),(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z5101 u14 14) u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1499 93),Z5768,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6892,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3392⟩,⟨⟨Z556,(R (R Z5177 u14 14) u78 78),Z556,Z556⟩,⟨Z1765,Z6120,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2660 116) 120),(R Z7138 u108 108),(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩,Z3732⟩,⟨⟨Z985,Z5335,Z985,Z985⟩,⟨Z1976,Z6416,Z1976,Z1976⟩,⟨Z2893,Z7534,Z2893,Z2893⟩,(R (R Z4155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4592 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1354 u92 92),Z5571,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),Z6735,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,(R Z7799 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z5118 u14 14) u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1556 29),Z5958,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2500 49),(R Z6958 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3488⟩,⟨⟨(R Z748 u16 16),Z5207,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1823,Z6182,Z1823,Z1823⟩,⟨(R u113 Z2708 113),(R Z7256 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3811⟩,⟨⟨(R u116 Z1025 116),Z5375,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u8 Z2043 8),(R Z6504 u92 92),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2979,Z7588,Z2979,Z2979⟩,(R (R Z4187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5066 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1407 u92 92),(R Z5660 u60 60),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2332 45),(R Z6807 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3292 120),(R Z7847 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z406,(R (R Z5138 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1595 93),Z6010,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),Z7011,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5265 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u116 Z1863 116),(R Z6250 u92 92),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 Z2772 120),(R (R Z7352 u64 64) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3866⟩,⟨⟨Z1127,Z5422,Z1127,Z1127⟩,⟨Z2136,Z6556,Z2136,Z2136⟩,⟨Z2997,(R Z7697 u92 92),Z2997,Z2997⟩,Z4272⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5083 u14 14) u78 78),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 Z1483 29),Z5723,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2393 45),(R Z6855 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3318⟩,⟨⟨Z512,(R (R (R Z5157 u14 14) u78 78) u103 103),Z512,Z512⟩,⟨Z1725,Z6064,Z1725,Z1725⟩,⟨(R u49 Z2587 49),Z7087,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3645⟩,⟨⟨Z932,Z5316,Z932,Z932⟩,⟨Z1953,Z6370,Z1953,Z1953⟩,⟨(R u120 Z2818 120),Z7395,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (R Z4126 u14 14) u78 78)⟩,⟨⟨(R Z1197 u88 88),(R Z5481 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,Z6612,Z2189,Z2189⟩,⟨Z3035,(R Z7740 u64 64),Z3035,Z3035⟩,(R Z4338 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25233 ok25233)
