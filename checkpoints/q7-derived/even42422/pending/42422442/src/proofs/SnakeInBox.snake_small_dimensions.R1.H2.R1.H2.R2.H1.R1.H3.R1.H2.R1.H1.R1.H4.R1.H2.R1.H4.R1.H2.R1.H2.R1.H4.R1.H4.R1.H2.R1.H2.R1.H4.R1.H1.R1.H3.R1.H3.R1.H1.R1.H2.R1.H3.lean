import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s42006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 9002803831672416895012) (lf 57349)) (node (lf 130304007577741) (lf 138546787287107) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 1135002771931004974) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 1130500273559961622) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13356032135) (lf 3473761) (lf 140748629082150) (lf 13356032135)) (node (lf 16308936883) (lf 1116991671687872542) (lf 16308936883) (lf 16308936883)) (node (lf 999917328870719638) (lf 9372026952319524274228) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153054011731837160) (lf 1130533262130511942) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422740499) (lf 13086752798) (lf 1108016362565845102) (lf 3422740499)) (node (lf 16644513974) (lf 963865983540641832) (lf 16644513974) (lf 16644513974)) (node (lf 876645) (lf 1144052852273938496) (lf 876645) (lf 876645)) (node (lf 140204444672183) (lf 1153029265873731592) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026919682161262724) (lf 98966985932852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 810742497369554988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1144046255204073568) (lf 16577847527) (lf 16577847527)) (node (lf 14093884496544902529086) (lf 6125057704176870785044) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3375413) (lf 1153029267752779812) (lf 1204363)) (node (lf 61026049777679) (lf 136347495694403) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 1080959575597416494) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 1130534359360454692) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42334217674757) (lf 3309933) (lf 140749837828144) (lf 42334217674757)) (node (lf 134702322573461) (lf 109956800512030) (lf 134702322573461) (lf 134702322573461)) (node (lf 696393) (lf 9298059833138968330294) (lf 696393) (lf 696393)) (node (lf 2007157) (lf 1130534364192292972) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 138551552344094) (lf 1153052359779008582) (lf 5838921751)) (node (lf 1466539) (lf 1135007169977434152) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 1117002666804510792) (lf 1925351) (lf 1925351)) (node (lf 9372058511608756486326) (lf 828744804203675660) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1035927981531652258) (lf 117658683621440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 900814489111822380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807456308923179341512744) (lf 1130511267736879112) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304358969585) (lf 140749837598740) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 1153049058962374692) (lf 4630814725)) (node (lf 131403384938639) (lf 117653515862046) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 9150404814656219037748) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 101166881923120) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758734477) (lf 3309941) (lf 8781713125362212110384) (lf 13758734477)) (node (lf 65424633258023) (lf 138546787287070) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810635) (lf 1080963973644025910) (lf 1810635) (lf 1810635)) (node (lf 136905641320629) (lf 828752500516749320) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1220749) (lf 117658683621416) (lf 1220749) (lf 1220749)) (node (lf 1564735) (lf 1080976068271767592) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1080976068271931468) (lf 7852630117) (lf 7852630117)) (node (lf 141303956185273) (lf 1153018271025725452) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10920940892388331929608) (lf 109964249694280) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7047028807) (lf 1144008871808499756) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621449416) (lf 1130512367516958732) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3350935) (lf 8560081966206000955414) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 1153018272770555942) (lf 4764803079)) (node (lf 62126769446957) (lf 1116987273641295902) (lf 62126769446957) (lf 62126769446957)) (node (lf 1089988771729391762) (lf 9150503893848021368884) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129454063665) (lf 138004548485228) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433743) (lf 3473789) (lf 1098987173078532166) (lf 1433743)) (node (lf 135802102669463) (lf 1144052852273938462) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353229) (lf 117653516222528) (lf 16980353229) (lf 16980353229)) (node (lf 69827109511223) (lf 792708306576998408) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351717) (lf 94563637682220) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 138546787385384) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9003074085041038983332) (lf 139646433230932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14020088513050675347548) (lf 8560027918612425900046) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 59926672416781) (lf 112161125564492) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 9297969756748374245422) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 1130533258372415502) (lf 68726792429645) (lf 68726792429645)) (node (lf 3244303) (lf 7231871364596804927524) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286727) (lf 3326247) (lf 891813892295540772) (lf 286727)) (node (lf 6936768500368374268044) (lf 117660831187030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59929625468997) (lf 7896107279136445759534) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590573) (lf 137998776270870) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 4899282953) (lf 3162467) (lf 1153051258119880742) (lf 4899282953)) (node (lf 8929043885775664726162) (lf 918834384642424862) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 100061195796534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731804336) (lf 140754334302278) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12013723795) (lf 5637431326) (lf 140753998643318) (lf 12013723795)) (node (lf 499755) (lf 900818886352863272) (lf 499755) (lf 499755)) (node (lf 876647) (lf 9298077857433082495048) (lf 876647) (lf 876647)) (node (lf 140204310421719) (lf 1044909887320621064) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 56628003282983) (lf 100066497396790) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713432342661) (lf 819749694476828716) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 9372063014101892137072) (lf 16577781927) (lf 16577781927)) (node (lf 141304358953199) (lf 7305649324896429572116) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597587) (lf 3408183) (lf 9002902910864219226148) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 138551552344160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13624729743) (lf 963865984212058158) (lf 13624729743) (lf 13624729743)) (node (lf 13503584176538450182190) (lf 1130500274633703462) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1207006484530044938) (lf 3309935) (lf 8707746005082144538672) (lf 1207006484530044938)) (node (lf 134702591025317) (lf 1135017065582231582) (lf 134702591025317) (lf 134702591025317)) (node (lf 991329) (lf 9150503894947532996662) (lf 991329) (lf 991329)) (node (lf 68727597867093) (lf 1130537662861443182) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782145159) (lf 95668450738216) (lf 1071986461069115472) (lf 118209782145159)) (node (lf 4362575925) (lf 139646432968744) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 9298239987019668127816) (lf 1990891) (lf 1990891)) (node (lf 8121147497) (lf 7231862344203410636812) (lf 8121147497) (lf 8121147497))) (node (node (lf 26940786663461) (lf 13087014976) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023060679) (lf 9298059827641410191404) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 1130533257969762312) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304291885304) (lf 6125057705276382412822) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 1153052357497307172) (lf 13221568645)) (node (lf 8781505959783715651726) (lf 138546786926622) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716473473078755400) (lf 98962489475124) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718383) (lf 138000521101360) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 3252619) (lf 9076870037741356564528) (lf 1171471)) (node (lf 11437512784544503578662) (lf 1117010363385823262) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056415) (lf 9298276005921082507318) (lf 2056415) (lf 2056415)) (node (lf 136905641205941) (lf 9002749773083725561864) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120958896734348) (lf 131952334995496) (lf 120958896734348) (lf 120958896734348)) (node (lf 8523358271) (lf 117653516222504) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 9150666036628746534988) (lf 7852564517) (lf 7852564517)) (node (lf 1121531563521933496) (lf 140749837533196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3020251147) (lf 963880284506996808) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 9298122878036193493036) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 1130534357749841932) (lf 15906726059) (lf 15906726059)) (node (lf 3383707) (lf 1153018271696814102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617434119) (lf 3293521) (lf 1044936279760633894) (lf 2617434119)) (node (lf 132503030849709) (lf 900815587817930782) (lf 132503030849709) (lf 132503030849709)) (node (lf 7852433429) (lf 1080962874132299828) (lf 7852433429) (lf 7852433429)) (node (lf 13577312605488242360368) (lf 17181925560) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171597) (lf 3408255) (lf 130854232637520) (lf 1171597)) (node (lf 135801968320663) (lf 900814488306286632) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 138546787287104) (lf 6510338135) (lf 6510338135)) (node (lf 69826975162423) (lf 882806691161735176) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 29139809902597) (lf 94564442988588) (lf 29139809902597) (lf 29139809902597)) (node (lf 175926223011888) (lf 1135043453861691432) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047274567) (lf 1135043453861691476) (lf 7047274567) (lf 7047274567)) (node (lf 114852565098911132447113276) (lf 747675608838094862) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 90673421184014633310388236) (lf 1080976073842098252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127556839325832) (lf 7896026214343152943150) (lf 127556839325832) (lf 127556839325832)) (node (lf 110016824881924623630630956) (lf 1130494775867523092) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227927) (lf 8707610890496253411364) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1071957877390688292) (lf 1138821)) (node (lf 8707709974640019669132) (lf 1117010368419266646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 7896125293534955274286) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 1130494776941264932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 109960357789828) (lf 3309923) (lf 882806693846089776) (lf 109960357789828)) (node (lf 11363464594523139899412) (lf 1116992771199516702) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510272585) (lf 1135007169977516086) (lf 6510272585) (lf 6510272585)) (node (lf 7852679219) (lf 138005084799056) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704687637) (lf 117660831105054) (lf 1044942872669454404) (lf 5704687637)) (node (lf 94905178124558540946620442) (lf 1135006070465789992) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942187) (lf 1117002666804412488) (lf 942187) (lf 942187)) (node (lf 140204310323383) (lf 1153049057083326472) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811084653856798556166) (lf 107214598307894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 819749696624312364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 138004682096667) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304358756543) (lf 9076536755975767752724) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 1062939679261327396) (lf 1409359877)) (node (lf 97318524477583) (lf 1135039058432458864) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 1116988373153349678) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 137999850012710) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758472331) (lf 3457393) (lf 1153030368069730352) (lf 13758472331)) (node (lf 6936804533563976614036) (lf 112156629106718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 100062001266742) (lf 761931) (lf 761931)) (node (lf 68727329300533) (lf 140754334679156) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963870385950048390) (lf 109962102112296) (lf 9076861061328427384936) (lf 963870385950048390)) (node (lf 8389107765) (lf 109957605818408) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 112156629172300) (lf 1990819) (lf 1990819)) (node (lf 136905775554793) (lf 8781388846397831544844) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727649128487) (lf 136352529055808) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 9150503889449974857772) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 140754333794312) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 828759099599880230) (lf 11074183301)) (node (lf 26941189365801) (lf 819749693805658142) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513271053890756680) (lf 900818887158333492) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946257) (lf 1130534360165761072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1215988393071165446) (lf 3424633) (lf 891820490707484740) (lf 1215988393071165446)) (node (lf 101717107957927) (lf 136347495694366) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967398977738) (lf 109957605818432) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1135043461982863540) (lf 7231871349203642138632) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 303139) (lf 138551552344104) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 139646433132584) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 117654187327572) (lf 15638241477) (lf 15638241477)) (node (lf 1024123) (lf 6051198666989325418510) (lf 1024123) (lf 1024123))) (node (node (lf 15772000427) (lf 1117002671837872200) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 1135001672419639340) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130493675953225742) (lf 1941613) (lf 1941613)) (node (lf 3293449) (lf 1062950677196406806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 1107986674543935526) (lf 10134560903)) (node (lf 1466419) (lf 95663954444318) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 8855401024664405458996) (lf 7986667591) (lf 7986667591)) (node (lf 132507192107185) (lf 1130531062973005892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1450127) (lf 3539327) (lf 1062977067757174888) (lf 1450127)) (node (lf 9076626847213796245654) (lf 94564442800168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054815) (lf 1144031961552699456) (lf 6376054815) (lf 6376054815)) (node (lf 113039213253971786519461942) (lf 1062950676256882696) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 7379481350381815316524) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1117010363385905238) (lf 7449927719) (lf 7449927719)) (node (lf 9445872513900345131228) (lf 1044936278150021134) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 97318390292621) (lf 117653516222531) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 9297978763947629002798) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 1130512368053829652) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440927) (lf 1153012775078117412) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 882795692287361060) (lf 1138823)) (node (lf 61026184060967) (lf 131952334995552) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 9298077843139431333934) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 1130512369127571492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11476770955) (lf 3309929) (lf 1062950678941237296) (lf 11476770955)) (node (lf 101716973740197) (lf 117653516058654) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510256201) (lf 7896107283534492270646) (lf 6510256201) (lf 6510256201)) (node (lf 16443662547) (lf 1130534363923857512) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 131954482479134) (lf 1153051260133146692) (lf 1237015)) (node (lf 2056381) (lf 918834384642424872) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 8855401035659521736776) (lf 1925349) (lf 1925349)) (node (lf 9372063017957968363702) (lf 1153056753664835592) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127005875364007) (lf 109964249595968) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 94564442964012) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129453998121) (lf 1130493675550572552) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445881521099197104318) (lf 1153018271562596372) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 140748494864420) (lf 2483134469)) (node (lf 96218744414351) (lf 4295295006) (lf 96218744414351) (lf 96218744414351)) (node (lf 130855441318030) (lf 9372026949020989390894) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735727) (lf 1130537658029604902) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11610988677) (lf 3178869) (lf 140749300170800) (lf 11610988677)) (node (lf 9002857884217955877012) (lf 117653516222494) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 1144014369366638646) (lf 778267) (lf 778267)) (node (lf 112434676557187077582258228) (lf 1152999579059339272) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 188425) (lf 112161125400616) (lf 1153055660864077932) (lf 188425)) (node (lf 16980091061) (lf 1144024264971190312) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 1144026463994544204) (lf 7315726437) (lf 7315726437)) (node (lf 136905775456441) (lf 6494001588452941152268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727112224777) (lf 918844286085726280) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 94564443127852) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 1130494775330652172) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227907) (lf 6494001593950499291158) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8707655927592038826022) (lf 1105927)) (node (lf 62125695688745) (lf 94563637493790) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438002440724053245970) (lf 9371846808334429126708) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856716849) (lf 138001864130628) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745222795) (lf 3375485) (lf 140750643200068) (lf 11745222795)) (node (lf 105015777091735) (lf 1135039055815114782) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389402717) (lf 112156629106752) (lf 8389402717) (lf 8389402717)) (node (lf 2023543) (lf 1153012773199069192) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 810742501865848876) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 1135024762163740712) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 1144031961552699476) (lf 15906676901) (lf 15906676901)) (node (lf 2056435) (lf 828752500919402510) (lf 2056435) (lf 2056435))) (node (node (lf 1417261) (lf 112163272949836) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 810743594733699118) (lf 7047028745) (lf 7047028745)) (node (lf 59930564993069) (lf 1130511268139532302) (lf 59930564993069) (lf 59930564993069)) (node (lf 3244301) (lf 9076861016248450646038) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 1153029267886997542) (lf 11208351879)) (node (lf 7717969971) (lf 819754091852234782) (lf 7717969971) (lf 7717969971)) (node (lf 118211661586583) (lf 1116991671688233012) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419347177) (lf 1130538759554515012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1450121) (lf 94568939094046) (lf 1099008063799459948) (lf 1450121)) (node (lf 12416630964) (lf 819750793317302312) (lf 12416630964) (lf 12416630964)) (node (lf 2089183) (lf 139646433230912) (lf 2089183) (lf 2089183)) (node (lf 136905775538391) (lf 140749837500424) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125906229436549) (lf 918829992434565166) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 6715425585324827770924) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 9298239994716249522262) (lf 16040927463) (lf 16040927463)) (node (lf 9335178535360133824700) (lf 140747018469390) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 97318390243469) (lf 13087014996) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 95663149285422) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307900154029) (lf 1130537656821645332) (lf 130307900154029) (lf 130307900154029)) (node (lf 3195173) (lf 792723699739787300) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 9076590807967389319204) (lf 90117)) (node (lf 103915460010125) (lf 139646433132611) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1144009971319963694) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 138001058545686) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7305658333200028598407) (lf 3490145) (lf 8707908129171172032550) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 1135006070465789982) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 9298276004821570879540) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445818464107210014896) (lf 1130534361642156102) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10134659219) (lf 109964249595934) (lf 140753461772398) (lf 10134659219)) (node (lf 16644513972) (lf 95663954444328) (lf 16644513972) (lf 16644513972)) (node (lf 942181) (lf 918844280784126024) (lf 942181) (lf 942181)) (node (lf 136905775440087) (lf 891787498379329544) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526040113556504708) (lf 963869282075574307) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 8855247897879028072492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1135043453861691488) (lf 16040911047) (lf 16040911047)) (node (lf 14093884496544902398014) (lf 6493992585651732906004) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335435) (lf 3391797) (lf 891802891542118436) (lf 1335435)) (node (lf 91276186993368266130636814) (lf 136352529055840) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 1116988373153251374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 1130537657895387172) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1206988890263601156) (lf 3162479) (lf 7305793455477668479024) (lf 1206988890263601156)) (node (lf 103916265447589) (lf 963880277192015902) (lf 103916265447589) (lf 103916265447589)) (node (lf 991317) (lf 9371846809433940754486) (lf 991317) (lf 991317)) (node (lf 68727597867123) (lf 1130537662727225452) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 47832447049751) (lf 139648916504606) (lf 1062977062656868432) (lf 47832447049751)) (node (lf 2056371) (lf 1144014369366392872) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 1135017065582428232) (lf 1990887) (lf 1990887)) (node (lf 2039929) (lf 6125057699778824273932) (lf 2039929) (lf 2039929))) (node (node (lf 1035923583015338118) (lf 6442975267) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430052551) (lf 7896107278036934131756) (lf 14430052551) (lf 14430052551)) (node (lf 108807751456828358694338600) (lf 1130512367248523272) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304224751857) (lf 9003074038853966594068) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9076861023945032040484) (lf 9463472261)) (node (lf 7010555477762724118670) (lf 6442778654) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 918833285130879028) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 138001058758704) (lf 17114718439) (lf 17114718439))) (node (node (lf 11610988677) (lf 3342709) (lf 9076861030542101807152) (lf 11610988677)) (node (lf 65424633258007) (lf 139646433132574) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 1116992771199860790) (lf 2056413) (lf 2056413)) (node (lf 139104664576181) (lf 738665111048454152) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1548437) (lf 6442778659) (lf 1548437) (lf 1548437)) (node (lf 4362592311) (lf 1117004865827602472) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 1117004865827766348) (lf 7315693637) (lf 7315693637)) (node (lf 1153058410315284712) (lf 882806691430170636) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10920940892388331913224) (lf 963880277192015907) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 4899528713) (lf 963864884700430380) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 137998105182220) (lf 7449976939) (lf 7449976939)) (node (lf 3449251) (lf 8707655918795945803798) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3211601) (lf 882806693175001126) (lf 1543626759)) (node (lf 62126769446953) (lf 1135001672419213342) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135158341) (lf 9298077846437966217268) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577312605488510992464) (lf 138004682702958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222795) (lf 3539325) (lf 140750777417798) (lf 11745222795)) (node (lf 100617327796375) (lf 783720896249823272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810637) (lf 6443139136) (lf 1810637) (lf 1810637)) (node (lf 66528440148023) (lf 8560081958509419560968) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29140078370853) (lf 963864884028997667) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 139646433230888) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 1117024657037197396) (lf 1892455) (lf 1892455)) (node (lf 14020088513050675347516) (lf 8707601871202370748430) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 59926403915789) (lf 112156629106755) (lf 59926403915789) (lf 59926403915789)) (node (lf 127556839325892) (lf 819750793988456494) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792429613) (lf 1130537656418992142) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548871) (lf 3375401) (lf 101166076264484) (lf 548871)) (node (lf 8707709976289488486564) (lf 1080981565829988387) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 900815589428756526) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1130531059885998102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9740205152082650513412) (lf 3195235) (lf 1153052357631524902) (lf 9740205152082650513412)) (node (lf 1482805) (lf 100061195714590) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 100062001102902) (lf 6510272597) (lf 6510272597)) (node (lf 1153054011597586608) (lf 138004279394384) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14161207443) (lf 10939432990) (lf 891820483728162884) (lf 14161207443)) (node (lf 516147) (lf 918833285130780712) (lf 516147) (lf 516147)) (node (lf 942183) (lf 963880277192114248) (lf 942183) (lf 942183)) (node (lf 140204310421687) (lf 1062924286098538504) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 56628540153895) (lf 100062001020963) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907571875973) (lf 7379517379178834346028) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 9372081032898448162936) (lf 15503777959) (lf 15503777959)) (node (lf 141304358953151) (lf 738671708118220820) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 9076689887159191650340) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 139648916504672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040681615) (lf 8855401021365870575662) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735787) (lf 138001058676774) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1207006484530044932) (lf 3342703) (lf 1153029268558086192) (lf 1207006484530044932)) (node (lf 134702591025301) (lf 1144024264971190302) (lf 134702591025301) (lf 134702591025301)) (node (lf 991305) (lf 9298077847537477845046) (lf 991305) (lf 991305)) (node (lf 68727597867061) (lf 1130538762373087342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100065692762246) (lf 100066497314856) (lf 1108015258624950352) (lf 100065692762246)) (node (lf 4362575917) (lf 918844280247222312) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 9298276015816687157320) (lf 1925315) (lf 1925315)) (node (lf 8121131113) (lf 7305649320498383061004) (lf 8121131113) (lf 8121131113))) (node (node (lf 22542605918217) (lf 131952334995520) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 918828887621337132) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 1130534357481406472) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304291885296) (lf 6493992586751244533782) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 9076897052742051069988) (lf 10000375941)) (node (lf 8781505959783715618958) (lf 139646432772126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513262256791060552) (lf 1116991671687970868) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9372026984762366017710) (lf 1130531061630828592) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 25840603750411) (lf 3277175) (lf 1153052358302613552) (lf 25840603750411)) (node (lf 11437512784544503578646) (lf 1135024762163740702) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728715) (lf 9372080996614564446262) (lf 1728715) (lf 1728715)) (node (lf 139104664461493) (lf 1153011673687425032) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551816850382935736334) (lf 131954482479144) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 6443139112) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 9298239989218691383372) (lf 6778560549) (lf 6778560549)) (node (lf 1153058410315186360) (lf 140746884251660) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7181033515) (lf 109957605818435) (lf 7181033515) (lf 7181033515)) (node (lf 44535120437257) (lf 9371909854331165917228) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1130537656284774412) (lf 16040943819) (lf 16040943819)) (node (lf 3178761) (lf 891813891356016662) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3293523) (lf 1062950678270148646) (lf 4764917767)) (node (lf 16174686383) (lf 918829986595848222) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 1116991671688134708) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 891820486613844036) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879440525) (lf 3441023) (lf 134152767570000) (lf 11879440525)) (node (lf 7010591510958326464662) (lf 918828887084204072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523620447) (lf 139646433132608) (lf 8523620447) (lf 8523620447)) (node (lf 69826975031351) (lf 891813890416492552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 55528894341157) (lf 107213927219244) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 1144050653250650152) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1144050653250650196) (lf 7047274535) (lf 7047274535)) (node (lf 141304224719085) (lf 828759097989267470) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 90673421238059478307651596) (lf 1135019267223158860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127556839309448) (lf 819750796135940142) (lf 127556839309448) (lf 127556839309448)) (node (lf 110016382146554406048989228) (lf 1130500273425743892) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424537) (lf 8781397866791225835556) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 1098979475154960420) (lf 1204357)) (node (lf 8707709976289488437388) (lf 1135024762163740707) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 918829987938271278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 1130500274499485732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1138699) (lf 3178857) (lf 891813893100847152) (lf 1138699)) (node (lf 11363716799950764785700) (lf 1144014369366392862) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 794711) (lf 1144014369366474806) (lf 794711) (lf 794711)) (node (lf 7986896979) (lf 138005219033168) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147925139) (lf 10939531294) (lf 140750642348100) (lf 12147925139)) (node (lf 1564861) (lf 1144013269854748712) (lf 1564861) (lf 1564861)) (node (lf 942115) (lf 1135017065582329928) (lf 942115) (lf 942115)) (node (lf 140204310192311) (lf 9076861008551869251592) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120682653817520134) (lf 1080963977066709046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 9150404810258172526636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 138005219033115) (lf 62129454227497) (lf 62129454227497)) (node (lf 9445881521099734106334) (lf 828753600833699860) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 1071946878650286116) (lf 2483101701)) (node (lf 131403519221927) (lf 1144046259834699888) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845455) (lf 1135002771931267118) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 1130531060959739942) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988683) (lf 3482023) (lf 1044931877553176624) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 1117004865827602462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761883) (lf 1080963973643927606) (lf 761883) (lf 761883)) (node (lf 68727329169461) (lf 140754334695542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117659959222406) (lf 109955995164712) (lf 1153051262549065832) (lf 117659959222406)) (node (lf 8389107757) (lf 1080973869248479272) (lf 8389107757) (lf 8389107757)) (node (lf 1597603) (lf 1080976068271833164) (lf 1597603) (lf 1597603)) (node (lf 136905775554745) (lf 9002749775282748817420) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727112241161) (lf 139648916504640) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 9298077842039919706156) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 1130481581190922252) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 738672807629848598) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 7231916401692590342182) (lf 13221666949)) (node (lf 35737416622125) (lf 94562295316510) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078755400) (lf 7896107282434980642868) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946225) (lf 1130537658700693552) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1215997189164187654) (lf 3449251) (lf 1044942878038360132) (lf 1215997189164187654)) (node (lf 101717107957911) (lf 138546787385374) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 1080973869248479296) (lf 1810525) (lf 1810525)) (node (lf 1117027414004498612) (lf 747672310303211528) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 319523) (lf 139648916504616) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 117654187327528) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 1080981565829988436) (lf 15638241445) (lf 15638241445)) (node (lf 1040507) (lf 6051207674188580175886) (lf 1040507) (lf 1040507))) (node (node (lf 11745452171) (lf 1144024269602144328) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 1144008871808598060) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930667) (lf 1130494775464869902) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326217) (lf 1071957876451164182) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 140749837746214) (lf 11208302727)) (node (lf 3691421747) (lf 1116988373152940062) (lf 3691421747) (lf 3691421747)) (node (lf 5839052823) (lf 9150548929844295155764) (lf 5839052823) (lf 5839052823)) (node (lf 141303419363561) (lf 1130533261996294212) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1155209) (lf 2684641310) (lf 1071984267011932264) (lf 1155209)) (node (lf 9076653869361651826838) (lf 1080958476085461032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523603999) (lf 131948912312384) (lf 8523603999) (lf 8523603999)) (node (lf 113038991888536552793096246) (lf 1071957875511640072) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517413499013) (lf 1144008874291871788) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 783720898799976492) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 1135024762163822678) (lf 7986798663) (lf 7986798663)) (node (lf 9445872513900345131196) (lf 1098979473678565390) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 130304007577771) (lf 117660831105108) (lf 130304007577771) (lf 130304007577771)) (node (lf 1925323) (lf 9371765740242601426990) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 137998642053140) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490079) (lf 828759099465662500) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 8560172045895129923620) (lf 1204359)) (node (lf 61026184060943) (lf 131948912312387) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 9371864819434403758126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 137999715794980) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3342697) (lf 1071957878195994672) (lf 11476787339)) (node (lf 101716973740181) (lf 6442975262) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120967253) (lf 900819987475267638) (lf 8120967253) (lf 8120967253)) (node (lf 16443662515) (lf 1130537662458789992) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563219) (lf 136350381572126) (lf 1153052359644790852) (lf 2080563219)) (node (lf 1564851) (lf 100061195714600) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 9150548940839411433544) (lf 1990885) (lf 1990885)) (node (lf 9372063017957968232630) (lf 6051171644292049518604) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005338427527) (lf 112161125400640) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027664485213765386246) (lf 1080958476085624876) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500509225) (lf 1130494775062216712) (lf 66527500509225) (lf 66527500509225)) (node (lf 9408965512754617893054) (lf 882806691967041556) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 8707908128071660404772) (lf 4630618117)) (node (lf 131403384971431) (lf 109955994943518) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528078) (lf 9372080992216517935150) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194287) (lf 1130538757541249062) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758472325) (lf 3195253) (lf 8707908134668730171440) (lf 13758472325)) (node (lf 9002857885867424645268) (lf 6443139102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608356753915930) (lf 963870382258569270) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 112434528969722038816768052) (lf 828743704423596040) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 172041) (lf 112163272884264) (lf 1153056760375722092) (lf 172041)) (node (lf 1548461) (lf 112155823800360) (lf 1548461) (lf 1548461)) (node (lf 7852597349) (lf 963882476886474828) (lf 7852597349) (lf 7852597349)) (node (lf 141303956283625) (lf 1153012773467504652) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57727649128457) (lf 918844288233209928) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436416071) (lf 1080958476085788716) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461640) (lf 1130500272888872972) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293443) (lf 828753600967917590) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 8781442903887011250214) (lf 1006706695)) (node (lf 62126769446959) (lf 963864884028997662) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 918833285667848244) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 138001998348358) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171595) (lf 3391869) (lf 108863999836230) (lf 1171595)) (node (lf 135802505339063) (lf 1144046255204073502) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820749) (lf 1080976068271767616) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511283) (lf 828759097586614280) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1368227) (lf 819749701120606252) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 1144031961552699432) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 131948912312404) (lf 16443547845) (lf 16443547845)) (node (lf 2056427) (lf 7231862345302922264590) (lf 2056427) (lf 2056427))) (node (node (lf 24741897609229) (lf 963882481382768716) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 810743596075876398) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 1130512367651176462) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326221) (lf 1153051257046138902) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 1153030367398641702) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 98961684070430) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122609976533143) (lf 1135006070466150452) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856689) (lf 140754334285892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 96766553849992) (lf 95668450738206) (lf 1108015263054217324) (lf 96766553849992)) (node (lf 136351858475188) (lf 95661806960680) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510338129) (lf 1144046255204073536) (lf 6510338129) (lf 6510338129)) (node (lf 136905775538359) (lf 7305793433487435923464) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 810742502000967812) (lf 95663954616366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 810742495222071340) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 9298276023513268551766) (lf 16577798375) (lf 16577798375)) (node (lf 2089087) (lf 9076861011850404134926) (lf 2089087) (lf 2089087))) (node (node (lf 130304007577765) (lf 131948912214083) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 95663954591790) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 140754333892628) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227941) (lf 8560081973902582349860) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 1153018272636338212) (lf 286725)) (node (lf 130304812884133) (lf 117658683703382) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140365) (lf 7527172397661583638574) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057627309) (lf 1130511268676403222) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1122313) (lf 3514795) (lf 1153049059096592422) (lf 1122313)) (node (lf 16308953267) (lf 1144013269854748702) (lf 16308953267) (lf 16308953267)) (node (lf 1108003719927611542) (lf 900819985864589366) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1085498367919587504) (lf 1130537660177088582) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 112161125400606) (lf 1108019661100728436) (lf 12013707411)) (node (lf 516157) (lf 1116988373152940072) (lf 516157) (lf 516157)) (node (lf 827459) (lf 918844281589432392) (lf 827459) (lf 827459)) (node (lf 136905775440055) (lf 8560181037701221892104) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368103) (lf 963869287243235380) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 9297969755648862617644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1144050653250650208) (lf 16040911015) (lf 16040911015)) (node (lf 14093884496544365527102) (lf 828752501322055700) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3424565) (lf 8560181053094384680996) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 138549404860512) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 1135002771931168814) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438291503) (lf 1130538757407031332) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1207006482449645572) (lf 3244399) (lf 882802289357127728) (lf 1207006482449645572)) (node (lf 103916265447573) (lf 109957605818398) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967241) (lf 918834385179476022) (lf 8120967241) (lf 8120967241)) (node (lf 68727329415253) (lf 1130538762238869612) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84023517546408279781031942) (lf 139651063988254) (lf 1071984262045827152) (lf 84023517546408279781031942)) (node (lf 2056363) (lf 109955995140136) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 1144024264971386952) (lf 1892547) (lf 1892547)) (node (lf 66528440393833) (lf 6493992581253686394892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1035927981061849222) (lf 10939531328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 900814489917128748) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 137997836746760) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 1157564759124410608) (lf 9076861015148939018260) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 1153051257985663012) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 131948911853598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 98961684168756) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 1130511270421233712) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758472325) (lf 3162487) (lf 1153051258790969392) (lf 13758472325)) (node (lf 65424633159703) (lf 117654187327518) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 1135007169977778230) (lf 1827027) (lf 1827027)) (node (lf 139104933028069) (lf 8560027915313891016712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1810581) (lf 10939531304) (lf 1810581) (lf 1810581)) (node (lf 4362592303) (lf 1135019264605519912) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 1135019264605683788) (lf 7315693605) (lf 7315693605)) (node (lf 9445854497302812360888) (lf 1062950676525318156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1400875) (lf 963880282359513160) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 8855401020266358947884) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1130531059214909452) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 9002803823975835500566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 891813892429758502) (lf 2617368583)) (node (lf 11216124826914795126824) (lf 1144008871808172062) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 7852433477) (lf 963869282075836468) (lf 7852433477) (lf 7852433477)) (node (lf 13577312605488510992432) (lf 138005085356148) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222791) (lf 3359103) (lf 127555697705040) (lf 11745222791)) (node (lf 135801968418983) (lf 810742494416699432) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072797) (lf 131948912214080) (lf 2072797) (lf 2072797)) (node (lf 69826975260727) (lf 8707655911099364409352) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 24741763391493) (lf 963864889196724268) (lf 24741763391493) (lf 24741763391493)) (node (lf 1441187619047702576) (lf 1117024657037197352) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 1135039055815114836) (lf 7449944167) (lf 7449944167)) (node (lf 14020088513050675216444) (lf 8781388847497343172622) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 90671650296583557193433100) (lf 112163273048140) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514207752328) (lf 7379517380278345973806) (lf 110514207752328) (lf 110514207752328)) (node (lf 59930162339885) (lf 140754333843470) (lf 59930162339885) (lf 59930162339885)) (node (lf 3293455) (lf 747687703466000420) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 1044936279626416164) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 1080981571400237142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 9298059828740921819182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 1130537656955863062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490004103) (lf 3228003) (lf 1153055656166457382) (lf 13490004103)) (node (lf 64324987412517) (lf 963870381587218462) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120885333) (lf 1080963973643763766) (lf 8120885333) (lf 8120885333)) (node (lf 1990771) (lf 138004547862608) (lf 1990771) (lf 1990771))) (node (node (lf 945853788350218387) (lf 5637693470) (lf 8560181070686570725444) (lf 945853788350218387)) (node (lf 516139) (lf 98962489376808) (lf 516139) (lf 516139)) (node (lf 843843) (lf 109957605916744) (lf 843843) (lf 843843)) (node (lf 135805995245751) (lf 140746615816200) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88858040197222780681601030) (lf 100066497658934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878649893058) (lf 819749695819005996) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266164902) (lf 138000520839195) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358887647) (lf 8560027921910960783380) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1153030367264423972) (lf 1089541)) (node (lf 97318524510375) (lf 139646433230915) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040845511) (lf 9298122879135705120814) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 1130511269750145062) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155211) (lf 3375473) (lf 891809488611885104) (lf 1155211)) (node (lf 103915996881045) (lf 112155823800350) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900407449786155080) (lf 9371864823832450269238) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 66528305913909) (lf 140754334629998) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117657878806662) (lf 10939269160) (lf 140753461166160) (lf 117657878806662)) (node (lf 8389140541) (lf 109956800512040) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 9372062992111659581512) (lf 1925283) (lf 1925283)) (node (lf 1693419988264583272) (lf 738667310071709708) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 57727112241189) (lf 131954482479168) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 918828888426643500) (lf 14430036103) (lf 14430036103)) (node (lf 136904835915977) (lf 1130537656016338952) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304291852528) (lf 828752501456273430) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 1153055656032239652) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 783720896249823262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052884082760) (lf 1135006070465888308) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1974385) (lf 1062946277337956400) (lf 1974385) (lf 1974385))) (node (node (lf 25840603750407) (lf 3309943) (lf 1153055656837546032) (lf 25840603750407)) (node (lf 11437512780695877238806) (lf 1144031961552699422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056403) (lf 109956800512064) (lf 2056403) (lf 2056403)) (node (lf 1135043461982863588) (lf 6494001586253917896712) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10551960982613777399830) (lf 136352529055784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 131948912214056) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 9298276018015710412876) (lf 15906709733) (lf 15906709733)) (node (lf 1153058410180968632) (lf 9076861010750892507148) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11745468587) (lf 109964249792584) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 1080958476085887020) (lf 7047028805) (lf 7047028805)) (node (lf 16040943787) (lf 1130538755796418572) (lf 16040943787) (lf 16040943787)) (node (lf 3211529) (lf 101165136740374) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 1071957877524906022) (lf 4765048839)) (node (lf 16174686381) (lf 95663149137950) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726246480931749908) (lf 1135006070466052148) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 1130512371275055172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171593) (lf 3473791) (lf 135252279214160) (lf 1171593)) (node (lf 9076653869361651925158) (lf 94563637493800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 117654187327552) (lf 6510338079) (lf 6510338079)) (node (lf 113039213253971786519593046) (lf 101164197216264) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 88255274378863047984037892) (lf 1080958479508570156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 1144052852273938472) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 1144052852273938516) (lf 7986864231) (lf 7986864231)) (node (lf 141304224719069) (lf 792711605111881742) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 90673421238059478307602444) (lf 1144026468625399884) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679563) (lf 8855256906177794457646) (lf 1679563) (lf 1679563)) (node (lf 110016824868412175078228012) (lf 138001058529300) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3359007) (lf 9002758795676143108132) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 140749837729828) (lf 1335429)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 8855355985369596788782) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 138001058660388) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1006739467) (lf 3211625) (lf 101166881570864) (lf 1006739467)) (node (lf 11363716799950764785684) (lf 109955995140126) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 712777) (lf 7527172402059630149686) (lf 712777) (lf 712777)) (node (lf 7986896947) (lf 17181925456) (lf 7986896947) (lf 7986896947))) (node (node (lf 12147925125) (lf 6442999838) (lf 1153049061109858372) (lf 12147925125)) (node (lf 1548467) (lf 100059853537320) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 1144024264971288648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 135805189939383) (lf 1153051256106614792) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 9297978762848117375020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 1130480481410842632) (lf 66528037642313) (lf 66528037642313)) (node (lf 9445881521099734106302) (lf 828759098391920660) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1098968476817162276) (lf 4630585349)) (node (lf 131404458762415) (lf 94560953106462) (lf 131404458762415) (lf 131404458762415)) (node (lf 130856783528134) (lf 1144009971320225838) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507192058031) (lf 1130533259983028262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758472331) (lf 3506545) (lf 1062946276331094064) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 1135019264605519902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 1116992771199762486) (lf 778315) (lf 778315)) (node (lf 112434676557187077582389332) (lf 1152998479547695112) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1543675913) (lf 109964249595944) (lf 9076870070726705397868) (lf 1543675913)) (node (lf 12685058221) (lf 1117002666804314152) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1117004865827668044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303956300009) (lf 9076536751577721241612) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 26940786647049) (lf 139651063988288) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899528773) (lf 9371864818334892130348) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 1130484879725854732) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195139) (lf 8560027923010472411158) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 792724799251415078) (lf 13221798021)) (node (lf 62125695688749) (lf 900814488306286622) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 900818887963639860) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 1130538758212337712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 1062957276547874884) (lf 1215997190170861574)) (node (lf 135802102669491) (lf 139646433230878) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 1144024264971190336) (lf 6510321749) (lf 6510321749)) (node (lf 1135041812513980596) (lf 8560036922513145774088) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 352291) (lf 139651063988264) (lf 352291) (lf 352291)) (node (lf 8523341855) (lf 1080981565829988392) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 1117010363385823316) (lf 16443613413) (lf 16443613413)) (node (lf 2072827) (lf 6125057700878335901710) (lf 2072827) (lf 2072827))) (node (node (lf 15772016811) (lf 112155823800355) (lf 15772016811) (lf 15772016811)) (node (lf 5436416009) (lf 9372062976718496792620) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478797) (lf 1130500273023090702) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178765) (lf 1107986673470193686) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 882796791798988838) (lf 13355786375)) (node (lf 7717953587) (lf 1135002771930857502) (lf 7717953587) (lf 7717953587)) (node (lf 7986667543) (lf 9298122882434240004148) (lf 7986667543) (lf 7986667543)) (node (lf 132507192074417) (lf 1130534361507938372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879424137) (lf 10939072542) (lf 1099005864776204392) (lf 11879424137)) (node (lf 9076653868811560468630) (lf 1116987273641295912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 136347495694400) (lf 1827031) (lf 1827031)) (node (lf 113039213253971785714155574) (lf 1098979473275912200) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 125906229502117) (lf 819750800632234030) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1144031961552781398) (lf 7986798631) (lf 7986798631)) (node (lf 9445872513900345000124) (lf 140749837549582) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130303739125925) (lf 10939531348) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 900815587818078254) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 1130531059751780372) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522847) (lf 7231916400593078714404) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 8781532974780047196196) (lf 1335431)) (node (lf 25841409253391) (lf 131954482479200) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 963865983540953134) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574827) (lf 1130531060825522212) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 909820592747806859) (lf 3195245) (lf 1098979475960266800) (lf 909820592747806859)) (node (lf 99517816152213) (lf 136347495432222) (lf 99517816152213) (lf 99517816152213)) (node (lf 794709) (lf 8855337975369133785142) (lf 794709) (lf 794709)) (node (lf 16577880275) (lf 1130538761970434152) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691241495) (lf 136352529055774) (lf 1044943972181082182) (lf 3691241495)) (node (lf 1564843) (lf 963870381587218472) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 9371909869724328706120) (lf 1876163) (lf 1876163)) (node (lf 9150697582724241866934) (lf 6051198665889813790732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005875298439) (lf 10939433024) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736542807803314182) (lf 1144008871808335916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205487820872) (lf 1130500272620437512) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304359002361) (lf 1098979474081218580) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 8781695104366632828964) (lf 2483200005)) (node (lf 131403384971407) (lf 112155286634526) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783495310) (lf 819754093865517108) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718443) (lf 140754334040102) (lf 17114718443) (lf 17114718443))) (node (node (lf 1417357) (lf 3228021) (lf 8781695110963702595632) (lf 1417357)) (node (lf 1499191) (lf 131948912214046) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 9150548930943806783542) (lf 1827037) (lf 1827037)) (node (lf 112434676557187076642734132) (lf 828744803935240200) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 153933104447496) (lf 10939433000) (lf 1153055660998295662) (lf 153933104447496)) (node (lf 16980091053) (lf 963882476215304232) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 8855401037858544992332) (lf 7047258181) (lf 7047258181)) (node (lf 141303956283577) (lf 828759097855049740) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10920688686960707141640) (lf 109962102210632) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57729796874311) (lf 1116987273641623596) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425608) (lf 138001058463756) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3318163) (lf 828759098526138390) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 9002803832771928522790) (lf 1543577607)) (node (lf 35737416605737) (lf 94564442800158) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 918833286473154612) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695729) (lf 16845832272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222791) (lf 3416479) (lf 1044943977549987910) (lf 11745222791)) (node (lf 101717107859607) (lf 1135043453861691422) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 1117004865827602496) (lf 8389369941) (lf 8389369941)) (node (lf 66528440377399) (lf 7231916385199915925512) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1400995) (lf 94568939257900) (lf 1400995) (lf 1400995)) (node (lf 139650796011694) (lf 131948912312360) (lf 139650796011694) (lf 139650796011694)) (node (lf 16443547813) (lf 136347495694420) (lf 16443547813) (lf 16443547813)) (node (lf 2072701) (lf 7305649321597894688782) (lf 2072701) (lf 2072701))) (node (node (lf 26941055082509) (lf 963882483530252364) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 7896017207143898185774) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 137998239399950) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162383) (lf 6494001601647080685604) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 1044926379995037734) (lf 11208417415)) (node (lf 12282405043) (lf 98962489376798) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 1144013269855109172) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419347121) (lf 138001997496390) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1204243) (lf 100066497314846) (lf 140753327554668) (lf 1204243)) (node (lf 136351858475188) (lf 900815587817930792) (lf 136351858475188) (lf 136351858475188)) (node (lf 1585320401457348688) (lf 1135043453861691456) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672231) (lf 882780299124572168) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1026919682631049378) (lf 107214061436974) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943860034904130) (lf 7527082324569524437036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257863) (lf 1117024657037197408) (lf 15638257863) (lf 15638257863)) (node (lf 69826975227999) (lf 1153052356020912142) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 103915728511117) (lf 136350381572180) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710789) (lf 1080959575597252654) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 1130493676490096662) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309861) (lf 8707655926492527198244) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 882806693040783396) (lf 548869)) (node (lf 130303739076749) (lf 117654187327555) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 900815588623450158) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 1130512368188047382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2751537157) (lf 3539297) (lf 9076861025044543668262) (lf 2751537157)) (node (lf 16308920467) (lf 900819985864507422) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553853078) (lf 918834384642506806) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153054011731837104) (lf 1130538759688732742) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161191059) (lf 112163272884254) (lf 140753864425588) (lf 14161191059)) (node (lf 499763) (lf 1144009971319816232) (lf 499763) (lf 499763)) (node (lf 827427) (lf 8855355999663247949896) (lf 827427) (lf 827427)) (node (lf 136905775308983) (lf 1153030365385375752) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30239724216359) (lf 107214464090164) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 9371756731943835041836) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 1144052852273938528) (lf 16577781959) (lf 16577781959)) (node (lf 115457101795695841518534718) (lf 7231862348601457147924) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3359031) (lf 8707755005684329529380) (lf 1335443)) (node (lf 91277957880799342247591950) (lf 138546787385411) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040681671) (lf 1144009971320127534) (lf 16040681671) (lf 16040681671)) (node (lf 13503521126143666995246) (lf 140754334023716) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 8560172052492199690288) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 1117002666804314142) (lf 101716973625493) (lf 101716973625493)) (node (lf 794697) (lf 918834385984782390) (lf 794697) (lf 794697)) (node (lf 68727329415221) (lf 140754334613612) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145171) (lf 94568939094056) (lf 140753058463824) (lf 118209782145171)) (node (lf 1126004373065187498) (lf 6442975272) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892515) (lf 9150666034429723279432) (lf 1892515) (lf 1892515)) (node (lf 8121147509) (lf 828752500785184780) (lf 8121147509) (lf 8121147509))) (node (node (lf 8486322024707295297670) (lf 6442999872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 8855337969871575646252) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 1130531058946473992) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 1157564759124410608) (lf 1153051256911921172) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 9076870031144286797860) (lf 11074084997)) (node (lf 8781442908838841073806) (lf 136347495235614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 963869282075672628) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 1130512369932877872) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758734477) (lf 3211639) (lf 9003083061446384140336) (lf 13758734477)) (node (lf 11437260579116744491030) (lf 1080981565829988382) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827019) (lf 1144014369366736950) (lf 1827019) (lf 1827019)) (node (lf 139104933028021) (lf 8707601867903835865096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1548429) (lf 13087014952) (lf 1548429) (lf 1548429)) (node (lf 4362592287) (lf 1144026463994478632) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 1144026463994642508) (lf 7852564549) (lf 7852564549)) (node (lf 1153058410315284664) (lf 1098979473544347660) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3154485291) (lf 963880277192015939) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 9150548925446248644652) (lf 5436416069) (lf 5436416069)) (node (lf 15906726091) (lf 1130533258238197772) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 9076590800270807924758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3260753) (lf 101166210482214) (lf 4764852231)) (node (lf 11879702701) (lf 95661806960670) (lf 11879702701) (lf 11879702701)) (node (lf 5704818709) (lf 98962489638964) (lf 5704818709) (lf 5704818709)) (node (lf 13577312605488510795824) (lf 138005219573878) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722761) (lf 3383707) (lf 129754720993360) (lf 9597722761)) (node (lf 135802505322663) (lf 819749693805658152) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 136347495596096) (lf 1826911) (lf 1826911)) (node (lf 65428660084791) (lf 1153018270757289992) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 55528357437477) (lf 94568939520044) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926223028272) (lf 1144046255204073512) (lf 175926223028272) (lf 175926223028272)) (node (lf 7986815079) (lf 1144046255204073556) (lf 7986815079) (lf 7986815079)) (node (lf 14020088513050138345532) (lf 1153011674090078222) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 90673421238059478307651620) (lf 1080976071694614604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044945627757707400) (lf 7527091332868290822190) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 1130493676355878932) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326223) (lf 8560036937906308562980) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 1062950678135930916) (lf 1106053)) (node (lf 8707709976289488486540) (lf 1117010366271782998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 918829987132964910) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167116) (lf 140754333909014) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13490004101) (lf 3260771) (lf 1153056755678101542) (lf 13490004101)) (node (lf 64324987297813) (lf 100062001020958) (lf 64324987297813) (lf 64324987297813)) (node (lf 712789) (lf 1116992771199598646) (lf 712789) (lf 712789)) (node (lf 7986913395) (lf 138004682096720) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 117658683621406) (lf 1153030369411907652) (lf 1220629)) (node (lf 417835) (lf 1080962874132037672) (lf 417835) (lf 417835)) (node (lf 843811) (lf 1080973869248577608) (lf 843811) (lf 843811)) (node (lf 140204310323415) (lf 8707908112678497615880) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811120685952419553314) (lf 100062001127478) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 918844288368394372) (lf 7896026213243641315372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 16844980251) (lf 1908841) (lf 1908841)) (node (lf 141304358887615) (lf 9002749779680795328532) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3391803) (lf 1044925280483409956) (lf 872488965)) (node (lf 105015240155303) (lf 139651063988320) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966907023) (lf 1080959575597514798) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 1130512369261789222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988683) (lf 3408241) (lf 8560181059691454447664) (lf 11610988683)) (node (lf 134702322458773) (lf 963882476215304222) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 963870381587464246) (lf 778333) (lf 778333)) (node (lf 68727329300565) (lf 1130538762775740532) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117659959222418) (lf 109955994943523) (lf 8781713156148537688168) (lf 117659959222418)) (node (lf 4094074925) (lf 963880277192015912) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 963882476215369804) (lf 1990851) (lf 1990851)) (node (lf 141303956300021) (lf 8560027917512914272268) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 26940786663433) (lf 136350381572160) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 8855355984270085161004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 1130538755527983112) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304157634800) (lf 7231862349700968775702) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 1153056755543883812) (lf 13221601413)) (node (lf 1450033) (lf 810742494416699422) (lf 1450033) (lf 1450033)) (node (lf 1513271053890756684) (lf 1144013269854847028) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856946281) (lf 1130533260654116912) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961448981879698046982) (lf 3342711) (lf 1153056756349190192) (lf 9961448981879698046982)) (node (lf 11437512784544503480342) (lf 131948912312350) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056395) (lf 963880277192015936) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513076) (lf 828753600028393480) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613777399822) (lf 138549404860456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 138546787287080) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 9372062994310682837068) (lf 16443580645) (lf 16443580645)) (node (lf 2056315) (lf 1153052355886694412) (lf 2056315) (lf 2056315))) (node (node (lf 11611234443) (lf 1117002669690388552) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 1116987273641721900) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 140754333827084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227913) (lf 1044936278686892054) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 1098979475289178150) (lf 9597689991)) (node (lf 131953275027628) (lf 963865983540641822) (lf 131953275027628) (lf 131953275027628)) (node (lf 1761367) (lf 963869282746941492) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 138001863278660) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11879440521) (lf 3506559) (lf 17181376592) (lf 11879440521)) (node (lf 9076653869361651925142) (lf 963864884028997672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604055) (lf 1135024762163740736) (lf 8523604055) (lf 8523604055)) (node (lf 113039213253971786519593014) (lf 1044936277747367944) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 88255274414891845003001860) (lf 1116987276527599660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 6715398563727063498796) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1080981565830070358) (lf 7449927751) (lf 7449927751)) (node (lf 141304224653501) (lf 9076590795872761413646) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 97318390292645) (lf 117658683621460) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 9150404811357684154414) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 1130511268542185492) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408159) (lf 9076545771971115532324) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 7305793448880598712356) (lf 1597573)) (node (lf 26941189316623) (lf 1144031964036055126) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 9150503890549486485550) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1130511269615927332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 3228009) (lf 1044936280431722544) (lf 9597722763)) (node (lf 11363716799950764670996) (lf 5637668894) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 991319) (lf 900819986669961270) (lf 991319) (lf 991319)) (node (lf 16577896691) (lf 1130533264412213352) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966046916740) (lf 13087014942) (lf 9076861041537218084932) (lf 98966046916740)) (node (lf 1548459) (lf 900819985864507432) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 963880277863219272) (lf 1892581) (lf 1892581)) (node (lf 9372063017957968363734) (lf 1153052355618258952) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100617059360903) (lf 109962102112320) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 963864884029161516) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1130481580922486792) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445881521099733975230) (lf 8707655917696434176020) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1107975676206120996) (lf 1409392645)) (node (lf 131403519221903) (lf 95660598951966) (lf 131403519221903) (lf 131403519221903)) (node (lf 122059348295822) (lf 9150666020136072118318) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114734831) (lf 1130534359494672422) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155205) (lf 3539313) (lf 1071953475720052784) (lf 1155205)) (node (lf 9002839869819446395028) (lf 1144026463994478622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007711) (lf 1135007169977679926) (lf 1007711) (lf 1007711)) (node (lf 112434676557187077582389300) (lf 828740405888663560) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 188437) (lf 112155286634531) (lf 9076897092324469669996) (lf 188437)) (node (lf 1548469) (lf 1135017065582231592) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 1135019264605585484) (lf 1876069) (lf 1876069)) (node (lf 141303956299961) (lf 1153011673955860492) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 57727649128485) (lf 918844280247222307) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259987013) (lf 963864884029325356) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 1130493675819008012) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3219847) (lf 8781388851895389683734) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 8560081975002093977638) (lf 7231862348606289805445)) (node (lf 35737416622121) (lf 918828887084204062) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 9150485879449511854132) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 140754334122032) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 1098986073566904388) (lf 9961448981879698046982)) (node (lf 105015777091751) (lf 1117024657037197342) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 112155823800384) (lf 6510321741) (lf 6510321741)) (node (lf 1135043461982748852) (lf 9076545756577952743432) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 417827) (lf 783720904101576748) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 1117010363385823272) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1135024762163740756) (lf 15906676933) (lf 15906676933)) (node (lf 2089211) (lf 6493992582353198022670) (lf 2089211) (lf 2089211))) (node (node (lf 8633859947400709554314) (lf 112155823800387) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 6715425586424339398702) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 138001058480142) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195149) (lf 140749837615126) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 8560172046994641551398) (lf 10134610055)) (node (lf 3691405331) (lf 1144009971319816222) (lf 3691405331) (lf 3691405331)) (node (lf 65426780905495) (lf 1080962874132398132) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363505) (lf 1130537660042870852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1450125) (lf 13086556190) (lf 140753059119208) (lf 1450125)) (node (lf 136901614297269) (lf 1144008871808172072) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114587351) (lf 138546787385408) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672243) (lf 1107986672530669576) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125905692565637) (lf 95668450885678) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 783720899605282860) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 9150666042126304673878) (lf 6912794663) (lf 6912794663)) (node (lf 9445872513899808129212) (lf 1071934784022380558) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103915728511141) (lf 6443139139) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 918829986595995694) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1130533258775068692) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178789) (lf 7305703376888051138596) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 9076680879959936892964) (lf 1597575)) (node (lf 61026049810471) (lf 136350381572192) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 95663954755630) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574823) (lf 1130533259848810532) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 3244397) (lf 1107986675215024176) (lf 1155085)) (node (lf 134702322573477) (lf 139646432968734) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120868937) (lf 9150485880549023481910) (lf 8120868937) (lf 8120868937)) (node (lf 9224480056519836713138) (lf 140754334580840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838725143) (lf 138549404860446) (lf 9076861042636729712710) (lf 5838725143)) (node (lf 2056383) (lf 100062001020968) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 1080973869248675912) (lf 1876131) (lf 1876131)) (node (lf 9372063017957162926262) (lf 6051207673089068548108) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 819750800901554310) (lf 5637693504) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 7527172396562072010796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820840) (lf 138001058430984) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304359002353) (lf 1107986673335975956) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 9076843009546522525732) (lf 4630683653)) (node (lf 131404458746023) (lf 5637472286) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978770662473870) (lf 819754094670823476) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773485231) (lf 101166881308699) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1679501) (lf 3277173) (lf 1153049059767681072) (lf 1679501)) (node (lf 30239992635415) (lf 136347495596062) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 9298122883533751631926) (lf 1810643) (lf 1810643)) (node (lf 139104933028083) (lf 6493992579054663139336) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 253979) (lf 13086916648) (lf 1153056760509939822) (lf 253979)) (node (lf 2072765) (lf 112156629106728) (lf 2072765) (lf 2072765)) (node (lf 7047258149) (lf 9371909871923351961676) (lf 7047258149) (lf 7047258149)) (node (lf 136905641238713) (lf 7231916387398939181068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10920940892388331929636) (lf 109956800512067) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535120453641) (lf 1135001672419541036) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465800) (lf 1130511268005314572) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326211) (lf 792716003158392854) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 9076590809066900946982) (lf 2617319431)) (node (lf 62125695672361) (lf 1080958476085461022) (lf 62125695672361) (lf 62125695672361)) (node (lf 16309182611) (lf 8855355988668131672116) (lf 16309182611) (lf 16309182611)) (node (lf 62129722499121) (lf 138004280049768) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171591) (lf 3441021) (lf 1071965575314260038) (lf 1171591)) (node (lf 135802102669479) (lf 1144050653250650142) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369933) (lf 1135019264605519936) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511255) (lf 7305703361494888349704) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1466531) (lf 918828892922937388) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 136347495694376) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369543845) (lf 138546787385428) (lf 15369543845) (lf 15369543845)) (node (lf 68727329366077) (lf 738668409583337486) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 59926672416805) (lf 112156629106723) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 810743596881182766) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 1130531059349127182) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211535) (lf 828753601907441700) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 1071947978161913894) (lf 13355901063)) (node (lf 12148170899) (lf 1080962874132037662) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 9298239976024551850036) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419314353) (lf 1130531063107223622) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1543675923) (lf 10939269150) (lf 1099009163311087726) (lf 1543675923)) (node (lf 136351858475188) (lf 95663149137960) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 1144050653250650176) (lf 843877) (lf 843877)) (node (lf 140204444672215) (lf 8560172030501967134728) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1026915284114751620) (lf 1144021519413788718) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926090784102505085681668) (lf 7896017206044386557996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 1135039055815114848) (lf 15638257831) (lf 15638257831)) (node (lf 69826975227967) (lf 828744804740546580) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 130304812916909) (lf 136347495596099) (lf 130304812916909) (lf 130304812916909)) (node (lf 42336231399437) (lf 1116988373153087534) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 1130494776001740822) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326245) (lf 8781442902787499622436) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p42006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x402c958d1d3255f04e47d952ad86da15cc238839ea55708cc8e741fd8d1e1bca0f8c1fd03e20c9a954c13b1f154a9e090839ea54b0e0c951d19510a54a8641a885aa53f003c00d929d8556045a94dc87b100d4a6691d8844a52f054c0c9926103220af481b8215252b16043c49233252714a4325528ba516022a948c5390b454a3e2d1928da3ea224a003c07d1fca01fc811857700ee3d7c0008005000e085c0c88809106a216c1cf846f08e204bc1709036a51700c47c5814124f14a2610c8190a50f14a4366528586d6151c2328382a5071f4c940c83510b6489a1cdc36d0735121e1ba83dd2409121624284c5090d49fe34b855b0a6949f62338382a2b70dcc8ad5261858a498293dc72b20160aac81a5279806600bc79652778ae611dc1cf527590f61f42939c07101210bce2c38075075d0bc6178831b05e549c62a7873f0b7949be0318095001949860a99260a4db011c935c075012149a6402926791921f82932c013001e04aa931c00f025949862b580690325497e34b87330e390aee37f8701025d0ade15d8315056d497609f875309d60d543c1914f0299496e27a83a308fd464e0409192a4b31454376888b11ae231a92bc4f90c6e1e4a8d1c35b2345313692a8c4d06662dea92ac32d06520cac5c24133898612f41ac8796825f04cc00d812ea4a71c048e852518ace14ec347859d1126235446286ee8daf0564026817a8da30fb421b46198dae146c36846158c32146430a524f91c220564598814a49b15a42d1524b838e08a2924c55f0305491e2e2864a85b71a5c2ad86ce85ab0b6c16a8326a48b0d5c1755243820604b2920c51721d3146432550e5a1ca43a432790e6a2af08a43a99156a47f20d444d523d8aae461291dc8d510a2489a0b6c1510072078c0b652398206045a91bc7570eaa1ea238fc6970da51c6e38d85230e3d42d685a90b70c9e42ca91ac15b034f16240d348eb859623ac415c8d3105548ce2c087890e3148c61b9855f072948be38c871705d21202916c8531177235c45d51dba3b6425a915c15d039e00aa908c061242148a62bb922786da0e7211ac2350f1e192a912c36d00da0e7a45fc8a7117d488e13e8326a443056c2c28534a43f22243e546e3877e1b8a90ec58500e6068a3fcc08b0ff2486e46b87cca433225c40ec8c91039485e2d0921583224836444889290d321ec434481b91aa206a371c6e3241a022a909d1f510c148461b6839d241f022c428920d91aa1f2a905ce530e4a3952904c7251d25481e1eb83bd1b45481602483928d3b14d43ac869d09a11b8e1b68153100221440c986e3073d480e2bc85b8a40305448c6817091a30d141b047c38f8623428ffc32d0ec547f612c818720ad47ee26c8760a3f30dac1c051f786da0e628fac8d510a147ce0a8816c8ec71d443b147618ea21d828f8c75106621d8a8f7c75923dd1e361b5853d07920e0234cc78d09a21a6436651ef8d3213428f6c53d079a168a8f5c75709ee1c4c3cb51e9827e0d3408e814ca3cf16d434551c5868a4712258c3330bce1d9a209c4fd06ca220c442883e881f103c2588412915f137c2ed88ae8eef13843bb51e587e61d6c27c863d0f320c742e751e38eaa1dd43bb86970aaa14d28f0c159008e157415481808f6f00343db87b4a3bf13f43c291dda29a21f23f5c8d30fd5476e394909ea3b30d6c3cd51d78cae15942d251d58a7e05b28e9c15b05ba06928e8c3590f29473e0ad857f0345473637985030b45472e2a785b8a3930a1419351c784fa0bb28e2c32d06c9470e0298116a383235444951bf820604c23cdc7570f3546f61b9815900aa00aa8ddc557082e0e52451c8d511451ef63de88c0a373157c02a8390a36f21ec42651b591ae1fe23ffc28b05f91f060828326845f1f043ff422d845e08b41934871914e21c28d9c4d1063205228d4c3ed08390a7e14f855d0d361b523f6d1a90fd946c630d82488f931fb43e4887d09f946be2c481a4a35b056c0d34109821204aa8d5c103025546a6473887ca34f073412451a5a31e13f28d1c75709f219243cc51a182b6162c0d3519f8f3a33da8cec849233723243ec489f9192227a8ccc6970d99465e3aa8776a32b235c42351938b1606928c8c89f11922122408c8dd1021463e46d887ea31b213443d87fc90df211c46b886ea29314548a488448f2b1d5c3ca518b908e235c44a51898d560cc43b251878b2e058c7fd51858b8a1842458c8b10ccd460e41288d311bd46060e682448b83128c59645bf8b7e145c2e048e58b021c62458c8e511ce22b23e2c7c5116145fe8a688d8a2fb0bd4190824ca2f705740af8326a2f3073410751778eaa0cf43068778a2eb165c334515d868645728b9d16106c545c68b08360a2df0cd41044ba9865a0cac5d4516d852a45ae41c882391ba208a8b4c37706f213428b3c27d22cb073419a8326a2c71d4435583610ec6458646d8838a2bf1e2484f515d84e60b2a8adc55b0725222646a880090830da41b347c78f8e21023d9c7b3111214528abd1570f094566114915791da20664598818902f239c40b5155820600aa457c6670ece22bc46dc8dd11b5454e41b915191ce1fb28a7c8ef0fe722143f9514d91ce23928a5c3350415452646a8888a28f0d941b4c8e511ce20da1b3c369060a0d9a8a2c13f09da0d1c0a6514386860d9a8a0c3f30869) (q (ReplayFast.packedGroup 6 0xb9c00380751d8601fc957400785ce016481790232016001c03880731f663f9498e80f9100d4c762bb87230e721cfc81b903508e64ab434782c525e9201e0398fe500de3d7c7fc821700b201c47d9857702a60db4239839f10a6216446b887b108e201c0ca82bd058a0bfc81b857b25aa406409b8f8b055640d4942803b263303cc7964007a05e402c9678006a5a703dc1084007a05e0b9c81193191fca15dc761900b00b24c6c0038ff925a604ec42c8f8b10f62334181830125f20aac15e9037206a11c434787270de5001e03b8f5f00b206bc960880111aa1f2c003808aa5a7408c9568381206e40cc2bd867525a54b060a981af25814c6e9578ec28a0f15442a7850720314c66761807d255d4c5e9838380a62b1a3c97a52f18a9a171433686128fb313fc91347bb826e3eca173c2e71d8640bc3dd92f10fb14c4e0ad9192a62349a4069530f8e0e0bc23ecc57d07be402c93892f70b7e16f481a90190c9a14dc2a6836b20620244016804500863e2c796846b08160e0c426884910f6232445087d9261e0784950530f8bd6029c2e1809525c91eee81792f10f754c2e04a930aa54b140c37952a181f23fe2937c70709091eee81182e71d8640bc80587bb1f664b249508fe48f770db403592a507c2406423980f31e5a00ec07c80ed1ff23d7c04a930f1fca15dc3dd8217073e046c9378854a61f01ac1b6815b0afe06940d182df042a40dc9839276a54b01ac1b68091002a00b40248045008640647c58f2d01fe03e40768ff91ebe1eec7f2857f034a16f493882df0a6e40d481b846b254a49da950c06d01f203b47fc8f5f042e0c042bb8153057a0b840ca903710124a84956526f91921f8406747bb8aee01b40a9836d012a085c93787bf0f761ed441a887b11ae216c40387df073e065409180cea61b0dcc1c9530ba60e4ab2984d227260f034c982d26710a94c0e26584c708fd4c060768f5ea5d7211c46b806d25d5206e40d8800a5874b0c81952d587c24b5297fc2e102614bf6265847ea5f710641ca528b86e6013c94552f590b24bd437952ed854a0c0a14dc2a505360c9a974c3ed08754b6e2e185eaa293170c8a452d38b7216fc2a883e4a57f08c48e752b586da0b1493b92cb25374a6c42c528b88320e42283c46b20690e062b7922685cf40bc1c092f105ce14dc95a8fe5035e3fe4283857d25ee16e480c867b0a8640c2283d28b05ce4ad47f281af1ff2402c2839022a5034a044044507a06e017c29b850709fe4b4c2bc9033255a216443d880725f64af615e8300a56f0aac17f528b85ce402c29b84ff0af64adc2de90310a8640641ed92ed20450b9e97882e68ddf1054268450d8dee14d2282c06125590b9e28292e90a190b9617282e7064d14368118061251613fc9414505a062150c80c92f7204614142bd92bc8a0b01848188541206a4a2c3e9883510b64ab481b86970a0a13fc3e987d1106a21ec42d8807073e4afc23784730a1a3f921c0d02f0dde0e0238fc3db0b751bbe97886ef0a9a4b6c2be871ea5b71bbc95b9037204601842b992db0afe15e47f29033035e402c7fc92ad10b221ec403830102a60af497dc195044203c47af488b91ae222c28a52f590f6233295bc54d0af616e433d8ff9035e402c7f282df258d1bbe97886eea56700d423292850d6a1ef63de884ca563235446246efa56215f481892f7203200d497d903725663f9402f81af20163fe437792f50b72153c81a87270d1e1194942884d10f623043ff86ba8ddf40dc2ba815306d60af495b85b90a32153c81a87270d1e4a14426887b1122201c4668515032a1bbc2e182150ef6192c81952b3a5664ac297dd00b02723ecc97cc2e106014bde2be83db25a94bd60d792f3a56e3fe2958d2b125e34b3c80552b1a0464ac480552ef85561b4a958d2b11fca15dc976c30100c20af409c813b1f663e2c170903706064ab423882ab10b240d443d87270d1e233437952eb90a648a2969c5b9256f19fc81c52b18afe4ac21c0d02f07024adc974900b0e7240dc9758fe502a6017c2ba92d30fa221ec4038193027204ec15e8fb323563e2a975c57d25614ba62be92daa5cf15342dc52e5a06610c47af52e38b8a184a970c2df03494b7e1b5803507054b7623782bd02614b6e2a6871ea5b315dc908471f8b7219e481c450d8e3a0ba47d94381a05e40c495b92b31fca017c80592d3259e1c7c3e688d7108e14341c08b34a5af11f4957471f8f9a235c42387230a1a4b5c1c0c3db20320dac01a838307024a14233871f081640d47c590371e5a0aac162804b24723eca96bc57d25ae40dc393927120694b5e391871f20324b562a885bc8e3f0dac38f52d386ea022c016803520320f6c968c5510725143602f81530f9a1f4446b887b108e201c0c9818d0a1a15d42b8903720664b441ed90190e3f00d41c1928508ce1c7c81a82ab1f154b462188f5f042e3fe433a85bea56715f495952cf8e8240e290dc1d5064d1bd690d88468de31bd428586f0a59b00d4942471f806a4a1481a854f0e3d4ade95b902ea597054c2bb8192a59315fc8e952c782b60692962c03124214b0e3399038a583085c0c852bf86da054c2bb8193073e0af4237871ca56f408c95a8fe500c24adc94552bda046018481b92ad2577214446a87cb25154ae642c929b03214ade3e9883510b648a295ac57f2567) (ReplayFast.packedGroup 6 0x14ec347859d0de6195c15e935d20654bb61c18e1b25da4d4c1c180ed08714d4e039815b243a161411d823f26a54d9619a922b04111eee1458116834b0e0c7f2807302b6001c811856920164d8c42c887b11321eec0d28585206640e4180873d01f240d47fc853b0cae16729b1c383252e40dc00390230ad20db41cf927708de4aa47d9529780e61bba940c0070ad206c490b85a1206619349409296a6c320d4404535f8f121c6a96ec15306da2004428819325ba0e7a9aec58503494d6e0d89359a6aa3fe29abc103005602fc27183f108414d5607c8382a6a706949a8c2d1064d48560d8815323ae086490a534f87da10829a2c0ed07054cf62c0933ca42f054c10c8657242d4cfe90685a0a66f17148a05281800e15a4940531d900221440c9839f057a11bc09747bb85ba1eea98dc4f723b14bce01f91ed231646ea96bd20d0b4546be0ad82e9235d473694685a09d871edc42947d1899612221c1cec3000e0e0c80591cd1ff2386c0d98fe50fa202042c5889b25ca3ecc09a93448fa3001c761838303663f9480587d11f1604e47d992d185ba01f48d552cf842a034a957c6f30a0616723e8cec3000e0e0c0d98fe502b6402c8e68ff90fa24cfc7d952a985ba04ba93cc15b05be16240d0523f81e210e2919c3ed0869226e0ad81a503460b4411647d1826a3b0a377c15b259d0e0e761800707b23b0c9198fe500be001c9198fe50ad60e0c1ba889b1d8648fc9a78f8b266e3ecc23c847b24f240643e886eea4f3001c8f687d1913221ec3e89278a4fb1ccc968523f800e1ca496b9036a4670e0c80592af1d8546ee1b5853d24f90e0e805889b08de3b0c003858f20460fa41b6856900c20e7c429885911ae21ec4238899266604ec81a8f8b070649348f6853720320e4e1b98392870704ec7c580070e461ca481b92d1203214f401a84a307051bbe02980071c36168c948853720620e548dd86ee91373b0c003900b24664c6c91f90370ace4aa4081931d00fe4b948df8fe5057a054c02f8193101220d444d92f2a63b001c91f90370b1e408c1f48471165d4aa69548ec2a47f4c6c80591cd1ff23b0c170934f1f1646fc02c807f20464c7491f534f82763b0a99bc1391d8548ce8058ec3000e1c8c394872b206e40d481c8697269e3f942b5805f02723ecc170925f2466161c819902325723d7c03b9336a65b0db4996534f8b120b7c92f534da3de13440858460a697041c268523f81ee48fa9a4c46b268f0dac1c1534582863e2a9a1c15303254bee02792fa873b0db415e839d25954d0619c8326a67f0b7403e91d3033e16141188438a573054c1c0822125714a0e2b49282873b202441a839ca67b1e2438b439d90b60e720d3c07d02b60ba40d352fb86e6001c2b4924d252214dc97d9030a63b1f4c41a92bd90b6001c95dc569244d4736761800703760f6495e846f2576408c805931d255e3f9409c8fb300fe11f481b872902763e2c8e6933b857a46aa8e6c56b02a6064c40488351136233c8e652afa5ca4aba99cc5010b414aee00383d903760db42b4806125760e7a999c53b0e56493295ec0071d860f640dd933320164c7409c8fb300fe4b947f2856b257a202441a889b02763e2c08191bf05c240dc39492f3a3da168c80c853b206a0aac8e152e582b64bca95ec0070ad6054c0dd819125ca4af299bd1bf25514cd6071802aa667001c761858f07d2001c0dd83d926632cbc2478b2ca65b11cc1cf528982a64a2298ec05f263a056c7f25327800e1c9481a932185560c0a98ec05f00ba3f947d992f385ba464a972c56b25814b8629e85650cae1682968c6970ab64bba967c58925c149e60a0923fa4f2022a817c76b0c1d20b63e9923f0b411f9e91f87d28a0f19248ec4007a05e402c967902f000e0ec42df92f3000e0ec49688ec30fce01d4817931f1f164bdc80c836b0afa141c4168090a5a3001c81792d10aa20f3c80c52d18fce0dd400383b1079e40641c992a8885f10bc26852c386ea01fc23e83aea57b086497251df8c4e1444379439380a60e4a452c4eb23bd1f9e817902306da4cb402c87e70e464b44761807100e63ecc7f2857720161ce439f9037206a11cc16288a4915719d42dd48a58d1e1bcc99388ca8fcf4cb402c902306da40bc9688ec300e201cc0378fb31fca3d7c0a985770fce15e42bd9033206e088423b82c526411f9e80587e71ff24af498e47e7a5a23b0c817800720460ec42de854d206216fc996806f1ebe01cc7f280711f66016496182170aee054c1b69331114a22ac464883510aa20143f383a1032a048c06a531da0464cb49688ec300e63f942bb815300de3d7c02c8007076240bc2df864d0cea19ec81990310442170c98e8194a663170c3298626a5a34cb4007801f2046001c1d8902f07724b4480c489d91ae2272990d321032910f61f684d0887310e4263843ca65f151c23586baa65b408c00383b107860ed4761932ba0324ca60248090a64f229c42b83a08fbb23543ee532591922292426c1e10a86102c96d4507800e0ec481785bf0c9a16f429b854d206207842058507109a21ec45085eb0b864b0a991c81b04c94c86404883510b60e8298fc04501214c763138809106a22aa283c551203214dc283803f07094c6610b8191100a23243f080d3012a4c62416c0431e59201e473882d06210b9e1d88090800f))) (q (ReplayFast.packedGroup 6 0x19547ab91d51ec94b76033903310aa499c06880d5012a085c79252cba04a3f8c0d88ff6a59349cc00992c380e204b2960cf2308063f8295fd18b25214af69069290a573401c2018f26a56b0f4c1e3901aa5674a4429e803f112a46549a352a7a2a20532950c3f708994a7603282170ad6064294dc45110d321a444c52918a7a1682947c583075d4a2e2b48661244e4a069098450a4ff0f4c7b0527d8cc2196481e527ba06649de94d9192a4d3100c3c651eba3d640ca92fc5570721495e01b87b6a4a3198432f903aa49313142658436a4630d5c176522f87ea00aa914c55126194876056802aa42f40cc2bb821723d548560699269032148162389002a3d7216c9b08190a3ab08cc8e9c585034547061e383bb202d235e25e88d6a3734c440ca51af9fee19848125189857a04ba81cc3d307764092473c58b075d23762be83ae91af130421b46e38aea1b8a46ad1692699234e2c4922e91970f3c95948af8ea222ba404c56b101123262b59214916715bc95c48a780aa48c2448c72524a1223e1e09332909b194c426488d80be4b02442c37324fd220e03692b490f70db493b42358cee08d243cc15123a912c63a884b0829704fc0a5414f827e053a3b4c7510ed105c60a8817082df05440b7437d86d60df21bfc36b06fd0e161b58384829b04fc0a6419582a606520c6c15303190e7e1b6839e8323054c0c8418f82a6063a3c0c7530f011e1e3a987868f071d4c3c148778ea246223b2c7510ec90e861b683a08ecf1d443b347858ea61e12421c3cd20711fd642187f4905f22144174835910a220a3dfc8350f7d1f6e41a87da8fa720d43e9445990f6116242cc87b10b11f9643d87e4901b22cc406482591a6209240fc8dd103d1ee646e87b890bf237442f483191ce20c2413c8e7104d21d645388ca90cb2324432427b91ae09ea3ebc8d70fad1ec646a87b08a2b224428a4873911e1452435c88d0a2912ee43c84ba906321cc25d482f90ee12ea40fc875097511664358458862320c418847b9905e0c4213dc81f04f500363dc800c8f631ec400647bf8f7e00328d0c5290c210e060338380a32701b496542f386ea0bca282c3c30a0945de0ac9248a06f056c90e416d8a8a05b281ac75724ad40ce03692288eef1d543bb502380fa474a34fc7590d3d075e0ae81d68f271d5c3c947978eae1e5a3ccc7570f31068e0ad81a28343056c0d0418382b2060a0c0c159030105f60ac817c82ff05640bf419f82b6067a1c7c373071d0e561b983948b9f1d6c2e747758eaa1dd23b9c7550ee51dc63aa8770875f0dd41d7428982be0a22230c37908c105ee0ac817a8ef31d543bc439186e60e421c6c3730719406603e91ae8a0f13e4283500b8b0e4b0a7fcc07d25913f9603c92be9f670d648f54f8b810246827afc3732371211e27091768707019c0368f54834b0c8418e82ec800f0e0c0039023034a019c98043998ad20db49478398824b0dcc9024007908e049400392e520153cb63ee8844800f3f94003935b000e0e0c79683dd20320ec47f2856b024a4bcc7c581030706049403883a302593cb67f2800726b6001c2b58383024a01c47969019079a4bcc98f8f8a9e5b0e0c0928e1b80e24ca2462c3cd25e5211e09280070e521cac8059037206a11f42c382e124bd064e2b5815325ae064a109c07302b608c40d1420d841a0c5c10948338e0e1d223f4c4c10875144e31d8684824b0e0c7d9812500c64c02092c3830a2601cc7d981a5026e3e2c98f80f907620f740928ff88a273ecc1c18fe501f23fe49a285131ebd1f86327859c8f6b12ec188883310ed144e00381b1070601a42b581532631049600390190a7a0dac0d2815b0706402c8c982bd1f664a5c81b84750e52159c70d81371f1603cc79680ed00763d7c04a81250236144c2ce86572066050c9a94513912a224c46b88d50f6a231400685130de504967d98383034a01d480581371f1603cc796804501da3d7c04a803b02b6162c0d1821523260af494b903708ea033c3ef87e111ae232442387e9250a049481a80fd253946ee04a80d2a2cf18ec3445039807e46ea404c1b1242d069640481a50e46001c805872925f240da818c5c50c1d20267d98809026e3e2a404d3592046001c1e08fb3034a1c8c811800720623f940d892b5206e202429b853b206a1a5c93d86d29013408c00381b1034a1c8c2b4836d257a20d440492cb02420e7c42c887b11324a0481c5031834a402c3918383252e4c9c81b46998ad24b748e0924c834b4d540039023078206942b48e1b1ff206c490a903324fa3e2c97990192016459c46a88930b4616949489333207214dc3269031206a1dac2e2873d0c1e1e9c20b84150d31459e0d280071ff206c48b38fb320460f040a9856906da4c7293ec383034a001c7fc81b122ce3ecc03890230ad20f0490a9033008a040c96e88d51126168c2d2929123da4ccc81c85370c9a40c480c90350ed617141b98611022e4bec9b25167800e408c1e081a5026e200495a8f8b201614ec29e9037206a49f480c48518aae4a2a400c1530ad20db4926889311aa200442892a7032523361ab9166834b001c81183831fca01cc0d283b1076e4caa419c885106506961c18fe5000e408c2b481a51f16402c94b9363206e216443d8899119a11c497692a107064a5c81b807302b6001c81c873d206a) (q (ReplayFast.packedGroup 6 0x216c9b0885524ce15dc033839701f2164c10b80d5032a462408e936a8b2703e406783b10b4e001c7fd839701fa4dac1f185930e521cac80190011f1e40122c9c04908e60ec481980671fe647d44498577072e4bcc4598ffd0aae485c7f99005076247d444992f31ffa215493380f31e4a025406982211ffe171433785931aee167439e853b2001164e80285931fc5485e9ad83f707293f8e326855710a622ec3eb844501520764308849d0eba1dac6aa90010e6e1ad4347900281fb40cc429815300ce0db403880f31e4a0254921812d1f0603f492b45a781f2033c1d880070b4e3f747f183df07ba3f9c0798fe10cc24b047919215889a4ad466751c18a86025401d81e11547029c8ce91f88fbf124c5aa45a7800e033c07c91c10b4e0f8480b8ff707622a8c10b80650fbd169e7fb83b1204a4b2c8d792150b4e4a7439188891126168429d902920121ca41818301242e0aac1708f89026e4daa8e0c3b107be0f74079806526de4de42b581b10cc24a748e08889012a224c9488f28a6f3085c032901b1e5e1f7e04a803b0806034c3ef87dd232a1f5c43091f9014e113427f825f23814dbe7fa8f250806025401d8ffb199e4db6424919b014946268c48194a6d315e42a6866d0b71169e9658ff70b4e40923c6c4010f194d7e95a844ca6b740cc909844aa6ab0d64193531d8aae183a979c5390cb6167295ec36506d21e12947cf1f026e3c728e6c843239949fe1b58095080649fc422837ea4ff1ec407e812c9f1b3e347da4f879f0e3eba8e6cccf1e393e3e7c784389167018c4598fdd1fc619848e648b380c6169c7fb8883116649ec90b8fff057a401439b935ea42f01948159217200549a694e8661257947362b4936c8b4f4a7433088890b4d40e6913865523993e3e34b872f267924be44981fda3ea40ca067c007259240e40fe807311ce033c7a98f5d0122012402180451eb63c6c4978f8f1ec124be035935a819f001c964903903fa01cc47380cf012200b402480430afe068c10a8383008a3e3c4974f2d81a63cb41bf4f8f8afe3e1c934927108e604dc68584651f1d49a609b8f84925f018c80b8f2b1f12402404a931d24e2034c81487df08d6151c8ca838487073ec47d78f1f00ce025420192f301a5033e0fe807311ce40e496480070706018c048802d0092010c02280cf01f224bc7c392691f1b04dc7c652698ad21984913885310aa465443284510a7a12749a34f87826e3e1a497cffb1fea4d6c79240cf80c6409480b8f2b1f120dac6678403012a03fc42288490fba1ec48cd89c3125e029c08f80cf01f209447fb4ccf807649a21c1c07311ce0244024804326a907f666780f91eae07f49958f5d25923d4c81c800701e63c6c93f8383057a0bca93fc3f7080649fc7ad4ccf83fa40e4964800701f2333c033928f1f523f749b480f31e4602549b780d126eb499c42a937388e60e6a9b7c09500ce0db408d811f13860e6c42988550f6e499c432803b01a63f8412c92a124fd4a3e6678067000e0db4964903903fa03e499581530aee40cc429885510b621949b0928f01e64b7408e811b087206542bc821701963c943db803b1fea154493f85bb07ee4d8e326844ca673151c9a3528fa066215493380671f56085c06980951a3303cc78f4ccf83fa4cac7f180f91fee085c9648fb100c6001c81c900901e63cac04a931d01a61f74430844d0c9a40b43a085be954703cc79542f385e62a8c08e8c9885e7048408f8a8683fb40e496481fd1ea63d547b080f91eae06c49b441fda0724b2400382f301f203cc9b5806326d24b2c9b281fd1fce3c8c7ee8569012a1984913885524ce219406880d3089a047c12883f72582101c68c8ba300923fa42ff839083fb0db40318153242a40cc96e885310ae216c08e811b023e21d49b08195042e032c7fd8f250f6e4d8c0168ff522b640043958d1b200a1cdc0fe9002900b11342d083f726dd0bce81c92c9000e01d4179928f075e158c048804501f220149b4933926e6333c12e8257174630240e68246a6e704dc7c15339a6e64dd40d89338a6eb11d481f537388ea400a402cfb51f5220140d88faaa6d32cbc08f8a3aa67311d47f75329842e0642402cfb51f523edc03282210caa06444028889264a224c99c8626a64f0c4c17a400d801a034a98ec3f70806405c93fc0490aa20e4290ac56b0aee40928e0c217242940e600391c1207249fc99583bb1eb947068e08049237301cc0485039800e4704964932726e640e498e80f901e64da49948095077615449bb80631fc6085c9ba902b058a46e29bbc57b0e7216f29bac5630aea16f439c902aa64f001c9939373a3824dc6024926aa6df14dc1c8536da44e4a342d2536b9f5201947d88fb51f5606c490b536987763fda9b3c15b0b0a4b1c015828302194d968068fdf03623fca006d26700194d8e01d856924d24d76951839ea6b700ec934856925314d6603991d4a6ab3c7c7da8fb11f5e15a4033803b253249a29a6c47308ea40aa95ac865109147068e0807511ba4ad22d3c8930b4b169c27f85a4a68b11cc78f53338aae4d3a995c07511b94ca61dd8f2aa64f0eec804531d87763ec298cc3f1013945f61ab917ca6030c8417a438387063d5493d90330aee215442d886526c2113412c8194a5f7100c8fc52f38fbe499c8ca88550fb31f648fc52ed8cc2) (ReplayFast.packedGroup 6 0x4bac9a34f2b8ad6039c7a683830cc203bc8614f29a256445c7958f7b1e5e3ca23ddc0410f7605ba797c56b24d13cae0d88f2981f2430a78fc03b012a100c6678f1da33a029a212c56b0366064220fc41f0982109278dc57700da08648f54d198b1603840d148058c0a1a122c9d1a907da12f421a450f8ad20ef4913885523ea21944498804848309048e94383a57e333a174c06b2659035635f8534819f0ba406a80cf07063d4c28784391ba24d4c09b81431ea1143e1748f588a031a3c94286f310ea212a1c1c2e901aa033c03984390b0a4b1c16e8f58819f0ba406a80cf0762001c1ef83dd1ec23d6c03980f31e36100c667884910ca4bb422642e981aa0ba406783e107be0ec4003850f0b2601cc2bf81a3042a03cc280806707064d1478f839b10a621548ca926701a604dc0018f1d250a3ccc793873f26410e0e03380950076034c9ba83828a03019c2808f8f260a0e6a2c9c50f000e0354174807301e615fc0d18215019e0f841d88ff92032164c9218f2700ce025401d80d31f0e499c2338855255a3e422c9c0671e524c2c80f450f81aa0ba406783e107be405c03980f31e5600ec0038403012a15fc0d18215076210e4955823b1fee4704813866d0b8a4da42878fb100c63e1c23290290e7640b2287c54d00e603cc1ef8f2b07c2405c70c857f03464b1c1ab83b1000e0b8c19381430076100c7c4846706fe2124816919b0ede029c0ec86108a0311cc7d742e981aa033c1d88593072e019c174929701e6140481f8f2f0ae60254913885524ce034c10a9037087114062c980cf05d20354954800700ce0ec42b4922710aa499c079929701f23e3428785011e6202547c080d31a32085481b4f318e523cd268cc729208d14060338569244e47d4449885710ea21549929267252e01cc2ce85010a0634647988585206e4b1c10a82bd01a6025479a93450de53cc6033922710ae21d442a9267208e3cc47db8471012a1bcc08e80d08a1f019c2b4922723ea224c42b887510aa499c039850f240a400c792859d012a140c06986f3042a0af40cf4f8d8cc222a47929037012a4b3a796c09500763cb27c3c0951e5b100c7964d3d8076100c3ecc44d10c621848ca91f50fb11f8e2808d18883310641ca42e98fc6164c03380d500e6033c1d88d3d1ff603cc79780951f0240f42c281a3258e0854069926710aa0e6c9568473207e0ba47da4f8180ce0e0410d93069bfb040c8e14d3d8b26033c03380d500e60ec42b4922710aa499c69e858501e6068c10a80d3012a3c9a69ec397087122a633086551ffd1f8e2c9839701aa01cc8ea84388f6f09f415846278b12068a2c9c00701f222a42c99025235e03540798f2b012a033c1d88439252e40ac394856700e6161481b92c7042a0af416e8fb100c64d3406987e30fba21d444992ae8b27033c04780f911520354039858b252e068c283931305a20b5c15e92e5019e0f741ba800701e60ec49b78fa90b2618ec11d8d3d0f6e001c3138f8c9a7b001c2618db71c4a37f470b91a9080611d469e47b782860c9a313cf87239a2124432844d08064a3a2c9c215000e01cc079815b1f02164c80d8f2f0076189a2c9c0f3252e164c39187290e564c8482545938b263e3c29e87b7112a224c8ca88a32562333c78f8f351e6211d42b391de8c4f3cbc20186269f531934330925124fa387411d8fa89153402406a931300e6162c0d18357042a033c1ee837501f2056c1d88007011e03cc4548e1d20363fec797803b0806470481d8627084e08ec324863b013a00ac1418fa9864e41043b787aa8c4f40f493e844d10c621848ca88a323f2140427f86269153033c1d880071152198480392b9242a3c9a3efc5a50fbe4a6a7c7cfaf1e52018c8dd48a99fea3c9404a8ccf0076100c9b647e583aa14d22c9c7dd0fca224c45485929f03092419081d3005604347b2c4c5099610ea7b1c1411e493d768c585a49eab22542ce4f23a426489a68cc21b0c4d22ce290860e8133173404c81d68b27164c29e87b78b3a15942b39011252e411a2c9d01d0aca189c280859d0e52401c94b901e8a1f1ca47f99297200503f6421918b0b39035606a8f55000e033c07c850f1eba3d5c1d885930f6e3d841f08f5b20662154432844d080603f23dbc3b10b2606c4819927b23ea0af444985a51eb2169e39183008b27198432f86591ec23d8c7b38f6526d21d047ac450f9eae0ec41ef83dd1ec23d6c2b581b10cc24a4444a9195199e03f60798f1a81ab001c07c80d51fba169c03380cf0762143c7d484730736214c42a87d724ce219407e83e101e63f8479192c1012a00ec22680a704aa034a07ec0cf0762169c00380d501f20e5c7f38ff101fa1ca43958fef1f1e3fb207ecfdd1fce03f404a80f31e45143e1d8807101e63c8c04a850f07c23f9c07e87231fbe1ca497c8fee8a1f3c8c0338fe1258200ec9218f8108ce49fc1bf850f253103f603385690cc2489c42a91f524ce219444980d3089a4bcc2ce821b07ee3fa429b853b1fd63fc42e28fed0cde40ba06ac5a700ce033c1d8903310b64d842bb80fd042e065442a926701aa04742d38067019e0ec4819885b26c215dc07e821710aa499c06980952312346207ec5a701f2033c1d880fd1f56164c1f08ff501e640cc429815300ce0db496e8f25012a00ec08d87b68b27033c1d885a72066)))) (q (q (ReplayFast.packedGroup 6 0x40a622683f70806445c217c551205110a6214842ea51315c4944529b81d24a2e7c490c3226a080c7898f7b00b6086c94d87dd01a602547a681411ef643ec1018f13226a3e24861929b11124a2c8438ff91fcd4a6e87d929b04063c4c02d822d0f964674045504b8406412c789529b84063c4c01680330062410c7d292998aa64a3e1538180a51715c444651898a9647e27f2c571005e46227c4c0f71e9a08b489a82031e2644ac1ea929921f603dc1168fe51f12409c97b4f89a2563d341018f13222e107c1e58f88a42f409c87d4fe5a42e410c89583b104063c4c07b8f4d005e3f94116913501161f348ca927f2536445a93fc54b25f5485e1018f1301ee3d34116919d24fe44ac9459117233a485c2a982031e2603dc7a6802f1fca08b4201808b0f9a09b48ca85b923f2151c89d873b226d4a2e8ce92170aa603dc7a6822d226a080c789928b251e4a6e1ed9299a23e49ee2b7927aa51f09b42dd528ba33a03dc7a6822d04063c4c93fc5630afa447c93dc02f242149a61f785cea4af15f42dd521984fa0bba90bc55302fe01448dd4fe584063c4c02f805b210e3f947bd41fd83fa1f2a902c551222d46ee8dd8fa4a3bf15c402f91898442022c817d21f032108b689a902f04593f9e7f38fd8a05f462489882031e26411c84381ab2086014481751cd857a0be28ddc20302763c4a823c203208e3c4a8c4c00f04063c4c0d981bb0372421c87d90c320860154028804d222e3e947a683d12312447c03091bb1fb20b740cf821504623dec04a9316a377080c09a8f12a313080c78990fb0366421c97281351fb140469a49136845b44d48088f4d231208b28d7d017223d46761018f1307aa44aa8c4c20301123c4a825c3cb225508b61018f13045a44c481e90430356421c823d0fb1ff204e47ec503d8aa6060481e90faa07f01f47c7503d84063c4c153902f82763e9244dc2031e2604d487d82a71f4908b61018f13005e3a940d981bb0372421c87d90c3208608b4040807d00f2447c7ec8f7b026a02541c08fa510a60a9c3eb817b03b2028a116d02b1136145c0c0817f053207bc116832705ae067a815c1f7054605ea814c3db0721409e3a0913aa04b162c0d1501f830205fc151901d83de0c9a808c2031e26404482181b501ee430a80bc3bf225540461018f1321f6404484381b3035e430c89881f91fd540461018f131d4a3ebc80890c29f5f3ebc0fc817f0dae145c28c8299113608b400c81a103ae0b5c1935011837644c42a98ff903023f641538fe7826a3e927d7c2a31f5d3f8e432844c9f13100c5954f31a3f2462c2d04f29807207748f94f1f82823d32551c55d03011f7e13e835705dd080e87d8f311546410c1018f29210e0a9c9728f8884073ca484380f91fce44c4798901122560f7488b80751546410c0238ea502f607643ef868504823dec87d935304063c7c7a64f2b84ca48642d24f299e6240441ee8fe722623f8c7958f289e5b12f424147df9e6240441ee91171546410c02381810aba44dc2328fe722621cac28b817b01f2430c89586611fc601d475283a30fbe06c487d908725ca4c4c0d18d191fb20b4416b8215039a3dec031832704063cb47a650119e6201d455190431fff011c0484fef866a45e27f3cf3100ea2a8c821804707be02427f1cf3100ea2a8c82182e7808e0b9a798c0f31fc62a8c82180471e9a3cc40c083351fcd3cc688f8fef22620f042b48f311546410c023855f0aba445c89b803b250a21148fa82e924e63f627f3cfe301f245e488f8fef22620f047988aa32086011c86191b9210e3f9c0d8821715f93fbe88f8fef077644aa7f7cfe722562a8c82180470aa63cc488f80f901e6019c8618f4d012a3e0489a85790b76193469e930d222d3f8e798911f1546410c02380f9218603b40798f7b22563d3403383bb1fc644c47f5c55302fd3f8e2b48661244e34f442a911710ca4a847af4f31a23e3f8c0468aa32086011c75283e31f1e154c843818121f63f8c88b83b11546410c8f082a7226e3e942a3803f1e613f9e0768f7a9fc70ec45519043008e03e48618ea50abe0f840c0817f22620cd42b480ed1ef6019c9138859113203cc7f18f4d0362025487d90871f024d4c89a4fe39546410c447913723c243ea7dad1b5112a1682551c0ed225603e48618fe31fb23ed47bd8aa302c23f9c0798f4d041a07747f5911f0776386c1f08493095244c429f83989fd70f74253849d17413f9e7f3806500ce421c7f7911e9fcf3f9c7ff8feb22613ffe07c90c307a619849458451223e2184444929d210e3fbe97290fa9fd701249144fe381e63f8a7f3c0f921860ec41ee83e1223e4a2c8984fe39546058407c90c31e9a08340ee8fe322564dc408c911f090a11cc1dd8ba29fc703e48618f4d03ba0584106811915460f741f0911f090a44c423981b715dd2a8e88b80410a9603e486180ed01e63dec8958f4d078e0774201809515453f86427822f02dd3ede23393469f6b06dc0d491311f63421c7fc90fa9f5f080c0bd4f2b876203e486183dd07be445c898912b03623caa7d4c47307760e7a7c8c04704193e267c48fd89f1f15fc2a992c703460604466817e9f1b157c0c04f89826e3e927b0c31d041d3d6e2af817e9ea707e40bf4ec381fe025401b836d1d860ba27a8c16f20853cd6023817a9e6713d49744f3188ce) (q (ReplayFast.packedGroup 6 0x1e412041f1845a080c78981b3035e43ec89890c30aa63a920c6c2031e2607c484391bb031a06ac7a680512085063687d8fe704063c4c7bd805b1146445c01a808b24ea22643e5888903e2421c0c69343057a0bfc898853d0b461c8c17e90fb1fce080c7898f7b00b6228c88b803501161f348da91bb05160a9c7a842ff83e2421c1018f131ef6016c7f388a3222e00d404587cb111206349a182bd21f61f348da919523763ebc823904305fe152c145816e831b43ec7f382031e263dec02d88a3222e00d404587cd236a46548dd81f1210e13fc2b591311f5e410c0b7828b031a0bfc823c2031e2600d439f9285226d063627f82031e26228c88b80351fce3dec02d808b0f9a46d487d91bb03e2421c2b591311f5e410c8f981d90f96222411682bd031a085410b90c30cea09ba81ec5290da53f9e451904b222d3d368dd81f1210e080c78981ab0366410c87d92992261228e4518f4d028246ea451d03d226246ec0298fe703e2421c1018f1303663dec04a802f00b60e3c1fb90470f9a228a823c2031e2600bc3eb80a49fcf0ec487d81f1210e080c7898f7b00b640f4898856b03664b043e5888926860af493a889923763f9c2d187230e560bf41559136a07b080c789802f2376014c0f89087208e447c2bb83c3242206ac81e9042a08f46ec2a880532535409e026817ea02320dc1b247ff8ffe05ba7f3c5370a7e14ec821913700aa4afa451c8a301153a9633a8ea483e307c482391309f5f014494c47bb8a961eea78fc04d01f53a96813920285c71a6c144423f8a6e157c2ae9011222d07c6116858503e2408c87d41f184063c4c7f38faf04063c4c0f890c303763dec116858500b63a9478f807d0206068c963823f04760b8c1939135208600cc29f913b01161f348da87bb02de445c14591c2a26b0144156833b02f53c7e7d782031e263dec0f890c300b63f6489a915b1e3e00b4019803520863e3488b4f1f84063c4c7bd805b03e2430c7d781bb01161f348da9205208640ac78f52059f5e080c7898f7b00b607c48618fd9226a456c116858500a205ec08b833b0036068c0a09178a2b744dc29d82031e2606ec14592170f9a46d4902816f22b5481610192051e25485e1018f1301164816019915b9136410a89ad135055643ea89acf7b03e2430c9659043227644d408b513b84063c4c0dd804b00a63d3488b902b07a21ff493a92c0a26b08b42c2801b020a068c963823f05de0aac181873d227544ae027838ea073156c1ca502b8a7e3ca280fc83906c5407640e82649f6315a41e280331f1f14fc41647cf83ae0c9a0f8c22d0b0a3dec1018f131d4a08cc3e781a30342006400781f10cea44c40dc90fb20860b5c168902b064e07bc78ec5cd03ad07c611682330b0a068c040911f0342080c7898ea51f1e14643258359203a44c47d885530aa2410c88b803321f60b4413781d903e244ac7a68403012a3c7493f501d845a08cc2c281a3001e06841018f131d4a06e487d904305a240ac80e826e9f1f08b411985850346003c0d082031e263a947c79131037243ec82182d705a2407a7c7c22d242e480a3e7c22d0b0a3dec3e79131255619d4040807d223e3f647d88f8f0f9647d488f82031e263dec02d93729f63080c78983b1077248142dd47cf9ef6080c78987cf11463e3e1018f1300b64b047a68f8f208600cc0454f8f9d4a01347c747cf84063c4c7bd805b0f9d1f8e29485190da51f3e1018f130f9647d411682330b0a068c040911f078a4aea116d135045a1f3c898915b1f62410c3f1853f0aca40e23f1d2af1fb2080c789889924ea1f8a967c53f0aca195c7da8f28a58300bc02d808a9f631f3c89891351f624b3c93a889922b644d43e791310aca08b494885a1222e14dc29d805525814b3e9578fd904063c4c3f1c7e300b2017c84382031e2604ec7d290fb05ba46aa3f1d15b04063c4c3f18f4d005e08b404552afa2b6080c78987e31e9a00bc116805d011643ec95790430f9e44c43e691950fc63d348958ccf222e01541018f13226a08b48ad805d251614ec89b8537257d4b2e02882af15454ae62af92b8a58343ec89b92bf8552060295cc05526194abe1018f1300ba456c3f18f4d226a1f3c898822d0a7e4a2c89552a1805e022a945c02f0aca1954416c82d0115456e3e791311f5f080c4518f128fc71f3c89882031e261f8c451c3d722551f8e3e791310fc6410c29f91350aca08b47d788a324ea226481cc5a11f6319548954faf84063c4c02d80e91ef5228e7d8822d0406022c78947e39f6208b41018f1301d23dec02d808b01d23dec89a87cf2262159411687cb24ea3ebc45188992186195c3f185a09f5f080c789805b009a1f3c89891350f9622247d79087202f08842124fb184063c4c01881411f493ebe7528f8f9f5e43ea7c4c56520711f3e1018f130f9e447c80b91350f9e447c7c490c3045a3e3c78d90869f1f3ec488b91350f9e447c2b782031e264a2c1168ea500f23e3c821803324213e3e02a8f8ea053014c8ad4fb1a26a1f3c88f856f04063c4c116803524211f3e1018f130f9e017402f8fb11fb11f3e8dd912b04063c4c81487cf005a00cc01a9043222e154c94dc3db261940a610183d51e251f3e7c490c3226a44ac32c822d04063c4c04587cd0f9e4654432902925363d32814d02900a2014c821927f222d) (ReplayFast.packedGroup 6 0x14c1ca47e18a721f82a1fc551090d50f6020854b268d50ee2b387250b4550e6147816ea86f01b47c4533fa67e064296bd2d7032150d629e83cd101146362a5918c9fc3152c0208fe0a3d701b48f5518d808246327f0c2ff051e3f82a19c0410a9647ca8c6d1f9231a47ca8f5c57723d550c6074843a8833155c0278418a85f017c40452d9805e4b62a16c5c50f1219bc32551a5a34a1d9aa11c04d28454ffe2a6874127fd50ae3b587a6a8530144a0f542780aa507a997c7bd265d509633d857f27d1508e2ac820702fd508633d854d0c25495e33d854d24ad507e0fd937aa83b152c02087f98ff247caa0dc0c9086d50660d5808aa82f13cc0a752b5a56a47e2a0ac53903661682a09d025086950462ce918b199d503e8a98362a04b0204812540d90720d7aa05c3d70a7e06e49455409902a20f2a03c4f31ea2453c8f4540581be03ea93dc3bf24f54c8e10c93232511500e37f847e874315dc1d0471f8082152c38f918d23f14076815901d0ff550061ba8434a7ff19e42dc53fd8f3a1dd29fdc63b04894fe610b8ae2a7ef03b421b53f581da090a96cc1af25b14fce07080faa7e3196422653ef8d7e1a7a9f6c2090c29430e27990c2a7d703848d653e98a9a16ea9f3c73f0b71483e030920f0a093ec60308fb09f0302547c0530980ce4c22815c1b720554f96030839ea7c7171491053e18ace1ca42d153df82e608229eec3e12619232e2a388caa7b7148430b53d988e2342a9ebd20123f14f5604a80a6905b018432e853903760f142b4882ca7a710c407d51c1881647029e8c8a1236e47e29e7c0e104914f3610d8264903708642b8805f04ca206c0c853cb86ea10fa9e4c375086d48ee1d8923aa43f487c04553c7868e0d8a7dac1b71f6a21e20bec2a902f94f162f885fd0a694f0e26c93c1a2e61d9a9b4c7a326d14efe3d1833f09ca4e948cb86bf276d4ef61a182c706c64eee415883a8b971d6c2e584d0a773074c12453b78bf617bc29a53b58d861b2c29a46d38a46145c3694f4d869e3d329d9c55b20524c349d8c0c5029107b626584c7090507a60f6830903d14ebe8a6915106aa4e0c0a7861b019210fa3e8c4f50fa210fa9d6c4eb09da2a7a9d5d1111e120ee488e53a987960f247885115a2263c041eb9114a74f037c1d68438a74b0cfc3ba4fe989ca4da20f5c32b04a607aa763cec7207606cc7f453a38c92091a9d0c35b04971bfc27b8796848f092c18e8246a73f1e8437f9034a73b1bfc28341eb838e07aa9cbc639272d4e6e30c90cca7331f1c25d539786b61e629cac3690f054e4e40b8222a72316240d0538f89b221da9c6c45d02194e2e1d686d0a71301e40cf5387a62610e29c2c62127070d542798784a70342643b5909ca6ff0cbc0b18296a6fb0fd404e537b8ab205fa81ec555207a184a949c52325254de626f8766a30f097c8c351b1819246c2407c807101e079a9bac55902f94dce3808796a6e3061c111429384be058c0f3830f05254dbe0e388d911c2205c40a87c5044a079c0d68664a6db15742ac87789027204c14b4f4d89d63d329b5c1c704aa07aa9b4c33f232d12c626f84b090272094409535b8f4218e4929534d8c76038421d53498d8e1dd2971c55525c54d161fa80db01394d0612d90a0a48b065c92253398e161c44996c5ff0be614d28c1c4ef23054cae1a48782a62f0cc43598764a5f702e497d530b839a099c070864906b60922983c26306c14c163108784a5f702bc01552ed84fa0ad296ec4c708414b162ab930ca57f45c43b252af8db24aae08c82f09ea313cc7a8529b8bb64a661b09217a2c21d9a823c331208e1d92902c82b0fe147be0d08f8b0c8610e28ddc585034146be31c835b048a01e412450578356415a8cec8db0ec9460e36f8782a2b70eac29a513b80f200aa89bc603232d44d630291318182083a88fc2ab0c31445e03f91aa916322c43c250fba49e079a534c35306aa29a2861c3550f06421e8a7814ea09747bc3695047a3060a52821c32104153f9e18e820a9fb3137435487649f4b20bc4774f7b8dd61e0a7a8c34f1e9b1b843c14f29851a201a789c57f03413a962ae817c914708240e8860e913701440bd481982321b6417748018aa605f23dac17d02f6145c00781a28e3f152c79444ff8aa6115e023817e873b0f7c99543118aa21c7a144c07722a908fe36986cd04fa4d02116c4570f69080e082828883e315ac02f842504064d0a0c6c18d045a10c40f8420384e60d2c1148819062107c688f822d031a09048438577233a080c789823f208600cc0f8423f831a08b41018f13047e10c48d7423f845a063411f8431223d08fe1018f13047e3e94018822d031a0904843857703e307c490842ff88d64ce211fc23f2262014494c90fa847f43ec116818d0482421c2bb82031e2607c411f82a7258a3e9211fc8011fb20bfc7d28fd9045a063412090870aee080c789805f03e208fc0c0839d24c908fe1018f1300624bac11f42ff85fe080c789822d031a0904843805f03e2014408181810a6e13fc34c480184063c4c116818d0482421c02f81f1026a3e94028880085ff080c789822d031a0904843805f03e2003c03d8077223e3f6417f9131078a43ec44d8801830214dc40084ff8e460c0a17fc18d00ee3f640078553113606020f8c18d045a080c7898241210e06ac0f890428483))) (q (ReplayFast.packedGroup 6 0xedc781514f86aa453a788ced91dce06c4788558f9dce3e6409a8fc8ab1b07d41935581866a5602ac5c071025556261d1958789ea10d2ac2c32104115526aa48ed8ab0715342a794a6ab0305d42a782b2aaff162403c81a2aafb186c21c557b8af61c62abcc4f106aa3dec0919516aaef0d4c8c15575853a0c9aab9c33502e60454158557184fa1c04176556f8bb63362ab6c04304111e1e36c8786aad74e0c47787f32aad453e0e682432302032430d914f282d55a61d885a2a29f453c9c142bf86b60afaab3c46521b155962779304aac7030c1045561823a0b2aaafc4ab09423572aaec63729f1556e27a83590e265502aacc35929f5552e8dd954aaaaf13cc8f4555589be101c3b3555380fa1f42aa8c0c72a9f138c9a7554da4921202aa5cf8b271210e2aa4cecb035a3c42aa3c34306c55486a908cc4aa8b0cb43b255438e261e6aaa0c6370f3554fe363953d8f464e92a9dc185048d54e641b8366aa3f180c3d1913aa9ff186ca8f5445a9fe511415b5537866a51e415846458b6a0fa215fc6450c7e0afaa9ac79d0e0204cc3ba55338c0a08320f5c1eb06562044a065531874a0f92a97c3a307c91db63b69169276954b68b491e2aa5741447899096aa530c7410855278eae1d546c354fb8c6e53eaa92c4f925d1548e3008776aa432d840c38c32aa3f0324974551d87b610e2a8dd48b11e154661d18438881f0dec2075517a29e053240cd46310320532a8ac15f297d52e613481cd06b618e4a2394b90b124602a89c199230146c69c191b1282d4b7625e92dcaa231d6c0e88326aa1f0cd40ba86c90565088e09f9151102e088c403550d8c36542e0648f3285830b0411255098c361a12a83c31b06260ad2a6ac70129a954162ee9503838e079aa5ec0c72979540636082b4a9ff05d4a7ec6c9056d53ee27c8798a9f31e84929548fa2a60532a2dd48f28b54cd646d876681cb039499a516584fe4592a7bc5b30d921d229d8c115276147be9c491ee843f426c71f9051043e201aa7ac68f0e4a4cbaa79c387083d53c636682b2a9df084433e8208a9db0cd42ff8175042153ae03e81a2a7274e4c41b54e9891e3572a73c6cd056946468c885eaa9cb044c08a802aa9c7454c0a554e1868e537ea509454a9bb0d1ca0794548b6316c434254db868a0d1c53854d9866a0c8414e8208a9af061c82854d589f21e5aa69c321062e1f92a68c321062e0aca9e5c3772795533e65d811f151d533626e8766a9970a0434f532fa65e0bfaa64c2b3056a01440bf54c792ce25ac29a54c59432287429a54c38bba2eb298dc6ff263553061f985cea97f09fc01547458d921d1215fc33522ca45ec14085348447088c15f814aa97b138c0a454bba8460ae2a4ac711292952e612292c704910fc61f783f103ad52de2c3871c8fcb45ec3f28326a96b0d1c1a18a8ea96701347f554af868a52baa58c18505994b1e03c92c6a67318dc27c835926721e6aa57c34317d552b61408326a9570dcc1ba83e2a953146c28b871ca94f51e415c540186ee5002a52c1750419528ea0791e8a943454c1af549f809e0e52772cee520b25276039819ea9370a64193549989ba17743b354978c8a14d2a4ac70b0a69524e11081c0a9231e848d1548f8e02141aa46c34322e5522e3e38362a91313c40a75487868e053a898c33b2261521626e8c669ea701347a95483824613c40a653798bb64de2a40c1cd229551fe7ad817f008e0faaa3ec3a7087151ee29a947703320bb2a3cc321042151de37d87050a6951d631686330a6951ce27a843aa8e30e8c242462f8c5e18d429a528b87ae4a2a69ec3b31a7922963a988a4859f0edc1675437877a50daa15c67d285550562b59414a7870cb49e1520f8786483a7c4c3bd1f110e0e1e483829e5f0f247974fe580ca3f929d9c55b27654c161a99304a6670fb499947e18aca1f82a1dc53b287550e62a49438a7cf15fc9f3513584da44d2967c1b7259d3ea60358fa89f6306e47d84d198102346280bc05f202d49fe01c927e9f6f00fc7db532980ca4ca222cc37108b109ee0ab827aa8c713cca314f7b869e3dea89dc3392275513e27c944ea31301048c4542d8b0250b29b4c4e526d105f62ae817ca62f137498b43118afa0c42966c3cf25990bfe01f82fea8df01c4921546d8aa6060294ec1b1253921ee035887aa2c70cb48b142e3a2e247c2150c2a105c551ae2ad94409eb701547ad53a589ca4e92473c08111cd45de02a9176a8d30d548a8914d09e6518c0a686d90232120aa33c4d7088a13f2a32c4f311b2238c8a8914d0f8e053c9c1821b2389518e1aa87829ef713bc7bd54618df61c149e2545f89de0d2436f939506cd4ece1c684e327654cce999841ca8bb4e74a2dc7af2345516619a80bd119a515e2618148897304748a242c1a29a1e143c084b90582201aa2ac4f1023e0532a29c0c9029d47768ee878291630d24310825b116144ee3638772812f091412480972275410e19a9043056551461968fd8a89f190c37e8792a46b01e491a544d80a64b12a25c60d0eed1f263e4814ea8931744343544786b618e43ca54458d8214d2286c6fd0a19510e023941ea6bb105420b84d0859f15a401a853d059e4934251849726ba4d1a167c035112a224c8ca91f5268e123c9f242cd859e0c2c16642e3820a0b8a212c05f08491eee8da87baa883) (q (ReplayFast.packedGroup 6 0x2ab424d8ab2adbb18dc27c80bd01be5004b6dc149005612fc08656d982e6030c10656d78f42556c6aa4a4d949a28dc1298a34949b095c12e8a4ca9cf0ad434b94e69aab124c254849d1aa95b5676d813b1f29539eaee94e6a36345348a881cd04ce0d5c8d856d3897e1a7a10ec351027e0872adec4432b79451e1a4914723055b461a284f32da1594ea2784f92ca617d48f256d184c20ca4b67d14726095b361a4834715a9594e06a965306261e5ab65d48318dd5b261a89454ad870944b6155fbabf623b2971d3a525c63fa2b63c5550c255b1640881e6ad87071c11256c19eb64dd4b05c6d7083d43a6901857921d108768a88827100e052c10e82c6a2ff45fc3b354cfac16533aa96c4e52a595a461a69690a30b15348c2566f8aba1b3ab36d66f2cda31eab37c6ab2cdd55be2ae86d4a2bb33ccab78cf69ee30d0c8ae4f5989ee1e6275bcf591ee206e475b56bf82be009c00e812d05e95af630496bb8d8a1dcab5cc3130ee95ade633848f18dd48161a69204ad6b058c76556b38aaa1b52b58d1471ef55abe8b088d0a97b0ceca5e56ad83664182b55c30321415aa60a492cb041108ae1ab822aac5f58bc5e856a7a6661842ae8c34f09e60474ae8814cad4b0bf485056a386520a52b50c10723855a7e0288208ad3b0eb4041569b86520d92b4cc32d0ecd5a5e22d84d0ad2b1be422d847eac2b322cb0a8c488d3b161c34e5693aaae1b84b48c7f110565582b47c34d06aa331ab46c1c7065e1ee2b45c4df10ed44c63029130aac309ccab0476986621da2b44c4b723d1572e1aa95caad0f030c0a4568591b64de2b41c6b3220d5996b328c7cad0320443dc828d03cd59fe2598766acfb46142e288eaac2b09cc8238ce2a987530c6a28bd10bbe35faa61d6150bb6530ab0ad6151799512e19e944aacf70cf435f8774a2bf0cf4193421f9c82457c10f567984121714b3bc5590c1d59d61ac84f92cd618f43cd56738e021e6ab38c1610ba20832b37c6a918cd1a6e34d86ceacdb1ab46af566b89f214d4a4a86430f351ae637086b8acd3043c148561986aa58629dec329023a4ef2b33c28505d91fa625e87e8ac030d24b00445f88be1a7a9dec2732779599663c9407187d598e8a8914d2361411e35984dd0222411ab30c3292cb1597e1d183e8acbb0cc49bc48eb8a2e192a090c12111d5596e14182eeac6758cc41b565986920d8ab2bc837229a460ab2ac3430692331ab29c50d2c9b1384b26565189e235d2b27c5d10d421de2b26c6072a871b143b8477786b2550a06ac4e10eee1dd42fa860701a9592e3568294ac9315f429a564789c218049a756458d2e1b4c38c46478642191aa6ac35929a9590e98b8d60847b09cc645409b847a026a475c34f0dd623ac7bd5641868e0d7ab1fc2092c7b1564186563b85060c9ab1cc1cd22f258de1059635809a51b2b19d151282d0c360238180845745448a68819064246c2113c22b061a089ab18c553041945768ae93bba7760d7a8d8c355236158be98b8bb8a9070d34a414f8d80aa3e32902c12309e20b2c902814cac5b153c367562b841e082c0268aa2ab93013402582b08d7b0eac2c646b9ab9220da281c6bd0a061ae2b14c32b03cd525e31f9496a9770504a5d56278b8e10fab12c3392ba61de2b11c2b500a20acab10c14128460adab0fc1412bbd587627983550299505e1aa9416aabf557c68684a31a41586e2a786cd0a4616e2b0cc36322a6555ab0bc63b25d158562f38d40ac270fb4324843a816b02d498c5611892a33b2b07c5530a9e0adab06c4f52a99582e090811d1589582630d80c9048d581e31d8246a70f4e1c12356058a52148438e56038aaa18420bcc11502f20adab00d51b0f09191e3c48646abff074c9be55fd82ba056c12255fb8f8a1992afcd205058d421e9c1835509e6421aafbcb9117a6501c5e755f58ab21842af9c27d0d921b04a3d521b8eb6486a323c23b05d9190632086470a6957c62a685b92bdf148430842c3869e13cca3182c3029952b63ac94aca7fb012c02682b69e3b0ce436393fc8137026c78e55ed89463542af5c6c70f3a4e92af4c6a30f654ec627183372761579e22e84d0abcb14ac01555e386560d92af0c15902be0aca8adc43b08720fcc8ad49e193c2279401555dfabba409c158481989e60d548a8914d10314dce1ac9372abbb0ac42ae82b4abb71b6424455d9a89a46a2927d24f0ed1575e159832702c207140f355d5912a167aae9c2b30ab25322ae8c7f10fd604f2ae7c4e10c021de2ae6d0952136195484b55cba30623bc3f99454ab934534a3142c186a6205c16055c786920d92ae2c0770255570e0e381e4ab831c0417751598c420d4c8ac9304ab7f10048c455bd8b2a19aaaddc6c90d8251d2adcc5870e31568e1d58434a0af18f4ad14ee38d1e4cba766cecd1ff6415c7714ecd9d9a06cc0dc8fdcab6f119482955b5913e225aad9c335041a0abc0a455b1866a0abc103c207029156be07995aaab5b0aac0a455ab9dce41840d59004ab1b0cd414c958c9d9b3afc0d68eccab530e54453804f0411558e19a81732ac555b619a81732ad9569e2c2864aab4b13e43cc87970c7a5252ad1c643276956862bf85b8ab3f06ec0d79068ab3b186c9c1559b874a10e2accc45b0df21b04a655597a65a5656a608534ab271924126551786aa13cca8b9382ab23) (ReplayFast.packedGroup 6 0x52408a811301b6037c10f87a90c8a042467892c50d92164c30b96dd2bc9042621c8a6b066e03a40a4811501b6037c0848684ae87149429394e482130cdc10f87a90c8a16bc39d8b1929920de413e81092e835cb424c56ff86ea056cb7f573f89522982addc2b320520ac2678ca6b01b6037c074833702925784a7283730a3a14ac2c98616892333542488cf0a7fb005c00a95bb27f92d6e9c18b2329062d6a9e4c37727915c9eb9383ea89331264b8ec9c90916270299ac32d2669547698991db08320facb8e4499892212644f9530d86ea0e94a3f83eb2b2a51ac15840bb87da1804b7784e1269e02ec342855101d254749864af995f228e2b9ecee103564152b9dd063035e3ba2b9cc4eb09da13a45665737899210dab9ac34728a95cce473843895f32c04583957915f148be1ba9473075a48bab98d1db2e39293652683eaae5f1324267843aae5b13d42405727914e5c9a3f6c7ed09f958863b59620ae57162c29a54fd914e53f41ca572990322362acac15f2b295c9e1ca946b0a361d24159827d0e415c960278390ae4751cc1d7559586420a04aca572189ae135459d571f9dd20edc77550dda1a60ee486e571dae3a2cb42458b2eae3b12642488b48ae3756641d59444ab2f1b24acb571980aa0e3aacbc1750ac1511629a81d12b2d50363b388db06925032103c335054e081a526c5ff066a2934453839529de014ca225717949a0e540298148ae2b0ce43bc4c0d981a23ba8eed1dd09f95c4e275932aa57b13ac9e58ce1065a0d2495e4ed3835206d476956ebadd61ea2b7ac4e50ef15baeb7584e506f25bd2b88cecd0546392c6ce81b31c515c3e1a488a4ae135c24721570d8992133c21a54ef82b20574a7752cf87ae4b3ab85c3a50b195c266cf81bb1cbd568e08a80c300ad567e27a95a2a3b7567c8ed570789ae135466b570589ae135460755c7865a571ab81c5590c2d5c0625f84bd14d6120c1d756db866e5394a8a96daadff162c9e24145828a45a4a7252878aaa4a1c30b56fd8a9e154c15956fb893a340a665d4a71995338624e849319c1529e1a4878aa79712742498d569997332c1a1878a9997332c9e58bf280ab0154a5349d989ae13544ec56f9802a005cb7bc3392deb4ed43bc4a6b897a29aab79c49d16a12bbe5738af715de55e451a493d893a24f2b78c953128223d4abc892aaa6f0454061817300ae54dc39e94a6ab3f567cb7881b11d9d5bc6acf8eeeaddf138420d56ed8bf618041ca4b19866e545415a82b302b25392090cb471632048459e56eb8f5248dc27284d0834f069c23f4aaf94b62b2c2f38aaeadcf02ec0154afb86a22beab6ec51f0a5a185ab6bc55908ad4f6e28b93daabbf01241c851ef80f247ba4fec4a90926129c68d49cf9252094c49349bd86261e6a252c9cf094a126c4de49cf939e12644fe549f86a22fda8f7c4f923de189c1ac879aa5fb4bf421a438d8aae0e32526c557293d28e65268a38aac70d643859666a937102c5cf47ed8fda0532151c2a329354d563ab827d26a954e6a9c9563035a06e476755639d8206cc7ef5539a01a41a40d58eeea9e312a42538b34a94f0cd40278053294d4f2e1a2878aa3b7414476d81b3212d2956254849d094e34423b0c32b065a25c238ec4d909ae337a10fd6d7066e1e7c3d0863709f2087c9e591db087610e426083f504da0c043b0871d14aa53928edc21f0c6e1e843cf96d723b5539e8a891e8a97f0cdc95fd17b297e0c9a8edc30109f210ec1fa84c108724f2c19b876123b6052405e871ca3b7539403a814101f51c7619b84f90292577c05b831b04fe0a043cd802b0b0e4e9c38e4c0d906a13f25d4c5230a2e1b3252ac3ad1aa91d860ac815f14a9087e10f876116d31814aa84a6b898210d23b0c0f10ec11e2e19692be8ec3087c985879f2dc2087c06496d7066e1e8431b84f9017a037c06d9401060229ac18d831d06821e2cab9820f29de174433c815929ca5b740a482b5023204bc26086a12b122bd45d48abf09da48d40a687ef11b61d84606825709522da2606cc190882303255fc4a9157d2ea68ed8abf09da05348a89538957f127455f4a6b866e1d5c8bd879b29ca539c190827f2ac600aa52ac5310a3e53c2529c251180212c45fb4a399472299c1288a52843f087c3c5835b06820c6c06496d7066e1e7c3d0863709f21d5c07480df01b6500452a93b107da138c210841d09a20524962811329ca5624298846094ab500419b8af514aa53940ac85310a3e1b3418082b294ab0cdc0a484c114aa29ac276814f22a220dcb738ba906c55ba61958362adcf56246aa4a55898212fc6aa95890906295408c814b22a220dc1b28ba9894e2ea2535ca6b14b2298453196e3a8a22aa6196917294d7094c53a8a6b0bce4f0a52aca5515524584af154b791b612c291ac4ed068e1f2210fc0f1043d2aa6b6f8a5509622aa2164c3430591087e31b84f90f361b6419b875722f60324b6b879f0f42038407480df01b603b4a00923529ca052426096e329ce09c414094b7043e2bd6254849d19cd087e10f8af516e3129c5b84af586562bd427683472dcb503c0a74af5946e0974b6a421f843e2bd412b96d4843f0d141958253043e4042b71c7a10601295652a8a59093e2982a5bd589296e10d257acae915da127c57a56e189b2135c26a8d3695532b742528aa8adbf))))) (q (q (q (ReplayFast.packedGroup 6 0x41aa51ccef1213206d480748c789d647721c2d2010709201603981a28edb239c38393128d233be41e790d88c5b03dc20f459388ca4462171c32904c2177417144a5ac660d9a24cc2612bc51246275832d069213f4a45888688670cb413085dd242e578a215c6c72e290a8e3e2888085331e74b29427f86b61e5213dc5ad07c5081e2fa926882130ca41b1410180f2473a05dd7230871026610f80bb013209b433e826b0cee04843d4872305ee03dc090842b049e0cdc14580f10fd210e4b97835d02924d3c8bd811502260a6c91781c52e724f2c67094010ea20cb4665810906ce20dc41c9151229a081c09f87b90d220404a2a8bcb0bce34fa080c14d02020b0c95e878304f615b423a88c70de5081e2498aae82430cdc272971501ee56b204cc0bb043e12943d1873d0e82081c337829901d218ec05e8099017e02b405b82f723760cdc0a0835d295a0a8c15c815f04e209fc0908645074e52ac01541218c7646ec30d812109ea4f241c7856128e90486b9c843315f20484577810906560d8c41b883922a2453446d878516b612c45704433ae723b344028a3909224e0c1aa88e911de236c3f98a53029a047c5cb42a39eb60fac97e8cf1100a5c4214cc2070cde18ec05d84a50e6e0bdc3a0873d066e087c07d80df0866036c218835d07d20a8ca9b94ef041a05d414c8d1906f211fc24c42a3a376026c151876c8857134c9a796e085470cdc15394570545081e05d84a505ee1d0439e87a30d0a081c05e80b7015a02fca1196dd0856037c2c9442b817a02fca11951d08724e1c1f593130ed9081e05d84a50e821a1439b82f70e7a1e8c19b821f01f6037c06d80e106ba18b430294ef040e082419082b9085652aca72442b871a568ca328029025610aa103d58d0986081a316c2f727121a142e8862d0c8a0e8ca00cce102125002316c62d0ed94dee26a84d9169d1db697e8cf1100a3b32316c33726f60a9c9d8926502924f6cb8044a5866e02ec10f87a909ca129433c86730ef20aac0a480e9087215f43bc854f0b7a0e8c6aa44a5843e1ea42729237066e02eca5d86330c5a19bcb7c877905561b2c0a480bf072a0fac252833709ca19bc3bc86cb0c5a18ccb7c80bb0556052405f839507d61b0c3b694a728e952ee10f87a901761a143b594bb299155c617b9570859f0184167542b8e7a50aa797c1b11e5d565619e96bca87300f4a1c53e78a9e4f9aa7ec0e32bfd117e143845e83e306cc0f8469980da1a629b7c25926dd025eafe8096a75f13cc9d74293865e0a4a280c7270a013b0e0338ec28fb30ecc3ec54f180ee490a371c06d0dc5469626c91a4a9771a1419b830104fa52ea215c3eb0855532610f87a90d0a1dac2729237066e02ec07d814901be036c15381152dda0fac252811528ca0514a53c4f50931164e2c99465866e5394a8a82b8a80333849e193caa7fb124c487530d8926268297ec4a716e312746664a4d894e265a402c25704ba2dc21a7c34f17c510a60db81a920f902ee05d826d085219bc33980bd2aa203ec10684310482229c1f39400885302ec13680bd085219e440284e52b665c52402c429017609b405e80fb01be038433c91cf066a083c190820d02e6036c10f87a90e6a1cec2da81a516320ad48d5842b86f20dd4ba04429817609b405e80fb01b6037c070833529de087c34288050c0617cc3d484290346476c67894ab149910a634285ff066a1494ba1814914d64094b8d83a52e6102ee10f80bb0cde19cc319862d0cee10a43d1833909ca5c5497e842b08665bac0ad91db12794bf607d83390eaa587c0af876d09ea355268cd47508be00aa5f9c34528c910a605d867308522fcc21883e897e710a410f87a9017619dc33980fb27fa0cdc0a080ad017e587c5f98375074e54525f9d4fd07cd10a605d86770ce610a4120940095f3129c5924429817619dc07d863b0ce60cdcb0f827d237650021d7c4f525f902ee05d826b0cfe19f410f80f101ee10e43f4934f204a0ebc3d183392e2a1b2c9868149055e54e4a7843af88721fa49a787a9066e052408a83af0746566cb9343af8fd20cdc0a48113022a10e481283af245e0564a9c8cf0875f124c253849d1a1504261a4834506862fca05dc109075e2be405d842895f3139419c83750ed6578457c80df01b603a4a72814895f3588407d4429875e042427283390f461d5434297150afa153c3618af901d210a40a4810728d61184a9785bc95f30ebc08484e52e2a1a142a783750afa565419c961f01f527f61a496e8875f04241ba821f0f5227f433c83af066e02fc9d884e301f646a40a480df01b64b140898b1929ca0e8c09691bd0e5e056ca9c82f12de10ebe0848375043e1ea44fe86792dba0cdca6483af07460faca8e80e101b65394b7088a71a320adc15895390d4209f457796f319c24f2ca53825315f154762ab83370fd25c5aa64c33701be4e9c07d961f04fa54721d7c21f0f5204241ba89fd2dba4f6c1d784f52b32532407480ad016e456c3648b18a993042433c80fb01c24094a00d1db19e3129c24e8b2c93fb1a142d7873b0b52565419b94c88b2714742958616821310e406d80df14d603a419b8149022a04243d185930cf21dac1f48b19280213d44fe459381761e8c21c80df01b629ac19b80e902925d0c34297150a9e51ac1f285bc821310e4535833701d2) (q (ReplayFast.packedGroup 6 0x51963ac875528c954de1e98da4aa3b19846d2551b8e5647b2a5dd2170abe0dcc3ad84cf0992130c0ac92250a7652ec7298e8507ae198434e85a50e523abaa77c72b1ced4b7e29e83d125bd4a7674287251d0d489694e83d70b421984912529d8eb6133c26484c31c9239f4748869d0b063a4c74787250cae167a944ce49253a4a24a64ce8f1cfa10c46ee54bb8a763a42a53c7590eaa0aa4ab74f89a94e485c02f8e471f1252ec7294f898a7650ec72a85811ca23e2472454bb8abe1d643aa94b385521b52a53d21700be224c8fa94a71ca2160c95d8e46a94f405c6ea889924ea017c045802f01d236ea3f3c5a10fce271aa45c7cb24ea47d444c87bd0b4a11bc391871aa8cb0aa4b3754578b0639faa14c3cb1d1550663299322a803485c2c18e9903b2017c72593230cb23a2a9eec7590eae1c5c38c846f057a49da9ebc6df1d6549de93b87bca7a31d6c3ac83752c914f263ad84cf0992130c73c8e6d06ea1a729cac02f006236d2963ce61258e19f473451eb8eb61d5c325821523d54d8e20591f8a67f19dc71e52c78eb61d540fd95f4a5834ae46d052bd8dd6399a95ac3cd07a639ba935c7291ccd48be91783bd079239b2917ce7d076e39ba912c6551c8e160c72852178eb61d640ac83730abe14d2900c54108ca10041be51199c5639642b59119252147762b4856b1c5d44663308e5c9f4314f429d8e769acb10042a192b508a534fe0d8806d155d347603281b1042e2aba68cc4450bb6469262cc53d076e4932629c4650a8e1aea5e5c4710ae61bca5cbc56b0b452d6e1d984010a86489c00091f895f315e433985ba955f15ac99f49c3868e0ca4139835f043a20da446c621114921361a384ed08251f6e19985dd23490afe3ab82be870b152c1c2459380e24c7a14ec0bf083d029e053829d0e721cd41d885931df20f0c871900b1099164ea1f90e3077643ba053c29d0e721cd428880a71df201249ee41fd857a22248c940a78e6a1ce4426829d0e721cd405390e307b6402a053c7350e724064839829d0e721cd40fe80a710b640ca053c57700c24d843ed85931eea223485090ef014e3d24427861f2029213e01994188d2307e47ad40a7805e4b0404a81ab202a3d6ca1381d921fa101c053459380ee4d842c981af01e242822c9c13b23264cec7d0429d8e6a1ce414e90a121b21cc488386911df24b3442787d3006a164c4e389c320e5271e02f81af01150a7639a87390d223be414e884d82723f5a30fc1f929650a7639a873921b21cc488386911df24b3442787d3108a47d401a85930a2215ec391861f07ca16d41ba807f203241cc02f829d220610c404581ab027640547d0815900a2040c0bf802b03f207bc9be429d80be436488392cd109e1f4c42588bf0a8e2abc30d884d202a05644e3828b0d761a3429a813b1f4250a402882ad053a53040bf831d2a21271e8778aaf21b22004b1a81fb1e92107c87e84030ca234ca30fd00b0c3e438a4e1c13920323f5a426c03528311a4639a87390d2203e485046918b261ce43988735220e43642a38aaf0a2215ec87780f31e92100c1be8845109247d44328691109a438c1ef93630b75213601d840327e2440c3de9073203201cc0d182411fae08547ba806b1f0d1ef62bb92248d2311bc1ce90e308e63f5c30fd019206641ca2f6c40b00764f4442645938e721cd45ad90d882d305a42a887390e6a1a42288cb9702d105c6020817083174274232909082d3062c57c85510a9a16cc398873502d22cdcaca964d165a2ba42c98b2a82d31cd439887390aa22abc39a87390aa6405439a87310e72154c2a8818b0c3e05a40b1818b0aa2153429b87390e621cd4391910721b243f49a388491096227c45f86b50a2217b420090ee8c3f14dc391910721b2405455780410a061ef49a345938bbe164a0c5caf90aa215342a985370e721cd468e87350e621ce42d985530a9a154457c8d65065a14dc36c89c30316436488390fd202a0d241b586a70bb6174c0a89307231220dc422914d0f66187c3c049c3a1b243f480a85db0bba46320c5c9c315f21cd42bd87310e7216cc2a9854d0aa2359429b82632142436488390fd202a0dac35385db0ba605448c4884523ea1ecc5e590730316271c2378d1897974b1c98993911eea438c11983812205271e0d585771df20e7487149c38e6a1cc439c85b30aa21c044e18aaf1a29270e36c87350e621ce429b85b30aa615342a88af91a7e3594383870117960cb41a48c53165e270c4e3930721b2441c87e9015106e1a9c2ed85d3229a46243c088450c3e1eca629c7350e621ce42d985530a9a154457c8d3f1aca1b6488c4bcb98b22c246298263179544665e5824f04b609841318afd15d20cecb1c4d65955e333269fc28b0a6e347686c90fd202a176c2ee804127ad346668c87070e02347268ccc990dfe328a5e5c34909de4e54ae34af995f21cd439887390aa216cc2d78aaf1a1d2be657c87310e72154c15b87350b66154486c8691008a0ed41e790e324d63be257cc5af15f21cd439c855118d2559c5e54af98e6a1cc439c85b30b5e15347f48af9172e5a0c6874ccbaa364caa606c4eb181a4caa5e5c7350e621ce48834b978e6a1ce42a890d90e721cd45adc3c721dd2be62d785b31a5212846b24aef82c63fca557d0d908ca441a2c9c5932271294e778900f0356) (ReplayFast.packedGroup 6 0x9ee03392ba813b0274a14875b0eaa09ec73985590c1e5b743378e7a84f70274737942905ce1d6c3ac87550eae05642e8827b1ce215a429c865b0b42224c49d8935166e2cac59985e7080e2ba46df81f90d0a24fcb4192211cf21b9c716493f85ce1d542ae81750d6a39da49dc27b072e0f8a3c6c241086d1b9e8fa888906da054c8c987bd0dce1bac3d98b6d0baa2d1a13dc09d28520b9c3ad87590eaa05642a9893f0f1a09ec73c857b0a6a254449d85db129524fe1cb875b0eb224d429a89378af25c3213dc553013a39bc173875b0eb205643c6827b0b56194432f8e751c8a15e4b3791eb1c5909ee0ac82e7013a154c3c68e6f28521d5c391827b080e36fc7a98e450cbe2d9cad086e10dbe49dc716478d872e39ec36dc6732e1916ae2d5894b25822d922d5c5b50b56253429a427b8e461d6c3ac87550eae24ec29a8b0b1cf50276a14836d05ce1d6c3ac87550eae056404e803f04f6150c3c68553127e10045958b45127624dc5a391f90a6a21142b185ad0af215ec2d58b43168219442e98eab0db61eca49fc78d0aa609ec04e942905ce056449f87590eaa1b3439f8e5c927f1d6c3ac87551d222cf4235941f169e24fc2ed85350b562d323c6c27b013a00fca1482e70eaa31642ae96ed0ad21e34748846b169e2cec2ed92b28f1b1e348c59362addb3a2c74d840108d62cea62cc27b0a86027401f942906da0b9c3ad87590eaa1d5c0ac96ed18b23a2c2008b45127624dc5a391f91682174c29a88450ca2158c4448e990f6648842c08e331d3a1b948c94c59adda09eca148c590802196c5a04c598ad209ec2a1809d007e50a41b682e70eb61d643aa875702b25c547a997011b86193c2058f811d1e2d1449d8937168e21148ca85d30a6a22543d9858118b21b6c7495715adda09ec1cb82e71c9219741f18b32addb0274173864d2dda193413d8543013a00fca14839705ce1d640ac8e8b08022cac49d91f907ce2124023889f02fe076496d94751d315c062a185690b4222548ca878d1f02370ab76c56908ce4aca13dc09d072e0b9c3ad875902b25bb42ae963508ce2cb449f827aaddb02741cb82e72dda163c1f1846716595bb604e9429072e0b9cb808df908d62cb449f83e32dda1d6c3ac875502b2508c2ac8dc50a6a16ac3075701821e0c64261809f02915be6910970ca6c715a432d92909bf33a8ca118dca961716ac3d2409d9bf202745859362a83f2d1449d8b3b0a6a1aa42d68b42a6c74b2c748839705ce0f9459ec46516592c2e04e8df926c6392458580f51b852c2e04e94291bf22c2c746840b167a2cea9b1c051049e3974153889b017a57927c0c03b26c52c2e028875b0eaa508c2ac941f0c1e370c7248b0b1d1e19bc74a4b0b85ce3e040768ddc813b37e4585809cade7183c336970caddb154c173875b0eb205647518dc71ea6393cb7685350afe15e471a96f19e363a82b76c465127d2c2e2018401161636f4a118e60add703cc6de56e981e6371a585d28f054e156444d80bd1b8d02766fc805128520e5c1738b2b167602747d782a707ce226c05e80f92bc902766fc942912761d545a282e716564b2c02883970eb61d640ac96e90d521acc5a18b0b013a0f9c2a992c0813b24ec19284cf011a2c6405680ed01395ba66fc92cb1cc95b761cb970c967b50a449d82e716560e5c3ad8759099213340ac83e30aa614d42d6857b168611fc2468b3c9bf350a41cb82e71be65b745958ded16760f9423291e11bf15b7620084031b6b37dca118db484f709ec29a56bd8b6a52aab1ac55d2c695a0e8fa875b0eb224d429a8589206638b2b29c1af1c954b7e96f8e70ac931d643ab858905be1c62ad1c853232a592296fc2ff108a47d496f8589206638ca96fc7590eae1c5c38c846f05be1ef471948bbaca6168235acb37165a1acc584437d8a7a1a3c392859d112a465445d92df268e0df435a95a31b5159be3ad87570466569ab29cdb1036638f2b24ceb11cf6559c6fd528f80a24a3ab1cce9f0e4a3ac2b1ac7590eaa1b32b19cb391666188457e56219c7a06bc72b55ff84322bf2960c5ad0a690b9e1d882e72bfe3d7c9609621077e0ee473756219b4a0ecc6d052c185ce0ec4aff8f5f2582368c73683cb1cf957fe1d892b92853133c261841d2846106a903d2071b4a0f1473e42e785ce01bc26492c1099e10da960c3b1285249b496055e5864a0c640bd81810ab2083aa14d4292b720ec4af292b91ce15006adc81590abe56b47198f5b1c9606bca004691899e130ca13869108415796a1483b107ae5792a32c7230e4a3964a328e76abeb170c32785eaabcb4ae473752c1a8520ec496053238cae06c40329322a85350a41e483d1076249b46d255e1a6c20652a14d5b92852369c1d8926cab7305642a993d09bdf196c2d08895232a56cc6f781351c0956ce01a878cab5b1d6c3ac83752e55568e2ea8005111555be33086551ca1475e3ac87570b121c5a7aec37507a21d6c26784c9098605648eb8e3b0d3a15642ae8e351c721974966872b1eb9475e1e8853d006a1d643aa85670e524f8446288951bd2465415392852ade38e27f1cfe3112d37fe1eb92170b0638dc264837302b2157c261875b099e1a7471d872923ae22543eb8139027637fc6f4810300fe0a9c8de91770282024c0ec8db9005e028aac6c7590eae56e2ab3c3b705fd))) (q (ReplayFast.packedGroup 6 0x56434e928f0a6a3a4c6f985830d1e0bfc8a48e8e81a71d643aa855d2966397204ec0091cfa56e4745942905ce02746e180f51d1a034c0be8e9081a7034c72e40f58eb61d54b8140d38e5639bc20580d31cde1d542328d3681a739bc29e8f81232a22543f08e8f08163a5406987371d26159c232859d0bba2eaa069cbb103c2177472486771a9102760048e7d2b723a2c737942905ce508c02686d71d1a05fc145855d1d221cac72e82a71be611ac17f932f013a212c34788bf1d263a5428187370bb617745d8409d8a7a0bfc99791950a163d52004c2e7072e50a404e893501a603d474585690a7a1f6474888bb1d1a00244a88dc30dae39741538df32ace465444a8b4f1c9206ec0d8865d1b4a38c42ce929724112d3e1cb84cf09922d3a4a8d429013a24d406980f51d160e5c3ec8e9111760024746856906da0b9c4a8889b054e39724a8c53d1f02465444a91b708163a443aa8df308d62eac4ea8d370bae14542ee86a30b3922ee17394230ab2252c72481bb0362369472e8e31008e4a5c94795e51d2625446f9400983b224d406980f51d1614f41738e8d11763a3c2e1864f0012370c205893fa3223e02004c0d31d1a03d474588bb1d1e170c1cb9429013a24d43ec8e910a7a15a41b682e703f239240dd81b11b4a397471892971d261a3c39287e1112a224c8ca888b23ea0bfc004839f10f60e046f9846f1c1253c46ee48bb81a63a341cb9429013a24d407a8e8b0fb23a4429e856905ce22ec6e181f91c9206ec0d8865d1b4a397471892970b0a3a4c81187251c121674946887a9177034c74681d9126a03d4745853d013a0e5c1738325099e0c64264809f0076102c7c0820f10921e348cd8e310366369407793d51bb91f6629e82e7099e13242ae88bb1c92252c7a98e8d1b86102c7c08849113e05f40ec95f51d1e1e3471881b30fb105f60be8e5c917706ec3eccda523c2397207ac3972e1a034c1cb80f50ce63a5207ac75b0af2133c26487571175034e49a809d28520e5c173875b099e1d64264875702b25b7407a85530af214d400b8feb0fb2034c45dc64b01c210da069c3250632193433a8673041e22ec2008e5701a63794120962101ce36c245dc6751c9e24fc1208e35035e039c6d447d98eb61d54336860e81eb24d407a840108061f6474b94231b891f663ec96dd126a03d420192148fb35b7449a80f50802100c3ec942905ce252c33b8e971b8e07e47a980eb0dae15746f08e61054e568c13d47d9a8520e5c26784c916163a5c6e38b4f242903d6b6e893528520e5c17380f516161f6474b88bb1276392c064865f1a0e0f9c0738e9f1b8a48dc8f548bb96163a5c2a182e72cde38cc49f80eb18b237123ecc0f528520e5c17387d91176341c1f380ef127d22eeb6e80f50fb259bca148b0b013a0e5c26784c90cb638d40d98da901de10da3ecd42901ea2c2cb6e8935072e0b9c49d82411f42333c422884923ea2194819844d0cb638d207ad6dd285222ec07a9423129637149058fa11b6503d645d864d2dba24d404e82e701ea19dc9598e971c9637140698ddf048238cc0d780e71b4d034e2a18067089a1f644318861000622748ca91f50fba2d6c069850904a217aa959d6dd01ea19dc45d9215872e133c26484371f4302741208fa1242a38a40dd80e71b35485604e81b30362039c6ce4fa19b7606c46dc40f591765b7404e8397099e1324345878d1f42482c07a80eb1b7206cc0778d9481eb374c6d981b301ea365a905c397099e1324a0d4fa1872e133c2648dc5169f03ac21b48bb8c9a5b7449a809d072e0b9c26784c9169e48547d0868b0f1a22ec74b8e330a8631669758f809177132426783972dba1e3449a8c59199e465444a89350a7a15a41738de501de22ea7d0c64d18b20b9c3ac86771c9e392c6ea85431f023e8412088450e4638a48fa81b30f7a3674721846f23c24cf49055215969e24d43268c592dba50a4173824f0d1647ac90a92378e46027c1928319049e083c3ac87571d2e377c2a18f8103c209044228bb51c6647d43de846f0dbe4cf474e51eb813e0c9418c824f041e0e5c7d08e9703c20f8c5cf4b4f926a1934b6e82e70cde2d3c74f8fa18ad214f4a084b4fa852252c2ac96dd013a2d3c71e8fa10366594a7d0ce3d013a395c0d88da70e46027417381b11cbe47849478e9b2c7237d496f8e9c98b3019c69e4b659bbe37540d88dd2969f0e5c5a3c4cf09921e32585c75b0eaa59da4a8c28b29e924d6a1483970eb61d5449a8e710aa62544b798e7292a324d47388e6f072e1d6c26784c90eae254432686510cbe39d472282378af2192c11b843692a35b7449f85d1126a39c42a98e6f28521d6c1928759063205642bc8535002e05fc4a88dbf041e101c33a89e892a324d47388553048238b404e8f531c8a06bc0738da0927f0e5c49dc4cf2e6d24d6737809d28520b9c2b489351bb209ec42c8899127639144a58e7325e61c8ca328e791cb224fcb248da1036638b24a6c4070899252e3ad87550ab207ec30b493f85ce510c73992f30e4648dc73d493b85ce06ec0d886611cb2368471691e100e61bbc7d08e7928ca167249ac5691cde027417389351c8a06ec0d886611cb23684716806f23c21bbc7d08e7928ca167444991f523ee21ec23792a91c0924d604e839701de36840d98e2d04825c32373c0e91bb1) (q (ReplayFast.packedGroup 6 0x39b42a9800528520b9c3ad84cf09921d5c0ac894b1ea63a046e0854308023e04424889f00f6193432882371d0501ee3ad875925b63a0c2bc867513d214d2000c0090002368c07c8005001239b473f822d1d020b9c723807b1b820df47178f2f01ce376a1becb472e1901ee32d853d0bda470403d8e830482376a116c0091cda14f4002942905ce508c4a58b0b01ea3704723864d03b200ec2018ccf109246548cd889527aa376c03d82411d0615942ce8e5b294e4a5c94e407b9c5e47743bf4001800a50a40ac807b045a00046d48da1284615644a58b0b10963654ad68d9d0c9a15943bf8d9a800300042b8884b2dd200042b8884b02b21d643ad83751d42160c29a855d1d4611941be853d00ea0014a1482e70eae00ec2018ccf232a225434e864d0cc2192c7278431042a47546f08e3500ca3e1a34ec2e70b3a15ac34e8e3490970dd400294290eb61d640ac94230ab2252c58595ad0a6a19342b185831b92394471b877f83620e0a2b8c3750eb61d640ac8e731cea15642c1853480030014a14800905ce056432a80011ce615644a580f52b5a4f2472281d91c5a51940d882191e5500062b280050caa0b9c29e837d0b3a22548ca8ccf108600046fc92cb1b6900061738565000a195429e837d0b3a22548ca8ccf2852056494280012dd2508c2ac894b2b5a36eca1a8db886fb0dd4a14875902b21c8cb1a872b0e523a8c7578b0b01ea161c996422d80f60dd4002942905ce1d6c1928759063e056474b8e71284615644a58dc52b5a14d472584031c66160c74c8245043230141d48c11091e303a03dc2e700f60df41168e7101da377c07c80f31c9647046e2422d8ae239d400282e7045a38b43bf80f91c891dfe32d85391a3a10c46ec422d82b21d643ad83750b0614d42ae94ef1cee001432d853900ea0b9c98982bd1cb24b943778e051cf2159c347822c8ae301d42b890250efe1f668ea87b384625cba3bfc1590ae256b42ae82e70efe394c75482411bc647040798dca8eff15c400284010cb61744a14877f0d0a1f623bfc4650d3b409431d8d328ae30014200865b0a7217441ba942905ce1d6c3ac815901f215c42c185350aba1a747148e392402119435188491676142444f85eb04ba335a34ec56b0d3a06c472986a3a4021cac8ca889525e51a762b584010cb614e47f185a08ae338dc728868503622d02281ce3908ca4cfc699437d80f60dd4002942905ce1d6c3ac81591b4e36ac6d0865b0b06100429a855d1b5a1cac1be8fe325e50df66d3856b0ace366c6d7808123aa1bbcb84817f87d62caa03dc00505ce05fc6d38da100f636741be8d95199e2124432865112990df630d80eb2e5d01ee002817f1b4210041b58da70aca14e4328861b0ba20dd4a1482e7064a0c7c3aa8323099a093c1fe85ed0d0a30546ca8b411a961dfc122804d2e1201ec97286ef012e529c0868daf1b5a0a9c1be86b318bd05fe00286510c361744a1482e70ae214e40bf824f0d0a1a8c20085ed0efe039c34e855d0a06372a3bfcb41049e186c192831f0492409460a821b16c91a8e12785390ca2186c192831f0d46039c1248dd9204a347471646a3849e17441928319041e36fc20381e1175d05fe002942902fe157407c86a28a07140c90046a38ca2186c2e88e450d0a394c20087d882ff15c402380050ca2186c2e8837528520b9c3ad875902b214d40bf869d03f239143428401074a341a34ec04702fe076429c800500120b9c0ac869d279236fca3284070fc256d4afa469d808e05fc0ec84c906ea0564261875b099e1a742b28539000a0b9c20095f5114222748db8895199e4bcc3948dcc8ae3011c00286510b8617441738e710a8610043bf8e4b0ae205fc7a981d9127e37122b8c55d1d36001473884010a860dac32885c30c361744a1482e708ca48044ea8d33108a1a0435187b30ae215b47198e9d252e397a351c4650eaa34dc34786a31d3a34d439b8e5e8eff39c430d9429049e1a143bf855d1d361f662328d328eff0b9ca148d07049e186c18f81592b5a51fc7199181043230523afc7410b711b5e2b185790af615fc7418e871c5e170c34781530f6517a60d9805f155d142e3958e648a07465439588950fc11026153889a87fb085410c90251b35063e37a89c682fb06bc02f902f138d034e942918b2a35027617f8df7054e3982002c00905ce1d6c19284cf0eb2132418f84c30eaa1d5c0ac94291cfa39bc1ba95b91d1602740028e8d0ab2183c4a5932d2b5a1a7472485630b0638c41228e931d1e06c410c92e1160e2bf444983a911122c04375818e800b39740048e7d2b723a2c0698e910e5602740ec8e6f0a7a363c173874f02fa38c4989808125ca0af416f8e091d261a3c2b380051d1e4754724865d045b167444992b108ea1bca002c5670d1e14f41b585c30c9e1f84448889511261dfc3be889d232a222c95895f50bd2055400281570de60ff4204875f045a4d1a0bec0091cfa56e474580d31d221cac2e8809d03b239bc29e836b05ce054c2b5817d0a2e140c74785c30c9e1f8444a889d232a222c2f48f810d1e1a946e18e931d2a07e439b86851ac5140eadc8e8b0a7a0b9c2818895232a3e046e181f91c92197468e80e91bb9140e2b5875b0eae1674326865d0c96099c724417dab723a2c2b581530a7a0dac1ba82e70eb6133c3ac84c90986) (ReplayFast.packedGroup 6 0x3b449d400980020f749364005800a00042af80f502fe4a3c0c7800900f656e4a0094271d2d01ee00092170ac60b9c7408e7f1be2509c2bc857f0062391c74182371c5d00260c780010abe05fc9478f8d055203d400292170ac63d6c0ec837305ce1d6c3ac815900123a047428df1284e14ec0188e47037619841be92251c5e225c910881d1d0609949e68135042a376c70382dd27110026000807b02b200042af95ad0b1e063c0bf8f8d001207e46ff8e2883f3000490b8f8d031e05642af95ad0b1e00240bf82a901ea00142b182e700be08b40459275113252ea0c7c0011f1a05fc15480f5000a3d6c0ec92170abe0b9c0ac8da91b4636b4a1395b92b5a160c6ce8da71b3655bc6d5872b03620ff4795417f9b3e03d4000921702fe162c72d417f82fe03d40028e612846396c00092170ac60b9c2c1818f1c86398c11b8e2a82ff001496340f5800201ec1cb875b00020dcc3ac855f2df2000490b817f01ea3674a8e86591b4e15e46d540f582fe001417381f90cc219640fe8ea11c6e03d4a1192d9046107f6000921705ce15e474b8e3328464b646e241f982fe001400092170ac63e341738e4f284636ec01781f91c96002490841f98c9a1d543ab8e431cae1d043d2417f8002485c0bf81f903fa392c7218faf027637aa0fec2e70002485c0bf81f9000a158c0fe85791d2e38cca1181af031e48420fec1fd1c6638ac7d7813b1bd107f60028001242e157c7ad82e70eb61d640ac81af1e363a8474c94230af608c4755802f0dc616ac7af8605166507e61cb89371b4d05fe173817f03f236746cd8dab03623c6a0fcc58f072e000490b858d000a3e34173875700c200240fc81fd011600bc11894232de2393a0fec7cb03fa522a118cdbb1e3637220fcc0051c6a38dca11927b1b7105fe2c780050002485c7c6858102fe00240fc8e351c76508c0c7920e83f300047c6858f001201841cb800505ce08b40fc8e43243e3e220fcc06105ce07e44e3422d8002157c018818f284637dc9478e6083f30b9c941418f8002157c0179395251e36f20bfc001242e16047c682e71b3a366c6d781b11b3e0aa46d6892f287503d672881af1c6d027602f81af283101ee34888a680130214192831f2e1206ecb88400580023d6c45384cf098617440608420800301ec04e902501021f640ac807b013a56b429b80092b72000400282e701ea39c47258035080247e432f935e81eb056403d809d2b5a157429b9313001256e40008085000a50a4173865b01ea1004ad99195112a063c729817f2e120b7c72a85670e4a16720c7d5b3232a225401a865b037616942548d6481eb396400280011c8a06ec004865b02b201ec04e95ad0a6e409410a931305ce4b9416f8e7928ca159c7958def03b2102204ec00900f656e4000800505ce027407a865b0a72063c7228e2d1a3a017c6ec8809086239d20c7c00500120b9c000807b2b72027407a865b2b66465444a94151c5206ec7ae911881eb39c47258e33006a150c200818f23f10276004807b2b72000400282e7013a39c401a8543080247e442488650eaa1d5c226864d0f563a7a04ec00900020014173875b0eae196c29c809d1c5a06cca0a85e91126085444480f5080e36fc7a980eb0a2e376480b8e750c9619dc73d40f580f656e4000808528520b9c0bf409d800a002432d800128520b9c20095b3232a2254a0a8e2b294e38e435185650a0638da004c07b2b720dd4000800505ce1d6c3ac8159046200247398e97006a100c29e8dc7009a03d475085830a6a1574751822d1c6a06cc02f837d1c9e07e40bd808b0f9a465404e437d836615ac33087e6845b00240ac87590eb601ec1ba80f51d42160c29a855d1d460004739803505ce02048ea8241045a378402d808b0f9a465496640f5801201ec192831f0c3603d471a9025279e002403d80f51c6a409430d87b281eb002400282311ce6100c6e3807b2b723a5c29e8001006a0b9c0d9805f23be20246f080eb1c9d0026118807b2b720dd4000800528520b9c3ac8159284615644a58b0b01ea4cb4ad685830012100c6e28dc91b7636e429e942e8013056403d85592b5a50a44a595b9000200241738e710ae24f247228e2d28ca017c4644237843205f2118c001010a01ecadc83eb00f656e4000942905ce133c595822d12963a5c0d98e35204a162c04091d5046202ea116c22d00f656e400081591c96393c0d985592b5a38a2116c07b2b720dd400094290eb205640dd81af1d2e38cc58580f50b164cb203dc001010a0014a14800905ce39b403d8e7f07ce08b4740942312963704723840303762caa116c0091cda01ec73f853d000a000404283e706d650a417384cf09921d5420095b31a1226dc5958845232a06cc44a8e5b1c5e529c3c68e851d06170c2b295e90fc101ee00080091cda00d4042800528520b9c3ad875902b2154c1168e810a8610048fc8849113e01ec0ec82371d0615e429a83e5137508de32892da80f700247368005045a3a042008001006a0b9c2a191f9108a154c1b5875b0eb205644008feb002e14d436b8e850552396a000c005285200240ac80010aa656e4736807b045a3a04200970d0eb61d642bc853513d219cc744422d801256e4a148b0b0cf23a2203dc009000256e403d8e47000a50a4326865f16163a0203dc001001256e46d184ff03b2)))) (q (q (ReplayFast.packedGroup 6 0x6e48424373a6ca0dcc0db81a920d125fe070824692ab16d4344491d81c210e2481cf0d0356420236bc0011c2e119471145eb8002001c0ef8e488b570c9436b4571877a0f5c77d44e9800e3b4cb9e4017802e00921bcc1b5035206dc76a43759fbe3fcc0d78ec086e741440d69096805303bc067401f893a270200bc379002e12a42b889b0802f007c00b80290c362764b87401f8052007c1b9815713750dce1bc801f0c76005c275861b06ea11044818a69270623bc3f9814f029a032408c960d2e39007e1bc801f2d7a12a448e401f802e13ac1bc861b06ea0ddc9c1835511de1fcc0a780c9086e13d4b5e85ea802f0de42d589b506f216ac01489ed09d219cc2d5837506e60f8c00f801713a6110404889a889d30de42d5802913da0dcc274844113a618ec4bf895504ae52ac3368675218a100485544e986f218ec27490b906f216ac4bf825712a913a627483790b5600a44f684d709fa221c3e389ad849e0d9a274c3790b5613a2492d005208206c47f849218a7a01040db8f30923303248434907a2fe4e0a480c347093123de88390f70e4a4422371c25922e91b5e000820a8cd3578442d4525a752445228ec339269113a6276892486f30de4292851d06ea0dcc36b837902ae2744254802486f300940ab861b06ea0ddc1b986e309d223dc1bc8a3313a626d41f183470b1e25541318367106e20f48a887c5029e199433480c90ba2235c20d844513d90de647b802509d2055c1ba837927060d5447787f3106a053408c972d120251544e4490186ea0d5401284e9029e032446b8379029a0464b968901135a5cd4506490186e60dd41f2802509d2519c4ee837706e603cc20e48f7804a13a4371815706ea0ddc1b98919124a240c48083e30692163c3c288f711da23bc47882630f8a20d43e3866528ce571c2e889072dde24824eec02509d60dd41bc890706aa053408c972d28aa27724f2c32d26f1278619495468dc71b8c34849cdad0a20e24e3c79d29a926a61ba837313524eac1db83c5878a3bf24d4c37506e6442c3bf911c9333058c067499186b62c024c3c25d2bc5087e10f94fa92fb1e7caac457186ea0dcc0ab8571133125ae82690cd035242322d5c37506ee13e42d5494d825a0bc24a3c4f90c9610e249ac5990cd5245e05e826d041922ee9d2867d0ef11fe630193688fcf18049b447a5867a180c3b94533867a44da012c533067e1394012814901e6271a012c0250ff11b560b1825d1fe5009601285332a7e27e42518a228a6714cc51189f9004a0dd41b984a10ae22732299c9f9142228a2297c93521ba3bba295c11702910516411901e80530ddc1b98532804b00940148a29065a26a2014c9a911761d54012852b0a4a147429783290656261ca63891709f228bc01484f5141100a60128305143a55e4a2a89910fe62334477956512f9009650e89a90f4a051445d8025130e57ac5178917128e0d241b2883709ea454459d4025828a26a4145833f09ca28744a6852b0a3a00a400f8017004a045c4ea814913c203dc05e896b0c2609842ef8f96828b05141458a29129a14ac28e8029002e14bc4fc86d50d66279430787e7022e3e8a4f2c52b0a3a00a400b837706e6138c05f84230c22045ca5e414594521e9450e837706e605149bc89e509c602fc21185d1299a27e20a2c9f9130e238c3e3837706e62c2c0a2853389c602fc20e4145930e26a451488a113220bdc295851d0c1e1f9c0a287ab21f9051617b801f126e490c3ab8533003e009427b814496170cdc4a6852b0a3a275430787e71f4e123c3d586e314111e964d48a1d14462d1c51487a511c61f1c5854b47917613d450494dd122d2ceeb9a8a0896170d9c4a3c263128d2c0631c8248942326a448b832d28a227ce8b093c693d3235c0a4494d929a271c087837506ee0cdc0798149097a4fda4eac4e3017e0522475c34911d5271e1ba837302ae0f944e649b7867e05224a8c32d29b925364c3811113f1252e2708f1c927f0ce415a493784fa0d64ae04935ae3e0f141e890d0925f18dc34349118d521e2a475c3292cae5962464c33122e24c5a45dc75509ca45a2450c32d2a8d1a7608c86d9090913a627384eb09da13a434e489d86b255c2448d3af106d212e3a085bc901342bc1e690a282af055c1d8801f002e02423fcc029002e045a3f6c4f709a10e1602083848fcf14ac292851d0a5e53144f285db14511b8e27c86e2855f0abc10647e189da0d343f645718b6a0f8a0abc15706ea0dcc2b847d9857a1c623d2cfd913f11dfe1e895908ae315c477d83bb1df915c61e383b51e05055e1e7857082ab05540ab87b88e3f096c8e246e386ea0de4a0146d78b720f8a34ec37506f22444a0189248d23124c24e89f28bd712a42498a108b5718dc21a457186ea0dcc1ea83c3221503f62b383cd0a7a1ca407e42d785ae4d422aec5c50b920922284c5170a42184a281c65f265214242f5440980e64c7a1fec05b07ae022a173c06100661fe2154c53f0b4108de19985dd09b21d9a118c4030e3d08b6342820d174d07f62e288eb0c1d07e60fc8b5f1afa166469041f983f22d742ca8b3083f3165c2cd8d1e831f01049a340058b0e2212000c0051cba00042af8f5b251e52f4453417f85d2380a03dc07b1c8503d672384711ca901ee0d88e2a801301b434792ad245a1aea002c0050012) (q (ReplayFast.packedGroup 6 0x19fc0258e491c9e39147298401078e1194681404b864a0c7c122857d0b7a14dc00083190416130c26792f708360e5c04e807501760324073804b000e532424f8e30809700042f68e211c6e3a840258e750352100457545ed800217b410c849f0dae387c70b8401181d17b671a8e2d1b720f1c2f6449f8352086457e8b05093e2bfa04ec325063e091400083190416027436d8717079e0f1c6d247178e2e1c840ef86992bfe38d2390c0011c221b5c10c8c068e2f2ba45d086990dad1b6e00083250632082c71089c11b563a3c02583d515d11b36817884e813b00047168e731b42385c73a81df01391a660d481b51b350e060008e291c2606ac6ce4169804a1d043aa87572e1a19cc3d341318db616fa025c0011c42077c75040258002389c734804b1d1204c474f8169145e37ec3668e7b0a960ed47db884523ea009471e806d0f7a4ab423786990b823aca012ce6900963a240988e9f02d228bc6fd80011c4e1b3473d854b076a3edc42291f50e2e36c42338ff907024a5c70780251a151c5e0008e270356141471e8eb3014e5922366c01700963a240988e9f02d239a42a893771d6628bc6fd80011c4e1d6c3ac84c9099a11fc23886cd138a14d42bf8e3d035636c40249273026e383a366c1311d3e15440258e89078604946d8416982d2012c5808e888b831d643ab857b0e2d05a60988e9f00963a24734875702d211bc34c85c11c7a475c59c93d716691a6639c84711d65170600b81311d3e1704756857902d211bc0258e891cd20004713875b0eb21d543ab8931166e2ce493885351d6214dc2a88e7b045e200c8c982bd0dd61c8475945c18096186cb864169809605a4b864381899213347fc848082d3005c59781311d3e012c7448e690002389c3ad875909921d54266857912622cdc93885351d6214dc2a88e7b1fc237ec11788530f7a38f47fc8409091205a4b24422f808246548da818f0d6605ba098c04b1d120004713853f078204c475984710e5208bc1cc41319cd200047138131035a06e471e92971b6104c63668ead00963a2473481312c9238f40258e890d9a3ab40008e270a7e1702098c3c10ad20004713853f0e461ccc2d18eb1112a224c8da91f528720ba41c08dfb1c1e379408182e100ee1a640988e3d08de4a5c9f28db08d9b012c74483c10ad239a40008e270eb213243ab84cd0d9a38f42c2874311a60b7c94b87330e4236c4758846f03724f94946888e8e87005c3ac875b00963a243668e3d24420f042c784c9099a3acc23f84710e52346c3a1855b1a1639ec2338dfb145e2cba366c3c10002389c29f81ad00da1b3475993e1251a4ab2366c06d0002389c0d683c10ad214fc2c093dd0e462e5c0c98893057a47d453445c1a86e3a52235c5550d9908be0008e27036e06e472b821381f236c2025c0011c4e133c025822f1d3e06dc0d681b91cae38f46d8935911ce162c1099472845f012c5178dfb0b823acc73480011c4e0c643aa83230afa49c475882b9051e28cc73d846b18da26049e8854d1d4e1a3c2a4872718a631ac46185af045e31a42ee81709467005c6fd80011c4e3ac4147832306320ae43ad87590aa214d4234898094530864508404b8b823acc264831f0646133459d8e7b0096383c241847511ce38f417a82c519320f341e78e9f073a36c2025cb3b1cf628cc00b85c11d662cec0258e9f0afa1d6c3ac8a29126214d2514ce7b0a9e2cf4758404b8002389c73d80411cd21d643aa85670e520f3406988c523da3ac46fd88950556040c3dd804b2d6628a259dcb470afa3a7c5a785c1168e162c2be8b3b00fe38f45b28e1b1b612cee7598e9f0e5238f4264831f06461334707848305ea11d41628cbd026e2cec3a14b478b823acc0008e27099213345a38e9f0a7e2d6c9f0889311122e9c707848324c2239c71e4ba78b822d1c5ad8e6900fe386c6d88b65204638f25b2c0011c4e3acc74f853f27c2224c444856700be04ec9a1933b1bf52d6e5a38b4f1d3d2d1e00b875b0eb2154429a8931094e25122e0cb471d3e029c5ad8b650b822cd25b2d00b1c1e28bc09b8dfa96b72d1c74f80a725ee28cc73d4b47968e2d3e1e98e94968f39a45a38db1252e38f40008e27035a14fc5a78b97112a46d407c8e5701e640ac6e74b4f9cd2402c70787550e461cac7588137223e37ea5a3d00b0272383a59dd0291bf52c2e3ac87572af52c061dd8e9494d316043ac875711ca1c84237839f0782029c74f4a33878e3a52517c0170002389c3ad8759145e395c07c8db1037206ac74f8e3d02b615fca1285350aa239ec74a83cb01ee28a2517c0011c4e06d40d48db1081238f2514ce7b1d4e00047138325099e0c642618dcf0422108c0f1949a94470eac3e84a1d86420c5c1584a11836e077480e4a0d8b7e15ec0b485ba941318542ab841c83d3058c0f440b1802e02c4b7340b7802e02dc90e49f993f22d2c2498b4893f312742478b5293a733844e949ed802e15649f149dd8026498a4ecccd91a8e317469d88eb1a85274e671848f19d9274624e8bc08d3b0ca49834691839a099c1244377a2a245348a2869d2655009623b8eb2803f0d241968362802f009400b8377003e562434849c98b6a1a124e0ce51036a36aa4ddc4eb260922361a9888c936b3dbc82f82212191055e05e8208803f055c00f49b186aa51524d4d5490356) (ReplayFast.packedGroup 6 0x40940008d99036e198410a83d31e5509961eb81bb15d108b631d91ad05be0b7424141e183c203f40008e1d1d163a5c6d3865f0a8a06d401991f30fee1fec444889f103a099410a912b07ee4b6c74c84311bbe140c8128e3283c303f4127805d099e130c210823103c23a2c74b8dc50cbe101c5d793d30d09078607e82310986133c210824f00ba00040f08379036e08b46d48d95080e2baa116c661049e0f5c11643798002387c6cc8db7080e0f5c5cf4231800208c424f8e1e8463077c0ee8dc6845b4f4c11641e1872e093c00080071d1a36946e181b70cba40ac50887f7042a22240be90251c6105f602f928881fb093c02e80010eb61d643aa855710a2184430b864d0cde5bfc07e817d000e370c7478a291c6105f61278325063e09140f081b102f907860008d9b1c2238dc9678db882fb00042b581e1046236647108db707ae0864017817c846314fc0ee86a31b2907865748ae307ae08646d540fd800238746d38dc51d3238cc1bc81dd1035017600083250632082442885aa807f012c00080fd1c3a3a2c738854b007e07640f08da7079606d4a0e82e700b2016c02e805f1cfe377c7058e3305ba162c9f541e1864a093c18c800102d303cc104403f809603f47388e8b078e012c07e803f004a05a40008e1d036a369c0d48e33081237d4738824f064a0c7c2338ba104be077412882311b8a301c33780e7049105a602580fd1ce2000470e8e8b007e00943ad875503c23a640b4861707ee4624424886527e105a6025855502d108c63ad87552c063a6c2328d0e83c31d6c3aa866f2c0605a659e8e9a81fb00fc127802500021d6c3aa80fd000e39bc02081b702d23a3c2b2865703c24ad449083f70c2e15540698e9083c3195c0008007036e39bc020824f064a0c640ec820910f21fec8da881d112a4b841e88da50ac238c410c826482d339bc00080070eb61d543ab866f02d236941e881e103b21854b3e960307ee08547489189108a46544448895084a50ec117ce930e6e14020f0c3d10cde000400380410eb61d548c6887907ee1ff430791b70aaa4b347484169845e000419284cf0632130c3aa823081fb00fc127802500020c94267831909861d540b481e101fa19bc1178231883a4fb2117c32509920c7c266822f01ce24ec12188e7252e4b94241422f8eaa1d5c2a1967c81fb0f2400080fd1c4206dc07986da81fb1984000822f046206c47088409252e379c07e8e2484630f2411886d7165908c63ac87550e7a11aa117c565079219843ad8755036e08c449082a907ee22548da943303b2185c2aa822f01ce5cba117c04101a6372a0f0c025007e05a41e4853d0cc2093c0008325099e0c642618755045e107410486150cde17b401a81bb06fa1b6c2b283831b6e07846dc46db800238841188dc88bdb36ac0008d99036e01043ad87550aca4b84490889507ee46d4a1981d90c2e15540698dac845f00fc01287550eae1eac33784cf099250c20f0cfb10376133c2648755166e0784741934d204907860dd80350a7a1d6c3aa856525c2248444a889907ee46d411792752866022c0ec805d27b6185c81185551c1905a633080011c2e14fc0b481dd1b7e078471685ed1b421a8e1eb803306f917b671680011c2e14fc95a8d1d01ce37620f0c0011c2e05a40ee8dbf03c203cc6d041e182b6000470b81b70cc23ec473695ad0aaa000470b803307ae53bc2d2889924ea0ff437341698002385c29f81b70cc205a46d083d700660df47d888791c5a39b48da815b2b5a22542aa94ef0b4905a6192824f063200040b482090cc2078473a85611c5a039c9918dd88ac3005c0218323099a056c204807324e6043497d41e1802e0c9412783190002082402184cd0cde150c0f085852046102403980af26cd150e3aa8757018207f20f0ce2d0002385c29f824f064a0c7c10a8243086239b49178d3e82d3000470b81b7256a2ba201fc04b007e39c495a8e710002385c0db8e7303be0c94127831904162ba201fc4c3099e106c127804b004a00040b48543007e15840f085ed0cba1a8c0038e910bd601040db8879236a1cacaea46a38bda00041e4818d0d46388a2f6c01700020c94127831904161d6c3ac8e1d1d16077c200865f173e2ebc4af83b30d0a515c29a41e1802e130c267841b00020c94127831904161d6c3ac85630a6a078470e8e8b03be10044af41e182b615ac95a8e31080226e201fc025009605a426184cf08360004192824f0632082c39e81e1007e159c2b592b50a0210045cf81df1c4a592470845019d26592471841e180020c9412783190416012c70e8e8b03be10041e38b9e807f130c267841b00020c941278319041600fc1e4922f07a2001c6d281b700ea07842058dc3008602420f0c24f0bd62baa01fc65d0a8600040c6800708022e7c0f08db7007e06ec0798d98807f00043aa8f31007e447c6f3418d8cba150c02081df1f6905a600087551d1a387c74b86610082152c0db83c902d21cf40c69291112a46d40b7828b0c3106362b3856b031a592471a4169802e3a5c000875b0eb2158475181690ac615ac29a815b1c6905a60008e1f0082034a025c0250e82012c2df81690202133c264934c893f07846db4169804a1d042df86732e5d02760208500809700943a08169009619cc2df404b8afa1d0426784c325ee16fc9ff92710836))) (q (q (ReplayFast.packedGroup 6 0x6d470a41e195f25c320eece59079e367a098c00106320c8c15996fd0e7607749e8813083bb149c2de41cb8e7658b20b7c0011c2a39941478dec81eb020426784c90986133407980f50b2646ca07ac00b004a133c264831f064613340b7873501ea17041758481204a4d342df416f81da05ba0d8c1a91c5505be26484cd09060e7449d40f58e6a2c2a040c00b1cbd012e93f86f5254100fe9ac805c8073017c4274033800206dc0d88e10801700940008757007e0784005853f0a7208c4709942b1c3d002e01c8025007e020402580f503ba07841c1837900160af4000874f039607c444a8893236a22248fa842506960aa47128d93006605bc43c82732d1a20a409c82ca855300043ab873706fa1c6c23787bd1c3200cc3ff41f18ad61d543ab85a105ce2e5a0e5c1e1004a00fc040804b01ea077401c838306f2002c3ab81cb112a2e5c3708b3883970aa40f881e1004a00fc040804b01ea077401c838306f2002c2b58153236a072c44542a9810207740f08039070624ca0f8c08103ba078401c838306f21d5c3728b388397009401f8081009603d40ee81e100720e0c1bc800b0eae2ce42b580010e9e1b842d188931132222493a84250c46072c7478e211b2200cc0b7887907fa0cbc0f8400b857a0e0c00087550eae38447188e371c52054429f865507ae1594154800b00c22254717837d1c760e5c44585c31c6a19f43d543978eae1a3c36e86e51c721cf46964383800206cc0dc8e1086f300e40f081dd004a012c01f808101ea00043aa875706f2388471b853f0ad6017c0c993430e4622243d388930c9a0aa21bcc03903c2077401f802500021d543ab856506f2017c1cb93430706222470980071c4a224c32a8737282a1e9c33e8e1e86f307842b2803903ba020401f802500021d6c26784c30eaa38447188e29006619541548895113246d493a887907fa07642048db902da0de471a44098102374c01f80eb1c510f5e0008e110066159432a8f8e872f1594000875700be4d0c444889328760e0c70980071c461954a1594151c3d0e0e2b293431112224c3aa87570a7e0aa40c982e78c9a1c8c3d3403985ce07840ee8025009600fc04080f5000236746d28d9b1b5636642b586550a7e06b41548895236a08bc6cb80eb00710df639b958c807300046cc875b099e130c3aa8d95007205b443c8da903b20de633e8a090c210b9e0f081dd004a012c01f808101ea03b407c80011c5239247098e511baa55bc29f81ad045f08840328aae83c300fc0258e4b03c2012c01f8e4b004a020407a8e990002387471981ab03ba00cc8ef80f11bbd08b630e888a83bb012c01f81dd045a392a0eec03f03ba08ba132d68d107108be1e98e4881eb08bc7258e4907a608bc72580011c2638a40d68e490eb2099417383791c8e0df493b846f267a03d21bec22f1c96392413282e70eb21d5c15e88e50e5239521bcc0011c2638a40d6856b0eb60c943ac831f0eae10c42c182431baa192c032864d0552224c39488891caa1f649a142e784ca392c0008e131c5206b459a42659c960004709853f1c5206b42b5861b0e461cf439b85a31ca6395444a8893236a2224a1c92611bd638042c9889924ea224c4448895236a392c0008e130a7e38a40d68d8d0e9e1d546ce8033084a2cdc1fe887902de071c19981f0845f1d543ab86770f4e1c8c39e873701f203c41174231800214fc29d8e22845f133c264843700021d6c3ab85830c960854116822f046236bc6cc8d971b36159c29f8065035a4b5a118c2310a7e00cc0dc82e71126099444484251c610b9e5cb85a30ace38ea132c8931132222493a842507fa374a118c0011c22388c71281b3084a4834a1d422f800238747198e9d1bbe15d40328da703561b32116c1dd1d160f540f0c0f91b4d077607c83d92a6d02060ee8241099e1324040843683bf52dc41c41ddae1a020604088e70992133497286ef090505f60398517034501763d99024807f00fc02e8049258a00fc02e8049099e130c0798421071d03f60db81a91c650176127803f00ba012c012800101fa05f40ee81df000e494470e8e1f1b3238640dd8061105a00b428741df83be481c0db8ae883bf3a2c74b8da71cfe15140da83bf05cd0776127805d0eb61d542ab86110cde5c320bec24f00ba00043ad875502fa155c42886110c9a19bc0ee80071c3a366470c8db71c4206ec93d41dd83ba37146ca8fb11b8105f6127800103c208bc0be8e1f1d2e3a043308fb082fb08bc118804f0002077c32f8e1d1c3206ec030850e81fb00fc0258025000203f40be822f045a38740ef8e96845f00046cc81df1b5108b61278025009600fc07e817d03c2198400081bb07ae08bc70f853f00660df471a822d07ae2cca116c58b11ce020426484cd045a1a12117c24f03c20f5c0dd8661000214e40ef822f1c222ccc68e868508623742117c1e100021d540ad95ad0ab6388c11787230e4a5924712422f8b4a225c432844d0bce2cda0f0c5eb1d1905f607e8397049e00040f08265000e3a346d281b70a7e00cc32e88790fee46d4444889502fa38c40ad95ad0ab63a44395859f0ace08ba132c1e10002093c02e80fd04ca36640db866106f210c43428af286f30784000824f00ba09946cc81b706f2365c1278325063e090c9fc8d9a86f3005cb97875b0eb248842ad8dad0e56) (ReplayFast.packedGroup 6 0x173a36dc313063a465c26085ce8daf0b9c8e846cf8e1e156a366c6390f351ad66aa955e8d47092411882428c8352f40a484e50c1d18be27a83a30da1189ea07814c8c3b1d4426e881e840f075410345ed9982127465945eb8bce16822f4d60d0872046430d95168b83094c46845ab8a9e4662280c021003614022d1c70f0e1201722d0c32d2531167e272860d018e4d3a2c1c6ff0d7e08142ad40e3839a038a2b0c1cd0d22099c071c24322f227b410440b3839a02cc071937c881b0dec206455b89ee1e4a2a2c4e51fd24e9429e96c68a870e8c21b42058c8618f402e404b8796012a0fac1f5040a0c9a29fc94112ca058c4c24521a492496a1dec3bd0892484c95d41f18a420bdc13e85230a2e07c229ec33d2cf656548cb85f700b914d62c091970b8a01ea233c1cd23020c4c105418f8a96119c0c7450f8b8a160c02e450d883e45dc003450b865a098cb2040c58712031420e450389f20fcc31e843a851321ec23b92f4809f013c20c83950ab61de200bc0170511140600b8b188993005ca22449f802e5bda240c0172a2911ae00b96da889b005c95f4425802e52fa204c01729c90a6600b829887fb005cb3543d7802e59d206ac01701a90e6600b95f2872f005c320438f802e525a1c1c01720ad0df600b915a86f3005ca3a4323802e5692072c01701c90afe00b82be863f005c3f24319802e534a173c01729290b3e00b9338812f005c04b42a9802e143213dc01728c108c600b93e2845f005c99641f1802e51ea0f0c0170c5d077600b94768363005c9df418d802e4eda0bfc017278905be00b93b481eb005c97d40d3802e4d5a040c017245501ee00b91e280bb005c29a402b802e00aa020c4f70dfe1e4a01fc3bd250209ea012c2f7238d002e024838e800b0174005875b00f6056c012803f24d6142c0028040807f009403d805d0b1e002c01f80810e921db426784c90f1a133c264843f01c255fa040c01702b61d6c26787590992156cad69221086900fe012800b00021d6418c8755064600fc2ad902905621b3a01fc017004a002c07a800106460c641598c5702de014c03d815b007e020403e9154810303d4191800b0eae34b4264831f099a020424182ef1a364af464f408181ea1324005800106460c641598c570eaa34ac3ab8d2d00f613348eb8aa728d2236498b8d10807f002c07a800106460c641598c5702de00fc03d805d063e006406980810263189c177819e81a700642c784cf0992164cb8491d5282602060a094fc807f0094005807b02b600fcad6855b01ea0174285800106460c64159858f01021d2462b816f00a6133447384c92472120a040c05d0016009403d815b007e56b42ad850b01ea402c0ad95ad0aae04c40408895236a380c09c8e611b3e05b4b75408182b656b429b85a30b4a15943268e611cc61974b378e42807f002c098801700ba14fc005807b008203d43ac875b02b6009401f855b0a6a16247338e5b08e20e6201fc01700ba002c03d8041004a03d40ad858f0eb61d6401f85570a6a16243a48b34807f002c730800b00ba14fc03d804101ea00fc72d816f249a22548da816d028236f201fc00106460c6400582b301ea2c22012c0f500f60174005802502623964020853f1cb615a401f81b70372390c6cf93591cc602042ce86551cb902062b48895112646548fa884305d237b42c98e02807f15a429f82cf249a23146cf8895112637b401f91f502fd01063ac84c90eae133439188d324d500fe08180450f75009600580011c2a01ec0ad95ad01ea01740058025010200fc29b8e591b3e01040dc818d01a619f433b8e611cba398c20085651e61034e020818d0a6e1d54694966f1cc6159406992911e62399444a8555236a39842f39432831b1934b378e630aca193c0698e610aaa3992040c07b01ea01740058e43036e390c26784c9204a3974330934d166501ee02e800b00f602041ec8d9e81030174005800101020c643aa8323031a0acc0d8418d80160174040818d166a1d5459b8025063e0c8c350872f05da2c5c5988b2509b2072e196948d2a8906360e5805d0016000403d87570eaa009418c83230e4649ac28581dd031a1e9a0eed02905620b6a0c6c64d24d6000470a8e431b3e38ac72c853f0bd215ac02f9435031a0854731942d1cc1072e02e800b000201ec040802503ba193433e86771cc214e470a8d9f1c56397473181cb00be4a2c6eb80eb1b79077601287550eae1eaa0e5c53f045e398a03dc0f900f5020600080811c2901ee26784c90986133403d859301e646ca03dc00b00ba01ec18f87550eae0c8c17580f5162e2cdc59c81cb16622c9436c9713065a23c43e3954681eb002c07a805c83971d5c59c831f06460bac58b84c9099a120c95e8b2e83631ad473240f587a63972040c1ad1c55017607a80f90016367c04080f5004a002c33f85bf141a1cec72e813107aa000419183190566133c26181b10622495c20d81cb035638acb37805c83971d545998b370d6a2cac2ed8ea283631334264847f0362399c9ec8e5a8363399423484651bda396402992288263000470a40f5810203d43aa8759004a002c09881cb0362154472181e10eaa39940ee86b483c307c46cf41b180020c9418c831f15f207840ad85272bfa16ec33c820b1c8608c40d881f11b3108c64e7892c83c34f440f041f18002)) (q (ReplayFast.packedGroup 6 0x24cc258894f26d204860908302809723d4496826b12520d14136892701e2093c0ad815901f203dcaf1883722a245345a6804b08fa254ca0b80cd04423b647f890811e76078ca0590890cf6421223ec43911ea53ec81a83591256520c4a0939f08fa0c04462404b969a147c0ad801502b2422c824912d1e9e3df478b938300ca012c4a9911b16320e525a6c61b0c6e4e0c4a94b4782b60564845904903563c5a59ec3330962179c87d4b3b9d6a078c78a49a9800e3cdc2039044921f056c0ac867d0cf624164d495491fe206cc82048fd920a12c447c46eb87da0934a39891311fa243c37597128427056c10949e782b605741ad95928427279c71e81ab04252cd68a1811d29c5064e032819296671d5c1ac917a965f1d5c596c33b22f52c6e0ad81592a923b6475c867504423c5a4cec49d13392c6631b9524926745348a884f312660532585c33526a90f2686b90f5079243aa584c1192bb52c160ae815906760842580c4d90b412bfe8a8914d2c3a24ce95794628f4f056c0ac837512661e9a57dc32d2c311ec6270877881ff05cc240406381fe018c3d8400d80c602540064aeb85064e32557c30d09fe154c0ac839d0afa0f7c2dd85bd2b321322534c4012b7e19449af4a338df60a14177474d8e8e029c3a64a3184d245e2517c33f2de91dc62a7854d0ee128ae95182fe85a3011c8dc410d85ba0b4408648ab8af2154c45546f5868e126437a8432945313acb0045619f1a107a121c357039a090c0cb8755067a1584b1d80f48ac30cf43aa8357039a47242b04a2589ee1bfc3ce835b0f2d285619687ef22a2236c41b887d2d320d9432f84fc94235c849bd84d509a60d1c276833f017e27542cf8aed14221de4ae78b4d093220dc8a8814f28aa03245a4862f2bb128461a384d526f6167c57684ed142218043b58b4d093220dc8a8914d029e47a4a2a80c916362d247d98b512706186c7994a1189a602fc9a74a098c020a72323c3590c8d0e6617b839883d7094c0f54933849e24ca472c4c711c907d600081f4818b138c06249f5865253723bfc3c90efd265e12a899693e7000481f494d84da2532306c33d0c191b6e3cf86da926f19b48c246cd86b61b32280c0130a01152e17b893682e3152c0b84319863a0c62186c553061927be0008e1093db00046cc49eb8002384a4f3c0011c4d276e197968084470d2c11149cf8eaa54b2160c7530581271619d96a893830cdcb0f439986ae0e621bec4f506f907ae1a281ea93730e34b8c44c986f213224dbc3291ee1266e1a6969287fb0d641fe4997866654124cac34d2ac10c8e1ac832286330c9418c499389ee168c3cb4985850a1a7a4c0c4f52c2d25d6115883692d71e7ca914967839a44c24b2c34715f5257e0ad96be929b0304a99493b8d160dcc39b925a92331d548af42a38546519a428c85102ba05641278156911f0d6c19341578676055a428c24f12ba249c131825712da1ef44ab484f911e4f1a416c15b02ba20b23dec95d10061d3c4b988f902b605743de896f10a20d5c416c2450486186c48c47bd8f7a2594279815b02be20b4b0c862712b60464383884e905b1d84a9f882c8f7b5374ae58761105a54fc4b7421ba82e086c9c141b782b61ef40db9061035a42fa0dbc1a9036e42123afc5270a3e1d7a499c15b02b224961ba81a9036a3b3a44ac3471129210612d8840924309ccb51460d82ba056430648e7931a520c50248e58996109c23f48d382b60564ad748bb867e139445d452187461482462c15b20e6440c7ba8fd7044223ec08e8974909f0d5c17a479193120d2c4bb424d82b60574126460d8c1a0842100c31302ba0564969852d0a4e08d407884390ba2099c1a0824f01f21e441ac884f118a08043d648c5929224a447a8953108313cc42093048403093c133852d0a4e08d4078843901f21e4428f815b003a009c10093ff0b761cd41d1894c8c831884a8b420184020c4c296851f02b6005401381592a720bdc08b8640909f25dc49689ab11fe26cc2798621260a23b447787c50fe619942cc89970746213a3c8c52d0a4e147c0ad835d0f2210ec1f6860f0f3a16e44698977125a26ac4c489a5133623144d748d38a4e147c2dc815b02b20c041b39539106e23d4495894522a212e2462c445030e165c83e48c3abf64e0a44fc24f06c9225e1278208912b5284a41488f906e45448a6887891170cb49e34877865a27cc43b47d98fb2256a185c7250616411a43dc4a9094627d243cd4172c124e0a428c95b11f2501c4b9484fa8aa2682424c347068623f2421c22104364152416c3290656256240fc753038e1884160481d893a27ba40dca1513b612c44b2480386b6056c0ae93fa8fff13944db40fda13e3ef416290508067056c0ac80331c96384c0d68e288067056c0ac803301fa38723f2c7e512e225b42ed895e8ffb056c0ac896a8fef1e1432884fc8fcb1f9451885df13d51f962f385dd13cd1f664ca85dd13251ef60ad815912491eee0ad81592076420c0d490ba8f670dd43d3cedb035641423ccca250bba259a3c6c15b02be48c23b6c343068a25d23a7c3470692248a3a1c273208d1cce1a48725a62e1c8647187c702111c6e3aa833f22f51c5e491914514551bd641b84af254d1bbe3d691968dcf19f4a7d46dd8e26141a126c35704991b6e2f786db0f3212f42639197062e) (ReplayFast.packedGroup 6 0x121e10980390f4e056c0ac83730a4e147c2de83e1076200242dc86730cf23fcc84c9095213629a48484069851201a2174c2130072056c8fe42a59236537450741b78656084c12e892329be285a0dac1b51db100f60d78eca8013002401e821302b6056480a81a920e500f6004803d054a26941098039036e214412f89ab0b6a2932152c00905130a24109429b802a057400e80230eae0d6c212428984ba2142034c21312ee0944428403d801200f410980390a4e147c42881b704ba09442dc880312ed00f6004821310a2097412889b312ee23fc01c830106ae20b2004c2130072149c28f815b02ba056401e8069090e00241818301054a395c0db95ab05aa0a6c2de83df05b21212004c487007a00540138009022d01a601c90a1051201a41804289807242841748069807a084c01c815b003a009c0ac82bd00d21c8c0969061036e4284ad58fc90e7e1ce498f83df0ffa433c1d890b10aea1a3c1444069803a009c09682130072149c28f815b02b241840db95ab1f9216f42dc83df25aa01a4469864d216242ac85c8d3d1e81149601c909285d300f417c800985560a2c39182130072056c00e8159200a41840db95ab014e1ff42a4931f07c20f7c86783b1215642c42328008807b084c01c815b002a00740ac8f99200a06dc85095ab007a0ba4391873f0e721ff4867828f08d2152434786bb118246dc04883b107c24a1485542e98426056c01c81592b5642840db9061200a149c28f801d004e16f496a83b107be42ac858818f00da15dc42291f505d20e7c9568fc908de4bfc8674487807242821e8c35322ad0e464d7849713410c7e4d989af0dbe2682151c76d0f2108d63a789b306aa23fa109c93d128908068f49153228505b626b87e082bf1f1c24c412186522252025cf4921de101c87e403981f2057c090804b0a4e147c00a820100720e442dd893101a34454292912707a23c3201cc12102be03dc02589490402084c49c80f101f2093c0ad83b1128a11148408f4b1ef23c3401c8065012a3f943e687cb236a1f740b680d10cce13b415142139272147c00a8159000e3cdc2018395204108060908945040203dc090804b049e0934496826f0ba21c5c3068b01129d0806090804b1292057c12782672346249c496895306560d241b288371072454446d8945046e1c6c4a7415f81ee04844968201042613849a7876f090e1d5402585270a3e14c40af826f063e048407089e712a60d241098201090e249c195824f06ca20dc8a6852d0a4e08d41ab86eb1e6624acabc89408e371c6c1ab88f5128a12e4495448781821832100c04b090e080459787aa890f084c28f852d00961844126c0bf2a9d084e025824d0f561d5c109804b049a1eac243804b04dd11f61a18432849b012c126847d090e09ba3ccc8e71225121e07089e688fb012c090824d0e3624b4137892712a60cac1ab88f52c3224aa126c24d02ba056419e92d2849b14b428f860f0c261d54109c2011659048607c80f100960484127852d0a4e147c24387ab0f5a1c6c23e8201046a084c517824d0c263ccc4e98367106e45443b084931226520c4c64761903a281233ac7ab022e1ffa243c75713ce084c596826e88fb056c0ac873d0e7654e2109c20104dd048607b80f108fa05640ad80f9120a149c025851f07da16ec09082670a5a009c298862f0426118427191a909a20c444a3447d809614b428f847d0c1e012c293851f02b6056424385b901f214fc39f93a48a7f41cc80a81ab1df1121e0ad815901f2241223ecb05024303e402585270a3e056c0ac89050b7216ec39183b102421d74243847d1fe24054053873f209e41343478575119603dc078826f20423cdc7b3821506220254984902c88fb121c09085270096147c0ac815b120a16e4296847d2842138428e875d0e4616ec0d59073014e1cfc847908d0d1e232c07890790c5e0c4429f847120f5121e09085270096147c0ac815b120a16e4296847d2842138428e85bb1d96029c78c80f701e246a431783110a7e11c4783447d9fd2048628f804b02b2056c482852d0c2204843f280f101ee18b49a7831111ad10be3cc8a188243056c0ac9089208a06ac78a404b81ee048402580f10a3e0fb405f84e3269e1074338890f090e10e2090c121009603c4135815b002a056407c890f120a19d421c8b47085e11f444f412181f2048238bc345068e23ea090c67d01e219dc3f480f7269e19fc0ac804b02b654e421c8f652e5e09b4135824f002a057400e802302421c5c18082f90f420d7421241218cfa1e8c090471782b2056ca9c801502ba007401187170f520c0c1ac84248e2f05640ad95390f421cdc38b84f50ec11c5e0ad815f10360bd44af811907461c5c52689a48e2f0d9c41b883922a2236c38b946911fa247a40dc2d909061d8646293fd261a1d841b3883911b6537440d48c5934a244c502876129b9227e0ad81591ece3fc44d4822112f111f607c815902b6241433a8b47121e03dc136826b120611f458d8b3b12ad11f60d583d5211229a483c41e389be1682025c26d124e03c4025847d106e20e40f188db12a61e7c58c894f096224e223ec92d04da249c195826b12520d1444f41e384d624a41368927038e24b41a28753065623d409f8807229a4544078804b0cee1fa433e824f02b603dcaf182c3269e20e4495893911b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bd43478549045a1bb21fec05128d90f5e2be857f071e1d041fe840907ae3baa204c5790afa48fa1fec7410af215f420480f907f9102686f865921b50ff63a0857d21250f5e84981af20c90e6641f8835106e45341a484eb09b21fdc580439786b6099c8c0438f8b5a15e42be8b31164a0e5c59c8a3b071e28442768347166e28540a780c908710e5e3bd85ad164a16a41cc83970f550e662d68a3b0ef616b42d4857b0afe15e42be8399123a58ca1ccd13f211644844419516872f16b41c78b39069215e42be8b31072e2ba424c8837229a26ec48e8afc872f16b459883990b5a0e3c2d4857f0af2163c1eb873b108e2cac22283970ba228ba1ebd44b165611141cb85d11fd10e662d6838f16720d2445a88b7106a1f1c24c8ae9166213aca33839916561ceca2543978cc60e5cb194399916a22dc41a87c728ce1264595884715d10e5e335824f12fd0e3e2d685a90af615fc2bc879d0ab61e4c3ca827f097a0c4c3ba91970e7e4cc413190a104de07ec07c853e85e716b42d485790afa2c5c64e8c8504c60bcc6518a87068e513c3ce8ca11936136458084330ba2176c1c78b8a8723176c0f142f38b5a16a464e82f30c422f942bc857d12390bce1c8857f0af2422c2be912100da15ec89f85630e4611c4956885710ea0bcc379873f0d1e44f21c8c57b0afe15e42be85630e461d0439d906d21be01b488090ff08e24c54956438f992a0304535934e85e716b42bd85790afa0e44651855b071e0bcc64c8fcb08e23f521c8c57b0b5216b464e857f0af215f42b190e3220641cc884806d0c4219a4956438f8ab604ba162c2c508ea32621c1c5c52c4d0a3e1478ee2848715542e3802280130024121437d8012264a1bcc0090dad0c8e004850e840b0024102431f8012168a174c0090a690b9e004853c859f00242a242a98012160a0f8c00903e102de00480b68163002405840178012005a152c00909910a8e004849e85370024235429980121022144c009139d09ee0048298846b00241fe422f80120f5a06ac00901a9084e004839883c300241cb41dd80120e3a0dbc009070506c6004837c831b00241bc417f80120c8a072c00901c905be00482e682d30024167415d80120aa20adc00904f50566004822e81eb00240f040d38012077204cc009036101ee004818c80d300240bf405d801205ba01cc00901e900ce00480d2805700244424027801201ea011c00900b90076004802a802b0d6c1ac81a0801301a400480150e820c0c19b8015001201a43a0852727fe0574181816926aa1ea451782ab036e03cc00a800900d21d04181875f10f6026450f40158072084c0ac828902b63b3407980ed004605a400480150f5e1eb419f8b32802b00540b480690012009c17b8675001201a439b801d042600540ac828902b600e4766809102d20d64151402380d2002401180330f4208d43d1816905ee056401c815d02ae0a2401c852d0a4e147c2988959298e25744b8897306522c0451485d12a1100ce034821306060564144815b00723b3407980330a5a147c2988527298e12a44b741b780d20c0c0b4800902ba4d543ff87a8806700e40ae815922dd008e10981590512056c01c8ecd053600cc0b48069001200540ae801d00460ba418180ed01e60cdc21282d526aa0d043d487ff09ca0aac3bc866f036e007400a8521012106de144803902b606dc1528977063e26d2152c28906560a948a38760836f06dc4d942e983b201a4004821302b20a240ad80391d9a03b4174831301e61e8c0b482f70e6e0054013811713aa052425f84bd10350ba60348159042600e40ad801d05123b3400481690e6e005404882a38a42257a14dc21302b20a240ad80391d9a05a40ae835727e905a60b48289851226744d2416980d20be419b803904260564004806906021d040ad8ecd006645ec07681690f42581c1ae41698072084c004806906021d0417c815b02ba05641c88ecd05360cd40b4429b85460024034821306021d0414d848702b600e41c8895712da256c174818720b6195482a42a3801201a418081d90a4a1d0414d848705460e44296851f08ce0d7419583610f3a20dc30891510c1a10bc3ec84b9093a242a306c2130072056c0ac87bb1ffa06b482c45258072084c004806906021d0401982f9002a057400e80230849121e0ad803912fd0e461c88850853700e40ae81590c36121c292829b02ae23e44b9956b12b5121e30d800900d2084c18087370e8200e40ad8015003a05641c88ecd0122121c195884906c220dc8a8914d0a4a0a6c07085210f325ce43c281b6853701a414d82f88a4b007410980150072002403483010e8200cc17c852d0a4e0574011864b0f1e1092243c39108cf01a44c4800904260c043a0803902b600740138159025623fc08e8fab1f7206b47e0439188ce084a034c009042600e40ad815906e601a4339839110a2119e144825f135501a62338069072300e40ad821302b20dcc00483910e761bac00a801d0f4e3fcc828909f01220f841ef818b07624244292943d00da4a8c95644678072056c109824701da1e9a1c8c6eb0072056c109815906e60024293851f003a009c2dc85bd0c1a19e4339878d08ce04ac3de87a7090e09741ef848507211bae01c815b042605641b980090a4e147c29887350b7219cc30688032bfa0d5c38c460d80d2) (q (ReplayFast.packedGroup 6 0x1a0238dc83706c50b0e1aa8753027e45448a682c3100d1c5e040937c87330e64ae346eb863a206230fc3590e260dba30ec55104090aa615496d3040918363809373098a152409992530c6218ac03d95430045152614293ee8a5b027c2e8934e82bf0d24982815f11e112ee3cf96b929f511b622d94ca882318ac36d43778e261b321b6c25b0b410dae1bb836b06da28821b8c3a307da561a1b7c4f90e2d0db625189f686d70ddc4fb836b091e281a1b5c37713ee0dac51384dd122a0db425089cb06de28b43ab87a1134e0d1c1b889e3018b138c06243719436269c51385db0b42096ca2e897a86df0ddc4fb84a113960dac5138915027e0dc41b784f306aa187447483a886db0ddc1b58a27122a27dc1b68a2d0e36269a1b6c37713ee0dac51384dd122a092c7d9939f134e0d041ad898f143625ec08e825b0dd618342d0436b86ee1d54272836b13ee12844e5848f140e03161f684f50c5e031426880db01be117400e436b86ee245409f89f706d60dc41b6836f13c6187c027846d140e13c425d8a2d0f3a4e947f484110d7e1b148a888311cd60c8c9299483131d12ee1bb846d140e2454278861f0a5911b630f8377122a04fc4fb837106de11b43ce8a2d0ea613cc1aa882f11de518c36c84bb06ee12141d184a1139511b630f837713c624544fb841108da02ec516446d827e0dc41b787530a9110467f485d1274a1a841b5837106de2174436841108da027c08787fe8e430cec05e81488b071c84b4c452d8ea6160a25dc119097511860f6947287530e8c3c287830c361b6429643778eda1e343b7846109d61d84253849d092626fc48689f1075227ec1d183770a1e21f407494670ffe1d7c4eb43a986d60db43f387a30132013c1d4910e88c3118424e8a028e9f1f9c2da804f07c511863b684610f19153e19f879d0082035404c85c5059d106619f874f276610643ff446181761dba174c78905d1090e2a7854d145d02ee27c84e50eaa1e7413d93a51fd2513c02786bf0d8a090c10282a909a21e4c23087310036041c3ff80e901e60fac05d478d893a28023b7c49d095227fa3b6c76d093a24323b6c4d90ea20dc41b7813f09da20c441b888b0ec312744cf458386e20dbc09f8fa506aa160a1c3d69507c60e1c0c6475f921a02fc1a484e509ea167c1f6934f2c8e46a44b0944d13f60e8c44884988e9f014c81492c5145d1c6e279813f06e20dbc445861d1071106620c8a2e884f1c4c21387768e3318c43674427884e122238bc7970f3618dc3d746eb8dea25a41a3871f106e4544092814b019218ba36bc4b104a65aba33ad3a51fd2155415446698c620102314c0e11e65187e30f89f709b6278a30fc4d509ae275a027c33f09ca013c3ff805328d60e542ab8a2e87bf0bdc1ef460d8bb6278a166c1870599168e26e85a08b0712ec23a94628ac71aac26f878a8a9313cc41845458ba21a84517400984ce002225dc13f06e20dbc25d87f5029914f61aa85358a1e14c6064814f21861fcc36c88ef2b3a0e8c296d3032b11149e1a386268a4b176c2d0451f8dfe496a287c3a30bd1132619c86c72a69127e0a0969f022d126e27c9540890f15f421c446b84fa409c15c446784c60d9a217c1cd062a0a0c1058a31009a0072212c2dd05be07b2204d151229a086a1efc27d127d0f5e9a591c2871f0734134962a86eb180c3cf8fe885ff0cec05e8a3085e759b463c8d5d0d66360a162c07507be4c7a147c04907c248a2116c0bf09ca1804111c1ed084106ae27584ed1585063e56f849b1585054e1968751068e088c808412581820934a5e84e32bb1035e17982c507ae0db439d8741071e16b42bd857f0af2145c2b1872303563e74837910521fe01b423892ad10a6215c8ca887501ae404c0c7822d024a435a06bc06d255a215499292670b1e187c7a380d702763bd206bc16100da054c12780852886070c07790f910163dcc2e1915104423b0c04a80d72c3a18a20d5c2c50e820e3c2d6857f0a2e0a3c17f81251f263aec0d592b91f090bfe14782f3058a0f5c3a0857b0afe03e47c9806d1f363e7c75d92ad25464b32147c3d7051e01b4391856305e60db439d8741071e16b42d4857b0af2145c17f812506ea11c434792ad10a6215c09d8875045a1bb4760877b1ebe3d6c42387aa86eb145c2bd85ad0e82049409d8ef685ff03e4036813b1dee3ba451592ac851f1d042d6857b0afe1c8c838868f05fe418c997828f05163f7c09d830d1d9d0bfe2bf81371f7604ec70d8ece85e70b1439d8741071e16b42bf82f320a2098c8378f9308d23332179c7410af615e421783d700da0b1439d8741071e16b42bd857f0af215f42b1872305fe06bc0d4825905e611c4204837521fe19648754375a55a214c8ca8091005a4a141ba440980de01c4123848518110dd60238049200d0bfe0368f95213a4ab41ba885301fa5b548ca807105fe0244024909086eb01b423892ad10ae216c43a936117961bc40ca868f0c42431a162c46707ae1094204873b0e820e3c2d6857f0af20b142358edb213a06ac282837510a6465496692b9212111ae0d782f39de6196477642c588ce109420487410b5a15ec2bf85790afa164c178848505e60b1407e8fd30cb23f32233c4090e8215ec2bc842fa13e440432c90ec884b10243a0857f0af24144836865920cd08b60a981ab1de6) (ReplayFast.packedGroup 6 0x13dc0b6871d141e2fdc53384ed09fa21f48a891e917c63ecc3bb863709da30045fe87af1a321ef41828bd9029a04642a54a0f82da1c74507892b06a213b427e887d22a2053408c871328e24bf2507c16d12561c7427684fd140f21f48a891e90e2f127464446cf817a03ea0b6c16d17ee299c26b84ed09fa21f48a891e917c624c42548bfe82db05b44988af482db13dc0b686370f3e1044a7d903505131b3c189828882db1c5c4958a0719b605b46464a0789da281c30d8a0f2e0e13f2507c87d110245443e291e91712279c6434a07940a12a46478cdd02db04740b64a058f3a010238bc2a90e2e135c2548cdc8e2f281427684fd10fa454415491e90952323a1f9c7ff09ca0fcc08a8113075a1c5c14d4a0593c60aa63ce82a8842f3ddc85b8439042e3e2c83f48bfab32242c45f423f8eaa1eb47f493a50aaa184c29485c9047d280e19595469403094c2f38b0093ff22842f649fb84ae0d9a4fbc2532bc5116622c851493e30ce4365877293cf177c4f345c18656170236bc32d0dad279e12a866693c712a454e49d789522ec24e7c4a91a9123d6acc86c90045060e14c87fe809b060c028804d0ffd010e02188f4939713d48254323a4820c8a4dfc73709091b1635f86c5036110be0e6842e834f3e2c0d3972c9377011c0228a1d2ad926e68509073035e3be24d7c96909ea409493c82dd091110a62148006931f01241ca41a79f16069a2c6c7030b1916de12185b692bb0e8c27a9519131e172e92485ca837706ec0d79084818f52f4063895c8b7b1a2434384390a9a0e8c1d585bc8c9717142bc866d0c9510a621489ae936b155415c49b389521be24d7d055035a42ca217c197064e0a140cc842e8fdb1d5c3f649ab89ae135469a49a9893a32d24d3c54d2c612696965820c934313dc3bb4993874626744c94241848247ba4c4c45b1311267e24e8d38933b13d44c78439086e492424484270e2a172a4c9c4f50872492494a8488931f0e8c46b498d824e2baa4c4c70d130925eeb1b820e92f30f8c1f48977809240e24b9d0f71df206cc83948b38a2e22ca4b8c49d1a1d25be9208af88cbb42d432991230cae44a2329c6530cba4492451c8a3041925b627a85b507461a2434596950c6605624b4cf8b271246ec0cf93912aa5259e27180c72aa2258696291a88707256c10783830c1d172e2e5864a911b292c51b888d1489257e25f890f222e11fa4aec209251e256e1078559041125660cb8129261d133e26795890009255e26c84d718310f361ec83cd1df90aa6125831b00821bfc15449538c861b3a3b0c7a523550aa6aca82a90ec1253e2548cfe92931274672494787c601241f4494589ee4e5a4a0c6890d0e16a40ac42bf89ee17dc30482bf063e476249fc18d075648ca49ec34906862a4a49cc4e1054524c627b879d26e50dde27b8376925b4ae4106438787462afc46284ed068e14c42f4437189ea0e8c2da838706e124ae24e8a96925345448a68927a82e53fc9c14923893a2a82486c45b10b91de624e8abc8b5b0cf42d6873b10ba1de2209c3290825223e3ab81cd111d18761d195892a5e18741f442b7914e0e5415b81411219247e03b91aa923b18dc53547c989da1f2248dd2490911109e27b8426922b17dc3f18a2e85d3139419d81b70c8628bc42e82e908d90fce27b87d1087e1c2438783f310ba0a8a04bc2bf012d244e094812700391be624e8d3485cf139438186f905cd243e25f8f2c8b9f173c011490d82ea5344a76460b8c1617e401148478d8e211a210c41d289a1082485c33b276626e2481c3ad05351cbe3978737056923fe0009574878b4eac3bf83c522150d3e1a48353069d23f66278cff271e3402295c4bf08ba14aa47dc5ad0b66008a473c3ab0e06121237cc6f90e5e239a47cc4a7093a345247ac0450ffd239e42e8a2e91bb127469b48d388b61a7a465c60314612316254849d1ad5224626a88909183566445f87030c66288a45fc159054a16bcacb48b799be335c98b8c42916b4e9451786030f59227e24e8cd6912b135426b8aac9123135c69c4885830e0b1a441c075090921ee31c931a836b06d47f848738c661a223e7c16f288d1e9600d800f022d0086010832703ae004408b4105839a127c08289188043008408287ce8e9f3554af68d708dfb171c21d438f8f460cf4301838f0f491b6e31b94fb206a513c36d83130dee057403d96ba874b1274697427f874a1d3a06ac33f0f3a4e94b2680d50d7e077437e827e90db1394435c79d0ec1217630485f70045214628d91a09093137426f8d2e908b136427e918f096120b61a38b34903b177c0f5481b89ba5a6235dc6bb117e1ff240cc7592391202e347836b8de621d43fe406386d6018a006c36b00191efe1b587be90070dac435451586d614523fec36b10e51fde1b592588fcb0d1c1a28a6e8ed3137435987688fbb1b04364818c8fb30ccca4c44b391b61d44b4c84b323fd0b8e196834506be20e43a884330bba071c17184b38966276a3e6c26912cd1f2e24e8bb68f7b0cc468c47bb81922c623d3c4b9197d1d7e3d0875e81c745e410480e3050a07d23ccc49d1ab11e5e24e8d528f23165c335442f82b210ba3c6d69123d11e261a4825b2d9d104e12d834508251e0e329970e8edf16d446e476d84b60d9a3b0d44f05cd1d7e81a86370dee513c0ac82a50b5e))) (q (ReplayFast.packedGroup 6 0xa2652a88a50a660a2425488f30b620e1a479c345068e29ca2d8c6372a32556c06485b109da053c24e9151196a35a4463c837114116c631b9589074613d48a0955b123a132c5398add14024e9c530826d067602f40a491ab09121c3c384831f02b216c2144c533114a0a241c348c1868a0d241a38a76916312a469348a582da1114254849d1ac5225607481828ee71e7c20883390fa2017425f87730bf601ec18f94ca8ceb0d141a48c1a8a6714cc97e464591d21fbca3193832c3a505c36c861b0ce917a606484608a672bd4299807707461914495849d19d603b42f4489184da512203bc4f507465a5437f851f28e24c0c290845d2b1201dc31e88fb128e036c00e488d8aae1a2a3c3c3550f0d202e27a891a856f1e8c04c85230a2e16a431982b703611f863d184908983566489d851d0bf601ec260818d2b3d1e1e1d184f522a245340a7814d01920464a8c92490c361e1c24447d1867201743ba4533913e05b4222894889230e8c9d2804f12f254bc39880ed0a410ade0788688855f17542f0880a831f1f449a2890282db05b40c782af056e255c2488533068e48d406484ed09fa21f48a8814d0232303436c894f2e1d1db62ed96988a67255c27684fd110e1f1c4458c3a8923255c53b849114e90ade157818f02da0adc29997050eda0d1c27684fd110e1f1c0848777893a2f6a3b6c34709da13f443e9151029a48d408c91e9110e1f1c06484e52a7e10ac3b6970f181a186c36c899d0fc2287a3b6cc3908ce2c1a299c18f05d312a424e8c22855302f445a826d0c060aa215bc18f14090abe0c78a6702da300c1aa93ad17ee135c27e887d22a2053408c8c0306aa135c46386d9114a186c3e480c90fa20e8c2538bf4831f05b40c782af056e5b8426a84d709a6224444a82e90f4614cc9d28099175618cc12984a501921b12174c4d509ae12bc26982e91a661e241948c5a85d310ac2e888b11a650ade157818f0eee0adc275970f09fa188c312887d110e1f1c4fd82e909d613f444387c710fe236c606872308de28f45248a3f11e65a64aa288a10d4a17841b542b78eee0abc1a2818f02da1db416784ed246a13f4064887d10fe221c8a888db0f8e47a40a685c113f6042408c8b1315ee2db459196992a8a230417b85d10d42015415b476d911a13b427e88870f8e27ec3b68b66911b0d145708ab7142e2b6a3bbc2af031e05b43bb84ed09fa21f444387c705d222324ced59914462172446c2af068a05b40c7877709da13f444387c702121704446953f0ff22e1a446c2af068a05b40c7877709da13f443e9151029a046444387c70212170491a80c9111a1db4640488d93a213d43638a2f2b3221741d5954c8eef0d1416784eb09fa221c3e385c113f60424446953f0ff2293a167c49d15850abeb83816d275a1ddc16784fd10fa4544b0e811906a622943e480c9055d253e30d84608fc31f4417b9025261d1dde167835302da4eb427e887d229a0ea42538a94859f05b49d684fd10fa45440c78a9f06a247a40a68c930e0e0464a3884a719a9063e0c784a91355063e167818f09d613f444387c713f621f48a88c0d0db25c3c30d8a0f246a587433ac0c902321182174c40906cd063e0b682cf031e13b427e88870f8e27ec2548b6a859f5c1c4f1835102da4eb427e887d22a2053408c87c90192253c45282af918e186c36c846085530abc3ff4217874626720b6c16d059e13b41a382a9042e255c27e887d110e45443e3814d023212e408482e911162fc42a58be085d3222c30f8bf0842f0aa4167816d05d2085cb70834709da13f443e888722a21f1c0a684b9021227ec08c86750e3e4e7c5a046759956152c631421785525b8410b42e9855205b416784d7042e4e7c27684d709fa221c3e389fb068e042443e91510972053408c82e90a96222c58842e989ae13f444387c705d21c7c2f642e989ae13f444387c713f62c8210bc16d059e13b427e887d22a20aa425c82e92ab613b427e887d22a212e444387c705d2170491a8637042e222c5ca42e989fa221c3e387af1f6617b438f84a91991085e13680c908723e2c421821685530b3c15482e90952305c4988be7023a5c143f042e985120ba4209c79d0ce90ba615482cf02da0ba44e7825b0952275c19589ab10990ba60b682cf0552286c4e784ed09ee12a4654877705d226ac2098c60943713b4100825b139d0aa60b682cf068e13b426b84fd10fa221c8a887c7097204241548a2114361e7c7d984a917dd288649895eb17ad286e15482cf09da135c27e816d110e1f1c50d8a21095230da510c90106ce098c5714a1f96de12645f642a9851205b416784ed09ae13f444387c70b820d1c084887d22a212e450f8931055257ac5bc4a1f82da0b3c27684d709fa221c3e389fb0b82286c1b3825b15e5286e167816d09ae48d41a384ed09fa221c3e3810910fa454425c814d0232032450d8fb31326295250dc4a918820fce05e82e907e50b3e167849d15590b3e1678a05893a29b2167c16d059e28149cf8a0514365cfc5008a1d89522b7250dc26d141e095c30f83012129283e2548a4694030d145004a05941e1de41a28a05143312745604a1784b628162ed8b00859f0b3c144c63708221e7c27b855b05123d62167cabf0f3a2814a27863d059d28462548ad6941f096c12b8a448e3b12a48a18a9082db) (q (ReplayFast.packedGroup 6 0x544a10fc097157d07b6b3487fe831f598452740a19256025e0b684ed043e028404b94670bda47a408e834d0fe220ac4a494a3060e0b2c36c82fe812f028410f84ed09ae05b443e888722a21f1c8f485ed088a025c0f68347228a240491a8109031e12745c6418f8192046419d81cd017a099c0ab895b04560b9c3ff8051060a56640f0818e860b13b443e915123d2127461e422ba2f207344ad80c90c1e171412384f526260e0a0f6c0a109da281a04bc21f014213b443e915123d217b444387c703da240404b846715cd025e43f88db09da21f48a891e90bda135c3b688870f8e05b419d81cd017a099c0ab9179000208ac2728305012e56c445a4305868e0424276915123d2283a115c467164107b610f80a109da21f48a891e90bda111444087c5191e07b45c485df0f222c520f6c4ed10fa45448f480a102da0cec0e680bd04ce055c8bc895b0ba208ac272930b192622d4b0e95b12c8a272c08c81ec845713b443e915123d2323c43f88db192247ec3548c888143087c276816d0142519c115870705ff03842908532847f0384071422b8dba0ea2050c0a1068e087c276816d10fa221c8a887c7228a053c08481190192038c11587070fbe08fc5c1846715c908feaf1849904ba2c3a115c16d043e028400484ed068e21f48a8814f0192038c44387c710fe236c3d78fb313a226b44d540e386ae0cec0e680bd04ce038c34840a1843e13b4212816d0456041410f823f126222043e280a119f62e7459484450bbe097c333866b0c3616644b78cd4814321f414483a325f90036050800c847f05b4004c35701c21b74004823e847313947f485090fa1041619f875506ae02f413388cd020a1ffa115c21f09da05b4115870705fe08e4a3384a7133908e643f88db273a33ec680844509da135c422830504722e7419b82f726aa4e84323931a860b0d5c19d81cd017a099c40c917912b61744351876701920c143e442ff8456087c276816d05fe1096a33894885ff1c1c276887d22a246c4b0e811928e21f7c5b88441047212846744239908a2e6c3de8b7a8457087c276816d0f5e3ecc1d4887d10fe236c2f48cfb1a0223f422287db04ce2e7210fc16d04d6087c2238635068e21ec276822b093a08e465c89791ad908e6253849d01c213d431d8f650a1e51a464b88c71a2508ae43d849d094e08ac48e8d1484570bfc11588d901c2143c68984b1174108ae1ab826b22a24534115966310f2109411c823b28e50bfe1ab826b0676073417f914f02ae0364000842e8c6b02643d186350b521a22223c91d25f9087e0b6821f12e213b42238a5480bb1d5419f835704fa0c9c0e9921b09ca06640cb82a300ba060c14c85fb08d5087e57a816d13c613dc1ad86cd06ee1b64384870f0952273c10f834709da495450b878d2946179c5c949e393c605b250bc34709da4f0c2658cc90652528a507c4a91881278e3d4891a93a312a46c584b117a90bfe1ab826b0676073405e82ff1032256c351491b84d6246a4e7c15905fd23f61ab8d0111fa12c45ce89b3839a516415681568bd34534a3186d92706186c8a8961d023217a4a0b4633817a18ca4d5d14d28c61b649c1861b22a2587408c9417019221e41ab822b032e598c9dc8303062e0a644c680b7121e05223efc2f70fbd267666980e10a4125e619694a2857f19244b7409786b645941ad8267039a0afc7f7914b017205d404b43a989da0ea4a3384a91b1125c63cf894492df0384a8c495da8ce1de24abc61b12fd1e4612f87908527208c408825f13b60a4a265c4a919050ea627684d709fa0ea4265494f923a2aaa49eca791e9a2a0248ec0e10c76546248dc0e10c7616f248bc34b030e5b0a481d453070d23fe0c686868f1b320c3c68cc88a2b216428a43a989d60ea247dc017053523e6254849d1779232e57084b114c922c656c84b114bd22961d18288912b17fca5248438952129c55347e1a04a0a22398c8431eda08647b446758b0a53aa313c5db0bbe298a29ec3ab051114d625386268a67129c4b844cb888211144584447918a0ea629e8abe851345348a884f5275e5874a3184cb161105b6144816d0abd0ade2548d4e82db14cc144816d0cea0adc4cf84eb075223c43e3849d1a6e222c556441386560cb45d9416d82da0a2429a939f00ee111c2538d06856f104c15b8534818f0cec06346db8ce625ba144c3f705110c8e94983228ca7197c32942ad855a23fa213c4cb084d19a61a3893c8c670cf4465438faa3e0e3a306c79f0db516c63d086688a931bec2a445ab8f3e18322c0c7310b5507c61ab81f088270a24209855f894e5bea209c413070e013c076952e8827104c29a4447888e5bea29ac2891365130606d8894851305b429982890a6a157c2608581088216c4313c49d180d16c622084d7093a248c689832d14022fccaaa969917421744200826d017a08347af8f3f04ae33c22c0d39f11f11306299828902da14d42af939f118211043d184c1273e23e4275849d1246314419480990c4e046447343af8c661c0c1d583ae8abf110422289708a6b0a240b68533074601dc46085810b6a0f8c4a383950abe155c3f085b109da14d424e8d6d184e280448b89d08b63230416784eb075223c43e3849d14da27ec51f4581918211141c380c90ef213b40a7849d0fe623bc1d48d66870f54644ae85810a41) (ReplayFast.packedGroup 6 0x2b2419684ed2946346465e8d7706b205a424d863704da1a14388870b134e0a922ecc631004517563d0863929f252e2061c011001e030c0c1455f8696221227ec2670eae0d6c8b281cd066a26448d780d900724f7c226416d82da007c2498798843f2304084416d8926087c0b642af855e28041298cbf04022b2a157cb8f23d2296a0b6c16d056e007c27e82af056e0d2400f849d176e12643cb45338d8e0bdcb1244fd89fa20e446d849d176e12c49e5953f0e9d13f624e89fd176d0b961728b7485532dd424c8c2a843f05b415b801f043e124c15484fd110e1f1c3cb846713f113f6275827e888327ec2338c2a8553547c15443f98eaa233215fc32d1a3227fa10fc2b7043e007c24984eb055e0afc1968d190f2d0afe6bc846716b10abe275883f106a09fea338796843f05b415b801f09260d24275827f055e0afc41b914d0f0a127430d821f18390afe1a48363065a4f2a157c4d704da0d2427582af106e20e48a688db0f0a127430d84a71aaa4f2c685832d057e1d9a157c9fb16b2228458e427f84fe12741158c1c84ff09b427584d713f227ec12b8839107e236c41a84fd017a35549e582f7065a555479e416d856e007c0b6849308aa13acb30883f092620d4a338797093a129c2498d551a1609fc04c416d856e007c249834909d6135c157816d088a35e45058c71065a12a42c196610baa1784b0088371072453446d97130eca2b1c2b686a72c320daa0b6c16d08aa0abc220834909d61d4c26b83292cc2580441b8839107e186c24e9151229a204441188db2e2615b4299855f14262f24565813f029a046c09b83f916b21166194825d02c658a4187829087f317642f283f9105e1a4c22c455f8db20ca439185830eca12c42ea85e10d421a9c4b18ba30ffa16d443a8749239a1bca299c349017a09b46ab83290b0655542e884010d0a1a1c10687411f1a3d0a0b6c7a902da12a4639416d869213ac26b83292cc212a4b0088391af6186c46d8583112205b2157c4eb09ae303427e970f0ada21fc44388db0f8e59844c18c75065a12a44508767055e1d9222ac49d18c9111e9d2903d1fd10f7e91c965b022d0e3e36383de860b08840de41ed865e097c0b181e903ce027c18781ec83d3097c0f442e5896230b2164c4b117890ade00f89d2853f037c04680fa82db12c45e3938f16fd04163a582ef05da16a4a75401f856e05b49ce810502da0adc164801f05ca0c145da832b053d0c1600f82c9020a0c14195849d17550c1600f82c902da041415b830505cb05e44cf82e509d6580430d896f0abd0a7e14f8ab7195a13b4a51429f86920d1c55b41798e0e0d5c19b82f703e209f4acc87df12b2486c0118127042657740bc801d0566074c156410582da0adc0828a2510f64c6c31f8446820b05b40e680bd0676099c107842f056e0b2400f829f020a17dc1c7832901c202cc0cd849d18b5066eacc8183004607840cd438f8a660d8c41b915108aa0c1624e8ca52c322ab214fc305039a02f419d8267041e17443d5829f0a664f0c6558ab51a9613b4100826316890a7e0e680bd0676099c10784470b8a109400083570e0e0c9c8c0829f05ae1d1a182c1cd017a0cec133820f0ba208ac1c7853327862372172c32b06522df215bc2c9003e0b9415b84a90609115665684b9156d0c165598d49195213b4100826316850ade15b801f05920b940b6863309520c12209c5e9106d0c165d8832b08a90ade00f82c905ca05b418282b728ba13dc36687090e1e273c20984a908a914ce1a18347151111565598ca909da0e0e1a394a2860b13ac1a48305065a12a4b6f94a319510c166a68cab280e2ad2172c16d05ca0c1400442e58592007c18287af1f660adc1a482e513ae0e0c2548d4c8707136425484331a910b963d7816d06ae007c0e68267067602f4212842f088e083c00095110b8a233434d918105ca0b5cad088f70df10c1600f816d04d608ac1bb82b713ae12a41648349003e05b455989ab106e578c12e8b428593007c44f42bf8ba227220d5c4551061063e19782730222592a050c45b27dd025e1ab9222803f05b404b801f01424e7415f8842814306ac26b818f088218ec4b78922803f028400f809702da0e0c164939d0609111e19d80bd04ce45e4217860e860b221c3e38669021221fc46d8305088e119c24c8a34888f17b45018a5e860b038426b833b017a099c8bc80b3085e1744b4c8305075256640c181e110ba066e0cd82468753127453d430595b2119c52442c98706221c3e3887f11b621f4413914d0142007c04b816d01c20c14985871d0a0e1b6412784472746551c0c2830705910c163d6866902120c1407083a91fd24e942aa86c303c206c2223c5ed04c22942217c33b039a02f44ad4425839a055a1d4c4d714221db450e4383803e05b41a6c63b043d0c1649e8a84843f09ac0709386803f025c0b6801f043e0c149ce81ab92ba12740d543058e0e135c1bb818f088203842908922831f13f425384eb129d007e04b84d702da21fc44388db0f8e028400f876d08ce29240828a3504c20d9a00fc0a1110e1f1c43f88db012e05b410f801f020a24c40c7832b05fe596456d42ff84d618d20c7ca5f14ca54fc0c7401f803e076419588b106ee5964465401f8ef20ddc1158a63003e232a115c26b06ae0cec0e680bd22f2256c40c815901ea)))) (q (q (ReplayFast.packedGroup 6 0x205c130881d013e557c3ff8113022a090ca8c93a701b623ea121c3a30c3620bc925824301920f9cac589928a870cfc27283f700120caca6e826102d62f7c6378c3f18aa2074416809f01921a5c3ff876113250026418854307ee233444f8bcf17a6572c0048bc2913f150c46687ad02d60d1c1fb8499106e4544a2a800906ae31bc19c827d113d23363d6816b068e0fdc45888cd0656126441b915128aa231c46ed55f09ea0e8c7f49337047123365bb884117a5232e69286471815231e1148c2891632f7c5c08c7d0656191a44fd21b0471150e2a188319afa128c6ad4543868e150c36e883106ce213641b915128aa1d3a2a1c5430d272f3c2518bb88a870cfc27c816b068e177c1308499106e20f48a887c528aa1a4c9aa874f1342186c31e809b0cca075c1fa854303f11a4e1308bdf18de20744d0861b0d2505ae1fb828b088e05ac426834706520d8c41e87c5106e209c4fa80e10a0e192436c899519822e446618cbb0bbe0984ade9519193521361a3832906c620dc8a8816b0516227c09f85ed2d12213244fc28b02d60d1c1948363106e4544458804d04de227a458cb7703261f9244fc13f02d60a2c17e834706520d8c41c85df04c22bbcb528e412702276c0e38b028fcb2ddc5c891e9023a1f920b5c3f7051605ac22348919ade2f0c2ef889082d7227c0b5404d867e13949b6804c913f0ca41a386dd06c627d441c8b531ade2f0c40888230bbe07b20b5c16b05160fdc22342299aea191c6b7419384b6094c5e6416b868e05ac6178b770bbe126441c8811104607b4581416b857a0d1c137889f1afa2f3c2ef825b0b82071c41b8839107a454440b881110461f14a2a81ed2c5235c40b589a10c36279c33282250452110c0c9489f91620ca41a38363107220f440887c5113e268430d84a307ee356c5dc85df04b64dac4f3804f080642a244fc9f51ade2f0c2ef889e916317441fb889f134218f497886130ab2128c6ad8bb9230e2d2a44fc34706520d8c41c8823102227d46b78bc3112307b45a9488f86420a043514887891a2ee2442c32b15a2290c562825d228d10469d286d3004f1044a239397097a009a3b9c97506c51c660b18b1e888b001c203900e82671e7c38c877280f710443cf844502661c4403d4369869230cc5b08c7b270a0da434e488186925ac243fc61b12dd21f622189349063098c1308af085830d245388a5d04b6188419581c7058220dc418487997222facb688c3e888f1eb4223484d985e2f3463b874b19812116070953a8dd70c84375484386b259ca41fc2f327351f6e3ed8b0c906b08143cd483189320d8412d8b768ceb0d648e392190cea1e6a207c443081d20be31e81b7040a0c7c236482984c6096c581469398f22f7c3498b0c8ffb073c9a247e5896e270a349c5970d251f7e9e38363068a29c23edc25d06c1198e22185950cc51f3e064924a8b971b941d383e70af2172a3e4d4090b811ef63d093728f4f04bc7e442bba3464e74283879d0e6e0aec3808615299e3f420aed1e502b91e46380822e835713cc09f8753035651a22ffc5af0bfe1a2a3c6c34504ae0d823b8c18d12811d96720874b868a09cc132c2650b811c7681280c92af91c2e20488368d731ae4b3042af8f3e0aba37ed16b052d1be613391788dd313943908113018613e405e833d0a061b943c7864305462174a5681f3053e0202372c43b08720fd4371c3a705311aee13e82b88d370e9c04146978eea465c2aa86130b8a1bf2349c665080e1b8a348c37b21a51a0e88883cf1e11191e27987888c7f42ac7a08403217118d6848909508063cf22f2d0d91e92100c87745e185fa4d022c3c8a3064226d22bdc33b111d13ee47187c71115135e12b93bb059912e626c9698888b1e7c20887d10a2e11120b7d735293e515203dc70b02de01ec4f844458c620de2082c7a102090e96186820c82d305a400f84930749110637286e90d750b968a985c08593494c44e86750a950afe14c8148856f15ec344410584fa0d6438082f7288e0412157c4110c724e5c13587cf097a17ec3b8868285530944ae1427f838e09cc19781630abe0944b62882882db058ca81416989ae007c0b682b702d2110415782a91072236c24982c9107e20d405d849304fe2b2a154c01f02da0adc0b48441055e124c154875d0f3a468c2c342a985ca228422282a928b60afc2768a8c85531f9415444458b821c7c5e242e59af22f244808aca85931db416442af8f42135ca7d860d292253541a08445106e20e48a888db09260b9425c832b1402094c565884d09f60aba25cca5b09722e3a222c493088a0cb44508365171e094c5f445878fca042422295eb16fe17045ee444597921704616444182d20adc0b6801f092621b426b875f2616110441c883f11b620d42c3827f89da09fa220c4410fca04242228b5528ce13b4565871f14dd111626b887f11b611142c3cac70eda2b2a222c87f11b621f48a884d7097245145aa81190eda31d42a58cbe82d30adc0b6801f02d2178424984bb0952135c5e38ac91aee0cac2228261109912ee19f84e50f3e18dc25d9197206a1a5c03d857b0b0e48fc34445e186ea124c98584a9159235dc2769467110e1f1c2208b5682d3124c00f816d056e05a42548d7b178e2b242f38347278505a605e84a902d1126e8a887a7159505a698587e51af6) (q (ReplayFast.packedGroup 6 0x246608193179a36041959618801303540048d4109c206442078830832303540c98d81069231dc08480d50012350419f89d5021e13845e688391046204419f819116b9064e0c980d500120b046a0419381aa2b3c06a8bcd185e064c19580091a820d142708755067e2754a509455046235ba2a1c163148514b66a38ab10c8e304a295cab102de34ea268ca7d29ba31ba215c33908561bba211d17726ea108a0f2d6290a5a079225ac36111a20d2461a418b87da062a191c4f32ca1062eaf384f51e661b4419183ad031510860118f650a91103627b84e10eaa0fb497486d12bce0eb40589333040a116c3f642c189f20384b0941d7ad9630fa0c8c4592c9e4dfa0c5c0b1269d04563ba91970aaa05fa06ac0090eaa139419f818b175a275452e80d517a606445c88115179e572c0eb40d583160cfc0048bad14ba2754272875501aa075e1188bc281ab0d1ca2a9151106e125c5e780d52bd62ddc5c081932d35062e19f84e50eaa09840c581d713aa02fcb668499106e20e48a6881110460b0456a824d04624ccc2e885f5158a13bc7bd945f2aca1e145478ad114e2186c0708f65148615240f6802303e229f2160c4e5067e5b3424c883722a227543aa9455058208c4a67961d1ae90b06272833f13aa1d5411882c0836f07b40b181b687e31f5405242c1867e5b3424c883722a2515441c88231022453405f89d5065635d4463946327065874a0b86d90c360464064824d29fa45f42e8819716a60a640f68c6e83af0024558818b0012351c1a48901106e45448a694552c3a518c69d81190db251c468284a11a61062e0c581d70eaa139419f89d5046208a6562848f1575075e19f818b13aa075c130832b09ca1d541148231817e0fb40628420845352d413d884d06bd075e0c581d7045224c420c4229867e2754087835904c20cac16080d50f3a57ac380953514e23fa4929964d14fa1e9435086bf068a08c411442c1958a125c56841d7831609ec0eb4229a48616dc13882f483af08a436e833f031608a438984f7017e13943aa81d726aa0fc4268845b0581075e1148713134213dc19f818b017e0d64272875503ae2064160d333045d075e1f885cd09a2075c008852a84530d1c42689008317002405d8d4300cb128c698400d8c0e24e2004c00d159e00345e6832b001201946c0818b2c3233020c5c009001a0194272840f179a31dc4fa8d6f0e0e062a0dbc545052d062e6c084f30656149c08c89f51ade51c46ad84a11a3d01961fb879d1fd2356c284854f091e35ba006c00d00ca2f4c0c58b9114ba06461a484f32c320474aab884104020c1ca8b87f116ee093c30d882b108a0b1a0c5c00d00ca2f4c0048a5d022b1394279840f17020ca44fa8527178604643839471177212845d2406580120fdc3ce92e3177201042478bc2801b13942a181b72caa09842ef832b00120fdc032842b0a12126441b883922a2453442f818b022a0034547888101c22b140278abb09420644552411589ca10acb2a83f715aa331ca519455105a12d42578d750192013c6b081151a4a06461d1951925e20f8a0c5d65509ca126441c885f106e45348a8842b04c2177c195924703160034547881f14e100369c2800c8317595456a8cc7186a528ca2a882d045212d425780c92a323584465811588861032032d6550bbe0b0410a8065093220dc41c9151229a2044411885f001a045208dc737031500362ef955728aa5874a0b9463131632ec08c811b0db251c4658800d03f10196b2a826106562b546638c7d027e0474b4d8273136e20dc41c9151104e204441191e902960b1c0f684b70aea0194403819103924c42160d65504c21a4424c883722a20b04aab887885830b045474691acaa2b546638c7d186a04fcb4d874b0c2720dc25b94e68b6f45b4b4d45339ac2210460f41b789ca00240db840f84fa14ca0dbc5432d9a126441c88231022177c08a85432d9a126441e87c51072217c4118811106e45342db846f04c2177c3098215081e07b463e93830c3621f40db440fa2a2177c5b18b4b12865874a0b828902360e8c598800d801a103a309c5431162150cb6684991072208c40885df03da2c0c2a196cd093220e441188110bbe07b4b688b628b6f150cb66833f04c2177c19580090eaa126441b883922a220442db827d0d8e0bdcaeb82b306ae0584b1481c7186a29c44d88c288b6f150cb6684991072208c408883722a2177c2db8115822a29f22dbd455112231ba2a1c0bb0011111e0c78aba8013002420ccad10487128c55d411583da290a004c009022a57dc08a87ad07ee002419594dd088e23740b541f99936555c692416b9aea586465d41159062002408a85070c921b640b58b9104862f0c387896f174a10642db81f91771090ea6e8307240905ae08a800902d60d1c19585df04c21264a6e883d0f8a192428382431ae21c3c4b784190b6e34846ae81f9860207e4348424389ca141c32480e107ee56f40db824312de557a121cd172c0a52a4309959b054506de637896f18a90456349834707ee126441d87eb00120caca6e81151ae2330c618811d103a013c04f87ff021e04f4aaf80852a5d04561a383f7093220f43e280090656537413085df09f256f42a1874f022a3fa49d28239036e171cac4955e822b04542518c1e822b0fdc19594dd068e12643a7804f106e) (ReplayFast.packedGroup 6 0x13e466c8cf500120cf43aa80bd09ca1ffc08a8915009e125c0588cec80cb002405e806515a2090c032c0090eaa0d1c0328d851afa350c63c8c3109f2096cb4d883722a251546b88fb3134218f427287ff009e02c609980b100a2045c91c84272bcd02c619e820d04121824190814480cb01943ff810f09ca02c427a834700121d540278915026608d40b08051022e48e4af3842718fa358419481090d5a1bf211ac009067a08341048609064205140bf8c351b02096c31f41458f5a1dac38988d3046904ce3ff87a5067a0c0c2f287ad06b22684389864323aa0f7cb3381a500a2217410840b1892e1d3a02ec25b04490086300824c80130084004953f00ba00240108133016257dc52e40b180ba297402e8bcf001200840998bd32b9602c45e14133979e04cc4438bc280bb0024010953f00b902ee24b94e880bb017405d8c8b19ea2a6c0a2821ba80e33e20a2c021001204cc1eb40bb80ba2a6c67a8009004201ec67c95cb19da02c605d8a2f0bf602c4386846c81771b2c36180b0813323a43f7821a80bb017404c8145296a0cac1b18447106e090c8a691830ef60cac05d4145804200240a2834d001105166188c35026630a42468c1e813302641958447296a27dc41b914d065655dc121877b017717a40b540998042002404c93a50d961b0c25d8144813300243cf80ba80bb0264195827f0042002402e8a7129ba104c3ef427f8012008403d8c3500bb01740ebc26b0c7625fa0a2c02100122b542e0883722a25cd46ba80b1831a4e9c26081b081330024010807b2d9a27dc04c883722a202c4004802100f65b344fb88370bd21062058c8852e6a1d3a04cc009004201ec05d404da2ee582a014cf350051009e27a95e7016100861578009004e0264a9e86a100422e645c08b9117720ca41398111052a20848a8848f178616c452e955717a50086004802104d6009c04c85a90f4621ca010c009004e02641578021189230fc5ef8a7d0b82047441b915103ae58742d88c7c8043009c00493690bde54f4026833f09ca0abc3aa860d06ba00840a4814501ee0be42d541458c1a15249b485d1028a0be413f40218542008213fc27f09ad05161a7832f2a7a1a849b485d1049e0d7c41c8811104603dc3ff810f0b6e11642844027804e0abc0048bcf17222e045cc8a5d0d7212ec5e94027855e0bf4026833f0012051413584d7004e0bfcb3242b798f2501c63e402784d61e7c31c8027056e511a0a2c145082116ae5fd8b2704a22bba26bc607153509fe09f84d719162fec593811d04fd135e36a85950b561d9458f4411855e00246248c3f161a2f7c63c8a7d295e0cac08e84d70dc212ec05d4145855e10440a245df81f254e2208c4bb00110bfe2088145865e051417f8cf5088f2b44b0c8cc285ff0bfc197965506c620e441185df088e2a3a2efc99b031f128c6584145865e358467c8d85198e063cb2a814488230cfc3cf84108a9333e461a82530d210bfe645940715350abe2ef8b9918922c9c0b180090a920abc67c83570eaa0bfc19f804d060633d454d8ce30c5a1ab40888a0913aa4dfc8e188210dd61f02316ccd919c6013c08890071f0a05047938403000d177e0048549055e177c5e9826b05fe0d245c0832906061dcc52e45df865600242a4826b055e0bfc02683032d9a181c2ef86d50ee631f22efc77316c515262a48b9918922c9c0b18bfb04a2071c004804d0bbe0cbc9b4953d0ba21a8467181e70222204a2efc97d19f23124593816304a20cbc1818cf515de2a6c07c80f7117613ccae58ec10ffe1a846768089021e0a5c66887871041165612e8253160515262a48009013216a43d1859510e516ae5ef86d51605165600485ab2d9a54f49b485d101321f9c07886710b2a2ee424786c517851656127832b06be20e44088823009e03e407b95310ffe043c2ca845918ce128462a459596961284598454986060024026897d017616542ef854914b9177e303832b2d9a1f7c2ef88368c0f290c36a8a7c8bbf45348a889330b9b505c38e93828b2b03c400488bb049e25f405d96cd060603dc3ff85cd17022974b4d8595106d1736195835f1072208c41b810f0d421654521937f14f916568a6893327064094abe40bb817636122a4c5490a9f2f7c61888eb2cc2104e2098c288a9315245e785c1106e4544b9a85e91ae11526ae5854917022f0c20996608a93572c2e088370bd21d3a05dc4a31ac1002605d800919e514265868273163d10ae61a8cc7030e2d8a1e8d17726ea18b20dbd09710023fca05dc0bb00122e6205dc0bb00122a6c0db8c8b071f33e4aab87f311de04749c28bfb2af2545c676861b12de08e62a48ce2836f06dc00480bb153609f419c800919f213941c7835724360f4467681790f5a4e9411c87d113aa1c540cc82ab238d0f46ae5840f19e90e3e272842b0ba200246718cf909e61d545fd8255038e18842878ced09ea153c1c782310a120f44250924701921b94668454f99f22fec31084f319ea545c1e888c3023203242ca80d48a1f047ca8b41b7801202ec54d89d30012312467c800919c604440db8bfb01c2143c2a4c4a119a106de197938511d2204441181b7164d151611889d487af33b42468ce2842f13843aa833f017e27540c9c4f907da0f5c20e40bb801202ec0c8ccf50946338a06ac21719a1002606a8acf01aa))) (q (ReplayFast.packedGroup 6 0x16bc3ca879306360c7426284c70d3e173a06accd919e6110c66840b3811e023400e409d8166002406a826d0606099c45982f929aa4ffc3ab81ff03e6174412780c306b20c9c169827105ae1c0415e80f901ae186c2e2860f0aae0fac098846f121e08e40a48367021e20e446d809d18f631744f28c76813b0d9c41e87c51072208c19482912d46051433281ad037216442cc8ed7013a3b420a2cd5b061635fa098c04f06ce20dc8a88133026214aa099cc7b065a1342098c367107220f446d87c502361994b2e85991a45046e56789f51add035e27c884281ab002405986150ce20c0ca7c82f881670024059826d01aa153430780f10a050356004824f0166099c13688b30ba2030c13381ff01aa068c81287a500f227a206ac1fb0bbd030e5b08b27167e2c0c1a281e28167093c004861527b619c4135867b0cfa4dd405994f90082068409794cf1f763f4c7908fad1f9e54840d68af1164e290c5818b1f03b608840a940b38012093c2e8826b0cf64dd403d85df002a1b9a058d00d007e4022050c751138501ee5b08b27161a2c0c5af834522c500ee1799106801300242cf803a809f5844668404382620baa01dc00900f600ec0e68267017a13944e293a48077002403d82670076010c19e80bd09ca1ffc319804f084a1be4a6c95b1054e17442bd87ad01422a6c5588ad514862aec567875304c6119c71f90911e7a046c41e84030162427c3e2877d0ccd028600486330086099c05e87ff29b215ec3d681cd084a0ab41a082a7067a1be427295b1085e028406a8c8a81431ffca6c857b0bee1744087804f0186047405981152af25864ae89557060e1fc441582c7059606bc36c8b4b16ba2d4c05087490942035c42e41159b02098c5b140b38ffe53642bd8201105a0c8c06480b30335030e09f8ca7198232c46638b1f0ea613cc13180b11e7901ee021807b0d8e4e9403d879d0012010ca8f8095007602f427287ff009e030c54d8a7115aa2a3c5218abb159e0d9c0c384a10c4220dc552914d102e1ff498282270306139c064808d0b95030e00480430f3a547c06180d506ce0804416883709e60c8c06491511ac20e1c25081f881ab0e3c67940c399162fac6608841198d028e18e81d106f901ee021807b00760c04145800903b202f4272804f1fd24e94ad880c280f7002405e87ff00f61eb445a860304da269203dc4190f3e025400480bd008600ec0c894b506ce20dc8a8807b0232533c1f987fd01be060a03dc0090086052c06486e92abd00ee004804307f2010c03d86c700764e9204ac0d5022900ee004804300f61b1c19e827d05ee0acc51781fb017a013ca8f803b15362ac406a863480770024021827d05ee543c3638a2f0bee034c19e82b303f6174405e804f0992547c39182bd0516076401d823519f100ee3ae80d5213e4e0479e909106ce1a3c2a3803b106e1adc8a888b9117a5cd4958919b01461bc404a84a481ab20a4617825716b902c626d938121220d9c1ff8463273101ee03d80b101a904565fd8cf304b22c9a06ac043051600240ec80bd0ffe22d402782ab2596030e86c8f49202a00ec0b887fb2336179405540b1801201ec3d6826d0c0602f43ff89a5116901ee0218009067a139408a800906b209f405e87ff12320cf4a8880c3039e044c00e80b10c1201ec0a280df0dd21ad2058c4e5145e0a8c1558711033a0692021c043001202f43ff81cd04ce055c028842f0301019607081e1048d010e0328043191602c400487f906ea33d410d8a9a816301940218bfb19e6322c0048a9b023a0644436864119f1010e0328043187e02c400487f906ea0adc14a40b197be31dc0048a7d108231f44368c790946319a021c065295e002406a806502660024272832910d6063c4fa822902d6010c42080b0845330d4b0c8bea831f090c56a404380120b9c272886b00863602099c13300ca0024a5780d584da180c05e87ff145e083408780d4817702ec3a7413386520194a578009017a1ffc0878133159e2b445388a8f04b609cc2db86ad157504ce00480bd0ffe043c03294af026628bc35081091072208c490818f198504ce09989f50e9e002403280bd0ffe1e948d5891505fa08a41508d810f5a178461a42a189ea182418f848509060eac4864229801202f43ff91ab009e03c407c81fb033e08a42f2853f167d08a64c9955e80cb019400487f904510a56004826d0c0602f43ff8375116a29f4106810f2d9a0352114c065001209b430180bd0ffe0dd4114427f868e1c2c0844229916a08340288aa281ab1a840b083290dfa0d8a032c229153608a406a8065048700242728acf14fa29c4194878909ce13bc5628abb009e128455283a309220f8cb4a85ac845303540328229046b2fec67986212a2e046408f8ced0e0e51c411c422980ca03541148c7701630d5408489f5016108a6279877b10822f7c19489f50a4e231c08c870728e214cc25088ca81ab1064032813319b21dec5fd8cf3270a23bc3f988ed0f8a188467a87ad1fd21744ae59517282e198c676811901920352099c1331082153a099cc771afa598447580b1906e17a46b7406580ca02c456a8931045102c603280b1138e33e2058c347138e31f461a8d810652096c1af883722a251544638707008731f41948009017a1ffc0278d610942232ca389239008654ba032c06519f2) (q (ReplayFast.packedGroup 6 0x17448b1804b00ee03aa025c67d04d630c40258a7080ef0cc41278163038e1f240f3404b84d619c4a7c8beb04d6093c3388041024230a2016c04b005a093c004807b005a00240258077049e027413394c315e22d845938b3f16c60cbc03c409d8012012c03b824f018501de025802d049e002403b807b98f631746248c7d065a137c03d940c80ef012c03b802d049e002404e826729862f445d68bd317320cc403c409d809600b4004824f0142457419484b51072236c08d96cd0e4a02749bc8d5a8143002408d80a1156233646098d411082351a08dcd871afe33dc56988411865028619884df0ece2364471914d0f8e12d45fd8cf319f24e1454d409d8a5a350203bc04b005a093c00481d9298618543d590fd05f201dc822816318f631746248c7d189a01e626f940c80ef226c4008f351f4e44cc78a813503663f6c16e9088809709ac1368009023609b403b88010cf619fc03c826b005a093c004817121fa4054877809d02c65b345d680a1009610042da85af2e4a436203bc0f900ed03ae3f28a5c816309aca9c90250c9a40548068ec1000e02c4804867d1d6e01840758f27088a0ef203cc0f904d609b4016824f001201dc33f880102e2046c03c830281432f445d68563179d01e600485b50142064203bc26b04da00b4127807900ed0286004809d01125ad40b540798012046c8128185001205c403c809d9732058c04e407982e25b3492a8361107a20340b58163037a02241f4819080ef09ac136807722ee01e204ecb990306336203cc00907d6013c0c84077801209b4135811b02e201e4326802d049e04c403b87a901421c8c00481712d9a49541b088371072454446d816b02c6051404e416bad9a05765e888c917710276004816302ba001c433887102d602746a2416b919212c4256816f1561051600383d5028905760048163000e114c04ec407013902865cc80a119b101e6135826d001219c49ed815d204a068c03c843882bb002413693750cfa09ac098414587a63b12099c315264d04c6482811b96c22bc45938b3f0dae2c0a016c0f70059030e0f180c281ab54e431b818e813b0cbc0b185e719ee027461940a18bce33da04ec5c128120aa203bcec702c606745e88bad1732137c19883472531013e02783cd0d05013e1e383d307aa3bfa016c009013a00b402787af060643f4a618267001200b4027809d0f5e0c0c127804b1a8a31745588cd901420cc4a6e861f1a75013e0168009009e099c0d6404f81aa013c016809d04de01dc8e7857f29d6003c0d0801528da1c04177831528f101de016826f01aa013c04e807706b21c04ab181a505da0c541088553045d01de004824f005a028408d80d5013a03e409880768143351462e8ab119b2304c0508ca6826301ec2ed8cf715a63314a9093bc823733cc6178acf18ee35fc66080a1823a028203bc0c31e8a3bc4529816b21ce02247c6807721aa100c68240d5809e0be4028c74129a9013e016809d0012013c3d783031e9243dc87e90ef0cb6101c6a0404f809e0574133809d01f203c419d805101aa40940c788d723aa1e9439040d58e020d64ab181a505da0bc410882831f1a1ff43c88177003a04a403f852f07ce07da028c15d04ce552c01680f101f2013c0ae8267013a093c00480d503c654e40f7897300a201ec62e40518012058419d8757023604c439080510302146c10183270f1e439432d865121e504c63ab87e903361e3c1b38329064e20e41388823052204440ed8d308237051467940d5818643c477881b320d501ee63d85db18ed013e07c8009005a057403d81e305f2099c127804f204a0b74a6a89bf07d207dc044808301aa0d9c099811b106e110c8a8852a81073c241e08f02809f0024016815d00f60be41ac8267013a1d5c12780f1067604c40f78f8d064e20641f5828305a61ff43c88177003a020c1d681f7009e1254099811b1ae6176c69d41f9894212546a841f79a2e2a9466889f518a9078e5b08b3f0bb62d72098c3590e020cec108832105ea0024098823903f212846988d5b03b7176c6af4131801201dc1f4807f24861c8426996b713a60d9c08d88371072454446d852b0eda076a03dc0f902ba00b417c8009049e099c061807b204a0b74a6a89bf07d2063c30d813080f70024127815d005a099c061809d05f21c041ac875700f607dc0f78f8d064e206414182d307d613e43fe87910f3605dc30d801d01be5a74098407b8e020d64004833b04220c8417a81e3047207e4044807b07a63c3a0fccd2318aa0c2c68641e380120fa403f807724861c8426989d32d6e0ca43ef883911b61d9c0edcad313ea35ca0aec02d013a0024a61815d0f5e0c0c87e415d805a057400481ada9860aea0cec54314b9066eb0a919e8323348c5d28c0b1a0a1b5c668416ba99e04bc7e8415d805a09ba03dcf0b07b2448a016c09d049e0024136826b02d600b433f880102ba01ec0b890150096058c5d6415d805a19fc04e85af02ba40d2016c16b04d609b4326809d049e002431b86810f4201ec0c785df22ee3a940bd802d05e643e487583c91aca435a0c7d025048210e2058c0b1000d060e5fd8cf7038e2cf203dcaf100f62cfa0b8cc7b170231745ef86d7189105ae31b816b29f20c0a03dcb610bce01ea0b5c09d01ad054e52e854314f9035e17d86370f421a0439f87390b52) (ReplayFast.packedGroup 6 0x863848158800b057c0618005004206cc4e981b706a206fa0cec7a1033906fe5b4824d0ba22c0412987ca836f02c49e5419d87da2c6431b84f9206a513c06f84350dee1dbc0ce41b380421d3a0d6c1c704a24dc20cec0690d0105c6271824d017e2582010c16f02bd00160af80c30042001454c80b1159613641a28171033705142d0400582be030c00280208327129c4914191893a2962002c371000a01da010c16f153205c41a28ac9157213544888021159505c612b8a4082df01dc1268759099e17f40c6415f82e21e5c0b4817102de030c0af89d30322096c1a8824d0ba22c049e54191929621043cc415f82be2b2c54c825b068a0514580415f9532211c4a58a5b2e72057c5664171803e05bc0b8875500ed063e26c84d51581062eb7e874882e3566419b89d5049a01dc0b8860b099a0014381925a80ef0cdc03b41898c42230a0c0c0c1041905de27a875509c210340c5416f82de355405e8337003e138c9d889d502ee1ebc1188181064a000444b418389ea4e2a0bbc59f003d05be6aa816f02ed0606271823112ce395c078862e82ef0cdc00f89d502e3138c118824d0eae59f4267416f866e1d542728545003d05b632c865f120d05ae08c947082ab18ac47a413589ee1ef2098c4e30eaa0cfc2a240eb846252f2061c77705d2030c0b480eb06e214d2061c16905d204c409a80c3140a13b429a80eb093a2fe46108c25068e285448141458ba2093209ac33713aa1d544238a05093a138c5fc8c2116e6240441b823122a25cd460e413182d21d5c29a80c501d5030e26c80c282430c3c2af411b85ee1c0433a40ef93a60dc497e40eb8926035e24e8c1c81ab056ca7980d28187135461240b18f46138428e40a1893a2eea03dc0c10c0a15844a640798ea20cbc0e383511e52265a031c319048900de0db8ff30b1e3cd43da91da805b493c0f34029806e018c1338bfb153631240048cf7066200a4679802d0ba2028467c8621120e1374671402d849a00b2031c0f10052002403c87ab006e31245cc8063164e058c6798cf70bba00b407b80f907a2001c03d861b0caa0fb421c87e920820c4420e407ba092411411989371209018e014826e806f00dc53e8347001231ec196802918ee00b41278361106e453403d8b8104ce03045ef938500c631f203dc24f006e29f41a3800918f60cb40148c770bba521494c4037801200a401b8d7f005a2b4c058826701820da46c3952700f502c61278329001200dc569834706c220dc8a680291afe00b45e880bf09c6030c6198b6102c602c43d58d872706186c1f680e1235210e42118311000e195482040b1801200dc016802915a60d1c127832906c220dc8a680b10187138c05f80091afe4e146c3824d09f246a491e80f125d102c61608c32806f028412796cd006e099c46480291ab614cc55d403781425b34194824f06ca20e446d93170052356c55d802d0052028413784e3017e5b34194824f06ca20e446d9317106e45443a883f7001204fc0aa80e1049a46a49998851247a06c4191814d029e2d2c5dc88231022177401b84b2814301e4016809d8182018e3ab807a806f072422c81e9006e018c1f8407ba97a138c0c94079805200b4160826e80ef138c2a2404da97a012e27182308053012c624802918fa0d240048c7b005a093c12685d10b46319a025c02904d600b413683f70012012c5cc89a317f633e467b8b2702c609340e3832f0c9a093c2e886710cfa4dd40f39049102a188c31288e10099012e014824f2d9a012c0048b6111922d2a025c00904da4954014826b005a093c25a8837107245448a688110096361c5e88c3315a6058c0e381e5097a249a025c029049e09b4b6688c900962ee2026c5d126ea1d8c00386a70d6201da025c0292d9a093c464875104d600241369255096a20f44068839102220dc40b802d0c9a0fdc0b1804b038e0aa4259809f0ba2175c2f1850d009a2aec09f81552d1a09d403bc44f10ca200a026c189044a15940df404b80525b3412788c904d6307a014c029189209ac5ef834504da00246268b81005a093c53e87bb009a19dc02587db134220dc637915129110136016802904d62f7c3dd826d1702093caac804b838e31241a28b0d187e17040c39392805300a4593826b160600245b0875104da2bc4521813f009601dc33b89a1009901de5218b271f6601364fa8b5280972c9c1a2850904c900a6135802d04da00240258b9917f633dc54d8163038e1d4409f835100f2013403b87a10cfe19dc04e89a100520c0c0584077aab201da03cc32f049e1744338867d0bfa17c440783790479012e004826d005a012c026807b00f21e8433b809d1b0626846b9848d1abd01ee016826d0096013403c87a10cfe19dc04e89a100f629744fa8bc280f726841ac802d04da01340049255049e058c01480b100f60d142e088c9107220ec40887c30552027c96e841f0f360b6c36c82df1aba59b43968fed03663b2204ec67f0f4209ac01682fb01aa03bc58c4079aab201e203dc26b14e227d4614407980960024136925504d6093ca578361106e454403b81630fca067203bc02d04da013406b901480970024136925504d600b412785d10ce219f42fe85f106f252bc1b088391022012c5e8816d1865012e127800904da4954135802d0bfa19f433885f106f252bc1b0883722a2))))) (q (q (q (ReplayFast.packedGroup 6 0xcb424e8c4480a70cc4025c16909b209342e8876711b62fcc32289d28067012c0138351000a13640b480e516d209342e88033189e2e1c12985a08097009c1a8800502d209342e8803309b20394627836d190100ce26c80e5093a160c675402b817e1804504833f0fce1ffcae787a500a61b4c3f18033005608b2013c04b029e00140bb81c902d203940138b6909ea24a441b85c1043e2e120e4c49302d202fcb23849d1aad05de2498169017e05dc0b48027043505deb238cee829f13b400281690926053c0e481db02ee04c463f4177800a05a412d87890612456424e80c902ee31b20edc35109da05a419496012a1a5b920e4c45509da0ca43c48796829f05a44e981310435012e2498169017e039424e8d6d1ab21d5402587fe81eb127461340e5801a0392077c7a1059103960b482c1029e05a407281db01ea03bc54040f581ca030c0ed80f5150607241a296e314f5076e0a7816901de13b40e4814f092603940ed832d09520e0c639955b1881076e07a80e5099507260a7849301ca311c254939f189503d607a814f845e053a0b6c35b0eae138c0ed414f81ca030c0b6834502d200140a78a7f03922a0c26c8433013a293a0a7c00501ca053c24e8c68829f05b407280c3000a07242768169068a096c10b8c4d06ca20dc8a8814f0192138c05f85032d4e093210bc09d02d10726002821702d105b6072875702da05a4002827b0926311c27c86ff009652f411c416d81ca00142548c4a81cb05a411980ef09260392075c4d9065213b41a385270b0604642e8822281cb05b43ae816909c602fc075823305160b0427c824d039246a42e894bd247a12e411c884311c61bfc3e380e483b70cec3908267039a1f0424f416d83b608dc0b484e3017e03ac119828b058213e412681c9235205b4a5e923d021208e442188370dfe126a0edc0eb08de27d411b81da81d705a411980ef0466274c37f84f702d20a2c11b80eb0473138c05f824d039246a44ea923d137903ae4e9816909c61d5c0754233846608de0b484e1067e02fc4ea8169051607268d496a1039108d60a28582846712a4119849d02d2339c160816911e605149e1423389522b742548cfd065213b44fa83831af6187c664416d868e05b2118c7af1f6508be1608168845316d48b342278d424dfa0c1c0ed019d009e27087552c8e0fb40c18026844303844c0421b893a33a20fcc63b03ae0384b9941f791b607c60a2876681eb03d40b441efa2a245342e68afe83b72b042458aca81b30cb426c84ed073203643c191a480bb0d1402e41ad869606b205dcd550175074e25381f8839701ecb60419d94aa557a0c1c0df0305064e133842e8323099c212418f81862f7a002c28b000902be05787fc815712f44af40a989ba2442001c0ab000602a20b6c34514e9036626c80d8822716d428940f5867e25aa077d39f033903964f08be90b822e3a000c0012bad037618c86a281b305b41cc40d58c721e8434340c7a6061614ac340b19f9211d4867409786ae099c4d9401f8eae0d6c8b28096801b003400f8757051600141ad916502d2025e2bd8335039a099c06080b503b6083c4ad81f10039007e0b4800d066a0a2c00281cd226a00340b4828b000a099c0e680c101ba211c3d584e3018e27143a6400d82d2003414580050926127425380d9003e02c404b84ed068e039419694a301de0cdc6578d0b06ae09f417b80f5017e16d490d80d50e9103be0bc8371192d03961a38bbf1aae0cac0bc94a3196d025e058849d0952124c1458005031e2b04484809701de0cb4072401f81b200341458005157e355447c84ed068e0caca5181ef06ee007a077cac310f62ae204bc1931516025c55c40e5869213ac45081cb2786580441b85410b864534220932a81b300340778af4812f16d417b80f5106500360b481bf022606449d88337001a0374145800501b203940fb85ed06ae09f417b921b0426025c0e9801d032e491444e8025023251bc3d586d901a614444b9925d16cd07de0c881bf01b207dc072811327620cdc00680dd0516001410d835704fa0bdc90d8213012e074c00e8197248a2274012811928de1eac36c80d30a2225cc92e8af70dea2ca210dc493093a32ba072c0e519c107de06c800d279506463bc80dd0436080c145800502f2064411b88e30f8e4e740fb892a84372864006c00d02d10286a3e8170801b138406e800d0516001419c86c70f6217d4207894b0eaa06fc089821b0142274c07285ed093a32e45c68caf042226c2072c34709da528c19584930f95028627693b12b32008c0728347044217b4a51832b01410886110849d19722e34480853d106d08861a384ed294608041958263093a2bb2072c717023a127467580e52a2d086e03b820281cb186c1f683ab09ea039421f4211a2a62402101c49d03ff124c55c41f78cd2126206ec1691aaa03661458005016a0cdc4ea829901ba060a05ac1d301b202d20f8c0dd111d07be25489a883d30384317400d8a2e1464006409784fa025c000c001056503d60f886c90d82084c18c806901ea49a20f2c8a703c9079e0e680c683773c440dd96ad217d079602982b883c7011c78f41db84ce073419a93de83931d5c27c843c837f0cdc4ea41b7906e119a002c493000906ce47385ba803f007c27688c514aa14c4317415f8c6e1a22002c00502d1) (q (ReplayFast.packedGroup 6 0x15429884a1024a1044123840102a6107a02ac2672a9600a40578335001203e407880f704da14d41f283a3074e04bc24e80bb13f20a6414d84eb02e6015c188838b120a40c402a43e581f203c446b83e907ca1c842a8944080ab1cf402a45358c5e2754097869b053114ce9d881708a630d94210821f047a13742d085db024a085a0e9c029015e03c412784390fd21c8414c83ad074e13544e981d3040213c41f9408381060f641e1911c8a5f0efc225451f866a1aea1e5c3132a510f161e583c50efe15c215cc8a70572155ca20445d825e571422e851e82a70cb40a9450b939a142a1e5c3c50a5e0f2c1d98f048a5f3bfc1df910c8a5b1244132835106f114ae00484548a3b1b7c1a48cca89b70cb4445852709b620e228cc4cf04c6097c175425584aa0bac12d846c8a2f072c12d845884ab095413082648a231eac04a90ca871b0e34496450d80120c22284c11d06ce184c4e1433d83ee0c943ec833c8a07155415944ed8a2e57ba275cebd02763dfa272c62714ae177455a44e1858e430c15644db895e467226cc459087e1d0c0c744d786121aa416d44d5885e128420944d180121eba267c2b70592098415144cd812a4282265c5511119113619a8327089a03fc05c84ac89930994213836908220d940c3844306f641d2010c953125e008481a403b8f5e00ea263c8b327d113161328187084d1306329865d0cb2198489744bb84e2176c13d44b98b72480cacd44b5866a560a259c6850d1618dc3d441b3836616fa256c3152b0905b600285a0803f007c0b6449f8796127a002c00529b502560028094822b001408a44a9800a1652215c005085500a600280288013001400442f3800a0bca1dec0050779129e00289d8807f001401f449f800a359224ec005299d126e00296cc892f0014b474493800a530a248c0052969122e002952088eb0014a93446d800a2dda231c00514e111660028c32889700142254455800a35fa229c0051b0511460028d44889f00146a14449800a277a223c00508a1111600284ac888300146a8443f800a2faa21ec005187d10d60028ca6885f001464d4427800a322a212c0051989108e0028cc688430014686441f800a34c220cc0051575104e0028cb088230014671440f800a307a206c0051ab910060028d5e87ff00146b043f9800a2f0a1f9c0051a2d0fc60028ac487bf001469d43d7800a33b21e8c0051ae10f360028d6e879300146b943a9800a35d21ccc00515490e3e0028ab0870f0014547437d800a29f21bcc00515350dd60028ad086df0014567436d800a268a1b4c00519b10d960028cd0869f0014679434b800a33d21a0c00517010cfe0028c5c867b00146334339800a31ba197c00518910c960028c7a8647001463e4319800a2e42184c00517a10bfe0028a5c85f700145d642eb800a2e62174c00517990b9e0028bb885b700145e742d3800a2d4a167c00516190b2e0028b028593001457842c7800a290a15dc005163d0ade0028b26855f00145b042ad800a2d8a155c00516950aa60028b3e854700145ae42a1800a2cc214ac00516bd0a46002844884f700146094275800a30a2138c005185d09960028bfa84b300146a04247800a356a122c0051af9090e0028ad2847b00146914239800a33e211bc00515a908d60028d80846700146a3422f800a361a116c0051b09089e0028c34844700145e9421f800a347a10dc0051a49085e0028d04840f00146904203800a31520ffc005174907de0028c7683db13cc1a3811d2c3247a418395f883b70734b3c91788397001467b41c98eb21d6c0114177865a095cb2041698aa616e20aec3131ec1054e22188ae829f07bc41b41318ba24a62075c00501d503d60028c7d2c86361a075d62f17010396002815d170100ee002861900750366002815281030cec04080390411035e00280d1120a2cc2029c005107d012e45b93172cba3392019c6fb130900ae1ac836e804f001438c8b90801b01a401185af0d090016013800d02d20014249849d094e31940f48c50804f012c1948169000a00ac27596010c3618a424e802703fd00ae0198027800a05a401387cd09da012c194849d068e5b9406489f5001a02fc13580fb005603645db81cb13322d22015c0e502d202fc01384ed00960ca424e838313ea138c0068cb91ab200ac6b680eb0e0e014a013c4ed00960ca424e83472dca03241c189f502d203d4b00861b004e3ccc657402782d2012c19493c7106e453427680f526561b64b00861b01ae127400283472dca0324293811913ea45f40cc8f33004d036602584ed0652580430d8169068e542cb72402782d202fc27180051aa603640138d5681eb035c276804b06524f1c24e8839104620441a396e501920e0c4fa80e502d2138c0028d67197235643838b51017e038c0758bc11ada07b43ff85d1021e089c51740d789da012c19483472dca03244fa816901ae580430d8f330e9d035e24e8052809705a4002804b13a5030e19d86f8804f081c013405381ca12a46b5404b83d24bf2013d333084100160138a050096009c0028053075213641a98169093a08d454b4053804e05a410181311431012e013803381ca0b3a013c0270066012c0b484d90926030c24e8331183a07dc322404b804e124c0b480d7026212746124033804e039407a4027804e00cc00280530096) (ReplayFast.packedGroup 6 0x580441b88390c36454414488db282e0324799821709be05fc4f2969903fe00ac2e88057017a08343428235955e03ea10cc2191011089695c95ba843f13bc28e421d869205fa063d0232552162c2c480c6834f13dc03e81a7021604aa10cc3b50782429a0fbc26503d70c2c207416789761162016c1670d5e178c01641e989e608020eec3ad0121067e196833305d5009e013843c80430024010409f842a095c0cf94d68043090c0f4802b0012072c21281dd004207ac1a18009055e4e7c1e494550fe245444158837013e095c12e84590baa0c2204fc11d0686002404f835f08b20c1c2af41eb8042002421281cb045e555c8a8883709e604741a1800906c60804abc95170656093c1e4861b061256644a04021801210942298021280e08ba010d1a30012114c0e5842508b207ac41b85c10612015c200848d00420f220f5c11d068600248a8973503d6052a0eec00903960c94194842504e604741a1802b03ee042429381dd106e12dc10e845883ef00240e5832506521094b0c822e83d300ac00481cb084a04740f484530f4208bc27981ed2a2e080410c834d08b107ae1e480c90c6e5464255823c83d30024251840083bb00240ee832906560c9427e850c83bb04741a1838306c6139c41b86cd104e1b64a5881d6805714ac1a7832d005617b40ee83cd03d208d4b0c836e83d30d3c12381eb03d220da0f5c52b005627fa0f4c2a3005617b41a783430a565b8c122836f023a0cb43a89151102e052c064939d04e202540c3821d061e089430d95190942087a0eec34f0a560cb4a6e836e80c70d6c0ee8062836f5664102402b836e0dbc1a781e9048a14ac196802b29ba0f32015c52b048e13741a7832d0056035c11a870702f209c45f981eb0ece0ba42e880bd00ae5b64057815d122648620f5c17904e20d3c17281ea83d300240f441eb8056035c11a961d02320d3c295870702f209c436b94710a66096206bc33704fa0d649aa871313420694177858501ae53aa0dbc52b03ee08ec1a7402b8a560dbc01581b7048900ae1a7802b0a5608d417b81f70e66091a015c34f001214ac0f582e100560bdc11d81f683d707ac0fb852b04770c2c12341eb86de14ac19680090a961ebca6e8fb3079907a622a836f036f0d3c1a396e3048d06d613491a6835f22a47fd416b868212c419f413d866247c43b386ab09be113a096c9ef13d606bc4f64125a176194485e403d836a56ac0d4803c807f425c849803f1ed503e6469845f0259035e11d81a4813f2514042c3c9091e100202ac1cb00aa0f2422a8243068e51548a881b680ab03e402a805d80ae09ba02ac055011208f404281cb0486115407c8459108211d4062805d01f6027c05e8309092607aa02ec1cb0486115407c8459108211d402a8089047a031422883a3045e098c06480df0482036c074805d064a0cdc13682991e7241540a48403080e29ac82990590c7a4c7202ec1cb04862104117834704c61a742848837084a4544389816b0295015612180d700aa072c22a80f908b22104117826306ce20ec3f5805d1f661c4c06883250802044409e84a1023251c411e405d84c6090c1b3883d101a20dc413881708b210942458969105a04740e080c900ba195439840d781f211640e58243068e04fc22a82630612035c13781c70b82124c30a8e4d10720a4c19290c504da034477240f98396090c22a826328ba08bc3d584f306ce080441b84252362229406b81250926185404490c501f23c5206bc1cb06120cac22a82630486590441e880d106e205c8a694e1079213d41a383ed01ae0c940f4823d011216640e0826d01c2517421d959d045d09b622a81cb08b2122c42080d11f6608ba0f4c3ed2b1207a4317861b0f9e116206bc1cb06120cac13182432c8220f440694e107920a2c0b1802901ae27ac062823c84cf3f2409b8f9884130cbc0e584110e86109a0fdc8c104ca0d4c11c41f386765a1a0efc8c9048e597420f41d389b2103a0e1c5fd127e01a20dac1b520c105fe19581df06c5054e189962a826317fc3b8412189ba137c20f40f7866a015cb6c81730b0e082202ec42508b20abc245812100b9035e04485990385016e02d8f230a5d020e04183d507a60eec782405784ce093c004805500ae0de412184192aa2001419684dd0261015e02a826d04ce0024127837904860dbc20c838f000a0cb426e929a80ab00a40578335001203e407880f704da099c02a80d100ae55449d889d509c64ccc0fd85f9053205fc05082a10c96569c48240d18f5e1eac27c811a80af015c06b8153114e0154004826d04ce093c06882b7055e0aac4b282a10152535414a415384da0c441f240d181f2099c068890481af015c07c83eb00ae015401480af001203c407b826d04ce093c2c7815301ae074c0f982f707160d3c0e5826504720da40f786210bb622b4332438b86ce20dc2f281ef04650a8615b82cb055e0a8c156832d0c8d07ce25c90e90aa612d4371843883a753547d980ba82a7015c13380d1a04a0f9202bc02900aa09f400480f901e203dc13682670a66242c0928057204a10e41e285790b7e16ec17b958080af09f402b80d701a228342df82f7004a543c1e585bb1156121a092c2a106ca087c11e8217065a142a06bc7af113a1eaa02bc1f303f6131c58587ab01ad01560e9861b04ce14b4004826d049e))) (q (ReplayFast.packedGroup 6 0x2a416d80f1004e07a411140f18a1a0bac19681228143015c00480a1061200a412781cb0656090c07883472c8220dc8a89455079218bc2994145801209ac02a40a183e21fd4050802b0336093c05a826b028a0de407896c907da09341eb867128e507c602b819f016a137447181f08337093c05a80a1005609ac0a2834509ba066a0a2c4dd04ca05140b640a18c9a00a407884e3017e002402b824d23524ccc19e86110142172498c820286b7001421940b580ae0b9c004840106b600ac2ee82ab06ca10342cb84190052093c02e8411068e12642d0883d09a6137c3e2841f0cca02d405f861b0142080a1adc41900ae0b9c004840106660aac1b2840d049e09ac208840f0b821b5c41b841f22a2453440b835b08263d440d687bb07fd0d6e20c835b2ab613d449383fe86ff0d2c1eb918304710dee1fc850d12a20bfa1b7c19f0056177417583f929ba0bfa1b2c36500ae093c01380090802104417383ff033e0d241b08837107245448a688db0962107c20c84f3290e54349c1435386a60ada1b2c00900ae093c200819f06b5048e29682c905d611b418c83f905fe13c4091435b88221064a70844086a70b4ca7082c6869f118ca7082748247048ca47878c86830caca70433d8ce248f218ac31d2c7e05720d4c429038604d483b90a70352406a045c3b101150c461d8859c861f0ec422543078762111a174c3b106fd0b8e1d891f8857f0ec422242b587620e7a158c3b1244d0a9e1d891f685470ec41cd42a187621692148c3b10521052e1e7814a852716640a5428987aa052a139c495029509c61e1814a84970efc0a542458776052a10cc3b9029508161db814a83d70ed40a541df8766052a0eec3d90295070e1e9814a836f166c0a541afa4fa06ba02dc3bf00b5028606f80a08367009c30f41a789ea070a0d0d12b0719060601a849e82d315fc0b4417580ae0602061c0bd0185055e02b815682ab0d543b94079827e01e2050c00f014104d61e3814a8083067c015849101ae238c3e3804106c10276155830b059d010613184ce804f4e74004802709ee015432687bd0041009e09a8041006e4e7c09a8005004e010404e802b04b61c7c1c88839067e236c0ef41358dfe04d44d084110942052c92d852111ca116c076861c826b0104055c0090411009e0048041004e268409a861b0056015404a819f02aa02ac1bc826505d60cbc1a885dd26de058698b8410815704d40208037000a067c1b0883911b600ac004804101560cf41a040ab801201040554155859e0adc16582e3059102ae17180e4806f07ac0c7402780820be4004802901564e7c0158095006e058401381d329ae061c8dd81a1293a54ac84d84ed0c9e28e2055c2cf056e0b1c15d82cb00ee1422020d39f008101de254846d04ae0b22020c04105ee566437f80ab00120154196802b09220d8c41c88db13ca01dc163838708320e3c13184dd037e02fc23e85a1054e0bfc2e88057041901de248800900aa0cb41b1883911b613dc3ab81552d32174403b8057017a08340ae8175106901de41c88db001201dc06b4155865a12bc26e8527023a104a06bc02b13ca124c40d841e81571d5c03b84110012072c015804109ee1bfc1b485db0156092c3cd873d048a010415b82f72b324e744b4820500ba131482c905d0aae56da055c009039600ac1b485db066e010415b82f706360d6c02e8095098a25a483090590e7a1e3c15c82710991010602081b3012a1bfc06b855b09ee1e6c18980ab06360ad439d95dd05620c744d081b300820024acc827102964ae40df81550046530430a80572ae608640ee96d482ab26841d588e7034e163206bc0ab2b321bfc10286c92c1e1d2202ac055055d010605587a10082092c0aa9506815702ac06b81b704e31bfca8c845d28e106de05586ff29ee06da055c0ab036709c43d0818b80125172068c6c9031502ae13887a100ba02ac0d986430c7a23d4acc820504e21e84015828929a203448a5825504e5034600485d101a246ec1b9800901a2025415782ab056e14b42d142898056156404a8273a12a426432d9096836702ac13887a10056017404a95cc815709c43d0959909ee1bfc055879b13420c6c18996fd0362247c0d940ab8e761e8400495990dfe239410285510a9a154c068805d012a410c055841b09264262138d5990dfe0104125831b06260814b7e874482ab16c40aa426f8942052a134c1a5004a0bb418a897a846b1eb43d4864d04690496260865d04d20492136c47908f64d72134c65d0caa196c860401b842e10c434440138026006c04842598b1615fc10b404f809e0fac0a542478886052a122c0090c9a1eac04a930b0a310906097849d1f8108f6097849d1f8508ee2fe806903925a5a11ac75d0041086e7ad95ba811302240a5408387d2020c0a5421787ce0f140a5420786f6052a088c8df022220949bf4203866e0afa0a5c14b06c907fe2f9862b0d0d05fe1a491b10e35052e004823d065a0e6411d8421029605fc10d8009047a0c2c10181ff05ee035a0ffc399068e5b8c103414b885e0d0c0bf821b001208f419683992a8e04741c194dd106e20e425783f322a2236c0a5969901921744126821713ca12c401581ff0c6e4e7c02b80bd041a12cc11a843882ff002411e832d073205fc11dd4dd07e505fe1cc84f3001208f41a4832d06c6) (q (ReplayFast.packedGroup 6 0xad4801885310ae465443a92a505c500c60248ebf002e3fd40a58035005e3fec8df846f027a1194800873f256d001e0248ebf002e3fd4003813b1f060504792840300923afc00b8ff502963fcc0638fdd02763e0c003807f006a00c48df82bd05c20c3c801886310c215d48ca92b105d20b8c24792a48063012475f80171fea54bc0a54017805e3fec0248ebf0aa2005c1c98070802f00bc7fd83db1fee005c0248ebf00c204ec7c18ff3018e3f742bb803110b61f4c035808a8063012475f80610561005e0178ffb0aa2012475f8017027651047c1401780923afc00b8289000d005e1fb802f1ff60f6c1c48ff7000e03bc7ee85771fe6005c801873925f1005e0248ebf0a0a04ec04388531f06016c3eb81411eae3c9400b8093014900be024858f005e03bc766402f80622264017805e8063032c01880491d7e0774033858f13d655a4150853b0a7240047fe83e904da105420b800711aa10b40d740318ad6159c7ee9019200500be0248ebf006200bc7b18f8280bf49d402f8fdd01df012475f813b1f064b447f9405f80923afc0ee805f0115019e03380cb8b1e0124027406780923afc033946b00e304ec7c14067a00214ec7f980671fee01fc0248ebf03ba163c0638fdd1d9a017c2b59569112622249a1813b057a46ac7c1406780923afc0ee858f00c215a409d8f831fe6019c082956880d700bc7b14067a5a23b32024c123027e019c1f083dd1ff63fdc2b48ff300920af4035807101963eac06382e11fba400c03682b510ae21d45e5868f12ee4002065c07100d6048c03383dd1fee0f847fd8569000e3ea409b88591f062264a3590010a76263c18885570cb63ff2038c06b00923fcc091806707c23fec39587292002400ca3582e11f0604dc7d5406b87ee01c4091806707ee012415e8ff307ba3fdc1f08ffb0ad2001c4f58fab00d63ea409b80ef10b63e0c9b0814326a63f740ca8215077a048c03383e11ff60f74003865b1ffa4014a168485030501c67f9812300ce0f747fb83e11ff615a409f8007018e3f7403680cb056901267f9812300ce0f747fb83e11ff615a4024813f000e01c47c1814510aa215c4328871029e0afc234900120720fdc148864d0cb63ff4802873d0ed61eba0a7c5a71fe501c67f9812300ce0f740389005060226fc0c1407180e246aa033c0671fe9051609f82a7024504f609e82be80cf04fc0038123030603b40798f571e4a100c03383a31fed019e03380cb054504fe2378182827b21bc174410f88e211cc08790028247048c7fb8245000d048e003813503863fd4a1f8ffa821f0b847d54105a476224a077c8a90779035e8fa82a68197484c18740578196015c21a83432dc6107a02bc0cb05f604140778057012e09ec12b82a880af0e3c082833f0d5602f402b832d0e46042443b883909a6208c46d8721027a043c06b4105868e0e3a077c0a9083d035eb3882968197002422840b5865a168426e884929c21062040c045020601c4040405d852a0ab4a0382ba808326e4163402d89de0fc2000c001028a00b4004800108b2017402082430b8220dc8a8914d2e6a0f240d984f5045e505cb0e94632706032408c86d90c363d9424140a1829e1702014c009048611641a2832b08a6261c41b883d22a2453440694e10792556c11788a5282e4e0c04481b72925000605a84dd005a0174050800900ae032c015849301ae238440a80ef06b600a402082f7005a0174195827d049e0d5c19b921b000103be004802d016a028402b80cb01ae238c3e3805d0656093cb2084a306e9032e05080b509ba0174016824f04d6032c002816d1222179c22740cb84d6028405a84dd00ba00b4020802900ae093c17b810503f60cac0b6836101e2179c41b94e104660f7c3f08afe80bb00b402080a1016a00a402b824f0a1a0bec26e805d005609ac236834501520b6c17b80ef04460bfc164846d065a05dca70883715fe1f841fc405d8a1a176c17f83470b4100b602b82eb0012072c02b80a1001200b424980b509ba0ccc3b388e1102a1854014804104fa093c02e826506ae0cdc091921b05ee0006109800080bb00b410a805c805b00a402080a1016a002402b824f04d6072c1b482eb056e09943a884dd033e12c40e388d9005a45341bc813f06a2201c06580cd89460d2a065c36d057a1c8c08282392706518c3118625091e1a541b5404180820de402b8041019602d426e80a1049e0334015826b01e30e3c17f86d708c50336065800909ca12442d040cb8012090a020c04101e2066c0e38351027e028405a824f0c9a00843a88333030e0da41b68427056e12c459e88d902ca454440b8827100e06b448b827704f2033406587bf119e0474166856d29060b0c25186ec830f1934010833309ba0d4410a86d711a205b43c589110552112421a88370bc6175c352818722a2205c41396c3023a07b4b9a82cd0ada1fda0cdc0f1014202d412780410c9a09ac0108265000a09ec26e85ea8083002405a80570142124c30a80410396048c26e80f106661d9c47087c511b2453415b836900ba00ac127819b0526274c013823910fe4e0a0cdc66b0cca091c30d896f13a5048e15b802b06961ebc35485972272586c899404180ae0284004805500120102078c0a10012015c175850d01e211b4135804081e3015c17583470a1a0c6405a824f042a) (ReplayFast.packedGroup 6 0x1e9a085c021033e58640db80a481af000409840cb89be149401540a5844612c41194085884e0d2c11c940706f101ae1a6810e80bb42540e19096802f00c47af8017051213a2010c05d0012008419281cb048608bc24d8109106e22940d9405d80120084014c3250396058c052402180120154004802100521ea40858084805300240e58021045e090c000805d08a6572c1e484f502de246c2288459005202f415780cb1e8227ec85c83fb080a06ac41b40298012143406b8029055d01760048243000201ac085813100ba022c28682e508b101ae17b86fb0d821d1a02ec001045207e2010c009045e00840048425048613cc0e5800100d608040f695170a2e06144ab4041800226e402e804083cb4094080843883bb126c1a383450686118c9ad838683a3236c07a4135a17204d485541c78f5604ec03f414d868e08440a641b791c61f1c46c91512a8e08e4aab8378836709bc20041afa1ee436410290e2835b074406981a4831f125c24d837881370024000818f0135065615582070551063e0ca820708a20e3c119818f0551065620083ff055610640c7c32d04ae213c13d8207081d057e22c81f7031d035e184825308b103361378273088101de06b875d035a01dc0ca80010f4240d4a7d815f125e0c6c18987390b02574a03bc0cd00ee557405d4077819a04bc24e81ad00020be47de89d3069a01da0afc00102bd06b63af8195819a02ea0c3c1ff0bb2250206bc0cd0c9a008406b8009030e090c1e4822b00125cd48a8883701960d9a06bc0d7030f00240e540d7819a00241e482430a1a035c12e82ae81af0d0428640cd8c9a0334aad8020819b556c06b8195019a06b4013818705ce103c36b816f083d06b6002802703b206b42e8860500ae137cb4c8005155106b600080bd112a0cb419b84f7041a083c0ae832103a20c7c3cd83630c6220e401188db11a61a84965954509a61c82066c411004e03320cdcfd9082106560138195019a10420cac0d72616067c1bb802709220d8c41c88db030e0b9c25882c1083d061e248819f2dc60d8c16d883911b612c40b7844e81af1d7401382f30c32556c17e819d21d611bc326863707460c1c87f90e110c215bc06b418383ca0e520c0c0d305e9005e76680171db5059616782ab0e660aba0b1c3290662072a0a7c09d056d052e0b180e4828b1ea4b55414382c60cfc0c786d7064904fe11182ad02c60c8a09ec2f90412074c12b809f0f1610f43598412824b1a14092802a82771464015413786263f9a096d09103d6424a036c06d0741048e26e84188243048488982891e01048609a814b1e1904360278fff035102de7e081c31f7d00963838024815b042c0ce409b8822081c1b440198532263400e93b1001209f419b83a300324bb4aee87b72ae6572422b91bd0406085c5d4928714d6472c339864d21fa3be486c818121dd00661d18299131a007400484f5066e06cc3d48001016e02cc10193f301f612fc2618a6b135e0064244958f0e1a0b5404a818d112a026a00cc001001209f419b811905b20c9c04d81730a3e00f435082b7055e136c1634011800213d40088019015a0fd406d80fb086e0e8c048410b801206cc19b827d05ee05e40908533044a04ac09182b32c46140408582d104b222fc812810c824700240d982f702f204acacc86c90fba4e9c0d880db02460a644c64123ab3200240d982f702f204ac36487dd0362036c9d380b7024504ae00080090f561332091c12102f20bdc000833704fa048c1d68299003a1edcab980472daa01dc137841082471c1c27a81230252037c40541238e0e080c25f847e82431c1c27a83a328e204a4093852108fe02dc06d84bf0405031e063802a821f01dc13282eb04a20ada086c33704fa089415996230a02042c1688feb042d042e383930f034a04a448980b7268904160008009017a2da444a8121065a0004aa287670d4217444c4818d11fe0a9434285a90f51040e1a4810307f208ac13a82d3088205dc12b80a9106e0f4417b81ee82070cb400081d901de09d45f986d707be09342e894cd088103be13e835701c2075c31d93b9032e1fa47b28299040602dc08689c0806f00dc22c40cb88b2095c15740c78926185412a90c4814b090ca6e83c881270bfc4a883f881171164b6483c8810f009c118407f8c2a124c86240718ea2236cb3f87b880d7090c08e842480cf42ac85882191dcd0186096869907010126128804880bf097c024405b8aae263a02bc36900ae113a024c163000d00d6085958a805f10c4041401780621544017857d1096005a018c031051204d476e40319dc2052c852402f805e3b8413890ac805f09141448ede802f3b9c14490b8800f001c39180491d7e04ec7c18ff3005e005c801402f800e012475f81391f563fcc17085a6802f1c9c9909000800f012475f800702723eaa003c0491d7e04ec7c18ff3000e005c0184007800e3fdc237810f025d005e0038ff7005e3fec7fc8fdd0aee012475f8061002e3fd40a582b510a64654966929f200100c60178ffb0206005c7fa81411e4a00c42058ffd0a9a04ac0038ff7005e3fec7fc8fdd0aee012475f8061002e3fd40a582bd021e0b8415a900310a6215c8ca8875259a1bcc800868d0e7e4bba018c031000e3fdc0178ffb1ff23f742bb80491d7e018400b8ff5006a052c15e810f05c2)))) (q (q (ReplayFast.packedGroup 6 0xd34029935b0042005c19681dd0ba200349e0805326b6008426e822b05cd0036029935b0042005c19681dd001a075c0cb819906ae17448b9969923fe12c426e86a1083e056c034828501f228ca00bc00d00a64d6c01083570ba208e411582eb082213741bc81d9066602143b3827d2e51003600680530b6a163c0eb82f7030a4d6c01085d10456067c0298009010a07741b18839107a236c406969901d61374155808904ba0702006c00d009e03b400b4085856e0bac19784110ed21acc088401780a60bdc042800d009e58f41ab866f03ae0b7416f81b5011e118402982f726b600844e980cf006a036427d8016811f021433780530e7a075c0cc80691eca00ca006c053010a1cf433782f703ae06641ab80010012155c07081b50aba09240068616810b00048b34071829e0082036c6fb2ccd01ae03b800280cb4e0c47788f10fe61f1c02981dd2e6a0424081833880bb0de411c850f07ad014e03b800300a6017400481cb0696067c03288d90335019602e837900ee08e48a89417019245349c1861b06aa0dfc00487a9000216f2029c077015e014c02e800106f20d2c11c95cb07ae02f4032829f0339019600c80ac80a70174000800903960de41a587a904720cbc115826516d20da4b4588d90812014a02ec05d00ee00d2030c38f29ba0f7a02ec00100121dec01087a900ba1a24345861b0ba20cb41a483632c0220e4257933480bb01743bd8021065a00243d48003069200041b18837107245448a688db00c2505c9c180c90c361a1c21c85d10a9a0e748ff876701f61a8426f8147028202fc05e846b094d01863bd8021065a0dd410f83f080bb1dec010832d00121ea41a4864d0002017485c8361106e4534030806521624bdc09a406583be092c855828f1dcd0186237800107460c1c858886123ea0a9c2b785730f01017602e877b000600243d4891b00420d240878aa9020901763bd80090f52246c01b805b84ae0b1c13f82ce8083010404e8020808b0df418584188083008401a849b000600240008145008209342718065034d01060048041006e000402d80db00ba022402281a101da00c202ec707074651c42da89471225016e3838521001200dc19683611072236c0008089008a02bc05e833b00b6001c0ab820d038a1744038969923fe137c146833e80b7000407d83152c7a078c168820f12264c02022c32d06c220f44068837229a002407880e5094a4e0c0a1830480830cb41b0883d101a20e446d800901c2075c31d822104560614a8c816b0112052c0de403580420cb424d8003000208dc156804101c20d5c01a81d70c7606140da822304ba0d7ca70883d07522034a8c808901de04fc0de403580820ab411b8021065a000c004802b022a119ca6e8839075200d40e84041855a08dc010832d09360004004822704ae05dca7088390752236c02087ab0196395c11980c50a6603d2020c021046e0ab411381771072236c196825729c20ea400480f5000600840b78105014900d624d8179045a02a41ff4017865a00040aa82f702d60c2c20f830b043a0b9a006c1d5062e000405f89d5001a03ec0228117020e00ca005c2ff07060c62001c041069a552c001806b0c9a06dc0008061046a01b401a800b0b6a0e8c4df83e31eb60dca005c0410c9a000c0358061046a01b40db8035069a552c000805b05f21d044df816f075a005c005810c80b7000402e80a701fa135201ac64d00d601b41a6954b0002499401a927302e2005a01ac34d2a9600042da83710746597c1f180351eb6016c49d406d8e46000424e812f1f7a3efc3a0873d0e6e090405b8fc51f8e14ec2b3830710d20c42032c52303550186020834d2a96000c03581b70042000409890a120c20be4262816f021603c2020c003000200243d581c70276395c09890a1018a14cc17c4003801206dc02087ab0056063c01080010006428404a82630322064c2138379010a02ac0b9811d1fae04bcacc806503c24c4c4f9896f257206ba001c00100120be400180e10326030c0f39031270d000e05e80af03b20004004809502623d04237896920c2131406580030faa47d403690b107460eb42998089053203dc0488ee680832da40db80410112018405e81d90002023c04d80570602179426595de813701840db8041069a552c010800101ae026c05582f9065a42848398257085610fcb0c846281375664066408f817a0d34aa580af0002501477c803d03760be418087390e7e05cc07f829b01f2035a020c061067602f45b4834d2a96000404780fb0082035c2da91e723b6006c17c86c105020ae2020c3010081023e03080bd16d20d341ae81d90002023c02b83010bca132c4c7408f815e02cc04780bd00020a7c1a6954b01ae16d44b691e7050e04bc0fa829b05f20dca030cb69067602f41a6954b06ba02bc0c780210002002411a81b7013616d414f8061030602ac17c813d03a6137c04f84348307023c05e8001053e0cec057829905361204076812f0e5e1482030c00100c2476c17c873d089a225402783210305026e5b481b7046a0d34aa580010366068402780310e82026cb9d41b780420b1c15d82b715f60ab20d9c0ed017a00040d9820d0cde10e43f48075263e1c820d9c0132b16011c048807524925cb4066410b8042042c2118319043a10d20d5c3ed09ea08ea098c001093a) (q (ReplayFast.packedGroup 6 0x4c09d836f218900660108011001a134401580010012004c09d81c7218a42840a281bf0bba3ebc01e82c88023003c0068001017a269c008835724064602008c0bd001e003400080bb004a16fc14f8011003100960068009001e02ec04380210056057c012825b06f20cbc1a5823902c6026446d819a804b003426880012d55003e01880bb006200342688025000600ac000800f04aa00ce18090a0801f1d5c000833b017a269c051820f009a003a018c003004e00940068095025e127400081310e823ef2012c003006600c401c854d004900e60018027025e12740068009007200fe126849280733f6c3a08fd08067003400480c3003e0e5c0c99030806300342688001060204ec850402f827604c2016c00d0e821342012c00d00020024276885100c5008e00482af001a00ac2ed85dd055205d4164401b800200f43a089250f65005e006800902cd004e00680092be1003e006800911664b9a006c0170026003c0068053000203a419d875f00062da406f801b00460094190831d005a1cf439b8083009e409421882f5024a03e40ac970b0756277492f402d804a0c74190800100a60034007801701d20cec3af80030036008c06f80af0026010c016902523a629ac10b82031bfa0522016c0250002014c006800f002e03a419d875f0006006c01180c9002606948ed86d909c100960008053001a003c00b80e906761d7c001801b00462da40098157114e013a011c75f0b6a16bc3a086790db607940d6820e8037003c5b4801700a60cec00980010bfe008cad4801b0b6a0482011c00d002e037c029800f01ae148c0d1875f00061bec142801300020c740d282f501f21cfc0178688802f004c00780010d9d004e00780530026035c012802d001e02f401885d113a6003c00b807b004a00040298013004600840068009006a00dc196806100b6137c0b64031802e003c00083a5024900b630d8025001a0004029800f0026008c0fd802100d6005c004805d006a00dc196805b06c220dc8a68065005a1e12012c06b001a014c38380250cde40dc01880330252220a019c06b00a61c1c007800100660c8418e81cf05ea049c48980391f2100ce03580530e0e0004007820f0416039c2908ffe80630cec0074025802e003403580530e0e000400780250062409403991cf024a58f419d80bd02ae0c5425681cf05de244c0408a6b03e500c603580530e0e004c007800105e204a4093803900620564092815d04d100c603580530e0e16a435e4025801e014c00080130e8204941d78158802701ac00b800f001a014c29182850df62014012803111a6004c39e803e80271bec14288d300021a244aa873f002601b41788313025200e418a4031804a000401980310d0d00ce0188032807f00cc00b963d00d6014c0068523100a146c00781ad02ad00ce012800d0a46201403580530df6005c0078001024a1d04134830d026d0096000806b00a601dc010800d0a46201400780170c36009433780331312017401a8065008900ce28d873d00da06b40a94025801e00040298077001a146c00b807b131e148c4028025006625b404880710172011c106866d035100ce007800d0a46201403580530df60a14294851b002e000401980b913ba04cc18a81808067009402980010122479c018c5d113a6003c00b807b001a01dc0fd8021001200d401b803102c90096007801700de01d43d288d70e41008e3d085ff030d005e035800f00a6000417b89bb002e00940468033001e014c17b827d2a1e02bc00e8023031a1f7437d845e8047014c2da800f05ee09f4a878335000204942f980d305e25c2c9219501004500ce012808d001a20148e980ed2b3500c612b80b4804b005c007800100a60bdc4dd827d2a1e003c02992c9012201cc17887050df60a9200bc0532b32003c17b827d2a1e0ebc152400f801a014c0008009021e005c03b8003007e00ccacc800f004a40940188083100a161409281a727b500c617b827d000216a40808805138203ea012c2f704fa4c3c1b980250b6a0c4c3db821b0b2600c2007c70705ee09f40078041004a476c18980d108ad00ce01f801700a6003403b800305ee0084087800100663d6c007804123b65b5c092861b00ba00d4032829d01e101067ad85b509fe00c2007cf5b204a010410b8feb001e473a020c17d08ad00fe00b8053001a01dc00182f7056e0b1c16582c901420ab2019c00d021e0004003801700a601dc00182f700663b6c01f85b5073a0a3c096403f802e014c006807700060bdc0878001000e00cc76d90950042067c326835306e64094076803e8067005c029800d00ee000c17b8001021e00840cf8033212e06e41a94033802e014c006807700060bdc000810f212a16d41444017801a043c0298001001200cc02087a1004e012492a834f002e45dc0bd8f3503c6200400d4017801249540008016808300840cf800d0066043c00080090092010401b8069002f001c06c94dd002d0126019800d00020994175832f009201a68bb8f351002013a020c00d021e0102019c00d021e002415782b7033e00cc02083528067014c00482af033e0034087802706a5005e1fc804906710036034800100a6003406a8003010a16bc31d80e11eca005c01981b0810b0004006851280d3014c0068001022607e200bc05300021a1c39d8124801b) (ReplayFast.packedGroup 5 0x340058017002a004c01580010012090c2ee823d0582185200bc013001a062a00ac013001a002418482ff033e537400b400b80260034015800904aa098418482ff033e005400584f1002f51741fc4015801a00ac13080130012021c0124013801a04ec00680090f56000403f800d00121eac008c0bf09c60004003800d217e00ac004824d235242e491e86552195003e32b8906800f003c2bf800d0002001c00880130b72134485081930275004e0088007001e15fc00680010012029c00990a102760cec05e8017003e076c00a8794802f00440068001000e428409d823f0005004e00680a70022002428387aa8023001c007857f001a000440294eb012a3b6c09c8fbc800f003c2bf800d005a408c0098011000e0bdc39c931300061214985802e800f0044009828b001a003c9f3802d001201542bf800102d216e49738551000e520409d4007801a00ac0008009219a001c86290ab0322176c2ee84d707090046009800f0afe408c00693e7005a002402a802b00023c4c40281a3204a025493c82f700b2004485890cd1f92433c0b485b925ce15cc3478477000e14dc86282b502a2174c28a4013801e15fc811802d001a000400b8013100a025477381391f91005e181800f05f20b7c2bf9023005a0034000813b10023f2405881390046099c77382c524dd004e009800f0afe00349f480c280270be400781cd060615fc2d981c906760b5a008c00f0afe003400080950b761544033400f801e006c00880130002005c07989a701da0cec0718039041a083c18682f70359006e008801700a2006a008c01100250066006800109a200ca009c0170032003400080090b7e004c1f084d10276431414e849280470034015800105a60fe402f833880371c041ac802705e20bb414192c28033005c00c824d09c602fc00680090a9a13b430885bb0b8e0f8420e40198002003409d80090926185486287412131005e00680010012003c00c8017003620047f5889d2762071a00dc031001a005c09d800900aa0064007802b0002006c01182c9058e0adc86286f50e821cd49554031801a005c09d800900aa00642e8854d0c2a184405f84e307de10747ad801b058e0adc15583470b45005e00c800f001a000405e89a70062025400b889d29aa1d040d696d507fa055a00bc00d00620254000800900aa00ac3d58039049a43142ed801704660da4420838e807307ec0068095001201542c7802b000217443258511007200d42d0862109ba103a01cc00d005609941bc8189047100c611f800e804b002401840198022003c00680090032021c01240318612024c1754025801a1344000800900aa))) (q (q (ReplayFast.packedGroup 4 0x12f407b801d0536006c4c680bb023604aa00dc00d001602540018019004e04ba00ac01b0026002c00281d9001a00ac000800900aa025400a82f700ae02ec2ed84df010e43140b681fd047209943108510802b003400580950006005400c401b8026002c00680090f561344013809505ee015429689d3065a032c03040178026001419a800d0002002410684ad0a06228a00ac02729aa04c2009c0050182003c00081bf0a660a7c14c400f815e0012005c0052616025c0014005801a00142e88009007d001600280130016038400680010012003c2768851002a138c001933306ae037200ac0bf0009003e1268005802600240068615000a001c015800103960de41b487ab0472067c26f90c5001e44ca009c00b000e003400080090c920b0430a81248017002c006802b0002002412a80128017002c0028011804e274a005c00d0056095400080090f560042002c00d000200240058015000a004e26880118022031a002c015000a004c013837b003e005c24e801b001a1bd4015401f801a00ac00482430422022a00bc013004e0dec00a8005002e006e006802b024610ca00bc00d0056177401389010dea20dc41c8119023e204446d854b04ea47fc03c8338802b004c004800d28b600340158009002a005c24e801b0dea053427883c88037) (ReplayFast.packedGroup 3 0xcb400780370f1213cc022400f801600840038045001600841968035000605fc002400b801e002c0138007001200a2007c007001e01141bc400f801e002c013801113ea0c2c22040118022002a007c00b004e001c19789510671002e005800d0012021c05d400b800e0034004800b05fa00ea005c0052616009c003812f093a0034000809505f23ef2003c00d0002002c00a8095000e003c00c801b004e12747de400f800e003c0068009010e02ec2a5807d1139001e00780050026005405e8017114e00340058095000e00ac00080090f5642fc855829f05260652007c005017a003400580150026003c00482990406)) (q (ReplayFast.packedGroup 1 0x453c8d880c31032066446c860b00950046005800f047200840068379000e0cbc279802b04ca4c1447488db02c1003e005800d0042001c0158009006a) (ReplayFast.packedGroup 0 0x2c00680030042001c00280010012003c1bc8239065e0cec00881cd06ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42006 : (runProg 6 (evenMask 217) (s42006,get4 s42006 0) p42006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s42006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7509,(R u1 Z3 1)⟩,⟨Z1137,(R Z4667 u106 106),Z1137,Z1137⟩,⟨Z1936,(R Z5540 u96 96),Z1936,Z1936⟩,⟨Z2774,Z6248,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z130 65),Z3761,(R (R Z7611 u64 64) u104 104),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R Z5244 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2237 u108 108),Z5649,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2887 u104 104),Z6584,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4212 u79 79) u96 96),(R Z7728 u28 28),(R u1 Z420 1)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),(R Z5334 u84 84),(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2491 49),(R Z5752 u96 96),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3032,(R Z6847 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R Z933 u84 84),(R Z4442 u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1735,(R Z5438 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z5865 u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3233 u64 64),Z7202,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R Z7530 u64 64),(R u65 Z28 65)⟩,⟨Z1167,(R Z4699 u112 112),Z1167,Z1167⟩,⟨(R Z1974 u104 104),(R Z5568 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2796,Z6388,Z2796,Z2796⟩⟩,⟨⟨Z266,Z3816,(R (R Z7642 u28 28) u64 64),Z266⟩,⟨Z1343,(R (R Z5270 u79 79) u106 106),Z1343,Z1343⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5670,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2946,Z6676,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z522 12),(R Z4248 u79 79),(R Z7793 u64 64),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),(R Z5361 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R Z5780 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3051,(R Z6921 u28 28),Z3051,Z3051⟩⟩,⟨⟨(R Z984 u84 84),(R Z4530 u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1791 u39 39),(R Z5466 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2651,Z5992,Z2651,Z2651⟩,⟨Z3295,(R (R Z7247 u28 28) u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7556 u64 64),(R u1 Z45 1)⟩,⟨Z1193,(R (R Z5202 u79 79) u84 84),Z1193,Z1193⟩,⟨Z2041,Z5595,Z2041,Z2041⟩,⟨(R u103 Z2829 103),(R Z6451 u28 28),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z289 72),Z3848,Z7678,(R u72 Z289 72)⟩,⟨Z1375,(R (R Z5296 u79 79) u106 106),Z1375,Z1375⟩,⟨(R u109 Z2315 109),(R Z5698 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2976,(R Z6795 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4290 u84 84),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1553,(R Z5386 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R Z5807 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3096,(R Z6981 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R Z1014 u28 28),(R Z4564 u106 106),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u44 Z1826 44),(R Z5493 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2680 u84 84),Z6068,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3328,Z7337,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R Z7577 u64 64),(R u1 Z92 1)⟩,⟨Z1216,(R Z5219 u79 79),Z1216,Z1216⟩,⟨(R Z2133 u106 106),Z5622,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2859,(R Z6516 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3877,(R Z7702 u28 28),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1396,(R Z5312 u79 79),Z1396,Z1396⟩,⟨(R u109 Z2363 109),(R (R Z5732 u96 96) u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3006,(R Z6821 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z883,(R Z4343 u106 106),Z883,Z883⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5410 u84 84) u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2574,(R (R Z5846 u106 106) u112 112),Z2574,Z2574⟩,⟨(R Z3179 u64 64),Z7089,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1111,(R Z4602 u112 112),Z1111,Z1111⟩,⟨Z1860,Z5519,Z1860,Z1860⟩,⟨Z2751,Z6152,Z2751,Z2751⟩,⟨Z3385,Z7491,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3506,(R Z7513 u28 28),(R u1 Z10 1)⟩,⟨Z1142,(R Z4676 u112 112),Z1142,Z1142⟩,⟨Z1941,Z5545,Z1941,Z1941⟩,⟨Z2778,(R Z6264 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z161 12),Z3765,(R Z7626 u64 64),(R u12 Z161 12)⟩,⟨Z1304,(R Z5249 u79 79),Z1304,Z1304⟩,⟨Z2241,(R (R Z5656 u96 96) u106 106),Z2241,Z2241⟩,⟨(R Z2891 u104 104),(R Z6600 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4225 u79 79) u106 106),(R (R Z7732 u28 28) u64 64),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),(R Z5342 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2495 49),Z5759,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3037,(R Z6857 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z943,(R Z4470 u96 96),Z943,Z943⟩,⟨Z1751,(R Z5443 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2616 113),Z5870,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3242,Z7206,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z7536,(R u65 Z32 65)⟩,⟨Z1172,(R Z4704 u112 112),Z1172,Z1172⟩,⟨(R u103 Z2016 103),(R Z5572 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2813 u39 39),Z6404,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3824,Z7647,(R (R Z271 u8 8) u14 14)⟩,⟨Z1348,(R Z5275 u79 79),Z1348,Z1348⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5677,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2958,Z6692,Z2958,Z2958⟩⟩,⟨⟨Z558,(R Z4258 u84 84),(R Z7808 u104 104),Z558⟩,⟨(R u29 Z1501 29),(R (R Z5372 u84 84) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z5784,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u44 Z3060 44),Z6949,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z990,(R (R Z4536 u96 96) u112 112),Z990,Z990⟩,⟨Z1799,Z5471,Z1799,Z1799⟩,⟨Z2659,Z6012,Z2659,Z2659⟩,⟨(R (R Z3313 u96 96) u112 112),Z7307,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R Z7563 u64 64),(R u65 Z65 65)⟩,⟨Z1198,(R (R Z5206 u79 79) u84 84),Z1198,Z1198⟩,⟨(R Z2051 u39 39),(R (R Z5603 u96 96) u112 112),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2833 103),(R Z6464 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z300,Z3854,Z7683,Z300⟩,⟨(R Z1382 u28 28),(R Z5300 u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2320 109),Z5705,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2987,Z6803,Z2987,Z2987⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4298 u84 84),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1557 29),(R (R Z5397 u84 84) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z5811,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3102 u108 108),(R (R Z6991 u28 28) u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u29 Z1050 29),Z4568,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1830,Z5497,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6088,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3341,(R Z7342 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3694,(R Z7582 u28 28),(R u1 Z102 1)⟩,⟨Z1231,(R Z5225 u79 79),Z1231,Z1231⟩,⟨(R u44 Z2152 44),(R Z5634 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2865 u64 64),(R (R Z6532 u28 28) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3882,(R (R Z7708 u28 28) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1406,(R Z5317 u84 84),Z1406,Z1406⟩,⟨(R u45 Z2383 45),(R (R Z5736 u96 96) u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3017,(R Z6829 u28 28),Z3017,Z3017⟩⟩,⟨⟨Z897,(R Z4351 u112 112),Z897,Z897⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5415 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R Z5850 u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3183,(R Z7099 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z1118,Z4608,Z1118,Z1118⟩,⟨(R (R Z1869 u104 104) u108 108),Z5526,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2756,Z6184,Z2756,Z2756⟩,⟨Z3425,Z7496,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R Z7518 u28 28),(R u65 Z20 65)⟩,⟨Z1146,Z4684,Z1146,Z1146⟩,⟨Z1949,Z5553,Z1949,Z1949⟩,⟨Z2782,Z6352,Z2782,Z2782⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3773,(R Z7633 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1328 u28 28),(R Z5255 u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2247 44),(R Z5661 u96 96),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u49 Z2902 49),(R Z6620 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4232 u79 79),(R Z7742 u104 104),(R u12 Z475 12)⟩,⟨(R u29 Z1483 29),(R Z5350 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2499 49),(R Z5771 u106 106),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3043,(R Z6873 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z959,(R Z4496 u112 112),Z959,Z959⟩,⟨Z1761,(R Z5449 u112 112),Z1761,Z1761⟩,⟨Z2635,Z5938,Z2635,Z2635⟩,⟨Z3247,Z7213,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R Z7541 u104 104),(R u1 Z37 1)⟩,⟨Z1180,Z4714,Z1180,Z1180⟩,⟨(R u103 Z2022 103),(R Z5578 u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,(R Z6420 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z277 72),Z3829,(R Z7659 u64 64),(R u72 Z277 72)⟩,⟨Z1354,(R (R Z5280 u79 79) u112 112),Z1354,Z1354⟩,⟨(R u45 Z2299 45),(R (R Z5688 u106 106) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2964,(R Z6708 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z562 u76 76),(R Z4274 u84 84),Z7835,(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z5377 u84 84) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),(R (R Z5797 u106 106) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3080,Z6955,Z3080,Z3080⟩⟩,⟨⟨Z996,(R Z4544 u96 96),Z996,Z996⟩,⟨Z1818,Z5478,Z1818,Z1818⟩,⟨Z2666,(R Z6028 u64 64),Z2666,Z2666⟩,⟨Z3317,Z7311,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R Z7567 u28 28),(R u65 Z69 65)⟩,⟨Z1202,(R Z5210 u79 79),Z1202,Z1202⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5610 u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2843,Z6480,Z2843,Z2843⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3860,(R Z7688 u28 28),(R (R Z322 u8 8) u39 39)⟩,⟨Z1388,(R (R Z5304 u79 79) u112 112),Z1388,Z1388⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5712 u96 96) u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z2995 u106 106),Z6808,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4308 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5402 u84 84) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),(R (R Z5838 u106 106) u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7039,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1077 93),Z4580,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R Z5501 u112 112),Z1834,Z1834⟩,⟨Z2734,Z6116,Z2734,Z2734⟩,⟨Z3357,(R Z7348 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R Z7586 u28 28),(R u65 Z116 65)⟩,⟨Z1254,(R (R Z5230 u79 79) u112 112),Z1254,Z1254⟩,⟨(R u44 Z2197 44),Z5639,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2870,Z6548,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3886,(R Z7718 u28 28),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1410,(R (R Z5322 u84 84) u112 112),Z1410,Z1410⟩,⟨(R u45 Z2395 45),(R Z5742 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3022,(R Z6834 u28 28),Z3022,Z3022⟩⟩,⟨⟨Z908,Z4362,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5421,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),(R Z5854 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3205,(R Z7122 u28 28),Z3205,Z3205⟩⟩,⟨⟨Z1124,(R Z4651 u106 106),Z1124,Z1124⟩,⟨(R u109 Z1906 109),Z5530,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z6200,Z2763,Z2763⟩,⟨Z3463,(R Z7500 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7523 u104 104),(R u65 Z24 65)⟩,⟨Z1155,(R Z4694 u112 112),Z1155,Z1155⟩,⟨Z1969,Z5557,Z1969,Z1969⟩,⟨Z2786,Z6368,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R Z7638 u28 28),(R u65 Z226 65)⟩,⟨Z1335,(R (R Z5262 u79 79) u96 96),Z1335,Z1335⟩,⟨(R u44 Z2253 44),Z5666,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u113 Z2927 113),Z6660,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,(R Z4240 u79 79),(R Z7762 u64 64),Z512⟩,⟨(R u93 Z1488 93),(R Z5354 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z5775,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3047,(R Z6883 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z980,(R Z4516 u96 96),Z980,Z980⟩,⟨(R Z1786 u39 39),(R (R Z5459 u96 96) u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2647,Z5976,Z2647,Z2647⟩,⟨Z3261,(R Z7237 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7545 u64 64) u104 104),(R u1 Z41 1)⟩,⟨Z1186,(R (R (R Z5197 u79 79) u84 84) u96 96),Z1186,Z1186⟩,⟨(R (R u103 Z2026 103) u104 104),Z5583,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2822,Z6440,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z285 72),Z3842,(R (R Z7666 u64 64) u104 104),(R u72 Z285 72)⟩,⟨Z1358,(R (R Z5292 u79 79) u106 106),Z1358,Z1358⟩,⟨(R u45 Z2305 45),(R Z5692 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2969,(R Z6747 u64 64),Z2969,Z2969⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4278 u84 84),(R Z7847 u64 64),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1533 93),(R Z5381 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),(R Z5801 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3087,Z6959,Z3087,Z3087⟩⟩,⟨⟨Z1005,Z4554,Z1005,Z1005⟩,⟨Z1822,(R (R Z5489 u106 106) u112 112),Z1822,Z1822⟩,⟨(R Z2676 u84 84),Z6052,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3321,Z7320,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7573,Z88⟩,⟨Z1208,(R (R Z5215 u79 79) u106 106),Z1208,Z1208⟩,⟨Z2107,Z5616,Z2107,Z2107⟩,⟨Z2850,(R Z6496 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z329 72),Z3873,(R (R Z7696 u28 28) u64 64),(R u72 Z329 72)⟩,⟨Z1392,(R Z5308 u79 79),Z1392,Z1392⟩,⟨(R u45 Z2332 45),(R (R Z5720 u96 96) u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2999,(R Z6817 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4318,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5406 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),(R Z5842 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7084 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1095,(R Z4596 u106 106),Z1095,Z1095⟩,⟨(R u44 Z1838 44),(R Z5510 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2744,Z6132,Z2744,Z2744⟩,⟨Z3375,Z7390,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R Z7596 u64 64),(R u65 Z126 65)⟩,⟨(R u29 Z1267 29),(R Z5235 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2230,(R Z5644 u112 112),Z2230,Z2230⟩,⟨Z2877,Z6564,Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4194 u79 79),(R Z7724 u28 28),(R u80 (R u72 Z396 72) 80)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5328 u84 84),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5746 u96 96) u112 112),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3028,(R (R Z6838 u28 28) u64 64),Z3028,Z3028⟩⟩,⟨⟨Z929,Z4386,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5431,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z5858,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3209,(R (R Z7151 u64 64) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z1133,(R (R Z4656 u106 106) u112 112),Z1133,Z1133⟩,⟨Z1927,(R (R Z5535 u96 96) u106 106),Z1927,Z1927⟩,⟨Z2770,Z6224,Z2770,Z2770⟩,⟨Z3489,(R Z7504 u104 104),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z7510,(R u1 Z4 1)⟩,⟨Z1138,(R Z4671 u106 106),Z1138,Z1138⟩,⟨Z1937,(R Z5541 u96 96),Z1937,Z1937⟩,⟨Z2775,(R Z6252 u28 28),Z2775,Z2775⟩⟩,⟨⟨Z139,Z3762,Z7618,Z139⟩,⟨(R u93 Z1292 93),(R Z5245 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2238 u108 108),Z5650,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2888,Z6588,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z434 65),(R Z4216 u79 79),(R (R Z7729 u28 28) u64 64),(R u65 Z434 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R Z5335 u84 84) u112 112),(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2492 49),(R Z5754 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3033,(R Z6848 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z934,Z4445,Z934,Z934⟩,⟨Z1736,Z5439,Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R Z5866 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3234 u64 64),Z7203,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7531 u104 104),(R u65 Z29 65)⟩,⟨Z1169,(R Z4700 u112 112),Z1169,Z1169⟩,⟨Z1975,(R Z5569 u106 106),Z1975,Z1975⟩,⟨Z2802,Z6392,Z2802,Z2802⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3818,Z7643,(R (R Z268 u8 8) u14 14)⟩,⟨Z1344,(R Z5271 u79 79),Z1344,Z1344⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5671,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2947,Z6680,Z2947,Z2947⟩⟩,⟨⟨Z531,(R Z4250 u79 79),(R Z7803 u104 104),Z531⟩,⟨(R u93 Z1495 93),(R Z5362 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),(R Z5781 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3052,Z6946,Z3052,Z3052⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4533 u96 96) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1796 103),Z5467,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2652,Z5996,Z2652,Z2652⟩,⟨Z3301,Z7284,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7559,(R u65 Z62 65)⟩,⟨Z1195,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1195,Z1195⟩,⟨Z2042,(R Z5599 u96 96),Z2042,Z2042⟩,⟨(R u103 Z2830 103),(R Z6452 u28 28),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u78 Z290 78),Z3849,Z7680,(R u78 Z290 78)⟩,⟨Z1376,(R (R Z5297 u79 79) u106 106),Z1376,Z1376⟩,⟨(R u109 Z2316 109),(R Z5699 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2979,(R Z6798 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4293 u84 84) u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1554 29),(R Z5387 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R Z5808 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3099 u108 108),(R Z6982 u28 28),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z1015 u28 28),Z4565,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u44 Z1827 44),(R Z5494 u112 112),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2682 49),(R Z6072 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3333,Z7338,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,(R Z7578 u28 28),(R u1 Z99 1)⟩,⟨Z1219,(R Z5220 u79 79),Z1219,Z1219⟩,⟨Z2144,Z5623,Z2144,Z2144⟩,⟨(R Z2861 u64 64),(R Z6520 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z3879,(R (R Z7704 u28 28) u64 64),(R u103 Z342 103)⟩,⟨Z1400,(R Z5313 u84 84),Z1400,Z1400⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3009,Z6823,Z3009,Z3009⟩⟩,⟨⟨Z894,Z4345,Z894,Z894⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5411 u84 84) u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z5847 u106 106),Z2575,Z2575⟩,⟨(R Z3180 u64 64),Z7090,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1114,(R Z4603 u112 112),Z1114,Z1114⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5521 u96 96),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2752,Z6160,Z2752,Z2752⟩,⟨Z3386,Z7492,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3508,(R (R Z7514 u28 28) u104 104),(R u1 Z11 1)⟩,⟨Z1143,Z4677,Z1143,Z1143⟩,⟨Z1943,(R Z5546 u112 112),Z1943,Z1943⟩,⟨Z2779,Z6272,Z2779,Z2779⟩⟩,⟨⟨(R Z164 u8 8),Z3767,(R Z7629 u64 64),(R Z164 u8 8)⟩,⟨Z1307,(R (R Z5251 u79 79) u106 106),Z1307,Z1307⟩,⟨(R u44 Z2243 44),(R (R Z5658 u96 96) u112 112),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z2892 u104 104),(R Z6608 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4226 u79 79) u106 106),(R Z7733 u104 104),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),(R Z5343 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2496 49),(R Z5768 u106 106),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3038,(R Z6858 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z945,(R Z4493 u112 112),Z945,Z945⟩,⟨Z1754,Z5444,Z1754,Z1754⟩,⟨(R u113 Z2617 113),Z5872,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3244,(R Z7207 u104 104),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7537,(R u65 Z34 65)⟩,⟨Z1173,(R Z4706 u112 112),Z1173,Z1173⟩,⟨(R u103 Z2019 103),Z5573,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2815,(R Z6408 u28 28),Z2815,Z2815⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3825,(R Z7651 u64 64),(R (R Z273 u8 8) u14 14)⟩,⟨Z1349,(R Z5276 u79 79),Z1349,Z1349⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5678,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2959,Z6696,Z2959,Z2959⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4266 u84 84),(R Z7810 u104 104),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),(R Z5373 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),Z5786,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u44 Z3066 44),Z6950,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z992,(R Z4538 u96 96),Z992,Z992⟩,⟨(R u103 Z1808 103),(R Z5474 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,Z6016,Z2660,Z2660⟩,⟨(R (R Z3314 u96 96) u112 112),Z7308,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7564,(R u65 Z66 65)⟩,⟨Z1199,(R (R Z5207 u79 79) u84 84),Z1199,Z1199⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5605 u96 96),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2835,Z6472,Z2835,Z2835⟩⟩,⟨⟨Z314,Z3855,(R Z7684 u64 64),Z314⟩,⟨(R Z1383 u28 28),(R Z5301 u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2322 109),Z5707,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2990,(R Z6805 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z745 u16 16),(R Z4300 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5398 u84 84) u106 106) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z5812,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3103 u108 108),(R (R Z7015 u64 64) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4571 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1831,Z5498,Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z6092,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3351,(R Z7344 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3704,(R Z7583 u28 28),(R u1 Z103 1)⟩,⟨(R u72 Z1237 72),(R Z5226 u79 79),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2156,(R Z5635 u106 106),Z2156,Z2156⟩,⟨(R Z2866 u64 64),Z6535,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z382 72),Z3883,(R (R Z7709 u28 28) u104 104),(R u72 Z382 72)⟩,⟨Z1407,(R Z5318 u84 84),Z1407,Z1407⟩,⟨(R u45 Z2385 45),(R (R Z5737 u96 96) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3018,(R Z6830 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z901,(R Z4352 u112 112),Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5416 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),(R Z5851 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3195,(R Z7107 u28 28),Z3195,Z3195⟩⟩,⟨⟨Z1119,Z4614,Z1119,Z1119⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5527 u112 112),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2757,Z6188,Z2757,Z2757⟩,⟨Z3434,Z7497,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R Z7519 u28 28),(R u65 Z21 65)⟩,⟨Z1147,Z4685,Z1147,Z1147⟩,⟨Z1950,(R Z5554 u112 112),Z1950,Z1950⟩,⟨Z2783,Z6356,Z2783,Z2783⟩⟩,⟨⟨Z194,Z3793,(R Z7634 u28 28),Z194⟩,⟨(R Z1329 u28 28),(R Z5257 u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5662 u96 96),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u49 Z2907 49),(R Z6624 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4234 u79 79) u112 112),(R (R Z7747 u64 64) u104 104),(R u78 Z491 78)⟩,⟨(R u93 Z1484 93),(R Z5351 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2503 49),(R Z5772 u106 106),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3044,Z6876,Z3044,Z3044⟩⟩,⟨⟨Z960,Z4498,Z960,Z960⟩,⟨(R Z1762 u106 106),Z5451,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2641,Z5946,Z2641,Z2641⟩,⟨Z3258,(R Z7216 u28 28),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R Z7542 u104 104),(R u1 Z38 1)⟩,⟨Z1181,Z4720,Z1181,Z1181⟩,⟨(R u103 Z2023 103),(R Z5579 u112 112),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),Z6428,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u78 Z281 78),Z3830,(R Z7661 u104 104),(R u78 Z281 78)⟩,⟨Z1355,(R Z5282 u79 79),Z1355,Z1355⟩,⟨(R u45 Z2301 45),(R Z5689 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2965,(R Z6712 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4275 u84 84),(R Z7836 u64 64),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1509 29),(R Z5378 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2520 113),(R Z5798 u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3082,Z6956,Z3082,Z3082⟩⟩,⟨⟨Z999,(R Z4550 u96 96),Z999,Z999⟩,⟨Z1819,Z5479,Z1819,Z1819⟩,⟨Z2668,Z6032,Z2668,Z2668⟩,⟨Z3318,(R Z7312 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,Z7568,(R u65 Z70 65)⟩,⟨Z1203,(R (R Z5211 u79 79) u96 96),Z1203,Z1203⟩,⟨(R Z2056 u8 8),Z5611,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2844,Z6484,Z2844,Z2844⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3861,(R Z7691 u28 28),(R (R Z323 u8 8) u39 39)⟩,⟨Z1389,(R (R Z5305 u79 79) u112 112),Z1389,Z1389⟩,⟨Z2329,(R Z5713 u96 96),Z2329,Z2329⟩,⟨(R Z2996 u106 106),(R Z6810 u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4310 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5403 u84 84) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R Z5839 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7054,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u93 Z1082 93),Z4588,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1835 44),(R Z5502 u112 112),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2736,Z6120,Z2736,Z2736⟩,⟨Z3359,(R Z7349 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R (R Z7587 u28 28) u64 64),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R Z5232 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2198 44),Z5640,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2871,Z6552,Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4189 u79 79) u84 84),(R Z7719 u28 28),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1411,(R Z5323 u84 84),Z1411,Z1411⟩,⟨(R u45 Z2398 45),(R (R Z5743 u96 96) u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3023,(R Z6835 u28 28),Z3023,Z3023⟩⟩,⟨⟨Z926,Z4366,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),(R Z5855 u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3206,(R Z7125 u28 28),Z3206,Z3206⟩⟩,⟨⟨Z1125,(R Z4652 u106 106),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5531,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2764,(R Z6204 u104 104),Z2764,Z2764⟩,⟨Z3465,(R Z7501 u28 28),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7525,(R u65 Z25 65)⟩,⟨Z1158,(R Z4695 u112 112),Z1158,Z1158⟩,⟨(R Z1971 u104 104),Z5558,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,(R Z6372 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R Z7639 u28 28),(R u65 Z232 65)⟩,⟨Z1336,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1336,Z1336⟩,⟨(R u44 Z2254 44),(R Z5667 u112 112),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u113 Z2928 113),Z6664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4242 u79 79),(R Z7765 u64 64),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),(R (R Z5356 u84 84) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z5776,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3048,Z6887,Z3048,Z3048⟩⟩,⟨⟨Z981,(R Z4518 u96 96),Z981,Z981⟩,⟨(R Z1787 u39 39),(R Z5460 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2648,Z5980,Z2648,Z2648⟩,⟨Z3263,(R Z7238 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7552,(R u1 Z42 1)⟩,⟨Z1187,(R (R Z5198 u79 79) u84 84),Z1187,Z1187⟩,⟨(R (R u103 Z2027 103) u104 104),Z5586,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2823 103),Z6444,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z286 72),Z3843,Z7673,(R u72 Z286 72)⟩,⟨Z1359,(R (R (R Z5293 u79 79) u106 106) u112 112),Z1359,Z1359⟩,⟨(R u45 Z2312 45),(R Z5693 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2970,(R Z6753 u28 28),Z2970,Z2970⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4280 u84 84),(R Z7848 u64 64),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5383 u84 84) u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2524 49),(R Z5802 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3089,(R Z6970 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z1008,Z4556,Z1008,Z1008⟩,⟨(R u44 Z1823 44),(R Z5490 u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2677 u84 84),Z6056,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3325,(R Z7321 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,Z7574,(R u1 Z89 1)⟩,⟨Z1210,(R Z5216 u79 79),Z1210,Z1210⟩,⟨(R u109 Z2121 109),(R Z5618 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,(R Z6500 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3874,(R (R Z7697 u28 28) u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1393,(R Z5309 u79 79),Z1393,Z1393⟩,⟨(R u45 Z2334 45),(R Z5721 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3000,(R Z6818 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4322,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5407 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2556 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7085,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1101,Z4598,Z1101,Z1101⟩,⟨Z1847,(R Z5514 u106 106),Z1847,Z1847⟩,⟨Z2748,Z6136,Z2748,Z2748⟩,⟨Z3380,(R Z7391 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7604 u64 64),(R u65 Z127 65)⟩,⟨Z1278,(R (R Z5240 u79 79) u106 106),Z1278,Z1278⟩,⟨Z2233,(R Z5645 u112 112),Z2233,Z2233⟩,⟨Z2879,(R Z6568 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4198 u79 79),(R Z7725 u28 28),(R (R u72 Z402 72) u104 104)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5329 u84 84) u96 96),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u44 Z2440 44),(R Z5749 u96 96),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3029,Z6839,Z3029,Z3029⟩⟩,⟨⟨(R Z930 u84 84),(R Z4403 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,(R Z5432 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2603 113),Z5860,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3211,Z7165,Z3211,Z3211⟩⟩,⟨⟨Z1134,(R Z4659 u106 106),Z1134,Z1134⟩,⟨Z1928,(R (R Z5537 u96 96) u112 112),Z1928,Z1928⟩,⟨Z2771,(R Z6232 u64 64),Z2771,Z2771⟩,⟨Z3491,Z7506,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R Z7511 u64 64),(R u1 Z6 1)⟩,⟨Z1139,(R Z4674 u112 112),Z1139,Z1139⟩,⟨Z1939,Z5542,Z1939,Z1939⟩,⟨Z2776,Z6256,Z2776,Z2776⟩⟩,⟨⟨Z141,Z3763,(R Z7622 u64 64),Z141⟩,⟨(R u93 Z1293 93),(R Z5246 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2239 u108 108),(R Z5653 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2889 u104 104),Z6592,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4218 u79 79),(R Z7730 u28 28),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R Z5337 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2493 49),(R Z5756 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3034,Z6850,Z3034,Z3034⟩⟩,⟨⟨Z936,Z4446,Z936,Z936⟩,⟨Z1737,Z5441,Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R Z5867 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3235 u64 64),(R Z7204 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z7533,(R u65 Z30 65)⟩,⟨Z1170,(R Z4702 u112 112),Z1170,Z1170⟩,⟨(R Z1976 u104 104),(R Z5570 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2805,Z6396,Z2805,Z2805⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3821,(R Z7644 u104 104),(R (R Z269 u8 8) u14 14)⟩,⟨Z1345,(R (R Z5272 u79 79) u112 112),Z1345,Z1345⟩,⟨(R u44 Z2259 44),(R Z5673 u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2952,Z6684,Z2952,Z2952⟩⟩,⟨⟨Z538,(R Z4252 u79 79),(R Z7804 u104 104),Z538⟩,⟨(R u93 Z1497 93),(R (R Z5363 u84 84) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),(R Z5782 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3054,Z6947,Z3054,Z3054⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4534 u96 96) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1797 103),(R Z5468 u112 112),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2653,(R Z6000 u104 104),Z2653,Z2653⟩,⟨(R Z3311 u112 112),Z7285,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R Z7560 u64 64),(R u65 Z63 65)⟩,⟨Z1196,(R (R Z5204 u79 79) u84 84),Z1196,Z1196⟩,⟨Z2044,(R (R Z5601 u96 96) u106 106),Z2044,Z2044⟩,⟨Z2831,Z6456,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z291 78),Z3850,(R Z7681 u64 64),(R u78 Z291 78)⟩,⟨Z1380,(R (R Z5298 u79 79) u112 112),Z1380,Z1380⟩,⟨(R u109 Z2318 109),(R Z5700 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2983,Z6800,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4294 u84 84) u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1555 29),(R Z5388 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R Z5809 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3100,(R Z6987 u28 28),Z3100,Z3100⟩⟩,⟨⟨Z1042,Z4566,Z1042,Z1042⟩,⟨Z1828,Z5495,Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6080,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3335,Z7340,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R Z7579 u28 28),(R u1 Z100 1)⟩,⟨(R Z1224 u8 8),(R Z5221 u79 79),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2150 44),(R Z5632 u106 106),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2862 u64 64),(R Z6524 u28 28),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z3880,(R (R Z7706 u28 28) u104 104),(R u103 Z345 103)⟩,⟨Z1401,(R Z5314 u84 84),Z1401,Z1401⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z5734 u96 96) u106 106),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3012,Z6824,Z3012,Z3012⟩⟩,⟨⟨Z895,Z4346,Z895,Z895⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5412 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R Z5848 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3181 u64 64),Z7091,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1116,(R Z4604 u112 112),Z1116,Z1116⟩,⟨(R (R Z1866 u104 104) u108 108),Z5522,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2753,(R Z6168 u64 64),Z2753,Z2753⟩,⟨Z3388,(R Z7493 u104 104),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R Z7516 u28 28),(R u1 Z18 1)⟩,⟨Z1144,Z4680,Z1144,Z1144⟩,⟨Z1945,Z5549,Z1945,Z1945⟩,⟨Z2780,Z6284,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z174 72),Z3769,(R Z7631 u64 64),(R u72 Z174 72)⟩,⟨Z1316,(R Z5252 u79 79),Z1316,Z1316⟩,⟨(R u44 Z2245 44),(R Z5659 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2893,(R Z6612 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4227 u79 79) u106 106),Z7735,(R Z455 u77 77)⟩,⟨(R u29 Z1474 29),(R (R Z5347 u84 84) u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2497 49),(R (R Z5769 u106 106) u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3041,(R (R Z6862 u64 64) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z957,(R Z4494 u112 112),Z957,Z957⟩,⟨(R Z1759 u106 106),(R Z5447 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2626,Z5906,Z2626,Z2626⟩,⟨Z3245,Z7209,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7538 u64 64),Z35⟩,⟨Z1175,(R Z4707 u112 112),Z1175,Z1175⟩,⟨(R u103 Z2020 103),Z5575,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),Z6412,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3826,(R Z7652 u104 104),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1350,(R (R Z5278 u79 79) u106 106),Z1350,Z1350⟩,⟨(R u44 Z2263 44),Z5679,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2962,(R Z6700 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4270 u84 84) u96 96),(R (R Z7814 u64 64) u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),(R (R Z5375 u84 84) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),Z5787,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6951 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z993,(R Z4540 u96 96),Z993,Z993⟩,⟨(R u103 Z1809 103),(R Z5476 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2662,Z6020,Z2662,Z2662⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7309 u28 28),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7565 u64 64),(R u65 Z67 65)⟩,⟨Z1200,(R Z5208 u79 79),Z1200,Z1200⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5606 u96 96),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2840,Z6475,Z2840,Z2840⟩⟩,⟨⟨Z317,Z3856,(R Z7686 u64 64),Z317⟩,⟨(R Z1384 u28 28),(R Z5302 u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2323 109),(R (R Z5710 u96 96) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2993 u106 106),Z6806,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4304 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5399 u84 84) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z5814,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3104 u108 108),Z7029,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4572 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),(R Z5499 u112 112),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2720 113),Z6096,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3352,(R (R Z7345 u28 28) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R Z7584 u28 28),(R u1 Z104 1)⟩,⟨(R u72 Z1243 72),(R (R Z5228 u79 79) u106 106),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2161,(R Z5636 u106 106),Z2161,Z2161⟩,⟨Z2867,Z6536,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3884,(R (R Z7710 u28 28) u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1408,(R (R Z5320 u84 84) u106 106),Z1408,Z1408⟩,⟨(R u45 Z2386 45),(R (R Z5738 u96 96) u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3020,(R (R Z6831 u28 28) u104 104),Z3020,Z3020⟩⟩,⟨⟨Z906,Z4354,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5417 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),(R Z5852 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3196,(R Z7110 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z1121,Z4620,Z1121,Z1121⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5528,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2759,(R Z6192 u28 28),Z2759,Z2759⟩,⟨Z3460,Z7498,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R (R Z7521 u28 28) u64 64),(R u65 Z22 65)⟩,⟨Z1148,Z4686,Z1148,Z1148⟩,⟨Z1956,Z5555,Z1956,Z1956⟩,⟨Z2784,(R Z6360 u28 28),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R (R Z7635 u28 28) u104 104),(R u1 Z195 1)⟩,⟨(R Z1330 u28 28),(R (R Z5258 u79 79) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5663,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u49 Z2908 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4235 u79 79) u112 112),(R Z7758 u64 64),(R u78 Z502 78)⟩,⟨(R u93 Z1485 93),(R (R Z5352 u84 84) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R Z5773 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3045,(R Z6877 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z962,Z4506,Z962,Z962⟩,⟨(R Z1763 u106 106),Z5452,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2645,Z5956,Z2645,Z2645⟩,⟨Z3259,(R Z7227 u28 28),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7543 u104 104),(R u1 Z39 1)⟩,⟨Z1183,(R (R Z5193 u79 79) u84 84),Z1183,Z1183⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5580 u112 112),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2820,Z6432,Z2820,Z2820⟩⟩,⟨⟨(R u78 Z282 78),Z3831,(R Z7662 u104 104),(R u78 Z282 78)⟩,⟨Z1356,(R Z5283 u79 79),Z1356,Z1356⟩,⟨(R u45 Z2303 45),(R Z5690 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2967,(R Z6730 u64 64),Z2967,Z2967⟩⟩,⟨⟨(R u12 Z567 12),(R Z4276 u84 84),Z7844,(R u12 Z567 12)⟩,⟨(R u93 Z1531 93),(R Z5379 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R Z5799 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3083,Z6957,Z3083,Z3083⟩⟩,⟨⟨Z1001,(R Z4552 u96 96),Z1001,Z1001⟩,⟨(R u44 Z1820 44),Z5480,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2671,Z6036,Z2671,Z2671⟩,⟨Z3319,Z7314,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R Z7570 u104 104),(R u65 Z71 65)⟩,⟨Z1205,(R Z5212 u79 79),Z1205,Z1205⟩,⟨Z2083,(R Z5612 u112 112),Z2083,Z2083⟩,⟨Z2846,Z6488,Z2846,Z2846⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3866,(R Z7692 u28 28),(R (R Z325 u8 8) u39 39)⟩,⟨Z1390,(R (R Z5306 u79 79) u112 112),Z1390,Z1390⟩,⟨(R u45 Z2330 45),(R Z5716 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z2997 u106 106),Z6812,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4312 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5404 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),(R Z5840 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7082,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4593 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1836 44),Z5507,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2742,Z6124,Z2742,Z2742⟩,⟨Z3372,(R Z7351 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7589 u104 104),(R u65 Z118 65)⟩,⟨(R u29 Z1261 29),(R Z5233 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2199 44),Z5641,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2873,Z6556,Z2873,Z2873⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4190 u79 79) u84 84),(R Z7720 u28 28),(R u72 Z391 72)⟩,⟨Z1412,(R Z5324 u84 84),Z1412,Z1412⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5744 u96 96) u112 112),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3024,(R Z6836 u28 28),Z3024,Z3024⟩⟩,⟨⟨Z927,Z4374,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5425,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R Z5856 u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3207,(R (R Z7127 u28 28) u64 64),Z3207,Z3207⟩⟩,⟨⟨Z1128,(R (R Z4654 u106 106) u112 112),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5532 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z6212,Z2768,Z2768⟩,⟨Z3467,Z7502,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,Z7527,(R u65 Z26 65)⟩,⟨Z1160,(R Z4696 u112 112),Z1160,Z1160⟩,⟨(R Z1972 u104 104),(R Z5566 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2789,Z6380,Z2789,Z2789⟩⟩,⟨⟨(R Z244 u77 77),Z3811,(R Z7640 u28 28),(R Z244 u77 77)⟩,⟨Z1341,(R (R Z5265 u79 79) u96 96),Z1341,Z1341⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5668,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u113 Z2933 113),Z6668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4244 u79 79),(R Z7770 u104 104),(R u12 Z518 12)⟩,⟨(R u93 Z1490 93),(R Z5357 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),Z5778,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3049,Z6903,Z3049,Z3049⟩⟩,⟨⟨Z982,(R (R Z4526 u96 96) u106 106),Z982,Z982⟩,⟨(R Z1788 u39 39),(R Z5463 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2649,Z5984,Z2649,Z2649⟩,⟨Z3291,(R Z7245 u28 28),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,Z7553,(R u1 Z43 1)⟩,⟨Z1190,(R (R Z5199 u79 79) u84 84),Z1190,Z1190⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5591 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2827 103),(R Z6448 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3845,Z7674,(R u78 (R u72 Z287 72) 78)⟩,⟨Z1360,(R (R Z5294 u79 79) u106 106),Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z5695,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2972,(R Z6768 u28 28),Z2972,Z2972⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4286 u84 84) u106 106),(R Z7850 u64 64),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1535 93),(R Z5384 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),Z5803,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3091,(R Z6971 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R Z1010 u28 28),(R Z4562 u106 106),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1824,(R Z5491 u106 106),Z1824,Z1824⟩,⟨(R Z2678 u84 84),(R Z6060 u28 28),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3326,(R Z7332 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,Z7575,(R u1 Z90 1)⟩,⟨Z1212,(R (R Z5217 u79 79) u112 112),Z1212,Z1212⟩,⟨(R u109 Z2122 109),(R Z5620 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2853,(R (R Z6504 u28 28) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z332 72),Z3875,(R Z7699 u28 28),(R u72 Z332 72)⟩,⟨Z1394,(R Z5310 u79 79),Z1394,Z1394⟩,⟨(R u45 Z2335 45),(R Z5722 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3003,Z6819,Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4326 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5408 u84 84) u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2557 113),(R (R Z5844 u106 106) u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3158,Z7086,Z3158,Z3158⟩⟩,⟨⟨Z1107,Z4600,Z1107,Z1107⟩,⟨Z1848,Z5515,Z1848,Z1848⟩,⟨Z2749,(R Z6140 u104 104),Z2749,Z2749⟩,⟨Z3382,Z7489,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7606 u104 104),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,(R Z5646 u112 112),Z2235,Z2235⟩,⟨Z2881,(R Z6572 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z406,(R Z4206 u79 79),(R (R Z7726 u28 28) u64 64),Z406⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5330 u84 84),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5750 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3030,(R Z6840 u104 104),Z3030,Z3030⟩⟩,⟨⟨(R Z931 u84 84),(R Z4404 u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1733,Z5434,Z1733,Z1733⟩,⟨(R u113 Z2604 113),(R Z5863 u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3228,(R Z7169 u64 64),Z3228,Z3228⟩⟩,⟨⟨Z1135,(R Z4662 u106 106),Z1135,Z1135⟩,⟨Z1930,(R Z5538 u96 96),Z1930,Z1930⟩,⟨Z2772,Z6240,Z2772,Z2772⟩,⟨Z3495,Z7507,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R Z7512 u28 28),(R u1 Z7 1)⟩,⟨Z1140,(R Z4675 u112 112),Z1140,Z1140⟩,⟨Z1940,(R Z5544 u106 106),Z1940,Z1940⟩,⟨Z2777,Z6260,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z155 12),Z3764,Z7625,(R u12 Z155 12)⟩,⟨(R u93 Z1299 93),(R Z5248 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2240 u108 108),(R Z5654 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2890 u104 104),Z6596,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4220 u79 79),(R (R Z7731 u28 28) u64 64),(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),(R Z5339 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2494 49),Z5757,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3035,(R Z6855 u64 64),Z3035,Z3035⟩⟩,⟨⟨Z941,(R Z4452 u112 112),Z941,Z941⟩,⟨Z1750,Z5442,Z1750,Z1750⟩,⟨(R u113 Z2615 113),(R Z5868 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3237,Z7205,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7534,(R u65 Z31 65)⟩,⟨Z1171,(R Z4703 u112 112),Z1171,Z1171⟩,⟨(R u103 Z2015 103),(R Z5571 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2810 u39 39),(R Z6400 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z270 u8 8),Z3823,Z7646,(R Z270 u8 8)⟩,⟨Z1347,(R Z5274 u79 79),Z1347,Z1347⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5675 u112 112),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2953,(R Z6688 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z554,(R Z4254 u84 84),(R (R Z7807 u64 64) u104 104),Z554⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5368 u84 84) u96 96) u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2514 113),Z5783,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u44 Z3055 44),(R Z6948 u28 28),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z988,(R (R Z4535 u96 96) u112 112),Z988,Z988⟩,⟨(R u103 Z1798 103),Z5469,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2654,Z6008,Z2654,Z2654⟩,⟨(R Z3312 u96 96),(R Z7286 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7562,(R u65 Z64 65)⟩,⟨Z1197,(R (R Z5205 u79 79) u84 84),Z1197,Z1197⟩,⟨Z2047,(R Z5602 u96 96),Z2047,Z2047⟩,⟨(R u103 Z2832 103),Z6460,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u78 Z293 78),Z3852,Z7682,(R u78 Z293 78)⟩,⟨(R Z1381 u28 28),(R Z5299 u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2319 109),(R Z5701 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2985,Z6801,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4296 u84 84) u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1556 29),(R Z5389 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R Z5810 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3101 u108 108),(R Z6989 u28 28),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u29 Z1044 29),Z4567,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1829 44),Z5496,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2713 113),Z6084,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3339,Z7341,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3692,(R (R Z7580 u28 28) u104 104),(R u1 Z101 1)⟩,⟨(R u72 Z1230 72),(R (R Z5224 u79 79) u96 96),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2151 44),(R (R Z5633 u106 106) u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2864 u64 64),(R Z6528 u28 28),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z3881,(R (R Z7707 u28 28) u104 104),(R u72 Z380 72)⟩,⟨Z1404,(R Z5315 u84 84),Z1404,Z1404⟩,⟨Z2382,(R (R Z5735 u96 96) u106 106),Z2382,Z2382⟩,⟨Z3015,(R Z6828 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z896,(R Z4350 u112 112),Z896,Z896⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5414 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),(R Z5849 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3182 u64 64),(R Z7094 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1117,Z4606,Z1117,Z1117⟩,⟨(R Z1867 u104 104),Z5523,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2754,Z6180,Z2754,Z2754⟩,⟨Z3390,Z7495,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R Z7517 u28 28),(R u65 Z19 65)⟩,⟨Z1145,Z4682,Z1145,Z1145⟩,⟨Z1947,(R Z5552 u106 106),Z1947,Z1947⟩,⟨Z2781,(R Z6292 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z180 72),Z3771,(R Z7632 u64 64),(R u72 Z180 72)⟩,⟨Z1327,(R (R Z5253 u79 79) u112 112),Z1327,Z1327⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5660 u96 96),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u49 Z2895 49),(R Z6616 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,(R Z4230 u79 79),(R Z7740 u64 64),Z459⟩,⟨(R u29 Z1477 29),(R Z5348 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),(R Z5770 u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3042,Z6869,Z3042,Z3042⟩⟩,⟨⟨Z958,(R Z4495 u112 112),Z958,Z958⟩,⟨(R Z1760 u106 106),Z5448,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2628,(R Z5922 u104 104),Z2628,Z2628⟩,⟨Z3246,Z7212,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R Z7540 u104 104),(R u1 Z36 1)⟩,⟨Z1179,(R Z4708 u112 112),Z1179,Z1179⟩,⟨(R u103 Z2021 103),(R Z5577 u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,Z6416,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z276 72),Z3827,Z7654,(R u72 Z276 72)⟩,⟨Z1353,(R Z5279 u79 79),Z1353,Z1353⟩,⟨(R u45 Z2297 45),(R Z5687 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2963,Z6704,Z2963,Z2963⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4273 u84 84),Z7833,(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),(R Z5376 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R Z5796 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3079,Z6953,Z3079,Z3079⟩⟩,⟨⟨Z995,(R Z4542 u96 96),Z995,Z995⟩,⟨Z1815,Z5477,Z1815,Z1815⟩,⟨Z2665,Z6024,Z2665,Z2665⟩,⟨(R (R Z3316 u96 96) u112 112),Z7310,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7566 u64 64),(R u65 Z68 65)⟩,⟨Z1201,(R Z5209 u79 79),Z1201,Z1201⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5607 u96 96),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2841,Z6476,Z2841,Z2841⟩⟩,⟨⟨(R Z321 u8 8),Z3857,(R Z7687 u64 64),(R Z321 u8 8)⟩,⟨(R Z1385 u28 28),(R (R Z5303 u79 79) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2325 109),(R Z5711 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2994,(R Z6807 u28 28),Z2994,Z2994⟩⟩,⟨⟨(R Z748 u16 16),(R Z4306 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5401 u84 84) u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),Z5815,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3105,(R Z7033 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u93 Z1076 93),Z4578,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),(R Z5500 u112 112),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,(R Z6100 u64 64),Z2731,Z2731⟩,⟨Z3353,(R Z7347 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R Z7585 u28 28),(R u65 Z115 65)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z5229 u79 79),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2189,(R Z5638 u112 112),Z2189,Z2189⟩,⟨Z2868,(R Z6540 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u72 Z385 72),Z3885,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u72 Z385 72)⟩,⟨Z1409,(R Z5321 u84 84),Z1409,Z1409⟩,⟨(R u45 Z2394 45),(R Z5741 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3021,(R Z6833 u28 28),Z3021,Z3021⟩⟩,⟨⟨Z907,Z4358,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5419,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R Z5853 u112 112),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3199,Z7116,Z3199,Z3199⟩⟩,⟨⟨Z1122,(R Z4650 u106 106),Z1122,Z1122⟩,⟨(R u109 Z1905 109),Z5529,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,Z6196,Z2762,Z2762⟩,⟨Z3462,Z7499,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7522,(R u65 Z23 65)⟩,⟨Z1154,Z4690,Z1154,Z1154⟩,⟨Z1967,Z5556,Z1967,Z1967⟩,⟨Z2785,Z6364,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R Z7637 u28 28),(R u65 Z221 65)⟩,⟨(R Z1333 u28 28),(R (R (R Z5261 u79 79) u96 96) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5665 u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u113 Z2921 113),Z6656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4236 u79 79) u112 112),Z7761,(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1486 93),(R Z5353 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z5774 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3046,(R Z6880 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z979,(R Z4514 u96 96),Z979,Z979⟩,⟨Z1765,(R Z5458 u96 96),Z1765,Z1765⟩,⟨Z2646,Z5960,Z2646,Z2646⟩,⟨Z3260,Z7233,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z7544 u104 104),(R u1 Z40 1)⟩,⟨Z1184,(R (R Z5194 u79 79) u84 84),Z1184,Z1184⟩,⟨(R (R u103 Z2025 103) u104 104),Z5581,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2821 103),Z6436,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3832,(R Z7663 u104 104),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1357,(R Z5284 u79 79),Z1357,Z1357⟩,⟨(R u45 Z2304 45),(R Z5691 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2968,(R Z6737 u28 28),Z2968,Z2968⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4277 u84 84),Z7846,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5380 u84 84),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2522,(R Z5800 u106 106),Z2522,Z2522⟩,⟨Z3085,(R Z6958 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z1002,Z4553,Z1002,Z1002⟩,⟨Z1821,(R Z5488 u106 106),Z1821,Z1821⟩,⟨Z2675,Z6048,Z2675,Z2675⟩,⟨Z3320,Z7316,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3647,Z7572,Z87⟩,⟨Z1206,(R Z5213 u79 79),Z1206,Z1206⟩,⟨(R u45 Z2084 45),Z5614,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,(R Z6492 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z326 u39 39),Z3868,(R Z7694 u28 28),(R Z326 u39 39)⟩,⟨Z1391,(R Z5307 u79 79),Z1391,Z1391⟩,⟨(R u45 Z2331 45),(R (R Z5718 u96 96) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z2998 u106 106),Z6816,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4314,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5405 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R Z5841 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7083,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1091,(R Z4595 u106 106),Z1091,Z1091⟩,⟨Z1837,Z5509,Z1837,Z1837⟩,⟨Z2743,(R Z6128 u28 28),Z2743,Z2743⟩,⟨Z3373,(R (R Z7352 u28 28) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,Z7591,(R u65 Z125 65)⟩,⟨(R u29 Z1266 29),(R Z5234 u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2209,(R Z5643 u112 112),Z2209,Z2209⟩,⟨Z2875,Z6560,Z2875,Z2875⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z4192 u79 79) u84 84),(R (R Z7722 u28 28) u64 64),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1443,(R Z5326 u84 84),Z1443,Z1443⟩,⟨(R u109 Z2420 109),(R (R Z5745 u96 96) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3026,(R Z6837 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z928,(R Z4378 u96 96),Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5426 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z5857,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3208,(R Z7148 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z1132,(R (R Z4655 u106 106) u112 112),Z1132,Z1132⟩,⟨Z1924,(R Z5533 u96 96),Z1924,Z1924⟩,⟨Z2769,Z6216,Z2769,Z2769⟩,⟨Z3488,Z7503,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,Z7529,(R u65 Z27 65)⟩,⟨Z1161,(R Z4698 u112 112),Z1161,Z1161⟩,⟨(R Z1973 u104 104),(R (R Z5567 u106 106) u112 112),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2792,Z6384,Z2792,Z2792⟩⟩,⟨⟨Z247,Z3813,(R Z7641 u28 28),Z247⟩,⟨Z1342,(R (R Z5267 u79 79) u96 96),Z1342,Z1342⟩,⟨(R u44 Z2256 44),Z5669,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2942,(R Z6672 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z519 12),(R Z4246 u79 79),Z7789,(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),(R (R Z5358 u84 84) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),(R Z5779 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3050,Z6918,Z3050,Z3050⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4527 u96 96) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,Z5464,Z1789,Z1789⟩,⟨Z2650,(R Z5988 u28 28),Z2650,Z2650⟩,⟨Z3292,(R Z7246 u28 28),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7555,(R u1 Z44 1)⟩,⟨Z1192,(R (R (R Z5201 u79 79) u84 84) u106 106),Z1192,Z1192⟩,⟨(R u103 Z2029 103),(R Z5593 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2828,(R Z6449 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3847,(R Z7677 u64 64),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1374,(R (R Z5295 u79 79) u106 106),Z1374,Z1374⟩,⟨(R u109 Z2314 109),Z5696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2973,Z6794,Z2973,Z2973⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4288 u84 84) u106 106),(R Z7851 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5385 u84 84) u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2526 49),Z5806,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3093,Z6972,Z3093,Z3093⟩⟩,⟨⟨(R Z1011 u28 28),(R Z4563 u106 106),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1825,(R Z5492 u106 106),Z1825,Z1825⟩,⟨(R Z2679 u84 84),Z6064,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3327,(R Z7335 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7576,(R u1 Z91 1)⟩,⟨Z1214,(R Z5218 u79 79),Z1214,Z1214⟩,⟨(R u109 Z2128 109),Z5621,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2856,(R Z6512 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3876,(R Z7701 u28 28),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1395,(R Z5311 u79 79),Z1395,Z1395⟩,⟨(R u45 Z2337 45),(R Z5723 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3005,Z6820,Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4334,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5409 u84 84) u112 112),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2558 113),(R (R Z5845 u106 106) u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3176,(R Z7087 u104 104),Z3176,Z3176⟩⟩,⟨⟨Z1108,(R Z4601 u112 112),Z1108,Z1108⟩,⟨Z1854,(R Z5516 u112 112),Z1854,Z1854⟩,⟨Z2750,Z6148,Z2750,Z2750⟩,⟨Z3384,(R Z7490 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R Z7608 u104 104),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R Z5243 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2236 u108 108),Z5648,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2884,Z6580,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4210 u79 79) u96 96),(R Z7727 u28 28),(R u1 Z408 1)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5333 u84 84) u106 106),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u49 Z2490 49),(R Z5751 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3031,Z6842,Z3031,Z3031⟩⟩,⟨⟨(R Z932 u84 84),Z4420,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1734,Z5437,Z1734,Z1734⟩,⟨(R u113 Z2605 113),(R Z5864 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3229,(R Z7177 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z1136,(R Z4663 u106 106),Z1136,Z1136⟩,⟨Z1931,(R Z5539 u96 96),Z1931,Z1931⟩,⟨Z2773,Z6244,Z2773,Z2773⟩,⟨Z3496,Z7508,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42006 ok42006)
