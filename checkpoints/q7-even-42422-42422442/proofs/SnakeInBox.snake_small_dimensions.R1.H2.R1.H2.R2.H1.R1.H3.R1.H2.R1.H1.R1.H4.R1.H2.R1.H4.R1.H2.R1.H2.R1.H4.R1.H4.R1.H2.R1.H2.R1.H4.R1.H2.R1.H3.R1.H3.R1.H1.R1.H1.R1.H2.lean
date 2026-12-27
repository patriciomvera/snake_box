import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s18575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155906297886) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 13288128568) (lf 1482805) (lf 1482805)) (lf 15101305041) (lf 3293463)) (node (node (lf 2885787659) (lf 139650862661696) (lf 2885787659) (lf 2885787659)) (node (lf 581699) (lf 1153055660864077932) (lf 581699) (lf 581699)) (lf 136904835899561) (lf 3408225)) (node (node (lf 14429642887) (lf 9127026696) (lf 14429642887) (lf 14429642887)) (lf 130305886822541) (lf 68727329300533) (lf 1597512)) (node (node (lf 8486322024707362447522) (lf 108861583835156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 118211661586583) (lf 141303956283625) (lf 918833285130903604))) (node (node (node (lf 1204363) (lf 98967589650476) (lf 1204363) (lf 1204363)) (node (lf 65424633159703) (lf 8560226106682844512324) (lf 65424633159703) (lf 65424633159703)) (lf 1892547) (lf 3211559)) (node (node (lf 918820095354028164) (lf 139652204838996) (lf 918820095354028164) (lf 918820095354028164)) (lf 1026932878448541828) (lf 8389501005) (lf 3195253)) (node (node (lf 1279072873654468620) (lf 1044909887320424456) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 14966907023) (lf 136905641074869) (lf 16643981379)) (node (node (lf 7046766629) (lf 135249997512726) (lf 7046766629) (lf 7046766629)) (lf 1827019) (lf 14093884496544902398014) (lf 963875879145463872))) (node (node (node (lf 11074084997) (lf 116559910174766) (lf 11074084997) (lf 11074084997)) (node (lf 11511308769138242404392) (lf 135253218738246) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 16443580645) (lf 3522875)) (node (node (lf 1543675923) (lf 9297978754052024352796) (lf 1543675923) (lf 1543675923)) (lf 57729796874309) (lf 1135037413527748780) (lf 3506557)) (node (node (lf 123158188507292) (lf 90169349013516) (lf 123158188507292) (lf 123158188507292)) (lf 14430150867) (lf 113038991888536552793096246) (lf 810734798842003486)) (node (node (lf 3154468875) (lf 114360215797796) (lf 3154468875) (lf 3154468875)) (lf 14832804045) (lf 1157564759124410592) (lf 1008923970718318659))) (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (node (lf 1135012671294636188) (lf 130857453863016) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 7986798631) (lf 3244363)) (node (node (lf 117110136348821) (lf 7527046293573482151976) (lf 117110136348821) (lf 117110136348821)) (lf 42336231399437) (lf 909393) (lf 11544059948)) (node (node (lf 8412490009117514285188) (lf 1153011674090078222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 121510330671253) (lf 9150697582724241866934) (lf 94562832375852)) (node (node (lf 7449468943) (lf 1153029267886997542) (lf 7449468943) (lf 7449468943)) (lf 17114587351) (lf 3547567) (lf 116558702215196)))) (node (node (node (node (lf 155659) (lf 94569274638376) (lf 155659) (lf 155659)) (node (lf 64325255864357) (lf 15838576696) (lf 64325255864357) (lf 64325255864357)) (lf 843877) (lf 3490077)) (node (node (lf 13624254603) (lf 15033172040) (lf 13624254603) (lf 13624254603)) (lf 1630403) (lf 136355080093864) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 2097275) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8707854109071898132620) (lf 112434676557187077582258228) (lf 14228414548)) (node (node (lf 1384489) (lf 6125057705276382412822) (lf 1384489) (lf 1384489)) (lf 999917328870719638) (lf 140754200477928) (lf 1144013269854871604))) (node (node (node (lf 7158066364012550996100) (lf 112161729380396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16510279846) (lf 130855037943876) (lf 16510279846) (lf 16510279846)) (lf 1925283) (lf 3326247)) (node (node (lf 1171471) (lf 139652339056726) (lf 1171471) (lf 1171471)) (lf 47833655336967) (lf 139104127639757) (lf 3252619)) (node (node (lf 10551960965571011592206) (lf 108860778528776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1071971074081079438) (lf 9298276040563618513108) (lf 16913031292)) (node (node (lf 7046897705) (lf 7305658340891777351716) (lf 7046897705) (lf 7046897705)) (lf 6510321749) (lf 140754603131118) (lf 954875284275494988))) (node (node (node (lf 13221601413) (lf 138550143057966) (lf 13221601413) (lf 13221601413)) (node (lf 417835) (lf 1153055658313941062) (lf 417835) (lf 417835)) (lf 15906676933) (lf 3440961)) (node (node (lf 29139004465157) (lf 9298023790048298139676) (lf 29139004465157) (lf 29139004465157)) (lf 12101532530700077023300) (lf 17114718443) (lf 3408255)) (node (node (lf 417827) (lf 107761535320076) (lf 417827) (lf 417827)) (lf 14430134419) (lf 140204444672215) (lf 918821190502998046)) (node (node (lf 3020251173) (lf 134151425392676) (lf 3020251173) (lf 3020251173)) (lf 14832738461) (lf 1157564758855778496) (lf 1144031966183538774))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (node (lf 8523358271) (lf 134156257230956) (lf 8523358271) (lf 8523358271)) (lf 15638257863) (lf 3490125)) (node (node (lf 47832446984211) (lf 864783492264230952) (lf 47832446984211) (lf 47832446984211)) (lf 59928551661581) (lf 860241) (lf 11677491246)) (node (node (lf 30239724199943) (lf 1153029266276384782) (lf 30239724199943) (lf 30239724199943)) (lf 1098995421161226388) (lf 66528440393833) (lf 963864889196724268)) (node (node (lf 15973343398) (lf 127554489745446) (lf 15973343398) (lf 15973343398)) (lf 17114587295) (lf 3293449) (lf 138548935098396)))) (node (node (node (node (lf 1138821) (lf 11274879016) (lf 1138821) (lf 1138821)) (node (lf 11363716797751741530132) (lf 2097208) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 106994141370981130044981282) (lf 3440927)) (node (node (lf 24740957888517) (lf 117661435084876) (lf 24740957888517) (lf 24740957888517)) (lf 46734412161093) (lf 7449960523) (lf 3228003)) (node (node (lf 1220745) (lf 82472499068936) (lf 1220745) (lf 1220745)) (lf 14966988999) (lf 136905641320661) (lf 14362632278)) (node (node (lf 3825541159) (lf 90170020102166) (lf 3825541159) (lf 3825541159)) (lf 778333) (lf 2072701) (lf 954870335600754742))) (node (node (node (lf 4630585349) (lf 136350985551916) (lf 4630585349) (lf 4630585349)) (node (lf 31339772813353) (lf 1153051260133146692) (lf 31339772813353) (lf 31339772813353)) (lf 7852597349) (lf 3424567)) (node (node (lf 1215997190170861578) (lf 138555109113976) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 14430036103) (lf 139104127590573) (lf 3449251)) (node (node (lf 1302685) (lf 130851011411976) (lf 1302685) (lf 1302685)) (lf 1712209) (lf 9298276040562678857908) (lf 878296495806578716)) (node (node (lf 128104447402121) (lf 891802890870915108) (lf 128104447402121) (lf 128104447402121)) (lf 8389369941) (lf 141304359002361) (lf 1135019264605519939))) (node (node (node (lf 1105927) (lf 12080185396) (lf 1105927) (lf 1105927)) (node (lf 1581213) (lf 130855843250256) (lf 1581213) (lf 1581213)) (lf 15369543845) (lf 3178821)) (node (node (lf 10182981059645083369476) (lf 9372062967922403770396) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1679563) (lf 140203773452463) (lf 116561319460899)) (node (node (lf 88255274414894044227608610) (lf 129751768203276) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 64327135158341) (lf 140204310421719) (lf 1116979577060089886)) (node (node (lf 59926403915789) (lf 1153049058962374692) (lf 59926403915789) (lf 59926403915789)) (lf 6510338079) (lf 3195139) (lf 92369446043676))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (node (lf 4228243487) (lf 17181818990) (lf 4228243487) (lf 4228243487)) (lf 16577781959) (lf 3359063)) (node (node (lf 10256777044238822162438) (lf 7527091336166825705524) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 114912724082885) (lf 16443662547) (lf 12215148598)) (node (node (lf 88859811084653856798556166) (lf 17181032462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 65426781003847) (lf 1693419988264583272) (lf 1135001675037114412)) (node (node (lf 4362461229) (lf 17181229094) (lf 4362461229) (lf 4362461229)) (lf 193520556818524) (lf 3162383) (lf 95668115193886)))) (node (node (node (node (lf 1138823) (lf 136350717116456) (lf 1138823) (lf 1138823)) (node (lf 34638441930791) (lf 140753863868472) (lf 34638441930791) (lf 34638441930791)) (lf 1876163) (lf 3227941)) (node (node (lf 9887797121271134789636) (lf 139651667968076) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 117111747289221) (lf 130857723322570) (lf 3285391)) (node (node (lf 221195) (lf 747672308692598792) (lf 221195) (lf 221195)) (lf 16040730767) (lf 139104933028069) (lf 15033720928)) (node (node (lf 57728185999399) (lf 107762206408726) (lf 57728185999399) (lf 57728185999399)) (lf 1827037) (lf 141304224719085) (lf 105557948653632))) (node (node (node (lf 2483200005) (lf 100067235512366) (lf 2483200005) (lf 2483200005)) (node (lf 66524816023605) (lf 127556637229126) (lf 66524816023605) (lf 66524816023605)) (lf 7852564549) (lf 3309881)) (node (node (lf 10671480967) (lf 6715425576528734748700) (lf 10671480967) (lf 10671480967)) (lf 40136939708425) (lf 1135037413930598572) (lf 3375485)) (node (node (lf 1581213) (lf 1153051256106614792) (lf 1581213) (lf 1581213)) (lf 15101206733) (lf 66528440148023) (lf 918841536836894748)) (node (node (lf 1044928033423917192) (lf 107763145932836) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8389369885) (lf 141304358969537) (lf 1008922877850550356))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (node (lf 2072757) (lf 8781695128555888640080) (lf 2072757) (lf 2072757)) (lf 7047274535) (lf 3260743)) (node (node (lf 14295474325) (lf 864777994706092062) (lf 14295474325) (lf 14295474325)) (lf 1663115) (lf 7449976937) (lf 10940039198)) (node (node (lf 99517413531813) (lf 1153055654421626892) (lf 99517413531813) (lf 99517413531813)) (lf 12544308438262509879316) (lf 140204310323383) (lf 810740296400142376)) (node (node (lf 1433647) (lf 11140530214) (lf 1433647) (lf 1433647)) (lf 15101321431) (lf 3293443) (lf 100066027552796))) (node (node (node (lf 11342520455) (lf 117660629778496) (lf 11342520455) (lf 11342520455)) (node (lf 175926223028280) (lf 8781713156148537688168) (lf 175926223028280) (lf 175926223028280)) (lf 8121032777) (lf 3391835)) (node (node (lf 10671546503) (lf 954868679756546112) (lf 10671546503) (lf 10671546503)) (lf 114912724033677) (lf 68727329415221) (lf 12885450816)) (node (node (lf 96218610196615) (lf 90169885884436) (lf 96218610196615) (lf 96218610196615)) (lf 12618104422856248672326) (lf 1693419988130267192) (lf 963865983540813870)) (node (node (lf 368681) (lf 1153055656166457382) (lf 368681) (lf 368681)) (lf 141302345490641) (lf 3195157) (lf 10603790366))))) (node (node (node (node (node (lf 548869) (lf 136350046027806) (lf 548869) (lf 548869)) (node (lf 64325255864371) (lf 140750776483896) (lf 64325255864371) (lf 64325255864371)) (lf 17248821469) (lf 3375389)) (node (node (lf 2885804043) (lf 13690830920) (lf 2885804043) (lf 2885804043)) (node (lf 614467) (lf 1153055660998295662) (lf 614467) (lf 614467)) (lf 136355080093924) (lf 3440993)) (node (node (lf 14429905047) (lf 9127813128) (lf 14429905047) (lf 14429905047)) (lf 8707854109071898132676) (lf 68727329169461) (lf 13691543628)) (node (node (lf 8486285992611741450374) (lf 114359142055956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 135804653068487) (lf 1153058410315284712) (lf 954862082686738484))) (node (node (node (lf 1335435) (lf 100067101294636) (lf 1335435) (lf 1335435)) (node (lf 93694038668630720082395158) (lf 8707800059272789360708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1892515) (lf 3227943)) (node (node (lf 918828892453707914) (lf 123159664394326) (lf 918828892453707914) (lf 918828892453707914)) (lf 1026937276495052932) (lf 8389500973) (lf 3277173)) (node (node (lf 10537312397) (lf 140746615619592) (lf 10537312397) (lf 10537312397)) (lf 16040648847) (lf 139104664461525) (lf 16912449571)) (node (node (lf 57728185999397) (lf 17181098006) (lf 57728185999397) (lf 57728185999397)) (lf 1728715) (lf 14093884496544365527102) (lf 1008911876090257472))) (node (node (node (lf 13221568645) (lf 117659421818926) (lf 13221568645) (lf 13221568645)) (node (lf 11511308769138242388008) (lf 17181491270) (lf 11511308769138242388008) (lf 11511308769138242388008)) (lf 15638241477) (lf 3350935)) (node (node (lf 115458788458643) (lf 9371765730346996776988) (lf 115458788458643) (lf 115458788458643)) (lf 44535120437257) (lf 1957999) (lf 3539325)) (node (node (lf 303139) (lf 8707601870102859120652) (lf 303139) (lf 303139)) (lf 16309199059) (lf 140204444672243) (lf 878300893987373086)) (node (node (lf 7181033515) (lf 127554355527716) (lf 7181033515) (lf 7181033515)) (lf 16980353237) (lf 1157564759124410560) (lf 1008923977362178134))) (node (node (node (lf 4764917767) (lf 12214403126) (lf 4764917767) (lf 4764917767)) (node (lf 4362592311) (lf 134155988795496) (lf 4362592311) (lf 4362592311)) (lf 6912794663) (lf 3293515)) (node (node (lf 7822230220957683957892) (lf 7527082322370501181480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 59928820162629) (lf 7315726417) (lf 11543273516)) (node (node (lf 8412526037914533249156) (lf 1153012773601722382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1098999269653364932) (lf 9372063017957162926262) (lf 918828892922937388)) (node (node (lf 61026049777679) (lf 108862791794726) (lf 61026049777679) (lf 61026049777679)) (lf 14967038111) (lf 3178761) (lf 117658213859356)))) (node (node (node (node (lf 548883) (lf 98967321215016) (lf 548883) (lf 548883)) (node (lf 64325255864341) (lf 15972810808) (lf 64325255864341) (lf 64325255864341)) (lf 942181) (lf 3522845)) (node (node (lf 111060205011083) (lf 16912449608) (lf 111060205011083) (lf 111060205011083)) (lf 1663171) (lf 136355080077480) (lf 3539297)) (node (node (lf 1237141) (lf 1152998479547695112) (lf 1237141) (lf 1237141)) (lf 8707854107422429315212) (lf 112434528969722038816768052) (lf 14227767363)) (node (node (lf 2751782949) (lf 738672806019235862) (lf 2751782949) (lf 2751782949)) (lf 1108007568553951382) (lf 140754200461544) (lf 918834384642531382))) (node (node (node (lf 1089541) (lf 116559775957036) (lf 1089541) (lf 1089541)) (node (lf 16510279830) (lf 134153572876356) (lf 16510279830) (lf 16510279830)) (lf 1990819) (lf 3162411)) (node (node (lf 25840603750411) (lf 136354475212896) (lf 25840603750411) (lf 25840603750411)) (lf 12027736542807803314182) (lf 139104127639725) (lf 3277175)) (node (node (lf 10551960982613777399830) (lf 114358336749576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1071978771065159822) (lf 9298276040563618513076) (lf 17046683683)) (node (node (lf 7046766601) (lf 91270471270436) (lf 7046766601) (lf 7046766601)) (lf 6510321741) (lf 140754603131102) (lf 963882476215304259))) (node (node (node (lf 13221666949) (lf 139649654702126) (lf 13221666949) (lf 13221666949)) (node (lf 11585104751532353863706) (lf 1153056757825585222) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 15906676901) (lf 3506497)) (node (node (lf 46731190509573) (lf 9371810766343270563868) (lf 46731190509573) (lf 46731190509573)) (lf 12101532530700077023240) (lf 140203773485231) (lf 3441023)) (node (node (lf 1351843) (lf 1153030365653811212) (lf 1351843) (lf 1351843)) (lf 16309182611) (lf 140204444672183) (lf 954849988058832926)) (node (node (lf 3020201997) (lf 135250937036836) (lf 3020201997) (lf 3020201997)) (lf 16980353181) (lf 1157563659344150720) (lf 1135030264486920288))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (node (lf 4228309039) (lf 135255768875116) (lf 4228309039) (lf 4228309039)) (lf 15638257831) (lf 3391829)) (node (node (lf 30238650327047) (lf 918826688061177896) (lf 30238650327047) (lf 30238650327047)) (lf 100344827939109294114947140) (lf 1657385143260479568) (lf 12080930868)) (node (node (lf 56628540203047) (lf 1153030365788028942) (lf 56628540203047) (lf 56628540203047)) (lf 9003002017000365523092) (lf 66528440393785) (lf 963864884029186092)) (node (node (lf 15973343374) (lf 129753513033766) (lf 15973343374) (lf 15973343374)) (lf 1843297) (lf 3178765) (lf 139648446742556)))) (node (node (node (node (lf 1204357) (lf 112161460944936) (lf 1204357) (lf 1204357)) (node (lf 134152566636692) (lf 140753058463800) (lf 134152566636692) (lf 134152566636692)) (lf 1892581) (lf 3490079)) (node (node (lf 42333143932933) (lf 123158993305676) (lf 42333143932933) (lf 42333143932933)) (lf 97926681079912863791333380) (lf 16040960235) (lf 3309923)) (node (node (lf 10067542152) (lf 738665109437841416) (lf 10067542152) (lf 10067542152)) (lf 16040730823) (lf 136905641320629) (lf 14362001475)) (node (node (lf 2751782921) (lf 8560027923010472411158) (lf 2751782921) (lf 2751782921)) (lf 761931) (lf 14020088513050675347548) (lf 963870381587324982))) (node (node (node (lf 1409392645) (lf 138550008840236) (lf 1409392645) (lf 1409392645)) (node (lf 66524279136309) (lf 1153052359644790852) (lf 66524279136309) (lf 66524279136309)) (lf 7047258181) (lf 3178809)) (node (node (lf 1215997190170861574) (lf 139654889193596) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1035945575395639430) (lf 130307497500845) (lf 3539321)) (node (node (lf 12953313437) (lf 134149546344456) (lf 12953313437) (lf 12953313437)) (lf 5436448841) (lf 2023543) (lf 878300893853155356)) (node (node (lf 128104447385737) (lf 11006312484) (lf 128104447385737) (lf 128104447385737)) (lf 6241820701) (lf 141304359002337) (lf 1135019269370642508))) (node (node (node (lf 1006706695) (lf 112162266251316) (lf 1006706695) (lf 1006706695)) (node (lf 2072769) (lf 134154378182736) (lf 2072769) (lf 2072769)) (lf 1892455) (lf 3293509)) (node (node (lf 12147925139) (lf 9372080982320913285148) (lf 12147925139) (lf 12147925139)) (lf 15772262603) (lf 16040911023) (lf 117660831105059)) (node (node (lf 88255274378863047984037892) (lf 17181016076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 64327135043605) (lf 140204310421687) (lf 1134993975838007326)) (node (node (lf 11611185293) (lf 1153051257985663012) (lf 11611185293) (lf 11611185293)) (lf 8523604055) (lf 3219847) (lf 94568469331996))) (node (node (node (lf 13355901063) (lf 12885491776) (lf 13355901063) (lf 13355901063)) (node (lf 8523341871) (lf 135256305746036) (lf 8523341871) (lf 8523341871)) (lf 16577781927) (lf 3424599)) (node (node (lf 10671546515) (lf 864790089333997620) (lf 10671546515) (lf 10671546515)) (lf 130305886871749) (lf 16577880275) (lf 12214362166)) (node (node (lf 88859811120682653817520134) (lf 1153051256509267982) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 65426781003799) (lf 13872496543863466164280) (lf 819750794189783086)) (node (node (lf 385069) (lf 1153049059096592422) (lf 385069) (lf 385069)) (lf 1585320401457348688) (lf 3211535) (lf 98966650126366)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (node (lf 31339772698647) (lf 108864805060676) (lf 31339772698647) (lf 31339772698647)) (lf 1876131) (lf 3260709)) (node (node (lf 112711552835723) (lf 123159530176596) (lf 112711552835723) (lf 112711552835723)) (lf 125907840311429) (lf 1941613) (lf 3457393)) (node (node (lf 1286173) (lf 91268592222216) (lf 1286173) (lf 1286173)) (lf 16040681671) (lf 139104933028053) (lf 15033172035)) (node (node (lf 57727112241161) (lf 108861718052886) (lf 57727112241161) (lf 57727112241161)) (lf 1810643) (lf 17249050861) (lf 918839882200670272))) (node (node (node (lf 4630814725) (lf 105564793733166) (lf 4630814725) (lf 4630814725)) (node (lf 66524279119913) (lf 129755660517446) (lf 66524279119913) (lf 66524279119913)) (lf 7852564517) (lf 3359035)) (node (node (lf 11745222791) (lf 9297969746852769595420) (lf 11745222791) (lf 11745222791)) (lf 57729796874311) (lf 1067481769849749676) (lf 3391869)) (node (node (lf 1843357) (lf 1153052355618258952) (lf 1843357) (lf 1843357)) (lf 15034097868) (lf 69826975260759) (lf 954870333855924252)) (node (node (lf 127554691580040) (lf 1153029267752779812) (lf 127554691580040) (lf 127554691580040)) (lf 15101305045) (lf 141304358772929) (lf 1135023662652096579))) (node (node (node (lf 1543626759) (lf 136351522422836) (lf 1543626759) (lf 1543626759)) (node (lf 1417373) (lf 1153051260938453072) (lf 1417373) (lf 1417373)) (lf 7986864231) (lf 3342663)) (node (node (lf 12147925125) (lf 9371810767442782191646) (lf 12147925125) (lf 12147925125)) (lf 15772246155) (lf 7449976913) (lf 10603749406)) (node (node (lf 95119098552453) (lf 1153003977508569102) (lf 95119098552453) (lf 95119098552453)) (lf 134704470319301) (lf 140204310192311) (lf 783720897659125804)) (node (node (lf 3154468903) (lf 1044926379994841126) (lf 3154468903) (lf 3154468903)) (lf 1843423) (lf 3449251) (lf 105563585773596))) (node (node (node (lf 11342520453) (lf 123158187999296) (lf 11342520453) (lf 11342520453)) (node (lf 2105537) (lf 1153051262549065832) (lf 2105537) (lf 2105537)) (lf 8121032745) (lf 3490139)) (node (node (lf 12282224791) (lf 1008911876090298432) (lf 12282224791) (lf 12282224791)) (lf 130306960662733) (lf 68727597867093) (lf 589859)) (node (node (lf 127005338443943) (lf 8707601874500905631764) (lf 127005338443943) (lf 127005338443943)) (lf 12618104422856248672278) (lf 141303956300021) (lf 1135002771931029550)) (node (node (lf 532525) (lf 936856480001851448) (lf 532525) (lf 532525)) (lf 15101321425) (lf 3277077) (lf 112160789856286))))) (node (node (node (node (node (lf 90119) (lf 138549069316126) (lf 90119) (lf 90119)) (node (lf 64324987412501) (lf 13959299128) (lf 64324987412501) (lf 64324987412501)) (lf 17248821457) (lf 3391773)) (node (node (lf 5033287691) (lf 14227767368) (lf 5033287691) (lf 5033287691)) (node (lf 680003) (lf 1153056760509939822) (lf 680003) (lf 680003)) (lf 1117020816129425576) (lf 3473761)) (node (node (lf 118209782145171) (lf 9933119508) (lf 118209782145171) (lf 118209782145171)) (lf 8117504253868195217548) (lf 112434676557187077582389332) (lf 13690830915)) (node (node (lf 8486322021408760414342) (lf 17181081620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 135804116066455) (lf 140754200477940) (lf 963869282075697204))) (node (node (node (lf 1335443) (lf 105564659515436) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407855654) (lf 127556503011396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1990891) (lf 3260711)) (node (node (lf 7527046286980775231620) (lf 136353804124246) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1630279) (lf 7315497005) (lf 3162487)) (node (node (lf 10537312397) (lf 107761266884616) (lf 10537312397) (lf 10537312397)) (lf 1071978771065159878) (lf 139104664330421) (lf 16912769148)) (node (node (lf 57727112224777) (lf 1153052356557783062) (lf 57727112224777) (lf 57727112224777)) (lf 122060556353738) (lf 141304358953199) (lf 1135012667535679552))) (node (node (node (lf 10000375941) (lf 123156980039726) (lf 10000375941) (lf 10000375941)) (node (lf 516123) (lf 1153051260267364422) (lf 516123) (lf 516123)) (lf 15638241445) (lf 3375425)) (node (node (lf 1220629) (lf 864776895194464284) (lf 1220629) (lf 1220629)) (lf 57729259970569) (lf 8523735147) (lf 3359103)) (node (node (lf 319523) (lf 1153011673955860492) (lf 319523) (lf 319523)) (lf 14295916691) (lf 136905775538391) (lf 819741998096760862)) (node (node (lf 90068884478223274941366282) (lf 129753378816036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14832803997) (lf 9482770506747171569856) (lf 1135024762163740739))) (node (node (node (lf 4765048839) (lf 112162400469046) (lf 4765048839) (lf 4765048839)) (node (lf 4362592303) (lf 135255500439656) (lf 4362592303) (lf 4362592303)) (lf 16040927463) (lf 3375437)) (node (node (lf 1237015) (lf 9297969753449839362088) (lf 1237015) (lf 1237015)) (lf 44535388872717) (lf 893033) (lf 13087637548)) (node (node (lf 8412526040113556504708) (lf 9529917454) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 990909030104334484) (lf 9372058511608756486326) (lf 954857689941966892)) (node (node (lf 131403384938639) (lf 1153030367398641702) (lf 131403384938639) (lf 131403384938639)) (lf 2089183) (lf 3211529) (lf 123155772080156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066832859176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 16375513144) (lf 64324987297813) (lf 64324987297813)) (lf 827427) (lf 3359007)) (node (node (lf 1155085) (lf 17046683720) (lf 1155085) (lf 1155085)) (lf 1728707) (lf 7449976939) (lf 3162467)) (node (node (lf 10134659209) (lf 1152999579059339272) (lf 10134659209) (lf 10134659209)) (lf 8707854109071898083468) (lf 112434676557187076642734132) (lf 14228676692)) (node (node (lf 31338833174565) (lf 7231862349700968775702) (lf 31338833174565) (lf 31338833174565)) (lf 1108003719927611542) (lf 1024123) (lf 918841538581725238))) (node (node (node (lf 872488965) (lf 117659287601196) (lf 872488965) (lf 872488965)) (node (lf 135252212498582) (lf 135253084520516) (lf 135252212498582) (lf 135252212498582)) (lf 8929278100447367282850) (lf 3195179)) (node (node (lf 25840603750407) (lf 138553498501216) (lf 25840603750407) (lf 25840603750407)) (lf 12027736550504384708614) (lf 130307900154029) (lf 3342711)) (node (node (lf 10551960982613777399822) (lf 127552476479496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1071978771065127054) (lf 9298276040563618382004) (lf 17046683715)) (node (node (lf 92919941079177) (lf 8560036937906308562980) (lf 92919941079177) (lf 92919941079177)) (lf 8389402717) (lf 140754603065566) (lf 963882483530252364))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (node (lf 1581237) (lf 127557308317776) (lf 1581237) (lf 1581237)) (lf 16443547845) (lf 3522881)) (node (node (lf 46732801187861) (lf 9298077833243826683932) (lf 46732801187861) (lf 46732801187861)) (lf 12101532530700077006856) (lf 16040943791) (lf 3506559)) (node (node (lf 1368227) (lf 114358605185036) (lf 1368227) (lf 1368227)) (lf 8929188018558074372242) (lf 136905775440087) (lf 954870333990141982)) (node (node (lf 7315234853) (lf 17181212708) (lf 7315234853) (lf 7315234853)) (lf 6510338135) (lf 3162371) (lf 1144037461594194016))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (node (lf 4228309023) (lf 17181802604) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 3424597)) (node (node (lf 47830836371463) (lf 1134999473396187176) (lf 47830836371463) (lf 47830836371463)) (lf 100344827885064449117683724) (lf 7986913395) (lf 12080144436)) (node (node (lf 88858040197222780681601030) (lf 127552879132686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1098999269653250196) (lf 66528440295481) (lf 1008900885470511148)) (node (node (lf 130853629116558) (lf 134151559610406) (lf 130853629116558) (lf 130853629116558)) (lf 1585320401457348688) (lf 3195149) (lf 92369580261406)))) (node (node (node (node (lf 1335429) (lf 117659019165736) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 140753326932024) (lf 1499191) (lf 1499191)) (lf 1925349) (lf 3178789)) (node (node (lf 42334217805837) (lf 136353133035596) (lf 42334217805837) (lf 42334217805837)) (lf 97926681115943859833552900) (lf 15906726091) (lf 3342691)) (node (node (lf 237595) (lf 90169080578056) (lf 237595) (lf 237595)) (lf 14027382927) (lf 139104664576213) (lf 14362894422)) (node (node (lf 7046766631) (lf 9076536757075279380502) (lf 7046766631) (lf 7046766631)) (lf 778323) (lf 1711436586065756252) (lf 1135007169977540662))) (node (node (node (lf 2483134469) (lf 139649520484396) (lf 2483134469) (lf 2483134469)) (node (lf 66524816023607) (lf 1153055658179723332) (lf 66524816023607) (lf 66524816023607)) (lf 7315693637) (lf 3211577)) (node (node (lf 10671480971) (lf 6715326497336932417564) (lf 10671480971) (lf 10671480971)) (lf 44535120453701) (lf 139104127393965) (lf 3187075)) (node (node (lf 1581215) (lf 135249057988616) (lf 1581215) (lf 1581215)) (lf 6510223437) (lf 69827109511255) (lf 85766739353628)) (node (node (lf 92919873962120) (lf 1044925280483213348) (lf 92919873962120) (lf 92919873962120)) (lf 8389369933) (lf 141304359002305) (lf 963886874261880899))) (node (node (node (lf 1543577607) (lf 116560312827956) (lf 1543577607) (lf 1543577607)) (node (lf 1482925) (lf 135253889826896) (lf 1482925) (lf 1482925)) (lf 7986815079) (lf 3162439)) (node (node (lf 14295408787) (lf 6641602572536254922782) (lf 14295408787) (lf 14295408787)) (lf 13758980235) (lf 17114718383) (lf 10940022812)) (node (node (lf 88255274414891845003001860) (lf 1153051256375050252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12544308438262509879364) (lf 135805995245751) (lf 1135014319085289502)) (node (node (lf 130303739076749) (lf 1153052357497307172) (lf 130303739076749) (lf 130303739076749)) (lf 6376054815) (lf 3227907) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 112163071557696) (lf 13356032135) (lf 13356032135)) (node (lf 8523341855) (lf 17181868148) (lf 8523341855) (lf 8523341855)) (lf 15503777959) (lf 3490135)) (node (node (lf 12282159251) (lf 864791188845625398) (lf 12282159251) (lf 12282159251)) (lf 121510062301381) (lf 135256306770130) (lf 12885426211)) (node (node (lf 88859811120685952352403462) (lf 1153052356020912142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 65427317907527) (lf 1693419988264583224) (lf 95662344003630)) (node (node (lf 4362461225) (lf 1153051258119880742) (lf 4362461225) (lf 4362461225)) (lf 193520556818512) (lf 3244303) (lf 100066161770526)))) (node (node (node (node (lf 1335431) (lf 139649252048936) (lf 1335431) (lf 1335431)) (node (lf 65424767508519) (lf 1153030369411907652) (lf 65424767508519) (lf 65424767508519)) (lf 1925351) (lf 3309861)) (node (node (lf 112711552835717) (lf 136353669906516) (lf 112711552835717) (lf 112711552835717)) (lf 1026937276964839618) (lf 8389501035) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 8560036922513145774088) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 13624729743) (lf 136905641205973) (lf 15033983072)) (node (node (lf 3825541157) (lf 1153030366324899862) (lf 3825541157) (lf 3825541157)) (lf 1810635) (lf 1153060609204256988) (lf 954868679756505152))) (node (node (node (lf 9463472261) (lf 11677532206) (lf 9463472261) (lf 9463472261)) (node (lf 66524816023593) (lf 130855172161606) (lf 66524816023593) (lf 66524816023593)) (lf 6778560549) (lf 3391803)) (node (node (lf 11745353871) (lf 9371756723147742019612) (lf 11745353871) (lf 11745353871)) (lf 44535120453641) (lf 1135037413930401964) (lf 3416479)) (node (node (lf 15101075613) (lf 6051207673089068548108) (lf 15101075613) (lf 15101075613)) (lf 1728595) (lf 69826975031351) (lf 963877533110681628)) (node (node (lf 127554691563656) (lf 108862657576996) (lf 127554691563656) (lf 127554691563656)) (lf 15101305037) (lf 141304224751841) (lf 1135023667417153620))) (node (node (node (lf 2617368583) (lf 138550545711156) (lf 2617368583) (lf 2617368583)) (node (lf 2072749) (lf 1153055658985029712) (lf 2072749) (lf 2072749)) (lf 7449927719) (lf 3424585)) (node (node (lf 14295408773) (lf 9371909846634584522782) (lf 14295408773) (lf 14295408773)) (lf 1679437) (lf 909421) (lf 11275624488)) (node (node (lf 99517145063557) (lf 6125057700878335901710) (lf 99517145063557) (lf 99517145063557)) (lf 117112149942421) (lf 135805189939383) (lf 810742501865848876)) (node (node (lf 3154436111) (lf 140748628885542) (lf 3154436111) (lf 3154436111)) (lf 17114603743) (lf 3482023) (lf 10469572636))) (node (node (node (lf 92368171745412) (lf 136352327729216) (lf 92368171745412) (lf 92368171745412)) (node (lf 1597507) (lf 1153055660595642472) (lf 1597507) (lf 1597507)) (lf 108807751456828358694338600) (lf 3318163)) (node (node (lf 14429708439) (lf 1135012667535720512) (lf 14429708439) (lf 14429708439)) (lf 121510062301325) (lf 68727597867061) (lf 1335368)) (node (node (lf 100617059360903) (lf 882786895388934164) (lf 100617059360903) (lf 100617059360903)) (lf 103367511432038389123694614) (lf 136905775554793) (lf 819754092724666420)) (node (node (lf 532521) (lf 13153894456) (lf 532521) (lf 532521)) (lf 17248821471) (lf 3211543) (lf 116558836432926))))) (node (node (node (node (node (lf 548871) (lf 139648580960286) (lf 548871) (lf 548871)) (node (lf 31339638464533) (lf 15570108472) (lf 31339638464533) (lf 31339638464533)) (lf 1153045214564942032) (lf 3440925)) (node (node (lf 9597722763) (lf 14362001480) (lf 9597722763) (lf 9597722763)) (lf 1614019) (lf 128108541542568) (lf 3490145)) (node (node (lf 118209782210711) (lf 140750776918086) (lf 118209782210711) (lf 118209782210711)) (lf 8707800064226900869260) (lf 112434676557187077582389300) (lf 13691805772)) (node (node (lf 8486322024707295297670) (lf 1153055654958497812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1108007568553951430) (lf 136905708437736) (lf 1135014320561684532))) (node (node (node (lf 1597587) (lf 11543314476) (lf 1597587) (lf 1597587)) (node (lf 12282282134) (lf 129755526299716) (lf 12282282134) (lf 12282282134)) (lf 1925315) (lf 3309863)) (node (node (lf 918828892453707908) (lf 138552827412566) (lf 918828892453707908) (lf 918828892453707908)) (lf 56630687899719) (lf 68726792233005) (lf 3211639)) (node (node (lf 1302559) (lf 1153029265873731592) (lf 1302559) (lf 1302559)) (lf 999913480043151502) (lf 134705544077493) (lf 16912449603)) (node (node (lf 3825541129) (lf 747687701855387684) (lf 3825541129) (lf 3825541129)) (lf 1810525) (lf 1153061708850118878) (lf 1135014321366990912))) (node (node (node (lf 11074117765) (lf 136351119769646) (lf 11074117765) (lf 11074117765)) (node (lf 1007679) (lf 1153052359779008582) (lf 1007679) (lf 1007679)) (lf 16443613413) (lf 3408193)) (node (node (lf 29139004465171) (lf 9150449837458353291292) (lf 29139004465171) (lf 29139004465171)) (lf 57729796874249) (lf 8523735087) (lf 3383707)) (node (node (lf 352291) (lf 1153012773467504652) (lf 352291) (lf 352291)) (lf 16309215443) (lf 140204444672231) (lf 864777994370547742)) (node (node (lf 1417261) (lf 130852890460196) (lf 1417261) (lf 1417261)) (lf 16980353229) (lf 1157564759124213952) (lf 1135024766928781398))) (node (node (node (lf 9597689991) (lf 116560447045686) (lf 9597689991) (lf 9597689991)) (node (lf 4362592287) (lf 17181769832) (lf 4362592287) (lf 4362592287)) (lf 16577798375) (lf 3391821)) (node (node (lf 30238650327059) (lf 7527091329569755938856) (lf 30238650327059) (lf 30238650327059)) (lf 59928820162573) (lf 893009) (lf 11677319203)) (node (node (lf 1368103) (lf 140747018272782) (lf 1368103) (lf 1368103)) (lf 1098999269653364884) (lf 2039929) (lf 954857684640227372)) (node (node (lf 11745411214) (lf 114360350015526) (lf 11745411214) (lf 11745411214)) (lf 1826975) (lf 3260681) (lf 136349911810076)))) (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (node (lf 11363716797751741530148) (lf 16509747256) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 942183) (lf 3408159)) (node (node (lf 24740957888523) (lf 116561923440716) (lf 24740957888523) (lf 24740957888523)) (lf 1613893) (lf 7315742795) (lf 3195235)) (node (node (lf 1237129) (lf 81372987424776) (lf 1237129) (lf 1237129)) (lf 14027415751) (lf 139104933028083) (lf 14362001443)) (node (node (lf 57727112241189) (lf 7305649325995941199894) (lf 57727112241189) (lf 57727112241189)) (lf 1108007568553853078) (lf 1040507) (lf 954863182198366262))) (node (node (node (lf 2483101701) (lf 123156845821996) (lf 2483101701) (lf 2483101701)) (node (lf 35737953558581) (lf 17181474884) (lf 35737953558581) (lf 35737953558581)) (lf 1876069) (lf 3424565)) (node (node (lf 1215997189164187654) (lf 139653010145376) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 15503909063) (lf 139104127590605) (lf 3424633)) (node (node (lf 122056462221454) (lf 129751499767816) (lf 122056462221454) (lf 122056462221454)) (lf 1071978770662473870) (lf 9298262528114529304756) (lf 774708756574732316)) (node (node (lf 128104447402149) (lf 1153012775078117412) (lf 128104447402149) (lf 128104447402149)) (lf 6510321693) (lf 140204243271902) (lf 1117004865827602499))) (node (node (node (lf 7231862348606289805445) (lf 105565196386356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1581229) (lf 129756331606096) (lf 1581229) (lf 1581229)) (lf 16443547813) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 9298113862040845713436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12175328511995280900106) (lf 17114718439) (lf 3539327)) (node (node (lf 29140078370853) (lf 127552744914956) (lf 29140078370853) (lf 29140078370853)) (lf 1744981) (lf 136905775308983) (lf 963857187447791646)) (node (node (lf 7315234829) (lf 8781695104366632828964) (lf 7315234829) (lf 7315234829)) (lf 8523620447) (lf 3187075) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (node (lf 8523341879) (lf 135255903092846) (lf 8523341879) (lf 8523341879)) (lf 16040911015) (lf 3539285)) (node (node (lf 47832447049751) (lf 864785691287486508) (lf 47832447049751) (lf 47832447049751)) (lf 100344827939109294114897932) (lf 16577896691) (lf 13087703092)) (node (node (lf 88859811120685952419553314) (lf 135249460641806) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1761367) (lf 66528306077753) (lf 1116987276527599660)) (node (node (lf 130853629116558) (lf 135251071254566) (lf 130853629116558) (lf 130853629116558)) (lf 1585320401457348688) (lf 3244301) (lf 94568603549726)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (node (lf 31339772796967) (lf 140753461166136) (lf 31339772796967) (lf 31339772796967)) (lf 1990885) (lf 3195173)) (node (node (lf 9887797121270128132100) (lf 138552156323916) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 125908377247941) (lf 16040943819) (lf 3178857)) (node (node (lf 253979) (lf 8560027915313891016712) (lf 253979) (lf 253979)) (lf 16040845521) (lf 134706483601589) (lf 15033172003)) (node (node (lf 31338833174537) (lf 10066788374) (lf 31338833174537) (lf 31338833174537)) (lf 104576584825608356753915930) (lf 1711436586065690716) (lf 1135014320695902262))) (node (node (node (lf 4630618117) (lf 98967723868206) (lf 4630618117) (lf 4630618117)) (node (lf 35737953542185) (lf 114362497499206) (lf 35737953542185) (lf 35737953542185)) (lf 7315693605) (lf 3277113)) (node (node (lf 11745222795) (lf 9371657643955939688476) (lf 11745222795) (lf 11745222795)) (lf 57729259987013) (lf 1135037413930598604) (lf 3219847)) (node (node (lf 1843359) (lf 17180983304) (lf 1843359) (lf 1843359)) (lf 6510223433) (lf 69827109511223) (lf 918820090991370268)) (node (node (lf 127554691580068) (lf 140748494667812) (lf 127554691580068) (lf 127554691580068)) (lf 6241755165) (lf 141304358969569) (lf 963886881576763476))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (node (lf 1482909) (lf 17181573200) (lf 1482909) (lf 1482909)) (lf 7047274567) (lf 3211591)) (node (node (lf 12147990677) (lf 9297933719155262193694) (lf 12147990677) (lf 12147990677)) (lf 1925323) (lf 1144045712696983726) (lf 10469531676)) (node (node (lf 88255274414894044026257412) (lf 1153052355886694412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12544200348022960848916) (lf 140204310323415) (lf 1144003926154002462)) (node (node (lf 129753983254668) (lf 1153055656032239652) (lf 129753983254668) (lf 129753983254668)) (lf 8523603999) (lf 3260675) (lf 98966515908636))) (node (node (node (lf 1188972292462395396) (lf 116561118134336) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1581121) (lf 17181884534) (lf 1581121) (lf 1581121)) (lf 1908841) (lf 3359067)) (node (node (lf 14429642899) (lf 918839882200711232) (lf 14429642899) (lf 14429642899)) (lf 130306155323589) (lf 2007157) (lf 12886237248)) (node (node (lf 100617059377319) (lf 1153056754067488782) (lf 100617059377319) (lf 100617059377319)) (lf 65426780905495) (lf 1693419988264484920) (lf 954870335063883822)) (node (node (lf 532527) (lf 1153052357631524902) (lf 532527) (lf 532527)) (lf 193520556802128) (lf 3293455) (lf 105563719991326)))) (node (node (node (node (lf 1597575) (lf 95669054717996) (lf 1597575) (lf 1597575)) (node (lf 65424767508503) (lf 114362363281476) (lf 65424767508503) (lf 65424767508503)) (lf 1990887) (lf 3162407)) (node (node (lf 774704907278172292) (lf 138552693194836) (lf 774704907278172292) (lf 774704907278172292)) (lf 954875284410613892) (lf 8389501029) (lf 3178869)) (node (node (lf 1279072873654468628) (lf 9127264264) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 16040845511) (lf 136905641205941) (lf 16644333688)) (node (node (lf 2751766537) (lf 114359276273686) (lf 2751766537) (lf 2751766537)) (lf 1827027) (lf 2089087) (lf 954870336271843392))) (node (node (node (lf 10000343173) (lf 112161863598126) (lf 10000343173) (lf 10000343173)) (node (lf 11511308765289750364200) (lf 134153707094086) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 15906709733) (lf 3506491)) (node (node (lf 783713206178758790) (lf 7084369465202851627036) (lf 783713206178758790) (lf 783713206178758790)) (lf 57729259986953) (lf 9298226494919463764140) (lf 3441021)) (node (node (lf 1843393) (lf 1153003977374351372) (lf 1843393) (lf 1843393)) (lf 5839167571) (lf 113039213253971786519593014) (lf 1135014318951071772)) (node (node (lf 3154485291) (lf 8560181053094384680996) (lf 3154485291) (lf 3154485291)) (lf 16980386013) (lf 141304224751809) (lf 1144030866671910996))) (node (node (node (lf 4764852231) (lf 139650057355316) (lf 4764852231) (lf 4764852231)) (node (lf 2072733) (lf 129757942218856) (lf 2072733) (lf 2072733)) (lf 7986798663) (lf 3457353)) (node (node (lf 14295670933) (lf 774711499716657192) (lf 14295670933) (lf 14295670933)) (lf 44535388921869) (lf 909417) (lf 11543085091)) (node (node (lf 125906229469349) (lf 90169483231246) (lf 125906229469349) (lf 125906229469349)) (lf 134705007206597) (lf 9372063017957968232630) (lf 810742495423397932)) (node (node (lf 7449468967) (lf 107763280150566) (lf 7449468967) (lf 7449468967)) (lf 1827031) (lf 3514795) (lf 112160655638556))) (node (node (node (lf 1006739467) (lf 138551351017536) (lf 1006739467) (lf 1006739467)) (node (lf 565315) (lf 1153052362329145452) (lf 565315) (lf 565315)) (lf 136904835915945) (lf 3375457)) (node (node (lf 12282159239) (lf 1144019866924679232) (lf 12282159239) (lf 12282159239)) (lf 130306960629957) (lf 66528305913909) (lf 589891)) (node (node (lf 6715398561535624495238) (lf 107762072190996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 135804116164807) (lf 141303956300009) (lf 878307492533633076)) (node (node (lf 3691421747) (lf 140750642249784) (lf 3691421747) (lf 3691421747)) (lf 141302345474257) (lf 3277079) (lf 117658348077086))))))
set_option maxRecDepth 524288 in
private def p18575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ae08b812a8253045c0944175828a05d20b6c14502d905c60a2817082df05140b745a18b1e168233cc58d153d193e2c68aa68b2b16342ca42ad85020ab22cbc58d0b2d168e2c785a28c17193c305463f8d1218fa33bc6890d0d19a634486688c5b19f431645d98cfa1762300c67d0c0117de33e85f68cbf1a7432f465d8d621972317c6b10c5d18f635e863c8baf1af42eb46678d7a199a1cbc6c7072d198e34c86aa859f1aa416741c58d6e07122f6c6b70bd9173635a85cc88231a4c20846618d2210421cbc677072d18fe33d83968c7b19e41cb42cf8cc20b3a316c663059d092e31f824a8baf18f412541c58c5a0712006c5d7001917562ea800c8b9b173400645d98bb20032212c42509712c9e0328b26956b0a2455a4b1782962c5a0a9c43702a52c0e0328b0296330f7458c45d3850e174a570c28715c12b7e2358ade830705340c14181829a06020b2c14b02c9058e0a5816282c3052c0b0417f829a05fa14fc287053d0d36146834c85430a1c150429d850e0a7259ec3e516790ace23882b2957701d455d4acf850e2b3a4aec05f00ca25725acc2f9054103ce079802896af01a403e4643892612da180c449060118a63218628968306645a04a8785a20c2234bc493150d11f60cc856d160a1a5c23e4b558ba2195a58ac2d1064919ae35e866a86c30d8458a4b53828a078c0b84173828a05ca5a0c14508b22d02592c0b700512c7e0a28b1e86af0d5c592866a95f312541d245f195f217c259ec4d50b5d0e0e1c18b3c8d2b18a420886430d29187e30f86b50bc601da190c32107490ace144807305652d461e083668547012c15182a106c22d32599c19700ae11842b58b3295cb0f3c5724b4f841615ac5a44b4d85a20e925a5c443065b06c4243432986520e841964b49832e08745778b04968f1ad42f845ff84420ddc2ff8b268c771b1c31d824a965f10fc5974b4584362c9a296c14d0a592cce58284ed0a822ccc314436d8a9e08b21b4c36907360db25a1c3a307420e1a206c40d08122d0610d817286030a1c1804b3f85a20caa582c14516090c06024830105412cf61bf83a496770f7c1d24b3988d6121259bc54308592cd61f285ae9667190c356468f8d6e1a3c2084185829a0612352c6b50d49029601080a49663051402b8b0588c22c12597c49309750e1635784b685670e141594b2d8c0a183a595c28905652ca609280e2964f05142318172964b1af434083ee964708541b785608cab13b42a046518caa1942590c42509ad2c7e0ef81708d5f1094294438f85121aba1c6c38d073e0e3a58ec04b02252c6e1a0838a952b0a1c54a4123808a048c58445e98cfa17a255ac47100d60aca2fac6a90be917fe07886250a631a642ff452d80ea2ad2260c2d1064d12f629884170a591056260841509792c662d985ac962f11440b24b1586ba0e92589c087013d2c46277844d0a5515be2b78a4c961f104c20a84d694a3294452684d9149d2c362248aac8cab1ad432a82aa82a7050c01a81d102a515be529856f1409158e04380be8abf157c20f8562830f0534239818696171b3c320c24b0c9e1902318c6b10c612c2604380a0960f0d0c27a46a18d6e1a82582c21d02e52c0e23182ab85020aaa539ca730ade283a351c6990d452c062b58a0695ff19342f14afd87b60c9a57dcafb10ba13ec42a4afb89fa13fc44f46178c2e1adc2f246978c9a1a5a57cc6b50bc52bde1aa8af58d7e19b6358866c8d5f010c15141578286194c0ab45db8bb61aba579c6b50ca92bc60a181528b2716342c9429384fe10cc160829289e313c41d24aef847e187c35a863295db03f41f1812e814f0fa42d640a3814600440534aeb87c2156c2d546738a8616e42d545158a46145421644a7894e165a1c9c6870d12192a177c3dd0ce50bb6176839305dd2ba61d483ec8ce716ec2d6437b86f619cc30845d380960a7a2e8c00d0ba61742573c5430b560e7c27a4ae587e6168c571c6c50cfd2b86221829c95bf11140d7848686bf0d6c1af83a495bb0fac0a04adb87820c2256cc28908d20aca56bcacd0c6918de34c863695ab0a1c1514ad387820e922fcc6b70bf12b461268140959f114402682a0959b1adc30b4ac7877a0b4419c83048c1b2b1c3064acb898607aa564c14d030d2b1e363867e958b035406e8028958710942954ac1817a07aa55fc8db07e52af61f284d50b592aee0a68475030d2ae61a0836a8bdf1aa42f745fb8d3217ea55bc4ef0a512ad623a8184956719fc338c6c70ce12ac6302868091b71aec34046758d1219d2339c5db0ce522de55888db027222da558c1351561194e329867d0c39181e31786b10c0d2ac609888ca955f07dc41e4aad892612e2245c46709051226244841309151a6e2ef86c08bbb177434d4aab8d8a1ae254bc58d152d2aa62c683b9154f13f42ca4aa5953209e2315c6470c0b1af430245cf8b9e18ac0e24aa385160a341d24aa1818a13dc1b34a9f8772128c2cb4a9d822a0ee408f4a9b83f6209a54cc6bb0c8d2a5e1dc8594952b11341514a938c2a193635a861e8bc31784326468d8b9e1a342084a9186820d9a35dc6bd0d752a3e3228a8d8d8e1832545c6cd0c271a2430946c58d8e1b12304c6c50d8e19122efc5df0c112a26418809511290fde08a83af023d0fd608b83d104ce04aa1c8c3f707220fd2543c2d70649) (ReplayFast.packedGroup 6 0xce41844b298242182c361859685e70bcc19542ff899210b2179c56300de0c92092c547166d029617982ff074901160228125014a2ca21c7cb3307be110c1c7847d07820d045a64bdb88860a8403a8ad515b22afe1e082d113210e16223838483ab00ec21e8af082c32afc2cb4047808e112c0ea81608d2310ec106869095ff064c0ee821b16962bfc0b64bd9807a01f25ebc3d702592f561dc8596951f2a3c13c418380ea060a355c6ab01a12f4e23182ac978b11240218bc497a3040c5e7c54f04552db61eb8b6c979b2f340fb81f310492f365e6881e95872b0c25c4bcd83f620ea5e5c31903cd2f262f28076978f11245e2c2f705412f0e02a8076978301fc04b4b41968218725dfc05900ed2ebe1e88bae977b025c00280769777099c13c4bb9812a04825dbc17703752ed6224844706c52ece1d68aa50b2d125e24b83a497630e8c1d0838a975f04b4306c60d07e12eb6168830a974b16345d24bab889e05920bcc17903692ea62a483e10b552e9e0bb822c974b2e042cb4ba38ab62e6a2bac2390ae92e861ee85b70b590606239818081870d240614b9f87360e2a5cec4c717312e6e081822a973309d41eb85a2972f0b640454b21883e2c825cac3b50b2d2e4e279834c959702a456544a782ee07a2124c2b30651083e1da84a6839309240e4820e972305f411345d98bb210425bac3d316e92e3e13485a0971b124c22384b697171b0c5b24b898a0616525c3c6bd04592e1626385a29707112456a4b818c7e1b025bfc36716fb0e8c18446698cd20baa112c16704492dee22682a096f31b142d14b77868a030a337c60b0cdd1ace2f086b296eb14d42d04b7386820e222bac4ff0ae92dc6157842c96df0ac4080838c96db09d42d08b6b951604b25b4c34106c52d9e1d884fb0b292d9627d8a9696c714f42d04b6183fe18ea33ac6750d9919a633486c096bf1afc2ed857896bb0d9c1b18b5b80962a9a5acc0e50a6608aa5abc17703cd26a60ce89a896ab110c24349bf938608244df4b4b80a601da151c4430545178e2f1864d0cf92506231817080db01b44a0495d87ba16aa35ec06d0d791146228895c968b067c21d820d00ee185c0aa4b29808a2ca25a0c5e900ed25760268ad48d2325740aa419b83c6066a190c44300921a420b1c1af02c50c7618e8320963f117458f49c38412270a56bc4410b02120a4e1c43b02a90b4e1698498937f2b5c11f495d92ba03420c1c475030526c62e689ad8bd6025a4d4c03503962bc20b9c061043605ca4d3c445132b11a4243499381be2a4207bc0f7018526461a08b3a931f01942318b1e931b2b5c121498b88ca120a0b1c44502c609540b0498987be0e1a4bcc06b00f925762fd861a861b010c03e419b88b2066c0b84307860e0e74186494183ca11bc56446bd83ca1af22eac5d5132124f633f83f08df70fc431e868081670e7c1d1832a816302cc00280b08d8f107425b46b585a20c0a34ec3bf0b3905d631381748cb701845a0465182360502311c3970c0517fe1dd83648be717cc05745f587ce04ba26bc1dd02e10aae15580ae88fb010c196c44305410a4e2fa847d065a0a4c01e810f09ae17fc5a2865a8bff26c44c789a90436089c43145f58df627022eac377139511f603586a915b20a4c01e81b700f9115e19582d101130224050432d93820cb4149803d1382044422b89ad08862b5423e82a089af06c45ab447d878227044d6810f13220ca454f846506ce2d2c5a2862312f2272c2ff89bc88af0a4c01e89c100d62b644df807c88a71b1c4da8195134d0aae2fa85d48527257c1498b3313820aac196869d086626e44a082e5110510ce16883048527270408782ab065a10cc229805b137a26e44e18941006e0a4c22b865088a724f44c9898f131a115c02f80370ca20a4a219c9c105560cb4087806b156a1aa4219805b1372270c4e589ab08a626ca219c993131626344ca89890866017423e4453886611f2196c6b700d62b644dc82c113850aae4af80430556110c1508ad516660ca4232832d09ad0aae088895d08a6043c4e082ab0d691bee27489c28557017c14086fb1322270c4a0897908ae01fc060803316aa0aaa5a7c449150d257603589cf12ba2702599c06b15b1114e599806b00f2114c2218329169311942434b3388a62ccc2358b4a968b26cc0c889aa9667114c56c804308860a8426b8ad496070fa4097462388ca110c2be84828bff26ac06085fe89af0f0419482d10982119418483e50926079c26b44539382114c03589ac88a727044d68b2b0d52114c4d586230d8e06544da42d585aa022a580c43f090d188e4af89ab00ba07740b886230bea02bc03f8940939f11b4595495d89d213844e7429385ca0a4a277c58b09de162232dc95d12be196c4d54aa788920a8254fc39f07460c9a4dfc1b70d5226b232dcb0308c6077432d49ad937a0aec4e1465b8cb618a40b846c7835206444d646bd88de060a35bc9bd056a26e234ec3990d391ad627489be8d630f6c26046ab8bf60032354c47516551a761ce83268d330ebc1f842a3850e0a8a23ec45908f91a4e02b8b488bff01942ff4691850e2d62344c21d16651a1e02b8b4e881b0184206467d80ca2d1233dc5691601129e2c684a6823f045408f412d822e04b20a8c14302a105560a1815482430454090411d822a047214ac27f0529)) (q (ReplayFast.packedGroup 6 0x64e1e78ae28323064c0c88195035224620c8c193123a0644490415d82ba1fba661c14b198505763e78bb90ff5013e0ae804e998b0a8400a842c919b0eb41d783ab11992c1e28b8b06907b004400780be83eb204443981f510792e2e0628b8a8cd719ac1aa48cf875a0ebc1d488ce998705340da4cc18c0a2ee265fca37149a0afc4954cbd88920a72306c3d10c1a04aa65dc21b137d107e595841f069932e65fe8860996f2a945b34a0b93b2077c5054cb587460cba659c67707210de61e683789963006c00780e2995f0cac1d2834318a132161e18c849933181435d8b3717aa023464c417d82fa2af46578844842313fc1084caf849e07cc4174bfb970a2aac5ca417d82fa22bc42c886b17f6094c4564bfb826a200461f88a307be2004128824f0fca20bc601867911361ae41a08bfa82fb094c128824f02f92ab6555859682fb22bc45687e5105e19e435c8b59026a200207fc0ff02fa08b2225c43f15590c0e026816508960c0a194c33b065113ce55184f3074932b624181b699570f0c1b14ca981ea2fc2653c2af071932965a784b899470f7c5fd4695828a1a540b74ca18a8a0d1c1c341bd8826112c0de4c9f86322a1a106c20d153908461088c72993b152458d4c9b8cc614fa64cc49b03ad2d861358b608b5f0f942168553099e16ba64bc55b163532561178c6e98cb09a46324c938d9e168a565ca8d0d8a2b2a18ec3c306820c741c44c0398e61a6c58b46cf8d921b3c3038c02842303341084c91807a0282647c269191b08e413c4c8b8c8a1b145ba42258a6e0892644c1250a330f1c28c4c878a361612137c0fb16050896137823303fe2f8c5b686cb015218c411281e68a3312bc28c859c990b146c2ce4c378b6230da641c1771906184c3668b9903d3130c0f44c8397ae32060548b56825304a40728bf098ff16e455e4ac3888e2b0a5c3c54b170d31f605484d503d531ee22281d689b7136c2cb4c7989360c1a288c51d0a22301a63bca9d136e08361068a9698eb14742c54c738766033408f4c718c8e31be1318278959709d45654bfd84da2ff2625c605023d181e30286bb153a082c54b42118c0e0842286c3b918962cda0cfc1a1033e24821d0c3a106091426146828706c505ae0b58644881714342058508980f132c6034c6d892a0cba635c3d704ea04aa5ebc27517ad0c2e1e0830b07460daa634c3e9017a04bc26a8b3d18cf0acc622418187be0602632cc1f0b45318e0a681e898c32c940f54b6b973209d41eb8b6a98a31334269842c88df1b14628826d151a2f5c05481ea80e302f4097818500e2079a0c2c1eb03ce11bc0c246758cea0de2612c34907492dc6195832905ae2dc25acc3d704ea2a343628b588bb30ed425085928497184c12541bd836e06f40348ac882d71b145f140db81b630920b4c16b02d21762589c0491625317e2b1800f1625317654c8a9698b70f041814c598ab608aa625c60b1895310e2328c4298af18ac13c4c558a720cfc1bdc3d506f52e4607f8b9098a70f942d685ab0992154a0c9c1a70356064c4ed4c5189862e62627c53516d9307613a83d7183a2e625f0c3d517c130e613a8c38989b0c8c1c64b2987722ca2625c6c30b25312608781b4988f02d42fa4c4585a20cba621c4670b5d31061ef832498170f7c6054b8b953a182c5c5454780ce01f400880be85ff0f942a382ff0b5930fe1ea827516c603bc60e4c3983ce07a405484c318722f5a61ec069030930ee0de81b700d2061a61cca8b173130de2a58bde986b0f4c5c24c33876a0b9c2cb4181953e0e220bfc181157605fc038838c96ff0f045bf4c31821604ba617c521185b037c1094c2b8a3e057c1094c0b98160e22614c4790af1309e024809e984b05741094c238a662cf2610c17717b9307e60186ce983b2a2c0954b5997c62d640954c1b87360e8c1854c1584d23052565cb9915962f5a60cc0fd025d305e6078140958313545604c158d721b0c5f6cbed180503ce07c80f29827019c03e40b5817202d256dc08d15b530166028be6964b02ec5924c118772047c34d8a96981f03ec09740b5816a00a2606c3e50b55156616b84988aa715642a94c0b87460c922b0c41708261582279c4f30859169e1f285a698130fa42d74c0789a210b22a9c553085930162a58b3c9807178413c4c01952e031427b836897ff0f540964bfd81de2fce1ea812a972b12845ca4bef81be0da25a2c03916892b962c78ae495ff015c57f4b8584e62e125a7c2d1169d066e02b819a89af017426b45cf828e173a0e2c14703890b3e14182ce8c5b0a0c3164be387ae2fca5b1c26f16c52e261ed8bee96ab0f6c5f1454787ca151a184c3bd061125060328940962f0ec45c44a7388d22d52506ca730ad215b4506412f87ce04ba354c0750d5101360268b1697f709d454686c507ae2fcc095853301ca0e2a0bdc4d102f607a25fcc3ab066a0fca5dcc3b717712fde202833a97eb07845cc4bf384ea16825f8c177044d2d8e1e98b6297df0b4419c832a97db0f5c54686c50256087c2d0412f817a04ba5f5c47106fe2caa5f4c3cf07e12d3e5a7830497cf172c55e4be5879a1a625f1c3bd0672101a1bdc37b02552e1e1f485af01f62e1c58146ab80fe00cc3554be1815204b2571c3f115c616825efc3e90b552f7607d8226966f0ee40904547899e151c2d3430985a2) (q (ReplayFast.packedGroup 6 0x249c50e8adf062a26ec4b4806d805e2d2c30b89c28057159c2bf857d03ea23fc004802b02ce28bc53a8a5700da23b449b8a4305660c5447a897080db06240d989cd0076270c30a864d00da0acc521846300ca135c58f80d080db32ec4d1402b83120cc447988eb036606c415989f1145e29d44e689a30076086c03089c30c2a193458f816d14e207741918970801323fc2be857f001200ac53a89f103622b7c47e8937139a0acc4d18bdb00aa012c5a28984805715fc004802b11fa23fc0d9818903ea15f453a8a43139a082421d806d0c2a193433e810f134501b60a889a9039a254c1808a6c805715fc2be800914ea00ac15989a311fe06240fa856714ae2734228834f00da082c4c2835d05460c7c2708a7080db086c11f863300da1934206402b83ea15fc15989a3043623fc0c486530ace082421d802b15aa0d3c11f806d8c6a18cc350864d118900ae01589be806b012c00ec04302250026004801d00120e3c1598b1c803b0c44329857d08ce2b541508bc705ea0bc41b08a9115b2007418984f280130c8447f818903ea194c2be857f0ace01b408c81b3178a00244ac894b128a25544a38209087607340a886150c9a19f4087893e8013194c08c804315aa0c845e288ff0366075c2b3857f0afa07d4036800913f226bc10481cb185e2082004c11911fe06cc2bf8009006a2732004c6530232010c56a847d05ba23fc2b3857f0afa07d4036818903b629d41a785670412270c30d86370d4617ec30c85ef0c2a1934004810f11ed0026032800883b723fc0d9857f139904662b3857f0afa194c0fa88ff00da0c840c4890b13e2015c4a9802d0c3e242c2bf832112a6159c2be865303ea23fc0c4806d023200b44f8805714ea11444e681659682270a08cc90b0afe0c844a9802d0ace15f432981f511fe062403689f112820b7402b8a75069e0a6403b85e50bce17b42fc8acd0d4218dc4e189cd163e00241008165038e2f04068c97101330c645384009801205c4204840f0a15002611f8219042e076c20582430b1a07c404b8099023200241dc863b01a2180c08f494194ea0a84567802b139a270c30e85e90056015c03b490b8afe24da0a9caef164d01b6190818903622b7c4e68a751282012c1508bc705ba01b401789c30c3218742f785e9177e00bc4a581cb177901b6485893902a6072c01a8619137e17bc10a8bc1121a01b426e893a928324dc521898500b22d1247fc65308ce121a47ec93714860af452b48eb91d6290a47cc2070412261a47bca4913ca32ec4ce48f5806227c457f89a291e724dc51782c314ad23be01789be91db24dc15c8a2e91d728bc15a8a5689e70f045a8839f05a613ca474c209039a054246fc4dd13a92316285840f02e5194e21f857f0ca623142738a6c918b29b452b831309ba29c2329c6530afe290a329c5670afe119c2be8445088612043298045145e231430a864d0c3618dc53a8a11139a082401d89bf048608540fb8c3d128227c2462c57f0afa111421f84430ca628bc46288d9938a2824534803b138523164e68231839a0752022c4430afe28bc2bf89370afe01145088653090211142be80310572159c4e68a75137e085460f41f58afe28420aac2091455053e1a98984808b0554240843f088a15fc0fa823111fa23a412f8259190a097428c88c511e623e447788f7019a053c04a84a512f601144a1423183ea120421f857f03fa23b412e851911be23ac2528a6c83eb15fc2be843f088612040aa8cef03ea07f440841f58a6623cc118854b11fe07d446c8be30d92181435d8b1711f20da406c80c5153a23120fac0fb025e07d2118c8e911e623d41188a1099df33bc53684a304aa23ba677c1fb03fa095446f4c1f94860acc29689a3043627c25c7cc1f171d33b615986a9044d2dce0628368931b0ae44dc48e587b22dca471c39f080d23866698bd8852b0f041b1415782ae0a5232ac337110505560aa86538afe1114508819d139905562bf857d088a10fc22184810caa2384217856705ba28bc53a8653145e140c50889cd04ee00ec4c681548ca7273453a8a110076270c329829491c3238425082770ace2a0450a89d31462082401d898d1385238653689cd14ea2844251820911c209544714655890215f42bf84450ca90fbe08e8ab107dd195612989cd14ea2844104824d11c917564e585d50ca933ae1dd8a9098f32f9434086050d762cdc5ea808d18f12be65da8af9096d2cb654e8b2d0255339e0fb87d4991316c46428bdf09523222664c3af19ce1f6c6648ce984ba338a673c253199133963ed8ce383f61f4a670c4cf07ca0c9266fc4a905a5337613a8b749617163c0df8b0b1709336e1e683f0972f09cc0c94559816e2e5a266c4cd0ab105861d68160999f0f3c66783f099b32494160892c98af0e7419240f798ae0482069c0d301ed2b8e2218ae291bb0f3c1e883cd11b9335e1e783d1100d083e34d820e99ab0f7c1c44cb5873e32d2039c0731655334e00c800f013d33462098b2a873b0e8c1ce8366999f2de433f4ccd879e2e3a665c26915c933261d683af0fd1331e1628a1e95c7012456a4997932e289415c8a38941f265c49282b71251265e15f82c5143503de1a480f692431f4c0f887d4923b040c11346af959e0a742e9844d042512fe22386af097d24662218ad4832b265c507822113b1) (ReplayFast.packedGroup 6 0x35c12a83fe82130a1c1b48113042603941c8867f0d022a3430286bb032e04243c3877f06160fd439981310e85065e3de879f06160fd439d81310e99042658b8c730f4e1cfc1fa81310ea9015e0028289050e04245208a3f13c613b40cb821d08c2015a084c2b9145a28ac4ef845f09da065c10e805799361892013c287051200144cb842102322b5c30b86190e1a0a1c1448005132e10642108483023215fc56b82ad0552159c0c48619002e009c2e3859102120a8c01882b9148228fc2768241137a058c4f180570c3e065a151c287051200144cb86170662005c50d8a2d145613b412089b902c60dd44ef820b043a1a243c883cd06e20ea41ab4241805e270c21d82090c361a8c2834109850e0a2400289970832108424181190afe2b5c1568567031208540848a2b048223bc4dc4241850e28ac20c84210906159c00b8163045a0dd4105810b12fd042610a8287051200144cb84190842120c08c857f15ae0ab42b38189002e00c415c8a41147e26fc4de8163045a278c343810b1301009e1438289000a265c20c8421090604642bf8ad7055a159c0c48277004e085412086350c662b34326810900620ae45208a3f032e270c4f181af137904260c48289050e286c5158b2713be06bc4dc802f1385009e20c8287051200144cb84210906046413b857f055a159c0c48027003e005c09a81390e6204241a8811301c6080412186330c722bcc2f483a7143628b422f82a2874f001402a803100ed0dd6516869313bd0d460028289050e266c15c8998855b0014144828714020ae44fe42a98c321c7208cc28705120462015c03b005500162108289050e001450787a912590016002842108320a2400f8287141e24b424182ad055208541a885090012247c49a853d043a1efc48d8b3d15910d4615482ad083210841438289141e24b4241861706620014383861906ea0d4408c857f0b6224d429e87be86eb109c20c84b7125e102c2138419096e0a341438363078a0e9c1b480c5125e0dd43d987cb0e7e0ba41e683ee86eb24bc250830b0e710aa6156842708320aa43c8850906a21e3425b8797094224ba154c41908420a1c1448a0f125a120c004841908420a1c1448a0f125a120c243891f055a06242b38707126610e4002892905520a9c49a84ed06ea167c29f86a70d5a1a84314850b160a082448d81af12290dd620c8421050e0a24507892d0906121c4948005126a0dd449984ed055a159c3838439054e185c19886190792142436887b90f7e10443de83ad07da19fc3628c350eee05dc5e584a6882309f4145828d0b220f1c28283a50d3e0c5c34684c512610f2630b861906750d46143828d19550ab61438289023224cc3838353121e106421082870512283c4968483000a15fc1448929126a0ddc0858910800b1c1c4998715118a1edc14887ad000a0f9455183c707921f1c185873c800b1c1c1a882910c321f0c1d486d3083210841438289141e24b424184390c2e0cc44948901120609f43e483cf00122ba449a867f0d0a117c27683970bba0014248848f09d5001634784110cae18b400282ac918b0a1c1448a0f125a1064210848305120a341ef88c48e2b106421082870512283c4968483084e0a34284836307320f0c25b892f0e2a231600483868f532b5c08c473185120a344c447158f5a12843e3470d8a120cea383c2871249186630b83fb85160a341fd461785120a1c30b892512520ad4495461785120a1c3868289050e287c15c8a3687ff13cc398430b8e02185c18543f985160a341fc83ff0749185e144828b050e0a3446288eb07f710041fd83a48bdf2a4c4e1430b91ee1c042f782b50c2e0b0c1858289050e0a34494871d0e0e043c66a8c790e2917be47b830b0e3a0a1c1c886810c0a1aec2f787a9166e2f54046849b060e186247bc2870616287c1448287143623dc185870105760af40c4842108320a2414388eb124a28940d981b113fa1adc4ef848302a70a1c2b38581001228ac5168209043a054a47bc30b0e02108420c8289050e23dc50f8a1b0576121c51248f78842106414488f7056a0b042438a3891ef108420c8289146e0adc2438a4c8e1b0b0c15e8a1a8bf717ec54e430b86161c72107c20f17710c2e47b8331050e0cec1c886810c0a1aec54e8b37152e2f54062808d09ee126c185870c91fb051c0a485d691ef300c47b824d0ddd23de3808c0302361bbc2c8833b028223d41448287025e31a408785c7023123d612a8bcc91e70ee43348bd48f53181435d8b3705d22f5230cc6190f5114261e0850891db09a413c48c587fa100c55146198c0a1aec6008a9c8c2f0b941718b288bf71a6c5ea45ef8c0a1aec54e8353152d17b6209841d0975179e21f84670012120a279c4a3075a165a252c36516f60d9a207c1cd033a2bc2206caa517a9102e3d484a10f79065e0cb8b30881304fc2e1435d83be123434a431f88c6062c26b8a9303a906b60348041035a01f2188c44d19d50bd619a84a102c10bc625284a3112d0a8e0318377055908fe2638ae48433128c0b0421787a205820edc23518dd055e1688ad2805710f40ab40098afe23fc015800901a306c44f840098afe0024068811991da290a068c8ff0afe15f40fa8009005623b447980d103120c5449b803112e229d44f88b4b15be17944e68acd138503460c48a3513c2)))) (q (q (ReplayFast.packedGroup 6 0x54011809e83970944126841b085609ec0e584bb0a55072e36a84bb0e4a052c37084910a1a072c4eb44bb8e4a009409a87190dfa1b6419b821689231c7c39284fd0dd5089e133814d0dd608bc378836d0e220f5409580e5044d009609f80250e4a1bdc25d86eb029a052c09d86d503f607f437086dd1932330c323810f1776089c24844cf845e326463844bb826e1b62214c6050d760fba149c29302250e9e35d86050c0e31da0b8c26704d21d5a012c13b0b7a05c437584290846106c00a802508561b545aa8703074e1bf425d80e30e120334148897c897710a420d8c8504ba12ea248c22f0de105c6375813f029a052c37b822f046e1bc40b886dc86db040c1b6448f8a362a4222fc3e11939114e3ab83f50f9910f63ae84fd0ee10bc62bf84848357156c59e41a98a4a264a0d3c8ab115e14dc435419f85e220a42508832833b06740cf81a9034e245a0cfc19d136a06ac489419d833a067a050c019001e028221dca8f0255026604c8acf185d10e62208ab6886f0f3420544358aae15441734143828623b2171c3bf07b2101c642851b19d60b8c5b4442d8c0a1aec54e8aa10b29059e1d980cd02cd109e26784c905cd10864e184ed0c2a1a942a0441987ca19ca1d0c399074110462a5895c881f11945804077892611b4173405380a600b403b440b87520fc21ffca9d0d562cda1fdc3d707910fe630186b907dd0fb61dc80f707da10321f7cb3717aa0fb6046849b06110f2613a8a8d0d8a2f5c2d180a909862e221e2c3e505ae13241954005800a32221d3c00519890e4e0028cae81e700140794375800a16ba1b8c00518c10d760028c5086af00146034351800a144218fc00516e10bfe00282fe862f0014623430b800a314a182c005164902d600280b485fb00142a94125800a049217dc00515890bde002851485cf00142164029800a00a2172c043053d0b8e17b8b5a808b12242338045090d0ab620a844906090aa615482ad129a0b8c4a442ad85ce0ba450f42a9949e25441728a2684e70ebc5f4839311d908fe1e78b84834309cc11f418b88a606740d0818b13b50a8e1398b0a851b09a45bc428b839a2512144caad17310a1e19a865484fb0e4c13c424199821a020b8cc49044d059e639866f06b1055654c8bba82a709a46458c8e828718ac08f410984e6333a068c269032502fe34086bb162d02662908bee80bf04dc05f4057877e0f742d98406806f2f5c54585a2800b0014380402795562d9a00fc52f0b15005e1ec8388800b015c1438037004e108420c8483050e001400b8057006e009c0d8809913be017c0d9801f0312054c5174099850e015c01b8017000a009c02f81b3003e06c40c4842105120ad401d89e700ca026452788eb0bce2b5c52a815514a5026602b8037000a005c143802703620ad44f3805f0366007c0c482310c2a193433e810f133d017e4fe82b5140900de02f8017000a00dc0d989cd00ae0344032805f002e04240c48287145e29b411881190c2a25c43268b1f0131034602f8005002e034401b405f806e106421084830afe2b5c00b8005036206cc084805703120a1c02f8463028601940b381710c422b3412089b913fa28ac21b88e88483005c0c48005006e06c420c8421090615fc02b810903662b5c02f8463028601940b88621159a0a1c0b3827d086a08c44af89b31392272c276821d06320d744e34171963e05c41208b0514160c644b2424194de0c644b74167944e27145358a0914d200ec0aac5ef1609050e02b80170212001401b81b30362108456b8419090615fc02f846303120a1c26b8621159a050c46c8a268287015c00b8109000a00dc0d981b108422b5c20c84830afe017c231818909ae18845668287028610dc0e68151023205544fe414380ae005c0848005006e06cc0d8842115ae1064241857f00be118c0c484d70c4a198c2b389b31392272c10e810f0ba904660e6831e80bf159c13e828713be27644d589eb13da27bc0a1843d0076103c10484ed08be185430d868d0d4612742834037806e015c0848287056e139451340378212297c08c896d00be253c0e7803680bf042452f84dd14c2299c18b83f915460bf419d403780ae017c52f8287144a00144a7803705d201fc5e086e50bd6075c5a381ad015e07744f441198232059c18c8a6082cf046408484dd14bd046602b82b7050e046418c8a28823304241438057056e136451341098516090417d828d074a0f6c1f3810904be094c0a04109884e106425c825b049e050202bc005002e0a2408489e3036228e41438057143504260848017051228044de8167031206dc08c8a4284830fec19d411988321084241856705120a1c50d803b15ae15fc51f8a41043a26fa084c00505120a1c50d8017036628e402bc2c1146e0fec19d84df09ca28f451d831705f62a8a00fc289050e1adc4e04017802e007c03e8004804f009c50f82b71499009e15d82b514490016210841905120a1c0028997090e0a1c1448005132e108420c84830ace0ab408c8ad70afe009c2cf8057035e04241208209147e0ae45154241800a0a24143898d137904261438289000a265c20c84210906046401385b10e520aa430b83310212065e65986c082130aa41438289000a265c20c84210906159c156811915ae15fc013859f00ae185c19885b90b6206bc084830b0dde) (ReplayFast.packedGroup 6 0x38434f83ab0e16001c3518239019d03863a58751000e08e43a040d7879e163c1d486890db5000e347813300061c82067cabf0f5d000e00183a90e16000c1d58705157e1a9a005c23517461e52001c6d70272000c37c400787960d0429280e106cd000e35386d70d561cb4001824507a21a42001c23504021b5c09880d70c7218f4005800700060a14141811707a2099c30686fb01e217f42fc80cf12091aae353863d0d5609141e886db02621b5a355c235047a08e43be87590f12156c0818ba70cfb07dc33e46a78c7a1c4a352cabf0e911a8e3c18abf0f011a362e585aa82671b5c31e803704be1cb434686a302661f040a587a2826716341d686a50f421a7c09946a582961be2351c7c502961e92350c1f70ef50ed619a83b48d3f0a14141811707a21bea349c3910cba1a0a31ec6d704be18f4348c1310db518f63478727022e0f3414182850b1a0eb4128c63d0d020942347c0370e351a3612d868c8cd70f3413f82850752102c31182450d0215ac335468d83f61b8a344c2850506045c37d442b875a10ac32746878d0e055a122c2850506009412282470df51a1e1a280b48cdf07ec3b3465780862e0a311c28505020de455984368c3316cc55e413382661d3a2f3c4790ae100de09f80370df113fe54e83b90c450fb6621848283c31aec3028a9d03c22a5a01bc0370c310f261ec8b1a85d70fec1fc40378792046c17583ed006e0ce41de82670bce1c2c39380570e5a0fec32b86450e26323c0d486ec806f0ce413385e70ace0d3c1d9866f00ae1cb432b80370e250fb61f68b5509fd0fb613383b90b2216342f381170ace09dc14282830806170c27f83ed07f208d41cb83d503ee19f416884d5167a2e24297847100de0e0c595467d8ee62e8c3bc462b80922a522abc2d1077a0f6c09780bd1712155c269807307020e922f3c1370e4204ec31586db0792099c08b83bd06722d541ee85bd0e5a1c9c1eb83b90bcd18ae31582eb0e9119d6150831e8ce707c43ba466f8e421c2c2f787268cd30a7c14e800f19a1199614e8cbd0cab11342ce462b827618aa1dac27f05060ed231fc2590f0918ae30c82dd05d5186609b86da85d7186438283c90e4e18ac396858f07ae0baa315c5b30c550bae1db8117050a0a0c31f83970d9a19941758b990e59186630c827f050613fc39a8737172a1284199866889ff13fc250870489ff1bfc382827f05060ccc47943b5876a19520b3c4ff02cd195e142828107a614d433a8b748cab12843348b948c732e8c3a24635846a32da319c4fb15ed0bae13f828309ba1384175462d97721daa315cabd03ee1ba230fc55b071918661dc83b50e6d185e2508bd48bdf09fc14284fb07622bdc5b345e78b1a0a14141863f174a1b3426e85a287bb0f742db840686f714e413680ef06f50f2609d86d6806f0f641eb83bf06720b441e48603024202341848b4f09520e941a382e7055e2a7c19280a9098600da2eec3390d61175625482e68b5f01bc56c4595831a2c122abc339098108864f882211345154e12e85c682c3332c26e81608a5f0f6c19c8b148a57124c6364507807a04ec58441dd83ba01740b6414d88ce15fc2414015802a053203bc01500ed109e00a8426800b00540024393802a0e4a079c01501e50dd600a837486bb00541ae4357802a0d5a1a8c01506a106f600a81bc85ff005417f4317802a0c5a185c01506150c1600a8304816b005405a42fd802a0bf2092c01502490bee00a82fa85ef005417b42e7802a0b9a014c015005110862b58420807300e42834515831a27ca0c7ca1313ba063c4db45118182016c2e642ab80b601fc155450b8b320e12284cabf0d51141e0608690891f0d0c0ab44358ca631d2004c5850012162a211c269079e324a208c3e10821106e3078a8d0d7619fc2cb84e707e50a2e136828a8823040c64b427b877609ea1b8c3c3091d0c7e1dd8b68863b16dc20842d3895a0b4a0b4c14502d109f61ef831c839f318c1b841bd87be0c7a0b8c43f037905361f084350b55052e2dc8ba8804b09f41f84023804625d40ee89f6802b009437b824f0029009600a81fd04b6073c39280250daa108c20d814d0296095437584cf0dba1c6437881711959137e5fa8bd688a7273c26042938766033411c814284531a045fc41cf84a609740e74227876e047a0b8c14d06da05340b8854b045105c626f86d50dd600940b885070eae0a4c13c86070c1e089a149c75711ba05c41d7814b0c8a191c3258a8d0c0a1aec33b8453025a0fdc10683f301ca02a406283310525141e37586d509be05c4367814d199a14cc11445058a9203f4275caed189a302226fc14d17b912ee0468ac683c313dc0f04485973e101a012c0250846106c0a6814b195a12140c586dc839716dc5d44025804a09540e544918c8e076a21ec3ad02ab08e40aa864e8857236c66d43a798ba09e2145c0ef18a909ee1ec840684a30eb41f841e1818a33aa0efc2790d6615da00ac015039f1bdc0e5c1fb0dc1027e251833702c1008e0f081df12c5005612981cb0936008c3b884a10ec61dc4128872f077209343ae814b04f6005404f876f004a1db460183a70eca1a041e08a87157e0cc43b483cd07e5027e3b8824d083610ac2b3843d0a5609343ae82510e5e052c13d8c111432275c06288f8804709ec12881cb002a052c0e7828a802b)) (q (ReplayFast.packedGroup 6 0x2d9c46d840a804b2b04012400b8016020c12e882c810702d4120400b81ae00143ff8ac11086071404180d701d616e445281df105a1f8c4538cc907e61a0435d8aa90015035e07583eb000a035c3ff40eb81d604f412e88a6827b04f44548219016a071209ec13d05ea224209ec7e301d6332400287ff027a210c05a887907ce02f40b08331167e130c211800a827b1f8c11f86c5048903ae07580b5800a04d43ff4005827a0974002402583ee210a002c02507a2228c002813b0fc5001601283d11146229c00280b510f2091c0fb8647108607f455e84d5102a16dc25388a503b621a205ac02507a202d2012c8a7004a228c09d813d000a1f8c09f887904ce07dc421827d0c1e2a3430286bb0c8a2a7454b82790416002a123c6050d762e541f78890804b229c0128843000a0eb4123887904ce106c13ecc7d0259091e127813c804b0714123802484a3016c0558132848f09c41d6813d038e1c3c1228a8d025a04ac05680ab02661a0404183f28267181435d8132848b19fc34c413d827a03aa10ccabd108504f61298219027a228c1e8882d03bf077c4534219843203ae07588788433094c4168219048307ec43c42198fc620b44538005043220b4453820f112200141e888a3077a0bbc19c84c909462ca40468ca5061108660f9884303be228c2dd8abc83bf020c10c413380060ee454e8121172a030401989b0800b00144218133000a210c12781c583ee21e2099c1f31059009609c87e2800b22a40028025105a07ec09c8878804b22a412d80058266215c0128879000a07f41178815190621a2099c02510f20954075c1fb105900963f1802504a6229a012c0b5049e20b40ec870f004902d609f88a281070cdc443403784822fe2012c003075e13cc25186b90d822ca454685df012231ac5eb811f01820aaa002c1d903fa07ec40a882d190621a4002800b84aa215a002c3d70b1e099c08b81ff18ca2eec21d84c50c8a03ac546863b17ae020c0e24003800a1c8429182510d1e000c1e687130d1e00dc2fe80b5000a148c099800b0bde156c01283910d1617840ed83b504fd00963478025076a002a012c0370bfa02d400285230266156c3478533001617bc13f823504c62ecc27181de801702d43934003806e17f405a80050a4604cc29980030d1e0ebc08a828505020a0c37d83f10b1a091c33f87a5004a19c40058378816b02d4382832f0bfa0f84634825d03ee07ec3ad40b5816a000c34782dd066a0e44340860517720cbc001868f075e096412e85490ebe0f3411c8244816b02d41f080fd15da09f4385427f8f162afc3c740b584fe0cbc347866b06fa1c1419a83910d1617840ed80b486fb09741f085fd18d219cc3b0432f8a461be2128c27f0f3102d638983e10bfa03f462c86f2800b17e439683e10a0a0014291868f073e0944299832f016a1e7431187a0865f1a3c3c786230f2502d619780050d1e094429980b518de08bc1be86230f760974337437d865e18fc3e2432f8d1e0e5c1be800284a30f84001868f075e0454142828317be30242d8832f0b1a0944291868f079a1e8426a839c873f0f84291868f042a152c604839f079a1e8426a867c873f000c1f08c370a963024197837d8b1a1a3c1d78115050a0a0c37d432f8a461e9426a86a0800b0f841e5832f06fa1c9c05a83e10a4630dc00282590f161e6c64a878086fb1a3c1be8397879a1c4a1bec37d0d0218141cf872686fb2fe4347432f80061a3c1d78115050a0a0c2c6832f06fa1c1438983cd072e180c33f86b9166e30cc1f9437d87c2148c347837d079a1e84634839d83ee1de21bec0030b1a1a3c1d78115050a0a0c1cb84ff0c0619fc35c80c5166e0fcc54b8597011a0cc427b849b16fd0cbe1e583e0816b192c33b86470c0a191433883e100061a3c1d78115050a0a0414180b5065e0e742d880a717be14cc2d683cd06fa0e5c072890706462c0a2d6c5b11752000c3da8c730c7d0e761f080030d1e2f9428287c4865f19141f080030d1e0ebc08a8285050616341cb83cd0a0a1c4a05ac6470d76181432283e107d2000c34783af022a0a1414183cb073e1c9c2c68a97153a0e5c27b80c5079a0e741b483b50f56055c14b8299091e0d1405a8427062e0cbc1598c088a4704d41f0c3e10db509fe347827f050211e419b869305910f86001868f075e1a7c2c685f30e4d00561f08014892f0f841a083c30b3a148c00ac015092e16b22fec5f90e5917ce00185f3024e046c01b81410bf216d439645f38d1e000c1d789090d3d07160e285f28927113414e439f8a360f0c001868f075e16c4642811f018a0da41b38449073e16ac2d68493024917e6001868f075e045414282830b1e0f3c37d437986f21f122a4c0030c5a1eaa20cc3e508320bfc21a85aa8a4b15342a282e689ff000c08a8285050613fa22fc0ef07aa10ea108c1ff046608421e5c0fd08bd0dc614b8299084e1a1c18b8c67181104ce1f2868c81c301ec6548079005103662a484ea81af04d42e340cf85623352003c60f17f9000e36b80030d1e001c1d6858f0d3e1a42003c00700061a3c36b863d0b1e04e409887a10e8e1a7c1d583a90f362afc3ce40078d1e000c36b863d0262035c389800701b21c2a003c58f0e16001c3a9869f07562afc3d840078e160f3c1b88007048a0eac35283411776328c32240078b1e) (q (ReplayFast.packedGroup 6 0x116a029cc19017a096409a812703b2145c02940b198320f9c05e8c450d5207ba029c005079a0fac2e2845b12e224dc058805288b7233c1f886810c0a187a167c5a510e909160fd81f9101d064e08b83f10cfe2a343408275199e064c5eb8c6b11fa123422d853b06e6091437d8085059d15ee19b888a88e714b461e84730719147e6258680814f147c2bd8357014d18f615e8a388be30e6c5be40b18be202c22bdc51f0a2615ec31e4527933e0ddc51b45178a4e145c1ae463f8d761814664812109e5187e090861e8c7b0d5c604463987d62f9a316c3e5169908a611482dd033e181435d84f317722f54419461f8fd2187c3f0423f847e1faa311c7e90fc20f4430fc0830fcd083e06c87db10fe083c412460d9562102a2f9c0870051175e43a82f510fd04ce25185f280b70ebc13883d10c1a2ebc1f8805b01561a0435d8679026516c62ae8836851313842738288892f0fc424b868084ff016c13f811e8abb093447a44758aba08b423a838c8b5716ac26f8135109d16ae12a813517990cbe59b8bd5011a0cba271c4e3133d08fe3f487d30b5608fa279c7e909e61f4a2d4c29718b515b653b8a110ada299a2c1c3ad075e22ea28cc1fb1069143e29a8192850715ec14144df89be14060fb883689bf095426f44f983ee212226fc277179913461b8834c895303d4115446589362b6a20eccd912550f0e364860f09bd035606a8b76872f16c428c851b190a2b9c254812505ce16a4232858285fb032c14042c98caa1ad2120c5b10a320904164835719be0b9a164c5b10a1e2b9a120c41d09a20e5a0a1c4a9095e0bf2049c11704d2163c476864711fa0f5c1db826911da03dc21d81430c8a024c0608a8d050204b202cc2c900b209045e4422386820f0a0e1c50318e61a6c2ec41698b1a07fc06384f9041614042eb8223038605a22f2c2410bca2f0a2fec23508bd052619f8166828f051c0a4863a85b70cfc16d45f9867e2e045b342df98660b7c5c0402784d2009c5ba45e799ba14d436585db0bcd17ce26382888b5f16bc195436787760d9a2f7c22f08bd14de187838282d714dc0b541ed862a07b22e8cbfd000909fe060827e8b9b13f411c83a68b7731ac2a68bd68b5b03941e445ab955613ca26dc3cf0c06181430586c50d021b0c5cc84db07e516964128bb90fb5125e35d84f287870f0c5da8496823b04741478b72832f065c27945758fd6025441a445f84da117a03bcb2100ed145628a848889ff139c27f42ff81ba0bfa171c5bd05c5155606c8004887315f421c45538366269a21dc26708751546132826910951536060828080ef2c3c03b40d9849e03621c3c469070d0eae5068a62866b0eac19a4109898e04222a4c3370ff1150e4028b9d1165061e034810f030d14961e1899082ff060c0bf81030c3d0d9621f8c7a807f010c01f836489eb0d1c27a4105820a030a27ac55509e906ee0dd81b5088a262a28ac54d0ca6121a0d1c2af08ca31020c7c18f0a2a06640d189ae8a2b14544e8452388261b1a288c995071913fe26e84e514b1061e55d81870719007e277801e866b0cd40d041a9878606a2258c51f0ca6162a06cc25501b110960fb884a872b0e5420543b588d20e321c8c55b04590b4e04e8358850f2bec143429b8536228206cc0d907220ed416943cb80862a9a1dac3eb04ba172a17bc3c305ae0b6417b82fb06cd0e4606c839105a72afc169439187d6036412d8add0796154a143c4251139036612d80d9050e097425e8a7515f60cee3f3889d10b60c5e60188b085a70fac258428787d6096c0a080d907d6172412d80fd09d614cc2d2855b0aa20cec1c88331050e302c169831686771a04341868b0c0a176c2f0833b076a0f1e3ed8c73109d0ed61da8c7310b6076c42643b58fae15d43f3433b90ee22740ed886685371fac42f8c031165036612d83eb0282097412d83b5066e03f406c83eb14ae0cec14d83150be903661f5825b01b205021dac7dd110a2144601888a81b303f41f580d8862f0b441ef85cb078e309418b42d3855e0b4c576429b87be0e241a48ca1076a0c5c1cd83ef013a2bb460d8c9f05350b4e1f7809d062a0c8c183829b85a60a6c17340d981b2154a192c2d1064a2d3c213435986b2026c01444e393ce086c50244c984ce3232258c33b050e295a256c37d03ad12ae134867f17da1a2a21ac4bd14e91096458850310b50ffe5cb883a87df12cc25682e686b30b5401442db89f60d62045c08b17620b6c29243e1868e0e2a1dac54d194d05e60ac807902f1003606080f1019200321cfcb130d690e7600d8b2a872f04942d4400d8a620032179c42705e50df625884ab05cd05ae0b581da86f310d40924371882e1092197c49b18350bfe14c836881c303845db40fb81f62e1c2a58ba685df0da4155c3e902ae0d142478370850b042c18b4283884e3022001c0030a210a0600182aa84ff000c1ff427d80061a520b4c00302d10036001800c848f000c2e6424580061982120c0030ba1086623c857683bf0c245c18ac6838b0ec42818592827b0c24563883d170504a65278cbd143d03ae2028a2e81af16dc55e40b596ae02a4094402587ca035a005cad500260d32002c0050ffe002c05a802510f1035e2d5854305fd002e00580050ffe22a41e781371145002e00588a3000a04dc3ff400b8016001409887fe8107) (ReplayFast.packedGroup 6 0xdc2bd8479112e0fcc12583c10cfe1a0434280c50192031c546863f0cbe02340478071031201641478bad15860dac55c81f3067a0014424837b016a21ba038c28303f2206a02cc0590599002604180f504a6002407f8167075e0f442bd83f30cfe1b1406888b30a8601c20b3c0f502721f7404f80f50272094c3f440098b72002428e8024813f03fc1e8809e81ff0a0c06887f901a20cdc0cb8804814f06ec25340838106029c41540cd87a20ebc1f8867f151a03fa053c0a70106059c13280cd0fa5059e06880830fdd029e09c80f48107020c06882830ffa0f44053889e824f1f3c60187f2810703d409c8283024e0344027818502ce0f44066885b010621720b3c1670fe5061606886230f9d03361d480cd0495049e07a813901ea0ea40688127050606140a5828919ae0fc434086bb09e50a261d480cd1806092c40241858506049c00280bf086e1a043028c730fd1049e07a80d1009e0a0c0c2814b0fae1fcc093885e850b277c512865b133106160278005086e1a0435d81850fad0a0e12980f484970f4428f83f0841f2b2c49e40f581ea209407a80d1041d03d607a824b03f60a0c0fd82648507099c1e88bf90cfe1a2c54685e1025a32545dd80a9104608dc5e68b5710110996027882081eb07ec07a8828849707ec06887ee84932d6435c424190ca092440940f581ea209406880f5041f083c3fb887f07a20e4a107c25f041d03d60fd820f01a2013c3f7882101ea20c421e824a81eb09940fd80f5106a03443f783d104820e5c41983ad07e60cdc413426583f603d441a80d10fde099c02788210cfe1a2c54685e107ea3254646827901ca208c41882370a9608b44048177179903d60fd820f01ea092e12f883281eb07ec06887ef01ea0f441d683f3075a0a22120c1fb01a21fbc41583d104ce092c41a840b009e2084340868b0d76178458b8c8d106620c41208bcc849720ac1d48be901eb19fc2558b59104502fe05f843681ab03d406a42499732130c253420f81a22b720b3c167062d04be0ff824b17f9049e1e883af07e204240384091816601dc54f40718cfe2a3463586810c0a0ebc1fb81210122030454681170b1e09d40a380708203040406740ff821201c2079c0ff095200a2068c13501a203cc5e68b3d09aa2af405e812f17ee0922079c13501e503f61f4848f01fa1474141802481fb0f04316834505de0bfc14240f381a231a45e640d1826a0b5409380f3000a04c41a083e301fa0e2458d8471019e0bdc466853304ca0344107887485ef0d0417b852484cb013c41a885f026a04c43f582d504ca226216ac12701e6014a132c881177207c4302884b0c8e303c11fcc9510e1042e43f81af10dd03ce09880f3079a04d4672823f079a013c1328bf9006e0cd4410881f0216303c411426590a621d40d781f710ca303c41f423f913200dc41a40f98aea2262079c13101f204d411f80f3075e0b54132887d10c214d460783fe84cb0ebc13481f70a1e211c607886c81e70dbc09380f3026a013c11f80f9079a099416a82f9104a21fc1c9c09f10e50be61d781f705f20584194c4e108450be64378c0f10910b5628c8880847f04d407c836f024e013c11f80f30fd61f5c3ed81530fcd08fe3ec823f181e1f5207cc0f9026a0b541d7810b19b50b5609a804f04cb079c427410b8cfe1a2c36285e116c6325444040f981f208541b7855f009e0fac09a87d70b92042c29c8a76821723440d788c681f3049c027813504ca2f32079c3e70a360bfc34385f507ce146c17f868701f2042c079836905aa0be42298b3e84cb04d41308c31025e02f416883e70782146c17f836901e60a5c2ac82f90725049e09881270652049c0f5c1fb1055049e09381eb026a1234132845b02ce141443e4265891a07ac09383c70b56141463986050c8e059c132884682cf31cc302868102cd099613281f1191a20c20b3c39502cd123609a87db12420f1e60c81eb809e001421b86810c0a07ac09a83c683d7001421b86810c0a013c6718c7303cf07ec410412783d604d40f38127108107ae60c81eb03ce0ca609a887683d700140f581e7108207c441541eb83ce013c4508855035e303c43341e783ce07ac0f783cf06521834639445b983216aa194c135009e213a0f7c135110107ae13b8bcd03ce303c0f5804f086e19fc34086c50c0a31cc0f78b63109907be639885e83cf079c09a87da83cf24840f381eb983200120f3c135009e10dc33f868b0d8a178460781eb03ce232c5b188be83d722f45b188b883cf32543ec41af96c6182464a418590ba19e44104163868a18b2093c82b03e221da027c04f0ab9049635c86c1151a177c09240fb8c0a03ea092c12b01f72a342c68117025a051c13f40db8ba221ba058c3d1092d029e04f888480e331ac1408bd680a72afc002404f87d6013c12b8ad0809f014c02780bd00e203ec58180f90216084c0c28c2b03d6079c26581af024a161a038c513014d014e12c81350c72013e0988c0f0162028c038812f1862156408780f301b6013c02985210d5d014e038812f0162028c2ac80f301b6043c60c80bd03120fac02981ef0d520ca2058c259026a0fac09380bd1862171c0388c2b01620d7428984ef0426036c0b181e6824f09640388189025e3064618810f000a157c1e680b100a6036c10980f302be15641ae808d160e))))) (q (q (q (ReplayFast.packedGroup 6 0xbe40268157181e020a17cc13502ad09261168157026a0922128cb63000909260fd804c82af0924128804f05f209340ab42f985f216e40be42f983ee0132128c24918fe05020e2cc730d360712124c24b04520a0c10681410492013c128813305f202fa128c249009e092c10682290506096409980be849305041268141041a092c114825104a602fc124824f094608b2128c141041a09cc125817d0b7e11bc35c824f05ea08b2099c3b9026609420f8c04d0b2207c4206436b809a08340048325066f0f4c19e8004866b32fc19a833712510d8623d823b0ae509261248bd482630ef416881308097012c33a435788ba2d4a025c31f009633aa1a8c3bb132100062308000868b12bc2ea401d8ba6007414f433d826e3064197c13502ad007e227801e85ab0cbc16a409383ee024a128c4c7173a30745b582510d910b561eb858f05a90cde15d892c866b0b1c31e40258b6e0092197c3d717f50ca611e832584d22e3a16ac11509420b5218bc1370fdd0be62df817c85eb02fc33c82f485ef094c05f42f5827208a203bc2d106720f6c2ee807706550bbe19c83bd073e0c2216dccd3139e177212bc3bd0d6908d65af859283e302fc250826482c3083c0268161046a09ca0b0c16104ae0134107823d042e0504610804f03e2095411642d58c2e17ec59486b900662a340a3812b0a9a04b2166c4ff14a213842748a78851329f42748a5c84472a7430586c30c2d000610e84ed0842150400086ad0c5216520d3c357094d00561a083bf04460052004c009034d05f6004817c8507002438b4273801221aa132c0091125096e004889a84970024400423f801223ea116c009105d08a600487e4842f002440b420f801222aa106c009115d074e0048888838709d41eb81e10d92183c5f1812b0a6616b20dcc7e710b6227444a81c31161056e0ad8b5719520c120adc4a703a605dc0ad81d70c8610fc03d81b883a703ec5ab81d302ee06d40438c90840b0b641b041ef887e190a0ddc3bf0b7a101a0d0c00910f621ac1178858832f01ac59540f7959e14242284081877216345dd80f7074e10343228647093a12843028a9d0192081431d8081012e17ac0fb85ce832728bc65e8a6c830b146c5ae8c84811f099c1dc8bbb0876023c3224169875613dc33d8a0d14c9059e20e8167149a0b0c5124167858e331a0b0c00910b221ec11c88aa813f002442c809f1159055e004884503ee21ea07dc13b01f504c61ed83a4825f0f5408b858d076217e2085c00910b103ee09c80fb009904261348b7481f700240fd825b105d01c657a8070817f0024456409f962e226a041c00903ee2112027c0091089013643d8009809e002404f80bf075e0f3c1f8867f0d8a04bc5b1884d009a303c3f98083009902fe0b080090fad027e00480bf10bd002604f80fb0012093c097810917ca19fc362813116c61a04085860704e62182085c12f021604c6004824f021204bc5f2868b0bc204c2084c12f079a01340b0810902ce055c1d683f10cfe1b145658b63026a22d20b3c109025e0f340b08167075a0fc433f86c516c61f620b3c8c9035e2302084c12f079a058405f88c311a60eb41f8867f0d162a342f08bfd192a22da07dc0fb0211055e0b087e8826302fc11f81668213058402683eb182d03361688b3a80b730fc430404d82ae033409883cf0212016c2d5809f0faa20ec4248329009904c605f884b021303340988cc90211059e05f8880826307dc0984157826a016a098c0bf03de016a066c13100b702fc02d87f1100e027c40283ad0a920682027c255009d016e02d80cd02c23322066c0bf10961b9c2d8800904ba212426d825b0faa2cdc54e80c9018e033202dc05b013e055c1d6810882af002412d8cc90af6068202dc0bf013e22cc05f872b0012096c02d87ea81b332e43fb40bf81b22b0407d83eb028202fc12d804e817f002406c8157017e2b043f941578aaa0f3405f809f02c2160c06c80fb07d6217420d8bfd180a213206cc0d9017e137a06cc0bf0b5603ec1f5865101f6002412d87da817f055c0b3816900122b042aa83cd01b20bd405f80fd03ee20fa05fc0090aaa02fc0fb884082d3002412e8ac109f1059e0ab80fb0012155406c825d02d203f40b3416981f600242aa825d079a175a0abc16102ad059e43f80bf10ed036604f80d882c3096c004415781f62b7206cc0d901f618e206cc16102ae002406c80050856058e0fb884682c3055c07d800901b20014215887c82af22c40ab80fb04720fac2e58a1082af03ec43f412f8aaa002207fc26b02d103ee127800881eb11ac11640d189960d441bc85848163045c097409f84ba0022047c0fb0c8d020e1e783af041d01c61d882da80b30f040b1405380862a541ad844d02ae0a82026c3af02c100de1f283248013034400480f502720a0c3f783d10452002441480370012209a01bc03700a6020a01bc05917ca002401b82830d021aec1d788311066193c1324037809e002404180d100b20ebc07a8253157e00145f28681006e013446e82dd066e20cc2c68217093e064c41a40378d7618141e088d511ae01c4216820d006e26ca038c8d50c0e235a02cc00901ea04e43e9404d8b72106201bc04d065d00260b380ff01ea0024129888b075e02c2004c09f01fe0f440b383af01ea020c09c804f00120a0c391885d1162) (ReplayFast.packedGroup 6 0x237a129c4dd146509362098417164e2c8c11f424b948e072449d417388ba052c0b9895a845b08ac0158445088610fc4ff8a15045a06c449181c914060c4c26e8a16845b137450b83130632092a115c22b0056295a091c213050d00ae0048405049a0024220843f0456110c0158257045a067c5274051906207ec43e402b888208ac529802b090210fc1268009045a0954143402b838e110421f8443088a08ac0048257138206241a7831f07760da41b18a05143e294c104802b0552048c54f8b3315b224ac0288164849b002409f824d045610fc24085c9080a293a126c009080a12040048409087e110c0048257088a08ac4e0825f04ba028c50f894d03a30ba40e888288497280c4ee89b70232259a0b2c02f02c9092649b80eb048f0724521423f80ca2f4a11ac235143d058e0b1887c846b24ac0e48a36845b16cc34e40018ad60002115c23f088a110c21f8441090211dc004822d027e02cc00483310456091c447813b112a1f7c1dc8c2d10a608e427e84e70469091e44a800909f62d9c35f85db0af208e4429813b04262e2c3ef422d80120cc4116423f81660cc4221843f047e00241298257112d08fe00480b30662110c21f822b045a08ee44b825d046707ec414422d888610fc12b422b84ae21d2114c5b315d506b6202810a82fb16f46424107927229140e48a30814f299c0be8a56809f28bc52b81ff126d007600483bb0736040c1cc838b08020ef400e804f0a9e04fc08380a711e9013e0048401080603f41dd810307360e641c5854f077a044412a891d035a084c21c84bf077a03f40cf804e844b15645e6420f82ce15da0dec0ed080a24dc52181f114cd050e2d98339077a25740a182c9061504f62938a548273019c076412f860a04c409c852e825b00f460940a782ee029a044c3db0112273c22b408987b613040448afc823b047417640cb817a1912042c83d037901c662f813c80070f541dc8267022e16345b28071025e0cfc35c86c10196083c54681470bbe2fcc0968b37010a000c17089ac80e711b4039407180e22d9a10cc3c506e9085e05981671499083e3198b66841b010c026420b83fa1f6a100c04304020a7a101ca3f14a606ac515420187761292041c2c5010507fe161808283f30b0404141f1857e020a0e9c2bd0105072e15d808283930ae404141bf856e020a0d5c2b501050686153808282fb0b1c041416788f2020a058c26d016104d609a81ee8003063400040158b6600520a5c05d06ad04961dc81248283072c19e814b01f605020b0c54507c1055e23382f082730d2c1ae405f80be002209ac25d165d042e0b38082820f020c244816681670ccc041409181220d7405940fd877e0022076c3350105031e1488082801303ec00440ad87820ee430286bb085a04845ea83a308c9020e0068083015902ee1dc84fb16ce0cfc35f86c10cda177c1aa8121051e12ea056c0ad047d003609f800c812f0b4419c83db09aa2cf4297832b01762faa041caaf03f6025c44681d30276074c30c80c701fa191c41380ed192a020a07ec7dd11161aec0e98b950852220a073c33905de2a1c16d8b88812f07f440880fd01ce1f7404b81d3155e155c3fc4097812e041c30186450d7207ec5dd888b104e2a7454b820b01d9041e1fd81d281fb03f407387dc81fb025c44581fb01fa218c413815b155d03f613481fb1106209c250840d045e03b612a885081cf04ec0e940c7826e074a05fca7514ce15a453b40bd87ae09d454686c518d6168466e80e50a660f2400240b599022ffa056c13f10e502ae1cd88e2813f0f64242409784ba2a6a041c8630ff22abc0fe88111906129c26a888c809f296c2748a7a809b0a84188829e801b04e4004c009021609340064009801a0024100817c80130024006c04d02810026026809f04520024139800d009e09340858097000a06ac04f804d001209cc006804f0496083464185c104ba020c10b409784960f541078097041a320c66e8535042e1b2c11d847b0bb615da04bc20f049616d405f84fd15521ae435f8a8d0bb602d410b8c2306c100360048273009a092c04f820f045204541418271049a042c00685b5017e16341dc8c0309fa2aa412d8c110d721afc36084110192031c546865d0bb6177c0028b3707aa2fcc5ff80ed0156091c2f581d308f230a411d85e50ae207cc1b98377012e0b7c165400d813e08a4107804d049609340858009041a17041eb8b85098e1b245b58c1d0c0a02b4055800d0a6a0f5c5c286cb0bb604540e985e70432080c12e82a3045900361148c7304b60a0c002800d023e0edc55f826480130bdc114809f0012083c08a858d017a042c55486b916c206fc127822c817b002412a81f30459020e0fc822c801308a404f804d0496002405f826d022a020a004c04f042a083c14185b5041a002461f822517c62db4002810b0d921b340d486050c26096c63583b301ce047c17e8120810716442c6820f049e0934116810b05ea07fc11984fd0d7e1b0c320862f03910136041832f017a020c09a804d013e0584107820d066e0c942998535000a041c11540bd817a09ba041c135013e05841b58135009a2b04041409f82ae04d417c82730492055c114804d013e083412a810b067a06bc002409f84e60134131825d017e06840f882790c8e1aec07e8255013d068612a81a085f3)) (q (ReplayFast.packedGroup 6 0x14bc004416b8bba00220afc27b0011054e18e800882a30fe4004414b87f6002202bc057001105266758008827f2d54004413b8612002209ccb19001104de1ec800882570f6c004412587760022091c339001104762de8008823316dc0044117880e0022086c405001104262018008820f1004004410587fa0022081c3bd0011016e02d888081eb0c4c0f640e18166017206fcac7001103760de8008819712240008482810b2b64007832c807f0edc30286670239002e184862d06720b4456381df06e20ab404b8b0d010a002a00bc349002d00760818009003a2f44065813f06722fdc01f80dd01be095412e84bd050e29d206fc0fb0146037c2ac80e081bb002409f8bcd04ba00245e8803f027e2f3412a8287001200745e8803f06722fdc12a84348083143402040cf89f221fa020cce70fb500d612e8bcc803b040c5e780cf0206002423a803f027e00d403d8043008200f4563801d01ba170c06f81d7095a142c27a40dd8206156c1c88b3d02fd0076004803f07be040c20383bf003a032c06e40d586360b3201ac1030196033c08180350215033e08180cf16de0ac42a78c0b030200ac09c40cf819e03545e88ba3001202ac09f82590b85035600480cf015604fc06a85bd01ea097406f40f58012033c06a8349027e09745e6830516ad03560818bcf0206032c01f80cf07360e8c1a480290012040c06a81df0136021c18185dd06fe03d401f828681eb04fc25e80f5170629a44e481cd000503d6085807d02d22e9c0b140d5807e12f406780fb053e0a1c101837f02d20cea067c0cf00120f7c081838b0a9e00fc203801d01aa0f7c20383bf01bb12f4143828881ab0f7c081838b0a9e02d2067c00907be040c1c5854f002e033c01f8403019a0e0c14f82d90052041408880b5035900fe004810301aa0d04067803f00520b641a8403f80120eec081834101ba00fc08940df848a000a065c489000202d407a84828103099c08b881b0fa2020440540b589120004245408f84ea0b52036c867109a0714437405d80ba003443a405d80ba214c0fd825510510176004805d02761f7a02ec0650ff6003443a826700ba00242e6889700da223c149814904222264002822910c901b6004805d00ca1fec006887504ce173444b82390992191432480bd0bb622642d9895d0a66083a02ec00d10ea08ec44a805d1132003443a823310ea01943fd8275022e00240e3813b0fbe07dc04086cf107e08dc117824080bb01943fd8009063a050443280050bde04fc43a403b801200ec09b805d100e217c30382370c1e20742128177016a0db4002403b874e00ec281885f00bb095428c403b8012228408a82790c8e07840028519038e04dc40383d50102023a00ac1fb000700244188003000a0034412803b002a20ac02e88350b6620cc5b386c30bc22e8c036405d80ca1fbc0b5882300ba07dc40f405d80ca1fbc1eb8c83173620242998328802b20c40018005001a2094004813b0fa6005441a805d035220846478645017a0cf43f7405d9062000c002800d104a002409d87d3002a20d441981c3062d00560048015082220cc41181e1092100ee0048003000a01744158831001a209401d8833027604dc3e987ef0386078441a864715d601b60ed882280bb20c40068825007620cc001800516ce1aec02e883515d6208c131863480bb00241348635196e208c11e813710121fbc64183c3103d00ee0068003000a20c407d87d3007620ac412805d106a2bac411821100d90176149806c807720940048259104204dc00a87ef106a032c647402787da000424440038006003441240039062002413b803b1042041c419802700ca1fbc1ea826700ba208c09d87d300060494415808f152e037c11e84f706ce2024616834302be069c5e64027906a009c03287ee804f20c408486cd0c261b2430281071066009c134853507a600ec36f800902761f4c1dc812b04fe2db2083c03b00db09644104065826e002202ec5fd106100ee004813b0fa620c411c8009026e1fbc13385cd02a620cc41a85b312ba14cc26486490bb6083a015c4890002262a011ca2714be06fc51d4001845a08ac0158445088610fc2208189000228c454089d30076270c30a861d0c9a17a40118973062a0c640838a4514fe06c44c789f4804706240118107148a06c44fa846309ad008e0c4831314fe052c4fa81b1169624e2000c22b005608b4004844108861114000824900ca008c1158481005608b4004843f08821a742218445000206240d889f1139a017411881190c2a292432681dd0b2a085410d8a4b133a1584086831f02450196015822b088a008c0c484dd00ca1884566823112c20c644ea4065804608ac015822d00120ce42208443088a000426e80650632092c4ea850706ca07444ab406580561114240818912d625840e48231121a18540d88af312c601942ca824d12ed008e240802b045608b40048441087e110c2228001085e062451a89bb041207340a8861509ba19345198023063225a2011ca1d146a062434e8339033e0954143831f000a068426b89e103620922000c189062a0c4c00081b10626137454189d5127601b44ba4001831206d40118b3306de094c00084dd13ed000612d800108ba052c0b9816f056608744bb4001950627544ba800103ba2a1410d82b31349096e3108acd0462) (q (ReplayFast.packedGroup 6 0x384002810f0279012e0298051009616640268105021204340858cbd06b62be2029c10d01210146025859900d6148c595404b809a043402584130892042c03580111655012e026810d00a2042c65e8aa70096003c595859b0a45014607083cb009a04342b7806b020a07b4008811116560da429185910252260c1a98a1e809b04140868469087e032c08e84b703de125404885ae8083043400583cb01b9008e00f8065007a040c0b586b500ce158c21f812e803f08d400f8925035624a200fc23503a607fc50d4001802e000400c804302220744609816a8033010c4bc40178002043c00b8011021a01040268019037e268c10d8023140d006608780190082013400f801100a2086c0cf899a80a3043c00c8041009a007c008819f14010136008810d003227c2020c011002e0444100801d006b219c063812300b9008e24485150396144200fc195043608744d0401181220064000810f01f6077400f801d002203846488a050552008a00fc09100320004087811103460db400f8515013d007e0ee857f0b020e344bc855301c200f400f821309c60aa4478402393ce2934271819911cd0066000810f0031007e4e08983040e281200bc001021e005c00cc01d08e5005e087800113fa0064088897f13320304032836f13be018407886010a62189c32c8285003e005c2a98547137207640c6816c803f0dbc11f8a1a8033266410a821b08e6277a00bc001002e00f40758979021e060200bc01701d6287a00bc33101220c1c154805c8023004400c807c8003000400b8123003d005e000812300f2000403d810f0122008c66a80170be200a4043816a80470004081813700f20e3c048807b001a033409d805306920dfc014858702d2026c028401f81220774000c07900f6025406180290166043400085890b16007407d801f04ba09640518bab0ab230ea00fc09500f6030c08680b30002162c088804d021e007c182803519aa32d45c68022806b025408680b30002067c2c4401f8166025408680010b16044403d804d040200740068187179a06dc0ac801e8003043c09b80b302c20254083810d00f60444026807901f6003400081b108fe0b9c16b8c25005200d418a8313033e03d404584990b0a0234051849b09ee0df402080ce806b04dc0b0800108fe0b9c1c6857d037214ac05b8a75006a06cc0c48415038e15f41098567026506e60d9838d0afa084c09b8161000211fc1738567031213342ce8261038e29d4099c1f501d6273410481d50c3618dc28082428167043c0f0813300f601e407d800d018600a412e80b2826704cc088807b009a080407d81b9012a04340b38a66833f041c29b40c3821e0444061413380f601e407d800d01a604ca0b8c1bf14cd04ce01482550167028c11240958166044403d804d00ba038404881110402025451181a309ca2882059c11100f6013410080e100ba02cc04a813313f502ce04882dd016612841728095144504ce09b81ad001a0b74172801d012221bc0708a2310fe08bc42e82dd04aa067a094c89d035a227a04ac0fb018e1f8416e8129014620ac04a894c825300744338091026604a40eb413382b22154502822f001a21da094c0fb0fc2077c42a824f04ba21dc267889e824b11a406541018222042a06ac341026e0354088822d0216040410282fa81ab0d040e18149026e0244116823101aa0d7a048c137024a08a40388341014a0a52038c125025212bc25a805700ca03ec1158347068a0244157816f06ba01c2094c137024a040c08b8133001a03ec2e18129087e1124259810b04562d3c04b88e1003a05c2094c00d026e049408181170266170c09482d104560d1c1f782af19c104a60068137024a040c08b81330b8612e4092806501f608ac1e2809700e10496099849b0452049402e80b3034615bc094889c834708b406583a3034504a606381288463335408780ec845b04dc06580b5070d08ae168810316750496092834116b908a60998137045208ac092834102be166457c422b8a160e1407e81168453111c0998137020604fc1688599157e13c42944211896a0052099c141026e06b4032800d01f604cc40288b310fe13e40fd81fd1066206c641886f1596191464a820384aa2172099c1410936080c59485fb17aa1ae43618a8d0bc2083c3fb86f5110204cc019420f828207dc0fd820d0fde09543f98c9517a21fd2106ca8d022a16341338147006620d401d825510e2325442f4033806616ea101c49b02821f3c3ed87eb03ee07f43ea87d119061f6460a8b950b2e01741d88abf0fc108061a081c283db294c53181f9145502060fe80810fd9078606580b50769077e12a80a28397110432985848047008c2728a668017002c50f8a1b03962892005c00b146e06fc526400b835607e451c40098016002200bc0170011077612b800882fb05f400441d1841a00220e6c8e5001107261008008838717fc004408981120022038c071001104be09780088287050c0044097812e002205dc0bb001102f605e800881cf039c00440ab81560022026c04d0011012e0258008837b0d44004409f813e0022098c131001106ee1778008836b0b8c0044025804a002203bc077001106b60dd800883532e8400441a785d600220d0c619001103ae075800881af035c004417f885200220bbc557001105ce1ee800882df) (ReplayFast.packedGroup 6 0x4c55f813f023a007413b800500ca00640188807116603ec3f5803b02fe001c4384019800a019409f811d0032007407d804d020e007c402881b187e320c437401f87a600741348c390f9e05fc36481e90b45004e00f8013004204ac09182d10206000403880830276027404d8919184a02cc06e40218256048c1688103000203ec0388083027606ec6138049064e00841d280e30702044a00fc0fb0256004c00f813f02460b4400e8277020601c4041813b03760124193862b12320e0c12c85870b85007e09f81230002034c038813b013a026c0148b6f056203b42bf81a28027004c00f80fb0fd5007e009801f02360954017401f8a320072009c065003a004c3fe81fb0fde097400e81fb0fde201407d8255024d004e00e813f03f603ec00987d30006069c08e8832802704ac00f80fb000a30fc09182d10032004c0548b3f064e130c2698c1d01ca065c5958113172232c40bc880c802704ac00e80fb003e097413b8005187e048c08180a316da130c26e8b3f02de02dc01380df0086004c05240278a66023404e80f30196025200fc12b003a03ec0fd8005024601340d6825d000500760958051001a009c00f813f0b86220400e800510fa040c086804f0fee313c07d80a900320b4459f832704ba203c03980e717e201da027c13f001a009c00f85c304ba05dc5e64027827e003408e887f003e013c440401d803a014200fc051003a04ac028800d02a6048c02a887700b2009c2478131003e0184035806f02160a5c10c4061939e2fac59a401f8246040c0b580ed006e007c033801680ab0144006815310fa050c43f8005017603ec3ed4051801a030c091886104da0144440810300ae05cc07d887f10fa1f6c02a8005051603bc5f98877015a183a02ac0fb0fb60144440805710fe040c0b9887d0122035443b8b650d82177c59b808d02750146081800d02460144002833d01f62afc04887f70fb621dc021814b07660234301812080a709744124051801a167c02d80c2809f019407d87f7034e1f6a026c04d098e1f543f881a7109100ee0a987eb007622ca026c55107a6168c36484f903ee05fc3ea4033973a00ca01cc115007100de091803680970474643401b86fe006a022c1030c59010e0918a868073032407f403581fa0612018c03104ea099c44040318fee09a4403402f84ba0a6a016c0d71799004e0078b8300f1003e009800f0532107a00bc0490be500460168031002200bc060800d002e1aa455a80f50b1215b40b1402f805a04240188011005a005c0028039016a15f453a80510366062401a89a301d6053c017403994ee01d45214035822200b2008c03100a600c4016803500222cca01ac03114ae038408180230742045a018c02d00620444055813f039100c6016803103120c340348035031e006423e403580322b3a018c123005a044402189a3159e0a8414f844d069e29d4017c9cd00722612016c02d00c2013c01780a7126d00be017813702be045c0818ae0805f04fc042402d934600b4026893714ce00bc0918a7714ce07c4521828f00f62b3c0958313062a02fc53a89cd14e225c421884ed034a00c43548b1b09b2064a018c45513e208840cd81e30c4a09f433184c50a7d00be49b81f114860c542388123033e25c456786a916560c4c4e689f114e200bc22c81e300a900b601882a500960c844d18063126e254c0168035000a01d453b80b5008a15f40fa818914ea01fc4e68adf13e2178c5df407f8312059449b4035839a022a018c031001e268c521812515b2048c18781bd15c204a4517857d17a2284453b821f006900c64d1893714860c544b880f7145e00c408786a915b227c4091831314e2078c22e8055828a015407d80050142254c03f80af050217dc0748174821f268c09280f7145e04dc094857d142229dc58d821f021e0492094c125126e015453a812914ee14540fa8189025a27c456f8165139904b649b8a2f00620c5457f8970825304942998584821f2f4401a40f782460cb203ac3771345011e06680e11499007e005810d018100660238189003e29cc00c80750321011e03a8189008e062c0c48083003e11a4580401f82de048c0818189003e2a1c07b840f01d903de0c4801f01be05ac033830c803f048c0b580f7025a007a07bc12302d6012407b8c1301d903de0b78443169101d60c4810f01ee29cc0c480f7021e14b40c18075024604ac0818083086610fc098811702ae2ce404884a9035a160409481cf05fe0274268412988960c8c16940f7831203dc08780750246040c0ce801917b210ca07bc10f01ee011a087c16b0d7a05ba023c083008e037a084c0011665006e5f5801b1725041e354816b03ca05ba082c86101de1fda078c0fd0cc9033e2bf80b480a3119c0288486819b02d401585a681972ca443740c380ca1fda060ca4302e228ba059c2b10051028e1e98b6b100a1f3c3fb828d02a1027e03c8668812b1fac29e87d88117110c091829c8107040c09186b480f7124c095830f06bd01e609d813100922b5420b8413073a0d32030ca57126e074c521405394ce28bc0fc8a5680a3104c32980ca809b24dc5338083145d012e5178247126d01060868091021a012c082804100a200ac026801f16b632f406585230b32315a028c04b021a010421f8105023a1a5c25b404d8096010421f814d021a)))) (q (q (ReplayFast.packedGroup 5 0xc004851b02fa03ec08e8001001e162c3f581350271003e0958003001205f4000825d0bda06d4002849b0a3603ec032811d035a0cc413b805d006a162c0258343039604d4012803101f2201c2b2803f19da183c5f08cb48017000c12e825903cd001e1a7800300020174004811d01e2001a004c01504ba000a003c0c7145d000e03280fb0002000c02e80070fd21f3c3f38b950d722a340048153028217443ec4009800e1fac00387cf000201743f48b950d721b145ce87d504ee082c60a87d119061f62003c001000601740038805100612845ca86b90d821b0c36285df0bc20024403815d1652088c0fb87f103fa003c10782508013000402e8007100a2e5436185e1000600240058c950fe5002e003800100ba20145ca86c10bbe09540ae400784ce000402e83b7022a000c00586450c8e2a3430286bb023e04845ca8007116222cc01d814101b5002e00081fb177607f4005883309f2206c0ad886f045e080a005cbbb0002000c02e84a1172a2ca411186b9151a002c1178bfd000a083c544825510b5002e000805d09422ca45ca86b90446023c0fb81fd03f6099c001800b0076083441c8823023206a412a80d100d9002e0008a8910da20640ad884680131fd40a988028007019400140078d8a2a342c781470065000e2b380070ace03ec001800100ba002432386bb172a1fa412e80148007159c0fd800304ba159c0fd800304aa002a003c1fb000d002e00584f90016217440284c90c8e1814639889f0002017411380c50472159c0fd800301f6020442e82390ace00040ad886f08be00140a48201037a0354588807b1685002e2b3800100ba07ec00183b7172a1b0c2f081fd03b60954005800f02aa21340ad880a801f00043f6815b0fe9002e0fb87f102aa20da003c25500050006003801d04ee004c00040098f9e1f9c26487d68003048c00080090cae037c01e800b00d6019407d8071011201f42b1817b1655002e011800a8013040c0918173001205bc01580ec8013048c02b810302e60494085830117060114007838100360d1c15784eb07de0022000c08302762b8c0248ad50826000406e8045013e025c1a482b1002e0d645e64001803200040cb4019827605ac0b7808700ce135402f4013800e048c1688013010604ec2d482ab0031004e09180130256001c091801f167e123c213401f800e007c095800702060b4402281bd091e00dc0378060803f04ac022848f0032109c60480b917d605ba00cc12b02460b44022848f012e0bca009c297088e10fc0808368800f04fc009801d04ee001c2e1801905a2040c0de825d04be039a00cc01d04ee04fc10885c2800f) (ReplayFast.packedGroup 3 0x180a003c00d000e000c44080030012068441d81f300a50026001887f10fa000402e84a102ce002408680cd14cd002607080470082293a003c003001a220400380fb0011001e12e80068013003400187db0002017443f84a1001221dc00581c5109d002e08c8c0d09620092004c00d0006035c41d887f0fb6050400281530012213c00080988013000c430826b0b1a000402e80650fee041406c83d501622cb4307861103821aec31880390bb1001e006802c8007000c003800904ba07aa004c00300120194000805d036a0974002800b001e06bc0fb801303f61fbc411881f0126320c11b88088027000c07d8ce8801f)) (q (ReplayFast.packedGroup 2 0x1c001800100ba002443e800b10ee03ec3ed80650fee023c05e887f0c060974167400b800600340054009801a000c00488770017001c000805d01f601943ed87f7011e21fc12c884f18e6180c5468c6b01ca0042004c00d000e167c001800100ba03ec03287db0fee023c43f81b504ba0014167805b16b2) (q (ReplayFast.packedGroup 1 0x1f6c03287f7011e21fc08e887d0a6a038410b80cf14a9002e006800300120434003800100ba03ec3ed80650fee023c43f811d10fa068c10b4009801a) (ReplayFast.packedGroup 0 0x70006000402e800d00120434005800501f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18575 : (runProg 6 (evenMask 217) (s18575,get4 s18575 0) p18575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h72 h76 h80 h92 h94 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4779 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R (R (R Z7698 u44 44) u92 92) u108 108),Z1307,Z1307⟩,(R u80 Z2476 80),Z3428⟩,⟨⟨(R u1 Z200 1),(R (R Z4858 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7847 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2669,Z3759⟩,⟨⟨(R u76 Z547 76),(R (R Z6001 u44 44) u108 108),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1969,Z2964,(R (R (R Z4012 u8 8) u72 72) u100 100)⟩,⟨⟨Z984,(R (R Z7258 u44 44) u108 108),Z984,Z984⟩,Z2230,Z3089,Z4435⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4800 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1380,Z7742,Z1380,Z1380⟩,(R u113 Z2513 113),Z3500⟩,⟨⟨(R Z295 u72 72),(R (R Z4888 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,(R Z1761 u100 100),(R u56 Z2748 56),Z3843⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z6833 u92 92),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u103 Z2021 103),Z2988,(R (R Z4039 u8 8) u72 72)⟩,⟨⟨(R u24 Z1002 24),(R (R Z7381 u44 44) u108 108),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u109 Z2319 109),(R Z3234 u64 64),Z4531⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4819 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1438 u12 12),(R (R Z7780 u44 44) u108 108),(R Z1438 u12 12),(R Z1438 u12 12)⟩,(R u113 Z2550 113),Z3596⟩,⟨⟨(R u1 Z408 1),Z5136,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1830,(R Z2786 u120 120),Z3878⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z6952 u44 44) u108 108),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,(R u109 Z2110 109),Z3023,Z4203⟩,⟨⟨(R u29 Z1056 29),(R (R Z7539 u44 44) u108 108),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u109 Z2360 109),(R Z3311 u120 120),Z4675⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4838 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u94 Z1552 94),(R (R Z7819 u44 44) u108 108),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u49 Z2590 49),Z3665⟩,⟨⟨Z504,Z5318,Z504,Z504⟩,Z1931,(R u56 (R u24 Z2850 24) 56),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z932,(R Z7094 u64 64),Z932,Z932⟩,Z2180,Z3049,(R Z4331 u100 100)⟩,⟨⟨(R u24 Z1158 24),(R Z7596 u64 64),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2420 109),Z3339,(R (R Z4761 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4784 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1322,(R (R (R Z7713 u44 44) u92 92) u108 108),Z1322,Z1322⟩,(R u49 Z2490 49),Z3456⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4863 u8 8) u72 72) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2679 u100 100) u120 120),Z3763⟩,⟨⟨Z564,(R (R (R Z6651 u44 44) u64 64) u108 108),Z564,Z564⟩,Z1974,Z2969,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z989,Z7307,Z989,Z989⟩,(R Z2237 u108 108),(R (R Z3103 u92 92) u108 108),Z4467⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4804 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R Z7750 u44 44) u108 108),(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R (R Z1408 u89 89) u92 92) u95 95)⟩,(R u113 Z2517 113),Z3506⟩,⟨⟨Z300,(R (R Z4893 u8 8) u72 72),Z300,Z300⟩,Z1774,Z2768,Z3854⟩,⟨⟨(R Z746 u16 16),(R (R Z6849 u44 44) u108 108),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u103 Z2026 103),Z2993,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u24 Z1007 24),Z7492,(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u45 Z2330 45),(R (R Z3259 u95 95) u125 125),Z4596⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4824 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1477 29),(R Z7795 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2554 113),Z3616⟩,⟨⟨Z476,Z5146,Z476,Z476⟩,(R Z1839 u44 44),(R u103 Z2827 103),Z3882⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6994 u44 44) u108 108),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z2122 109),Z3031,Z4219⟩,⟨⟨(R u24 Z1096 24),(R (R Z7549 u44 44) u108 108),(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u109 Z2364 109),(R Z3315 u120 120),Z4692⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4843 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1557 29),(R (R Z7824 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2604 113),Z3677⟩,⟨⟨Z528,(R Z5363 u100 100),Z528,Z528⟩,Z1943,(R u56 (R u24 Z2859 24) 56),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z953,(R Z7136 u64 64),Z953,Z953⟩,(R Z2186 u108 108),Z3054,Z4346⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R Z7612 u44 44) u108 108),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R u109 Z2424 109),Z3357,(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4789 u8 8) u72 72) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1330 u30 30),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2505 49),Z3463⟩,⟨⟨Z264,(R (R Z4870 u8 8) u72 72),Z264,Z264⟩,Z1723,(R u49 Z2693 49),Z3769⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z6772 u44 44) u108 108),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u103 Z2008 103),Z2975,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u24 Z994 24),(R (R Z7313 u44 44) u108 108),(R u24 Z994 24),(R u24 Z994 24)⟩,(R u45 Z2297 45),Z3158,Z4488⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4810 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1415,(R Z7762 u64 64),Z1415,Z1415⟩,(R u49 Z2524 49),Z3575⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4901 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R u103 Z1809 103),Z2778,Z3861⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z6865 u44 44) u108 108),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,Z2030,Z2998,Z4132⟩,⟨⟨Z1025,(R Z7513 u92 92),Z1025,Z1025⟩,(R u45 Z2335 45),Z3291,Z4615⟩⟩,⟨⟨⟨Z88,(R (R (R Z4828 u8 8) u72 72) u100 100),Z88,Z88⟩,⟨(R u94 (R u93 Z1529 93) 94),(R (R Z7799 u44 44) u108 108),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u113 Z2558 113),Z3632⟩,⟨⟨(R Z483 u12 12),Z5191,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u109 (R u103 Z1899 103) 109),Z2831,Z3946⟩,⟨⟨Z905,(R (R Z7017 u44 44) u108 108),Z905,Z905⟩,Z2144,Z3037,Z4243⟩,⟨⟨Z1114,(R Z7556 u64 64),Z1114,Z1114⟩,(R u45 Z2386 45),Z3319,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4848 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1567 29),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2615 113),Z3716⟩,⟨⟨(R Z536 u12 12),Z5589,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1951,(R u113 Z2927 113),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z959,(R (R (R Z7157 u44 44) u64 64) u108 108),Z959,Z959⟩,Z2203,(R (R Z3073 u44 44) u64 64),Z4362⟩,⟨⟨(R u24 Z1203 24),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3382,(R (R Z4770 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4796 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1365,(R (R Z7731 u64 64) u92 92),Z1365,Z1365⟩,(R u113 Z2509 113),Z3491⟩,⟨⟨(R Z273 u8 8),(R (R Z4875 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,Z1756,(R (R Z2731 u85 85) u125 125),Z3823⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z6807 u92 92),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u103 Z2013 103),Z2983,(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z998,(R (R Z7355 u44 44) u108 108),Z998,Z998⟩,(R u109 Z2313 109),Z3195,(R Z4515 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4814 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1426,(R (R Z7776 u44 44) u108 108),Z1426,Z1426⟩,(R u49 Z2530 49),Z3586⟩,⟨⟨(R u103 Z344 103),Z5115,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1822,(R Z2782 u120 120),Z3873⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z6877 u64 64),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,(R u103 Z2058 103),Z3009,Z4156⟩,⟨⟨(R Z1038 u88 88),(R (R Z7524 u44 44) u108 108),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u45 Z2339 45),Z3297,Z4656⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4833 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z7804,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u49 Z2579 49),Z3647⟩,⟨⟨(R u76 Z498 76),(R Z5258 u100 100),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u109 (R u103 Z1912 103) 109),(R u56 Z2841 56),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z920,(R Z7035 u64 64),Z920,Z920⟩,(R Z2159 u44 44),Z3043,Z4263⟩,⟨⟨Z1148,(R (R (R Z7581 u44 44) u92 92) u108 108),Z1148,Z1148⟩,(R u109 Z2409 109),Z3325,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4853 u8 8) u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z7833,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u56 Z2645 56),Z3735⟩,⟨⟨(R u76 Z543 76),(R Z5710 u100 100),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1963,Z2953,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z968,(R (R Z7208 u44 44) u108 108),Z968,Z968⟩,(R Z2210 u44 44),(R (R Z3078 u44 44) u64 64),Z4399⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),(R Z7631 u64 64),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,Z2469,Z3413,(R (R (R Z4774 u8 8) u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4781 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1311,(R (R Z7704 u64 64) u92 92),Z1311,Z1311⟩,(R u80 Z2477 80),Z3451⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4859 u8 8) u72 72) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7850 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2675 u100 100) u120 120),Z3760⟩,⟨⟨(R u76 Z548 76),(R (R Z6003 u44 44) u108 108),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1971,Z2965,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z7265 u44 44) u108 108),Z985,Z985⟩,Z2232,(R Z3099 u108 108),Z4443⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4801 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1381,Z7743,Z1381,Z1381⟩,(R u113 Z2514 113),Z3501⟩,⟨⟨(R Z297 u72 72),(R (R Z4889 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,(R Z1762 u100 100),(R u56 Z2749 56),Z3847⟩,⟨⟨(R u80 Z708 80),(R (R Z6838 u64 64) u92 92),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u103 Z2022 103),Z2989,(R (R Z4041 u8 8) u72 72)⟩,⟨⟨Z1004,(R (R (R Z7382 u44 44) u64 64) u108 108),Z1004,Z1004⟩,(R u109 Z2322 109),(R Z3235 u64 64),Z4535⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4820 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1439 u12 12),(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z1439 u12 12),(R Z1439 u12 12)⟩,(R u113 Z2551 113),Z3613⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5137,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,Z1831,Z2787,Z3879⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6954,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2115 109),Z3026,Z4204⟩,⟨⟨(R u29 Z1057 29),(R (R Z7546 u44 44) u108 108),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u109 Z2361 109),(R Z3312 u120 120),Z4676⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4839 u8 8) u72 72) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1554 29),(R (R Z7820 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2591 49),Z3668⟩,⟨⟨Z510,Z5343,Z510,Z510⟩,Z1936,(R u56 Z2852 56),(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z933,(R Z7106 u64 64),Z933,Z933⟩,(R Z2183 u108 108),Z3050,Z4334⟩,⟨⟨Z1167,(R (R Z7598 u44 44) u108 108),Z1167,Z1167⟩,(R u109 Z2421 109),Z3351,(R (R Z4762 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4786 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1323,(R (R (R Z7714 u44 44) u92 92) u108 108),Z1323,Z1323⟩,(R u49 Z2492 49),Z3458⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R (R Z4866 u8 8) u72 72) u100 100),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2680 u100 100) u120 120),Z3764⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z6730 u64 64),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1975,Z2970,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R u24 Z990 24),(R Z7309 u92 92),(R u24 Z990 24),(R u24 Z990 24)⟩,(R Z2238 u108 108),(R (R Z3104 u92 92) u108 108),Z4479⟩⟩,⟨⟨⟨Z35,(R (R Z4806 u8 8) u72 72),Z35,Z35⟩,⟨(R (R (R Z1409 u89 89) u92 92) u95 95),(R (R Z7751 u44 44) u108 108),(R (R (R Z1409 u89 89) u92 92) u95 95),(R (R (R Z1409 u89 89) u92 92) u95 95)⟩,(R u113 Z2519 113),Z3517⟩,⟨⟨Z314,(R (R Z4895 u8 8) u72 72),Z314,Z314⟩,(R Z1788 u39 39),Z2769,Z3855⟩,⟨⟨(R Z747 u16 16),(R (R Z6856 u44 44) u108 108),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u103 Z2027 103),Z2994,(R (R Z4045 u8 8) u72 72)⟩,⟨⟨(R u24 Z1008 24),(R (R Z7494 u44 44) u108 108),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u45 Z2331 45),(R (R Z3260 u95 95) u125 125),Z4599⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4825 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u29 Z1483 29) u30 30),(R Z7796 u64 64),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u113 Z2555 113),Z3618⟩,⟨⟨Z477,Z5147,Z477,Z477⟩,(R Z1843 u44 44),Z2828,Z3883⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7008 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2128 109),Z3032,Z4227⟩,⟨⟨(R u24 Z1107 24),(R (R Z7550 u44 44) u108 108),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u109 Z2365 109),(R Z3316 u120 120),Z4704⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4844 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1564 29),(R (R Z7825 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2605 113),Z3708⟩,⟨⟨Z529,(R Z5373 u100 100),Z529,Z529⟩,Z1945,(R (R u56 Z2861 56) u64 64),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z954,(R Z7144 u64 64),Z954,Z954⟩,Z2187,Z3056,Z4347⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R Z7613 u44 44) u108 108),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,Z2435,Z3372,(R (R Z4767 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4790 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1357 u89 89) u92 92),(R (R Z7722 u64 64) u92 92),(R (R Z1357 u89 89) u92 92),(R (R Z1357 u89 89) u92 92)⟩,(R u113 Z2506 113),Z3465⟩,⟨⟨Z265,(R (R Z4871 u8 8) u72 72),Z265,Z265⟩,Z1735,(R u113 Z2708 113),Z3773⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6795 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u103 Z2009 103),Z2976,(R (R Z4027 u8 8) u72 72)⟩,⟨⟨(R u24 Z995 24),Z7314,(R u24 Z995 24),(R u24 Z995 24)⟩,(R u45 Z2299 45),(R Z3179 u64 64),Z4491⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4811 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1417,(R Z7765 u64 64),Z1417,Z1417⟩,(R u49 Z2525 49),Z3581⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4903 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,(R Z1815 u100 100),Z2779,Z3864⟩,⟨⟨(R u80 Z806 80),(R (R Z6866 u44 44) u108 108),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u56 Z2042 56),Z2999,Z4140⟩,⟨⟨Z1031,(R (R (R Z7515 u44 44) u92 92) u108 108),Z1031,Z1031⟩,(R u45 Z2336 45),Z3293,Z4616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4829 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R (R Z7800 u44 44) u108 108),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,Z2575,Z3639⟩,⟨⟨(R u76 Z488 76),Z5192,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u109 Z1905 109),(R u103 Z2832 103),Z3950⟩,⟨⟨Z906,(R (R (R Z7021 u44 44) u64 64) u108 108),Z906,Z906⟩,Z2156,Z3038,Z4247⟩,⟨⟨(R u94 Z1138 94),(R Z7560 u64 64),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u45 Z2394 45),Z3320,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4849 u8 8) u72 72) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1568 29),(R (R Z7830 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2616 113),Z3719⟩,⟨⟨(R u76 Z539 76),(R Z5598 u100 100),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1956,(R u113 Z2933 113),(R (R Z4003 u8 8) u72 72)⟩,⟨⟨Z960,(R Z7166 u64 64),Z960,Z960⟩,Z2205,(R Z3074 u64 64),Z4375⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),(R Z7622 u64 64),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,(R (R Z2459 u16 16) u64 64),Z3384,(R (R Z4771 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4797 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1368,(R (R Z7734 u44 44) u108 108),Z1368,Z1368⟩,(R u113 Z2510 113),Z3493⟩,⟨⟨Z283,(R (R Z4884 u8 8) u72 72),Z283,Z283⟩,Z1757,Z2734,Z3829⟩,⟨⟨Z671,(R (R Z6811 u44 44) u108 108),Z671,Z671⟩,(R u103 Z2015 103),Z2984,(R (R Z4031 u8 8) u72 72)⟩,⟨⟨Z999,(R (R Z7363 u44 44) u108 108),Z999,Z999⟩,(R u109 Z2314 109),(R u94 Z3199 94),Z4519⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4815 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1428,(R (R Z7777 u44 44) u108 108),Z1428,Z1428⟩,(R u49 Z2531 49),Z3589⟩,⟨⟨(R u103 Z345 103),Z5125,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1824,(R Z2783 u120 120),Z3874⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z6880 u64 64),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,(R (R (R Z2082 u72 72) u100 100) u120 120),Z3011,Z4164⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z7530 u64 64),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u109 Z2356 109),Z3300,Z4667⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4835 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R Z7811 u64 64),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u49 Z2586 49),Z3651⟩,⟨⟨(R u76 Z499 76),Z5267,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u109 Z1917 109),(R u56 Z2843 56),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z921,(R Z7067 u64 64),Z921,Z921⟩,Z2170,Z3044,Z4315⟩,⟨⟨(R u24 Z1149 24),(R Z7582 u92 92),(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u109 (R u103 Z2410 103) 109),Z3333,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4854 u8 8) u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u94 (R u80 Z1648 80) 94),(R Z7836 u64 64),(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,(R u56 Z2646 56),Z3739⟩,⟨⟨(R u76 Z544 76),(R Z5712 u100 100),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1964,Z2958,(R (R (R Z4009 u8 8) u72 72) u100 100)⟩,⟨⟨Z969,Z7210,Z969,Z969⟩,(R Z2212 u44 44),Z3079,Z4415⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),(R Z7689 u92 92),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R u80 Z2470 80),Z3417,(R (R Z4775 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4782 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1317,(R (R (R Z7705 u44 44) u92 92) u108 108),Z1317,Z1317⟩,(R u80 Z2481 80),Z3452⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4861 u8 8) u72 72) u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7851 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2676 u120 120),Z3761⟩,⟨⟨Z554,(R (R Z6207 u44 44) u108 108),Z554,Z554⟩,Z1972,Z2967,(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z986,(R (R (R Z7277 u44 44) u64 64) u108 108),Z986,Z986⟩,Z2235,(R (R Z3101 u92 92) u108 108),Z4447⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4802 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1382,(R (R Z7748 u44 44) u108 108),Z1382,Z1382⟩,(R u113 Z2515 113),Z3503⟩,⟨⟨Z298,(R (R Z4891 u8 8) u72 72),Z298,Z298⟩,Z1765,(R u56 Z2750 56),Z3850⟩,⟨⟨(R u94 Z714 94),(R (R Z6841 u44 44) u108 108),(R u94 Z714 94),(R u94 Z714 94)⟩,(R u103 Z2024 103),Z2991,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z1005,(R Z7394 u64 64),Z1005,Z1005⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3242,Z4547⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4821 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1475 29),(R Z7790 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2552 113),Z3614⟩,⟨⟨Z459,(R Z5138 u100 100),Z459,Z459⟩,Z1834,(R u56 Z2789 56),Z3880⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6958 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2116 109),Z3028,Z4207⟩,⟨⟨Z1065,(R (R Z7547 u44 44) u108 108),Z1065,Z1065⟩,(R u109 Z2362 109),Z3313,Z4687⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4840 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1555 29),(R (R Z7821 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2602 113),Z3671⟩,⟨⟨Z512,Z5350,Z512,Z512⟩,Z1937,(R u56 (R u24 Z2853 24) 56),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z934,(R (R (R Z7121 u44 44) u92 92) u108 108),Z934,Z934⟩,(R Z2184 u108 108),Z3051,Z4342⟩,⟨⟨Z1193,(R Z7604 u64 64),Z1193,Z1193⟩,(R u109 (R u103 Z2422 103) 109),Z3352,(R (R Z4763 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4787 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1327,(R (R (R Z7715 u44 44) u92 92) u108 108),Z1327,Z1327⟩,(R u49 Z2494 49),Z3460⟩,⟨⟨Z247,(R (R (R Z4867 u8 8) u72 72) u100 100),Z247,Z247⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2682 49),Z3765⟩,⟨⟨(R u76 Z593 76),(R Z6747 u64 64),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1976,Z2972,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z991,Z7310,Z991,Z991⟩,(R Z2239 u108 108),(R u45 (R u29 Z3115 29) 45),Z4480⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4807 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1410 u89 89) u92 92),(R (R Z7752 u44 44) u108 108),(R (R Z1410 u89 89) u92 92),(R (R Z1410 u89 89) u92 92)⟩,(R u113 Z2521 113),Z3519⟩,⟨⟨Z317,(R (R Z4896 u8 8) u72 72),Z317,Z317⟩,(R Z1791 u39 39),Z2770,Z3857⟩,⟨⟨(R Z748 u16 16),(R (R Z6863 u44 44) u108 108),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u103 Z2028 103),Z2995,(R (R Z4047 u8 8) u72 72)⟩,⟨⟨Z1018,Z7495,Z1018,Z1018⟩,(R u45 Z2332 45),(R (R Z3261 u95 95) u125 125),Z4600⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4826 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R (R Z7797 u44 44) u108 108),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2556 113),Z3619⟩,⟨⟨Z478,Z5163,Z478,Z478⟩,(R Z1844 u44 44),(R u103 Z2829 103),Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7009 u44 44) u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2133,Z3033,Z4228⟩,⟨⟨(R u24 Z1108 24),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2383 45),Z3317,Z4706⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4846 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1565 29),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2613 113),Z3710⟩,⟨⟨Z530,(R Z5380 u100 100),Z530,Z530⟩,Z1947,(R u49 Z2895 49),(R (R Z3999 u8 8) u72 72)⟩,⟨⟨Z957,(R (R Z7152 u44 44) u108 108),Z957,Z957⟩,(R Z2188 u108 108),Z3061,Z4350⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R (R Z7615 u44 44) u108 108),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R (R Z2456 u44 44) u64 64),Z3373,(R (R Z4768 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4793 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1360,(R (R Z7726 u64 64) u92 92),Z1360,Z1360⟩,(R u113 Z2507 113),Z3488⟩,⟨⟨Z267,(R (R Z4873 u8 8) u72 72),Z267,Z267⟩,Z1737,(R u113 Z2713 113),Z3774⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6799 u44 44) u108 108),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u103 Z2010 103),Z2978,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u24 Z996 24),Z7318,(R u24 Z996 24),(R u24 Z996 24)⟩,(R u45 Z2302 45),(R (R Z3181 u30 30) u64 64),Z4507⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4812 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1420,(R Z7767 u64 64),Z1420,Z1420⟩,(R u49 Z2528 49),Z3582⟩,⟨⟨(R u103 Z341 103),Z5061,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1819,Z2780,Z3866⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z6867 u44 44) u108 108),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,(R u56 Z2044 56),Z3005,(R Z4151 u100 100)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z7516 u92 92),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u45 Z2337 45),Z3294,Z4651⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4831 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R (R Z7801 u44 44) u108 108),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u49 Z2577 49),Z3642⟩,⟨⟨(R u76 Z489 76),Z5209,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u109 Z1906 109),(R u103 Z2833 103),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z907,(R Z7030 u64 64),Z907,Z907⟩,(R Z2157 u44 44),Z3041,Z4248⟩,⟨⟨Z1140,(R Z7563 u64 64),Z1140,Z1140⟩,(R u45 Z2395 45),Z3321,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4850 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1569 29),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2617 113),Z3722⟩,⟨⟨(R u76 Z541 76),(R Z5653 u100 100),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1961,(R (R Z2942 u89 89) u125 125),(R (R Z4005 u8 8) u72 72)⟩,⟨⟨Z962,(R Z7169 u64 64),Z962,Z962⟩,Z2206,(R (R Z3075 u44 44) u64 64),(R Z4383 u100 100)⟩,⟨⟨(R u24 Z1206 24),(R Z7626 u64 64),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3385,(R (R Z4772 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4798 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1369,(R Z7740 u64 64),Z1369,Z1369⟩,(R u113 Z2511 113),Z3495⟩,⟨⟨Z292,(R (R Z4886 u8 8) u72 72),Z292,Z292⟩,(R Z1759 u100 100),(R u56 Z2736 56),Z3830⟩,⟨⟨(R Z693 u16 16),Z6812,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u103 Z2016 103),Z2986,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u24 Z1000 24),(R Z7369 u64 64),(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u109 Z2315 109),(R Z3205 u125 125),Z4527⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4816 u8 8) u72 72) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1431,(R (R Z7778 u44 44) u108 108),Z1431,Z1431⟩,(R u49 Z2532 49),Z3591⟩,⟨⟨(R u103 Z346 103),Z5126,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1825,(R Z2784 u120 120),Z3875⟩,⟨⟨(R u80 Z819 80),Z6918,(R u80 Z819 80),(R u80 Z819 80)⟩,Z2083,Z3018,Z4168⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z7532 u44 44) u108 108),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u109 Z2357 109),Z3302,Z4668⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4836 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z7816 u64 64),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u49 Z2588 49),Z3654⟩,⟨⟨(R u76 Z500 76),Z5302,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1924,(R u56 (R u24 Z2844 24) 56),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z923,Z7082,Z923,Z923⟩,Z2171,Z3045,Z4318⟩,⟨⟨(R u24 Z1154 24),(R (R Z7587 u64 64) u92 92),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2411 109),Z3335,(R (R (R Z4758 u8 8) u72 72) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4856 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1659,(R Z7841 u64 64),Z1659,Z1659⟩,Z2652,Z3756⟩,⟨⟨(R u76 Z545 76),(R Z5715 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1965,Z2959,(R (R (R Z4010 u8 8) u72 72) u100 100)⟩,⟨⟨Z979,(R Z7238 u92 92),Z979,Z979⟩,Z2215,Z3080,Z4423⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),(R (R (R Z7690 u44 44) u92 92) u108 108),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R u80 Z2471 80),Z3424,(R (R Z4777 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4783 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1321,(R (R (R Z7712 u44 44) u92 92) u108 108),Z1321,Z1321⟩,(R Z2482 u108 108),Z3454⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4862 u8 8) u72 72) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2677 u100 100) u120 120),Z3762⟩,⟨⟨Z557,(R Z6599 u64 64),Z557,Z557⟩,Z1973,Z2968,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z988,(R Z7291 u64 64),Z988,Z988⟩,(R Z2236 u108 108),(R (R Z3102 u92 92) u108 108),Z4464⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4803 u8 8) u72 72) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R Z7749 u44 44) u108 108),(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R (R Z1407 u89 89) u92 92) u95 95)⟩,(R u113 Z2516 113),Z3505⟩,⟨⟨(R Z299 u72 72),(R (R Z4892 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,Z1773,Z2754,Z3852⟩,⟨⟨Z724,(R Z6847 u64 64),Z724,Z724⟩,(R u103 Z2025 103),Z2992,(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R u24 Z1006 24),(R Z7490 u92 92),(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2329,(R Z3258 u125 125),Z4548⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4823 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1476 29),(R Z7793 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2553 113),Z3615⟩,⟨⟨Z465,Z5145,Z465,Z465⟩,Z1837,(R u56 Z2796 56),Z3881⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6970 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 Z2121 109),Z3030,Z4211⟩,⟨⟨Z1095,(R (R Z7548 u44 44) u108 108),Z1095,Z1095⟩,(R u109 Z2363 109),(R Z3314 u120 120),Z4688⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4842 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1556 29),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2603 113),Z3672⟩,⟨⟨Z524,Z5354,Z524,Z524⟩,Z1940,(R u56 (R u24 Z2856 24) 56),(R (R Z3993 u8 8) u72 72)⟩,⟨⟨Z936,(R (R Z7127 u64 64) u92 92),Z936,Z936⟩,(R Z2185 u108 108),Z3052,Z4343⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R Z7605 u44 44) u108 108),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R u109 (R u103 Z2423 103) 109),Z3355,(R (R Z4765 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4788 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1329 u30 30),(R (R (R Z7716 u44 44) u92 92) u108 108),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u49 Z2496 49),Z3462⟩,⟨⟨Z255,(R (R Z4869 u8 8) u72 72),Z255,Z255⟩,Z1712,(R u49 Z2687 49),Z3767⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z6757 u44 44) u108 108),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u103 Z2004 103),Z2973,(R (R Z4025 u8 8) u72 72)⟩,⟨⟨Z993,Z7311,Z993,Z993⟩,(R Z2240 u108 108),(R u45 (R u29 Z3121 29) 45),Z4487⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4808 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1414,(R (R (R Z7753 u44 44) u64 64) u108 108),Z1414,Z1414⟩,Z2522,Z3566⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4897 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u103 Z1808 103),Z2777,Z3860⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R (R Z6864 u44 44) u108 108),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,(R u103 Z2029 103),Z2997,Z4130⟩,⟨⟨Z1019,(R Z7500 u64 64),Z1019,Z1019⟩,(R u45 Z2333 45),(R (R Z3263 u95 95) u125 125),Z4611⟩⟩,⟨⟨⟨Z87,(R (R Z4827 u8 8) u72 72),Z87,Z87⟩,⟨(R u94 (R u93 Z1528 93) 94),(R (R Z7798 u44 44) u108 108),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2557 113),Z3620⟩,⟨⟨(R Z480 u12 12),Z5176,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1894 u39 39),(R u103 Z2830 103),Z3886⟩,⟨⟨Z894,(R (R Z7016 u44 44) u108 108),Z894,Z894⟩,Z2136,Z3035,Z4231⟩,⟨⟨(R u24 Z1111 24),Z7553,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u45 Z2385 45),Z3318,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4847 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1566 29),(R (R Z7828 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2614 113),Z3715⟩,⟨⟨Z531,(R Z5454 u100 100),Z531,Z531⟩,Z1950,(R u113 Z2921 113),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z958,(R (R Z7156 u44 44) u108 108),Z958,Z958⟩,Z2189,Z3067,Z4358⟩,⟨⟨(R (R Z1200 u85 85) u95 95),(R (R Z7616 u44 44) u108 108),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,(R (R Z2457 u16 16) u44 44),Z3375,(R (R Z4769 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4794 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1362,(R (R Z7729 u64 64) u92 92),Z1362,Z1362⟩,(R u113 Z2508 113),Z3489⟩,⟨⟨(R Z270 u8 8),(R (R Z4874 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,Z1755,(R u113 Z2719 113),Z3793⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6800,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u103 Z2011 103),Z2982,(R (R Z4029 u8 8) u72 72)⟩,⟨⟨Z997,(R (R (R Z7346 u44 44) u92 92) u108 108),Z997,Z997⟩,(R u45 Z2312 45),(R (R Z3182 u30 30) u64 64),Z4508⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4813 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1424,(R (R Z7769 u44 44) u108 108),Z1424,Z1424⟩,(R u49 Z2529 49),Z3585⟩,⟨⟨(R u103 Z342 103),Z5072,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1821,(R Z2781 u120 120),Z3868⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,(R u56 Z2047 56),Z3006,Z4155⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z7521 u64 64) u92 92),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u45 Z2338 45),Z3296,Z4652⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4832 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u93 Z1532 93) 94),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u49 Z2578 49),Z3644⟩,⟨⟨(R u76 Z497 76),Z5220,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u109 (R u103 Z1911 103) 109),(R Z2835 u120 120),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z908,(R Z7033 u64 64),Z908,Z908⟩,(R Z2158 u44 44),Z3042,Z4250⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z7565 u64 64),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u45 Z2398 45),Z3323,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4852 u8 8) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1606,(R (R (R Z7832 u44 44) u64 64) u108 108),Z1606,Z1606⟩,Z2628,Z3733⟩,⟨⟨(R u76 Z542 76),(R Z5708 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1962,Z2946,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z967,(R Z7172 u64 64),Z967,Z967⟩,Z2209,(R (R Z3077 u44 44) u64 64),Z4396⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),(R Z7629 u64 64),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3388,(R (R Z4773 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4799 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1370,(R (R Z7741 u44 44) u108 108),Z1370,Z1370⟩,(R u113 Z2512 113),Z3498⟩,⟨⟨(R Z294 u72 72),(R (R Z4887 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,(R Z1760 u100 100),(R u56 Z2745 56),Z3842⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z6832 u44 44) u92 92) u108 108),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u103 Z2020 103),Z2987,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u24 Z1001 24),(R (R Z7370 u44 44) u108 108),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u109 Z2318 109),Z3211,Z4528⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4817 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1437 u12 12),(R (R Z7779 u44 44) u108 108),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u113 Z2549 113),Z3595⟩,⟨⟨(R Z347 u72 72),Z5127,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1828,Z2785,Z3876⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z6931 u64 64),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,(R u45 Z2084 45),Z3021,Z4184⟩,⟨⟨(R u29 Z1044 29),Z7533,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2358 109),Z3303,Z4672⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4837 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 (R u93 Z1536 93) 94),(R (R Z7818 u44 44) u108 108),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u49 Z2589 49),Z3656⟩,⟨⟨(R u76 Z501 76),(R Z5317 u100 100),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1928,(R u56 (R u24 Z2847 24) 56),(R (R Z3989 u8 8) u72 72)⟩,⟨⟨Z924,(R (R Z7088 u44 44) u108 108),Z924,Z924⟩,Z2179,Z3048,Z4319⟩,⟨⟨(R u24 Z1155 24),(R (R Z7590 u44 44) u108 108),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 (R u103 Z2419 103) 109),Z3337,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4857 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7845 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2663,Z3758⟩,⟨⟨(R u76 Z546 76),(R Z5716 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1967,Z2962,(R (R (R Z4011 u8 8) u72 72) u100 100)⟩,⟨⟨Z983,(R (R Z7250 u44 44) u108 108),Z983,Z983⟩,Z2229,Z3083,Z4428⟩,⟨⟨(R u29 Z1255 29),(R (R Z7696 u64 64) u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2475,Z3427,(R (R Z4778 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18575 ok18575)
