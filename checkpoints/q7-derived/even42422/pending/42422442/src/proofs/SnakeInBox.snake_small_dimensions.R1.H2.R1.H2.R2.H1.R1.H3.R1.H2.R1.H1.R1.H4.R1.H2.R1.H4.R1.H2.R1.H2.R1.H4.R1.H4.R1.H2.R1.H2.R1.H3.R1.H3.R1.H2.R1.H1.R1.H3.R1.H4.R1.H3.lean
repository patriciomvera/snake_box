import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s38628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1130537662727225452) (lf 57349)) (node (lf 1035927981061849222) (lf 95662746656814) (lf 7231862349700968775702) (lf 1035927981061849222)) (node (lf 16980091053) (lf 8855211861385427648542) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 9298239993616737894484) (lf 1925351) (lf 1925351))) (node (node (lf 1122313) (lf 3309873) (lf 9002758780282980319240) (lf 1122313)) (node (lf 8707655931444491223180) (lf 116561319755860) (lf 8560172045895129923620) (lf 8707655931444491223180)) (node (lf 14027382921) (lf 810742498980167724) (lf 14027382921) (lf 14027382921)) (node (lf 16040943787) (lf 1130517865075179532) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 3514795) (lf 8781388846397831544844) (lf 44531361898505)) (node (lf 3691421747) (lf 954858784151683088) (lf 8781695110963702595632) (lf 3691421747)) (node (lf 53331750412365) (lf 8265105211006091182126) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 1130517865746268182) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 153935386148872) (lf 138549404860432) (lf 7231916388498450808846) (lf 153935386148872)) (node (lf 9076653869361651826838) (lf 819749693805658140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1135007169977974838) (lf 1827037) (lf 1827037)) (node (lf 66528440148023) (lf 1130533260654116912) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1204363) (lf 3244303) (lf 8781280757807751200776) (lf 1204363)) (node (lf 7046897701) (lf 963870386754863158) (lf 9076590800270807924758) (lf 7046897701)) (node (lf 12819226783) (lf 7084369466302363254814) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 1130481580922486792) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559947) (lf 3506497) (lf 8781478916191355863048) (lf 15944059559947)) (node (lf 131403519221931) (lf 1135030264486920288) (lf 8707908128071660404772) (lf 131403519221931)) (node (lf 5302214667) (lf 918828890037256236) (lf 5302214667) (lf 5302214667)) (node (lf 110016824881924623227781164) (lf 1130500273023090702) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013707411) (lf 3342703) (lf 8560117989505461846028) (lf 12013707411)) (node (lf 93091568007182266614972436) (lf 963870381587218448) (lf 8707800052675719594040) (lf 93091568007182266614972436)) (node (lf 16174948557) (lf 8855301945472603127860) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107185) (lf 1130504672546062372) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551816850382935736334) (lf 10939727900) (lf 9002947934765865107470) (lf 10551816850382935736334)) (node (lf 991289) (lf 1008905279020367900) (lf 991289) (lf 991289)) (node (lf 6510321741) (lf 9298113881832055013440) (lf 6510321741) (lf 6510321741)) (node (lf 8121147497) (lf 1130533261190987832) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 6493920521460625080328) (lf 10000343173)) (node (lf 15772016811) (lf 1080969471201927232) (lf 9076843001849941131286) (lf 15772016811)) (node (lf 1614019) (lf 9298077834343338311710) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1130512367248523272) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891447050372) (lf 3440973) (lf 8781695088973470040072) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 116553869918224) (lf 8560118003799113007142) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 1080958476622889004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 1130538755930636302) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116558232961156) (lf 3473789) (lf 9076861010750892507148) (lf 116558232961156)) (node (lf 6936804533563976614036) (lf 1080976068271767568) (lf 8707908152260916215888) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 9298113875234985246772) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13651122103080490516530) (lf 1130538757407031332) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 303139) (lf 89620801847326) (lf 9002749779680795328532) (lf 303139)) (node (lf 1564861) (lf 112155421147164) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 954875279242330188) (lf 6510338135) (lf 6510338135)) (node (lf 139104664527069) (lf 1130537660042870852) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617368583) (lf 3424553) (lf 6493992579054663139336) (lf 2617368583)) (node (lf 97318390292645) (lf 112158239719491) (lf 7674638258362913259556) (lf 97318390292645)) (node (lf 1630279) (lf 1080950780041494558) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 698139315498287116) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370651179753903570950) (lf 3359063) (lf 6789068428839538032652) (lf 81605370651179753903570950)) (node (lf 62125695672337) (lf 86869471903760) (lf 7674674293757002055728) (lf 62125695672337)) (node (lf 8707854109071898132620) (lf 864786794020339758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110620845065368920025317422) (lf 1062934734143586324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615985488007) (lf 100066497314832) (lf 6125057700878335901710) (lf 100615985488007)) (node (lf 135802102669491) (lf 1135024762163740688) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430036119) (lf 8855355989767643299894) (lf 14430036119) (lf 14430036119)) (node (lf 112434676557187077582389332) (lf 1130534359494672422) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1026919682631049378) (lf 954870334929666092) (lf 9002839851673342902292) (lf 1026919682631049378)) (node (lf 1548349) (lf 116556286296092) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 1080981565829988430) (lf 1843421) (lf 1843421)) (node (lf 991329) (lf 1130533262801600592) (lf 991329) (lf 991329))))) (node (node (node (node (lf 90119) (lf 3318163) (lf 1130538762373087342) (lf 90119)) (node (lf 2617548809) (lf 95668451344430) (lf 8707601875600417259542) (lf 2617548809)) (node (lf 532543) (lf 7527055295275178770462) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 9298167937122211463254) (lf 1990891) (lf 1990891))) (node (node (lf 9195012228) (lf 3359031) (lf 7305703361494888349704) (lf 9195012228)) (node (lf 1433647) (lf 117660831383638) (lf 9076680879959936892964) (lf 1433647)) (node (lf 1712325) (lf 7527136367765052981292) (lf 1712325) (lf 1712325)) (node (lf 62129722712141) (lf 1130533258238197772) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44533509398541) (lf 3228003) (lf 7674593209172499939340) (lf 44533509398541)) (node (lf 12148170899) (lf 95665565057040) (lf 9003074054247129382960) (lf 12148170899)) (node (lf 53331750412305) (lf 8855446057362144362542) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194665) (lf 1130533258909286422) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302683) (lf 107213926793244) (lf 8781442890692871716878) (lf 1302683)) (node (lf 66524279136309) (lf 963864884028997660) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810587) (lf 8855355995265201438784) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 1130537658700693552) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1597587) (lf 3440913) (lf 6051171642093026263048) (lf 1597587)) (node (lf 7046832137) (lf 100066497855542) (lf 8560117995003019984918) (lf 7046832137)) (node (lf 106115691389105) (lf 8264961087021922041886) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 1130485978969063432) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3227973) (lf 7674728314962298044424) (lf 24740957921293)) (node (lf 105015240155279) (lf 1135039058432458864) (lf 9076861023945032040484) (lf 105015240155279)) (node (lf 1679437) (lf 1008900880974069804) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1130511268139532302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 3277173) (lf 9076626823570268815372) (lf 14161436819)) (node (lf 134702591025331) (lf 1135007169977434128) (lf 8781695115361749106744) (lf 134702591025331)) (node (lf 5839167571) (lf 7822338320538517733428) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 891802896575283236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86441664369572064459407374) (lf 138551552344092) (lf 9076861011850404134926) (lf 86441664369572064459407374)) (node (lf 12416630964) (lf 918834384642424860) (lf 12416630964) (lf 12416630964)) (node (lf 8389369941) (lf 8855446067257749012544) (lf 8389369941) (lf 8389369941)) (node (lf 8121131065) (lf 1107986673805738040) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 9002677715489687502856) (lf 11074117765)) (node (lf 59926672416811) (lf 107215269593152) (lf 6494001601647080685604) (lf 59926672416811)) (node (lf 1613893) (lf 86869472296990) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1130531058946473992) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3359055) (lf 9076897037348888281096) (lf 1171471)) (node (lf 1450033) (lf 8053293072) (lf 8560172046994641551398) (lf 1450033)) (node (lf 112713566560397) (lf 810743595673223214) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 1130494775867523092) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 3383707) (lf 6789068429939049660430) (lf 1237015)) (node (lf 9002857884217955877012) (lf 117653516173328) (lf 9076861048134287851600) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 8855446060660679245876) (lf 14295802005) (lf 14295802005)) (node (lf 16577880275) (lf 1130504672680280102) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351843) (lf 783720896249823267) (lf 9076545763175022510100) (lf 1351843)) (node (lf 2056381) (lf 1080976068271767580) (lf 2056381) (lf 2056381)) (node (lf 6376054863) (lf 9298122895628379537484) (lf 6376054863) (lf 6376054863)) (node (lf 1139548161054572732) (lf 1130517868967493702) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 8560027915313891016712) (lf 4765048839)) (node (lf 130303739125925) (lf 117653516173347) (lf 9002803831672416895012) (lf 130303739125925)) (node (lf 12027664488512300269574) (lf 7084333445201925619756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121032805) (lf 1130493675819008012) (lf 8121032805) (lf 8121032805))) (node (node (lf 96217938911371) (lf 3539287) (lf 6789077436038792790028) (lf 96217938911371)) (node (lf 62126769446929) (lf 864785690750451728) (lf 9002839867066505691184) (lf 62126769446929)) (node (lf 44535523139599) (lf 8265060175009817395246) (lf 44535523139599) (lf 44535523139599)) (node (lf 1080995317913796782) (lf 1130538756333289492) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963857191810515078) (lf 112161125400592) (lf 7305649321597894688782) (lf 963857191810515078)) (node (lf 101717107859607) (lf 131949449314320) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761493) (lf 1135007169977630774) (lf 1761493) (lf 1761493)) (node (lf 139104664576181) (lf 1130538757541249062) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368103) (lf 1080958479508570156) (lf 8781587009179482718228) (lf 1368103)) (node (lf 8389140541) (lf 1135024762163740700) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 123153356161102) (lf 942181) (lf 942181)) (node (lf 794689) (lf 1130537660848177232) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 6051162634893771505672) (lf 1138821)) (node (lf 7046832167) (lf 864790095440904244) (lf 6789149499130388987926) (lf 7046832167)) (node (lf 4228243487) (lf 8855220868584682405918) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1080987063925211232) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3359035) (lf 8781442887394336833544) (lf 9597722763)) (node (lf 25841409253391) (lf 1080987068958376032) (lf 8781541981979301953572) (lf 25841409253391)) (node (lf 1613961) (lf 8855301941074556616748) (lf 1613961) (lf 1613961)) (node (lf 68727060930637) (lf 1130538755796418572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 8560081960708442816524) (lf 10035389090457605750796)) (node (lf 16308920467) (lf 954862082686615568) (lf 8707746009480191049784) (lf 16308920467)) (node (lf 62127843418129) (lf 9298239972726016966702) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194609) (lf 1130537656955863062) (lf 7584194609) (lf 7584194609))) (node (node (lf 51129237020685) (lf 107215269134364) (lf 7305739393590442262542) (lf 51129237020685)) (node (lf 8120639543) (lf 918829986595848220) (lf 8120639543) (lf 8120639543)) (node (lf 1728715) (lf 963875879145553984) (lf 1728715) (lf 1728715)) (node (lf 135805928259766) (lf 1130511270958104632) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 7305550239107557474312) (lf 2483101701)) (node (lf 1400875) (lf 918841539252813888) (lf 9076626829067826954262) (lf 1400875)) (node (lf 12953559225) (lf 864777995108745246) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 1130494775062216712) (lf 15906676933) (lf 15906676933))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 8560181037701221892104) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 86863432089616) (lf 7674638259462424887334) (lf 131403384971431)) (node (lf 42336231399437) (lf 954857687056285740) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823949) (lf 1130517865209397262) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5704425491) (lf 3309943) (lf 7674737324360576057356) (lf 5704425491)) (node (lf 103916265447589) (lf 963875879145439248) (lf 8560181070686570725444) (lf 103916265447589)) (node (lf 16309215443) (lf 1008905279020580916) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587536) (lf 1130517866685792292) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14966579343) (lf 783715955963707422) (lf 8707538824106122330132) (lf 14966579343)) (node (lf 499763) (lf 918839882200645660) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 9298239982621621616704) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 936856485035114564) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 6789077433839769534472) (lf 13221798021)) (node (lf 59926672416781) (lf 112155421147171) (lf 7674593222366639472676) (lf 59926672416781)) (node (lf 11953868503918561476612) (lf 954849990474891294) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 1130534357481406472) (lf 16040927463) (lf 16040927463))) (node (node (lf 43431850270727) (lf 3178833) (lf 6789041407241773760524) (lf 43431850270727)) (node (lf 4362477615) (lf 819741997224149008) (lf 8781587019075087368230) (lf 4362477615)) (node (lf 130306155323533) (lf 7896026214343152943150) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 1130504671472320532) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691241495) (lf 10938974224) (lf 9002677718788222386190) (lf 3691241495)) (node (lf 30239992635415) (lf 138546787237904) (lf 9076870068527682142312) (lf 30239992635415)) (node (lf 65427317907527) (lf 9298239976024551850036) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007157) (lf 1130512369261789222) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 878300894926897196) (lf 8781442893991406600212) (lf 1351717)) (node (lf 2056383) (lf 117653516173340) (lf 2056383) (lf 2056383)) (node (lf 6375989279) (lf 1080976068808933452) (lf 6375989279) (lf 6375989279)) (node (lf 7986864223) (lf 1130533262130511942) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 13355786375) (lf 3522861) (lf 9076536749378697986056) (lf 13355786375)) (node (lf 103915728511117) (lf 131948912164899) (lf 7674674287159932289060) (lf 103915728511117)) (node (lf 15503909063) (lf 8264925065921484406828) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 1130500272888872972) (lf 16175145189) (lf 16175145189))) (node (node (lf 95667109314694) (lf 3473755) (lf 6125057699778824273932) (lf 95667109314694)) (node (lf 132504104607919) (lf 963864884028997648) (lf 8781532981377116962864) (lf 132504104607919)) (node (lf 61028331806735) (lf 963865983540903982) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877742) (lf 1130494776001740822) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 123151745048592) (lf 8781388847497343172622) (lf 7896026205551422750854)) (node (lf 135801968418983) (lf 810734797835190300) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 8855401025763917086774) (lf 778333) (lf 778333)) (node (lf 1135041812513980596) (lf 1130511270421233712) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88859811120685952352403462) (lf 107213927415852) (lf 9003056024455457079316) (lf 88859811120685952352403462)) (node (lf 4094009373) (lf 131949449314332) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 138546787582030) (lf 942187) (lf 942187)) (node (lf 8389533793) (lf 1130533264412213352) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 7231754255613330292744) (lf 1138823)) (node (lf 3825606693) (lf 1008905279020490804) (lf 9076545764274534137878) (lf 3825606693)) (node (lf 12953575599) (lf 8264952079822667284510) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 138002668584987) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3506491) (lf 7305739390291907379208) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 123158389522528) (lf 8707800041680603316260) (lf 91277957943850287122169870)) (node (lf 15638077577) (lf 7822338316140471222316) (lf 15638077577) (lf 15638077577)) (node (lf 68726792233005) (lf 1130493675953225742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 3162479) (lf 9076590794773249785868) (lf 1543675923)) (node (lf 64324987297813) (lf 98964099989520) (lf 8707755016679445807160) (lf 64324987297813)) (node (lf 12396716465226540220432) (lf 819754096281436212) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129454063665) (lf 1130494776941264932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478164998020038606860) (lf 117653516083228) (lf 9076626824669780443150) (lf 10478164998020038606860)) (node (lf 8120639541) (lf 864790088797028380) (lf 8120639541) (lf 8120639541)) (node (lf 1663131) (lf 1135012667535769664) (lf 1663131) (lf 1663131)) (node (lf 1112522164304265398) (lf 1130517868027969592) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630618117) (lf 3473689) (lf 9002650693891923230728) (lf 4630618117)) (node (lf 11745468587) (lf 954868679756505152) (lf 8560226081394077073430) (lf 11745468587)) (node (lf 565315) (lf 7822338308443889827870) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1130504670667014152) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 3293511) (lf 8781587002582412951560) (lf 112711552835723)) (node (lf 131403384938639) (lf 100059182235664) (lf 9002803832771928522790) (lf 131403384938639)) (node (lf 59929625468997) (lf 9298122878036193493036) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057627309) (lf 1130533258372415502) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704425477) (lf 3219847) (lf 9002947933666353479692) (lf 5704425477)) (node (lf 134702591025317) (lf 112155421147152) (lf 9076843027138708570180) (lf 134702591025317)) (node (lf 1744981) (lf 7896161325630509187124) (lf 1744981) (lf 1744981)) (node (lf 1085498367650955440) (lf 1130533259848810532) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1835166) (lf 86866653634590) (lf 7305649324896429572116) (lf 1835166)) (node (lf 516139) (lf 1008911876090232860) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 112158239735884) (lf 14832804045) (lf 14832804045)) (node (lf 8389566573) (lf 1062957274601717828) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 8707538817509052563464) (lf 1543577607)) (node (lf 90673421184014633310388236) (lf 1008918473160097859) (lf 9076545771971115532324) (lf 90673421184014633310388236)) (node (lf 15369609413) (lf 9298122870339612098590) (lf 15369609413) (lf 15369609413)) (node (lf 16577847527) (lf 1130538755527983112) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 3375445) (lf 9076437672385918910476) (lf 25840603750411)) (node (lf 4362477613) (lf 954849988058529808) (lf 9003056034351061729318) (lf 4362477613)) (node (lf 130306960629901) (lf 864786791201767470) (lf 130306960629901) (lf 130306960629901)) (node (lf 61030076637231) (lf 936833944576983060) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47832447049751) (lf 107213926793232) (lf 6789077437138304417806) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 1135023662652096528) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672278) (lf 8855301946572114755638) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867093) (lf 1130531060959739942) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99517413499013) (lf 918828892922937388) (lf 7674674278363839266836) (lf 99517413499013)) (node (lf 1400987) (lf 138546787237916) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1080980466318344270) (lf 14967038111) (lf 14967038111)) (node (lf 1024113) (lf 1130538759688732742) (lf 1024113) (lf 1024113)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 7674593206973476683784) (lf 11208417415)) (node (lf 130304812884133) (lf 1008922875703066708) (lf 9002839860469435924516) (lf 130304812884133)) (node (lf 1630405) (lf 7822230229749414133804) (lf 1630405) (lf 1630405)) (node (lf 16040960235) (lf 1130511268005314572) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3375457) (lf 7305649320498383061004) (lf 9346855575561)) (node (lf 131953275027628) (lf 1135001672419213328) (lf 8707800048277673082928) (lf 131953275027628)) (node (lf 100949364644900102929465414) (lf 1135002771931119662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946257) (lf 882790749182656534) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825377289) (lf 131952334995472) (lf 7674593210272011567118) (lf 3825377289)) (node (lf 7010591510958326464662) (lf 963857187447488540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 1008906380142968886) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 1130517867491098672) (lf 2023543) (lf 2023543))) (node (node (lf 127005875298439) (lf 819750800632234030) (lf 9076897043945958047764) (lf 127005875298439)) (node (lf 12953559213) (lf 7527046288075924013086) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 8855446078252865290324) (lf 1925349) (lf 1925349)) (node (lf 8121098305) (lf 1130538761970434152) (lf 8121098305) (lf 8121098305)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 1108015261108060268) (lf 90117)) (node (lf 8486322024707295297670) (lf 107214061289518) (lf 7305649325995941199894) (lf 8486322024707295297670)) (node (lf 1564735) (lf 774706005379743774) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1135023662652391508) (lf 1990887) (lf 1990887))) (node (node (lf 73735) (lf 3375413) (lf 9076545756577952743432) (lf 73735)) (node (lf 8707709976289488486540) (lf 1135023665269669972) (lf 8707745998485074772004) (lf 8707709976289488486540)) (node (lf 1908935) (lf 7527091331768779194412) (lf 1908935) (lf 1908935)) (node (lf 15772246187) (lf 1044920335097200652) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398543) (lf 3539297) (lf 9002749775282748817420) (lf 44533509398543)) (node (lf 3691405331) (lf 963865983540641808) (lf 9003056039848619868208) (lf 3691405331)) (node (lf 62127843434573) (lf 8855401021365870575662) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211025) (lf 1044920335768289302) (lf 7584211025) (lf 7584211025))) (node (node (lf 237595) (lf 138551552344080) (lf 7305703364793423233038) (lf 237595)) (node (lf 9076653868811560468630) (lf 864785690750451740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 918839882334961728) (lf 1810643) (lf 1810643)) (node (lf 7986896983) (lf 1071953478740197424) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1335435) (lf 3293455) (lf 9076428662987640897544) (lf 1335435)) (node (lf 7046733833) (lf 1008906383028650038) (lf 7231952421693516349462) (lf 7046733833)) (node (lf 1581121) (lf 7527091324072197799966) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 698139315229851656) (lf 7852564549) (lf 7852564549))) (node (node (lf 42332338626571) (lf 3547567) (lf 9002839845076273135624) (lf 42332338626571)) (node (lf 105015240155303) (lf 131952335061104) (lf 8781695104366632828964) (lf 105015240155303)) (node (lf 15772262603) (lf 9298077842039919706156) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 828747553117241358) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3482023) (lf 8707691942095406694412) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 1008906378532012048) (lf 8781587028970692018232) (lf 93091568025198314593222676)) (node (lf 132506252353741) (lf 864790092555223092) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 882795697320525860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960965571011592206) (lf 8053612572) (lf 9076734911060837531662) (lf 10551960965571011592206)) (node (lf 106115288719541) (lf 1080962874132037660) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 8855401031261475225664) (lf 8389402717) (lf 8389402717)) (node (lf 8121147449) (lf 1071957876786708536) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 6789068426640514777096) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1080971125838446656) (lf 9076861016248450646038) (lf 8633859947400709554314)) (node (lf 1630403) (lf 963857187447881758) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 936833943771676680) (lf 7047274567) (lf 7047274567))) (node (node (lf 112161729912970) (lf 3457357) (lf 9003056017858387312648) (lf 112161729912970)) (node (lf 8781505959783715651726) (lf 117653515763728) (lf 8707691956389057855526) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 1135001672419835948) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 1130485979774369812) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 116560313360530) (lf 3506557) (lf 5534689832924518449166) (lf 116560313360530)) (node (lf 9002857885867424759972) (lf 112158239719440) (lf 8781695128555888640080) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 8265105214304626065460) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896691) (lf 792724804284579878) (lf 16577896691) (lf 16577896691))) (node (node (lf 319523) (lf 86869472206878) (lf 6494001592850987663380) (lf 319523)) (node (lf 1548467) (lf 954875276826345500) (lf 1548467) (lf 1548467)) (node (lf 6510338127) (lf 9298113888429124780108) (lf 6510338127) (lf 6510338127)) (node (lf 139104664527037) (lf 1107993270875504708) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 6789140484234552836104) (lf 4764852231)) (node (lf 97318390292621) (lf 112163273244748) (lf 8560081973902582349860) (lf 97318390292621)) (node (lf 56630687948871) (lf 9298239963929923944478) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 1130484879725854732) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723237347941498886) (lf 3408215) (lf 7674512144379207122956) (lf 81605370723237347941498886)) (node (lf 4362477585) (lf 1134993975837704208) (lf 8560118009296671146032) (lf 4362477585)) (node (lf 8707854107422429315212) (lf 9298023799943902789678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 1130533258775068692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532423) (lf 105564055535632) (lf 6493992582353198022670) (lf 118208171532423)) (node (lf 105015777091751) (lf 1080987063388209168) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 963870381587415094) (lf 16577650839) (lf 16577650839)) (node (lf 112434676557187077582389300) (lf 1098969578946330662) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1026915284114751620) (lf 963877534184423468) (lf 9076626827968315326484) (lf 1026915284114751620)) (node (lf 4362575925) (lf 1135023662652096540) (lf 4362575925) (lf 4362575925)) (node (lf 1843409) (lf 117655797940302) (lf 1843409) (lf 1843409)) (node (lf 991297) (lf 1071971070926241872) (lf 991297) (lf 991297))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 1130538762775740532) (lf 155659)) (node (lf 7046750245) (lf 1135002774548742190) (lf 8781388851895389683734) (lf 7046750245)) (node (lf 4228309039) (lf 783713201815928862) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1080981566367072342) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3408183) (lf 7674638242969750470664) (lf 1138699)) (node (lf 26941189316623) (lf 1135024764781297750) (lf 7674737337554715590692) (lf 26941189316623)) (node (lf 15638077637) (lf 864785691690139692) (lf 15638077637) (lf 15638077637)) (node (lf 68726792478797) (lf 1071941932861472780) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44533509398537) (lf 3309923) (lf 6789194529629104635916) (lf 44533509398537)) (node (lf 16308936883) (lf 1135002771930857488) (lf 9076861030542101807152) (lf 16308936883)) (node (lf 62127843434513) (lf 1008901982096457774) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 1071941933532561430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269907) (lf 107214463729692) (lf 9002803819577788989454) (lf 1269907)) (node (lf 4362543159) (lf 1008900880973791260) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 918839885153534016) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 1107982275759226928) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 6124958618387998687240) (lf 7158066364012550996100)) (node (lf 7046897673) (lf 1135007172595253302) (lf 8707691947592964833302) (lf 7046897673)) (node (lf 12953575609) (lf 8855256897381701435422) (lf 12953575609) (lf 12953575609)) (node (lf 15638241477) (lf 738675560167014408) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 3260741) (lf 8707745983091911983112) (lf 42333143965709)) (node (lf 131404458762415) (lf 138549404860536) (lf 6789194543922755797030) (lf 131404458762415)) (node (lf 44535388921925) (lf 1080958476085739564) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639725) (lf 891797947900542990) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 7674728317161321299980) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 918839882200645648) (lf 9003056044246666379320) (lf 99517816152213)) (node (lf 7718215763) (lf 8265060178308352278580) (lf 7718215763) (lf 7718215763)) (node (lf 132507057856689) (lf 1130512369127571492) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546511) (lf 774708756708950046) (lf 6051207677487115059220) (lf 10671546511)) (node (lf 12886417590) (lf 963870381587218460) (lf 12886417590) (lf 12886417590)) (node (lf 6241820701) (lf 1008911877701107776) (lf 6241820701) (lf 6241820701)) (node (lf 66528306077753) (lf 1130538758749208632) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 9076464691784659927048) (lf 13221601413)) (node (lf 59926403964965) (lf 1135012670153392192) (lf 6789149506826970382372) (lf 59926403964965)) (node (lf 55531042086981) (lf 1134993975838097438) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1062934733338279944) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204107) (lf 3408207) (lf 5534662810227242549260) (lf 17043571204107)) (node (lf 3288719405) (lf 138546786828304) (lf 9076680881059448520742) (lf 3288719405)) (node (lf 130305886871693) (lf 8264952088618760306734) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 792718756500865044) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080563219) (lf 3408255) (lf 7674512145478718750734) (lf 2080563219)) (node (lf 9002857885867424645268) (lf 123151745400848) (lf 9076870055333542608976) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 1008905280631341108) (lf 16443416725) (lf 16443416725)) (node (lf 16577880243) (lf 882796796832153638) (lf 16577880243) (lf 16577880243))) (node (node (lf 1368227) (lf 783720904101576748) (lf 6789194534027151147028) (lf 1368227)) (node (lf 1564851) (lf 112158239719452) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 8855446073854818779212) (lf 778327) (lf 778327)) (node (lf 1139548160517701820) (lf 1044943975603830854) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 8707601867903835865096) (lf 9597689991)) (node (lf 103915728511141) (lf 117653516173379) (lf 9076590807967389319204) (lf 103915728511141)) (node (lf 12027736546106338197510) (lf 7527055302971760164908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121098345) (lf 747682759690207244) (lf 8121098345) (lf 8121098345))) (node (node (lf 96217938911367) (lf 3359067) (lf 8559964867118130970636) (lf 96217938911367)) (node (lf 91882494649641645491191824) (lf 918828887084204048) (lf 9076626843361478115376) (lf 91882494649641645491191824)) (node (lf 61028331806791) (lf 8855355985369596788782) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080995317913796782) (lf 738675561106538518) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870386419851410) (lf 112163272884240) (lf 7674584203072756809742) (lf 963870386419851410)) (node (lf 135802102669479) (lf 1135039055815114768) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843415) (lf 8265096208204882935862) (lf 1843415) (lf 1843415)) (node (lf 139104664461493) (lf 828759098861748272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691372583) (lf 1080971124496269356) (lf 9002947938064399990804) (lf 3691372583)) (node (lf 4094074925) (lf 1080987063388209180) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 1135030259721961550) (lf 827427) (lf 827427)) (node (lf 8389599345) (lf 1107999867945271376) (lf 8389599345) (lf 8389599345))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 6124949611188743929864) (lf 1204357)) (node (lf 3825524745) (lf 918841538447507508) (lf 7305658333195195957270) (lf 3825524745)) (node (lf 516143) (lf 783713204634501150) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 9298240000213807661152) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3391803) (lf 9002803816279254106120) (lf 11476770955)) (node (lf 34637770711055) (lf 123153356161059) (lf 9002902910864219226148) (lf 34637770711055)) (node (lf 15637979273) (lf 864785694508711980) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930605) (lf 698139315632504846) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090457605750792) (lf 3195245) (lf 8707655913298387664908) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 963869282075574288) (lf 9076680890955053170744) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 1135002771931463726) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 1107970730551590934) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478020865789331144716) (lf 112161125400604) (lf 7674674275065304383502) (lf 10478020865789331144716)) (node (lf 4362543157) (lf 95662746484764) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 1008911876090347584) (lf 2056403) (lf 2056403)) (node (lf 135805928128694) (lf 891813891691561016) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 7674485120582419595272) (lf 4630585349)) (node (lf 3154485291) (lf 105564055650368) (lf 8560172038198548529174) (lf 3154485291)) (node (lf 12953559217) (lf 7822284265248361283614) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 792718755695558664) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000833945388945089052676) (lf 3211591) (lf 8781541966586139164680) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 94560953008144) (lf 8560081975002093977638) (lf 131403384971407)) (node (lf 59928820162629) (lf 9298113870836938735660) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 1044920335231418382) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190509587) (lf 3424633) (lf 8560181039900245147660) (lf 46731190509587)) (node (lf 103916265447573) (lf 1080969471201902608) (lf 8560226106682844512324) (lf 103916265447573)) (node (lf 14430134419) (lf 1080962874132250676) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 1044925283906158628) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140077751713934) (lf 810737553727979550) (lf 6493992585651732906004) (lf 8191210140077751713934)) (node (lf 499755) (lf 105558351282204) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 1135012667536113728) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 1130517868833275972) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 7305586267904576503816) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 112163272900684) (lf 8560036937906308562980) (lf 59926403915789)) (node (lf 11953940561512599404548) (lf 9298113863140357341214) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 1098963530357309448) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603766799) (lf 3211601) (lf 7674485122781442850828) (lf 25840603766799)) (node (lf 3288719377) (lf 864777994168942608) (lf 9076734924254977064998) (lf 3288719377)) (node (lf 130306960629957) (lf 8264961095818015064110) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 882790749048438804) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838725143) (lf 13086457872) (lf 6051207674188580175886) (lf 5838725143)) (node (lf 65424633159703) (lf 1008922871206674448) (lf 9076870070726705397868) (lf 65424633159703)) (node (lf 65426780905495) (lf 1135006070466347060) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867123) (lf 936839992360697894) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3557138469) (lf 819749701120606252) (lf 9002803822876323872788) (lf 3557138469)) (node (lf 1466539) (lf 123151745400860) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 9298239989218691383372) (lf 778271) (lf 778271)) (node (lf 7986864191) (lf 1071965573368102982) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 6494001586253917896712) (lf 10134610055)) (node (lf 130304812916909) (lf 13087211598) (lf 8560118002699601379364) (lf 130304812916909)) (node (lf 14430036103) (lf 8855220876281263800364) (lf 14430036103) (lf 14430036103)) (node (lf 131957033582820) (lf 828747552983023628) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95668115988618) (lf 3490139) (lf 6493992581253686394892) (lf 95668115988618)) (node (lf 132504104607917) (lf 1008900880973791248) (lf 8560181059691454447664) (lf 132504104607917)) (node (lf 61028197556295) (lf 1008901980485697582) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 792718756635082774) (lf 1974385) (lf 1974385))) (node (node (lf 1543675913) (lf 123156241842192) (lf 9076536752677232869390) (lf 1543675913)) (node (lf 105015642742935) (lf 918821190502694940) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 963870383869182006) (lf 761939) (lf 761939)) (node (lf 1135041812513849524) (lf 891809493645049904) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100617059360903) (lf 1135001675037114412) (lf 9076843000750429503508) (lf 100617059360903)) (node (lf 8389107757) (lf 1135039055815114780) (lf 8389107757) (lf 8389107757)) (node (lf 942115) (lf 8855401042256591503444) (lf 942115) (lf 942115)) (node (lf 8389533761) (lf 1071984265065775208) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 7674476113383164837896) (lf 1204359)) (node (lf 3288637449) (lf 1008913530995081268) (lf 6789194535126662774806) (lf 3288637449)) (node (lf 12953575583) (lf 8855247890182446678046) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 698134917183275016) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3350935) (lf 7674674271766769500168) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 1135030259721961507) (lf 8781587017975575740452) (lf 91277957943850287122137102)) (node (lf 1908873) (lf 7896125292435443646508) (lf 1908873) (lf 1908873)) (node (lf 110016824881924623630630988) (lf 747682759824424974) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3422724115) (lf 3244399) (lf 7231952416195958210572) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 1135006070465789968) (lf 8781541992974418231352) (lf 93089501971846011145191444)) (node (lf 12396716473473078771728) (lf 864790089736650804) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7583965233) (lf 792723704772952100) (lf 7583965233) (lf 7583965233))) (node (node (lf 85837127663780156267462668) (lf 123151745310748) (lf 7674737325460087685134) (lf 85837127663780156267462668)) (node (lf 8120639541) (lf 918833285130780700) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956932425629850) (lf 8265096213702441074752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147509) (lf 1044936279022436408) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 9076437670186895654920) (lf 4630683653)) (node (lf 11611234443) (lf 1008911876090257472) (lf 9076734915458884042774) (lf 11611234443)) (node (lf 581699) (lf 7896125284738862252062) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 882790748243132424) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3342663) (lf 9002947931467330224136) (lf 112711552835717)) (node (lf 131404458745999) (lf 105557411463184) (lf 9076590809066900946982) (lf 131404458745999)) (node (lf 59928551661581) (lf 8855446056262632734764) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1071941932995690510) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704687637) (lf 3391869) (lf 9076734909961325903884) (lf 5704687637)) (node (lf 134702591025301) (lf 954875276826345488) (lf 9076861041537218084932) (lf 134702591025301)) (node (lf 46734814781461) (lf 8265096207105371308084) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085497268139327664) (lf 1071946881670430756) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15033958558) (lf 954849988058832926) (lf 7674584206371291693076) (lf 15033958558)) (node (lf 417835) (lf 1080969471201902620) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 1135019264605536332) (lf 16980353237) (lf 16980353237)) (node (lf 8389566525) (lf 1130533261996294212) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 8781325793804024987656) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 1008918479804039244) (lf 6789194542823244169252) (lf 90673421238059478307651596)) (node (lf 13758931077) (lf 8855446048566051340318) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 698136016963354636) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863536651) (lf 3391829) (lf 5534689831825006821388) (lf 43433863536651)) (node (lf 3288702993) (lf 963857187447488528) (lf 9076861025044543668262) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 7822284274044454305838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 1130517865612050452) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546408279781031942) (lf 95668450738192) (lf 7674521152677973508110) (lf 84023517546408279781031942)) (node (lf 93696104730989123407757334) (lf 1008923970718318608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134423) (lf 864791192066850870) (lf 14430134423) (lf 14430134423)) (node (lf 68727597867061) (lf 1062940781927301158) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229502117) (lf 918841537910636588) (lf 8560117993903508357140) (lf 125906229502117)) (node (lf 2056363) (lf 963886874261880860) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 116556286296142) (lf 1843297) (lf 1843297)) (node (lf 1024097) (lf 1044949473161969744) (lf 1024097) (lf 1024097)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 8560036922513145774088) (lf 13355901063)) (node (lf 130303739076749) (lf 1008922877850550356) (lf 9076626836764408348708) (lf 130303739076749)) (node (lf 15637995717) (lf 7896017206044386557996) (lf 15637995717) (lf 15637995717)) (node (lf 15906726091) (lf 891797947766325260) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 3408225) (lf 7674584201973245181964) (lf 26939175854093)) (node (lf 131954281685166) (lf 864786790262095888) (lf 8781587024572645507120) (lf 131954281685166)) (node (lf 100949364644900102929465358) (lf 8265096203806836424750) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946225) (lf 1130511268676403222) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 153933104447496) (lf 131954482479120) (lf 8560036925811680657422) (lf 153933104447496)) (node (lf 9076653869361651925158) (lf 1008893184392282140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 9298167919530025418806) (lf 778315) (lf 778315)) (node (lf 66528440377399) (lf 1044931880975925296) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 819750800901554310) (lf 918829986595848227) (lf 6125057705276382412822) (lf 819750800901554310)) (node (lf 16980123837) (lf 774706002561171486) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 1008922872817385556) (lf 1990885) (lf 1990885)) (node (lf 8120967233) (lf 1071986464089030764) (lf 8120967233) (lf 8120967233)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1130538762238869612) (lf 155653)) (node (lf 3288653861) (lf 954870335063883822) (lf 7674584207470803320854) (lf 3288653861)) (node (lf 4362592311) (lf 9297933719155262193694) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 8855446079352376918102) (lf 1892547) (lf 1892547))) (node (node (lf 73733) (lf 3391797) (lf 6789194527430081380360) (lf 73733)) (node (lf 8707709974640019669132) (lf 1135023667417153620) (lf 8781532974780047196196) (lf 8707709974640019669132)) (node (lf 1630345) (lf 8264961094718503436332) (lf 1630345) (lf 1630345)) (node (lf 9224444023324234301610) (lf 1130531059214909452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 3162467) (lf 9076536751577721241612) (lf 26939175837705)) (node (lf 7717969971) (lf 1008901980485435408) (lf 9076843016143592292400) (lf 7717969971)) (node (lf 44535523155985) (lf 963865985822670894) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210993) (lf 1130531059885998102) (lf 7584210993) (lf 7584210993))) (node (node (lf 253979) (lf 86865915133980) (lf 7674638246268285353998) (lf 253979)) (node (lf 1515577) (lf 918828887084204060) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 7896125303430559924288) (lf 1810635) (lf 1810635)) (node (lf 7986798647) (lf 1130534360165761072) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597579) (lf 3375377) (lf 5460875831733246869512) (lf 1597579)) (node (lf 3825606665) (lf 1008913531129298998) (lf 7305739397988488773654) (lf 3825606665)) (node (lf 4362543153) (lf 819741998834958366) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 1130484879457419272) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888523) (lf 3178821) (lf 9076626821371245559816) (lf 24740957888523)) (node (lf 97318524477583) (lf 131949449314371) (lf 9003056033251550101540) (lf 97318524477583)) (node (lf 13758980235) (lf 954857684640317484) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 1130504671069667342) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 3506547) (lf 8781478918390379118604) (lf 12013723795)) (node (lf 101716973740197) (lf 1080963973643681808) (lf 9076734934150581715000) (lf 101716973740197)) (node (lf 16175079633) (lf 9298023803242437673012) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074417) (lf 1130511269615927332) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399830) (lf 13087211548) (lf 8781695092272004923406) (lf 10551960982613777399830)) (node (lf 105565532897460) (lf 98964099989532) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321693) (lf 963875881427320896) (lf 6510321693) (lf 6510321693)) (node (lf 66528440295481) (lf 1130534360702631992) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 7674512142180183867400) (lf 13221568645)) (node (lf 1417261) (lf 105564055994432) (lf 9076870023447705403414) (lf 1417261)) (node (lf 1663171) (lf 1008893184392675358) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1130517864806744072) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3490125) (lf 9076842994153359736840) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 123151744991248) (lf 8781478932684030279718) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 7084360467899201519662) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167084) (lf 738675560972320788) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087049461892) (lf 3539325) (lf 6051198666989325418510) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 1135019264605519888) (lf 9076843033735778336848) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 963869284357554228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 1130500274633703462) (lf 16443662547) (lf 16443662547))) (node (node (lf 352291) (lf 1134996726899245086) (lf 6789149498030877360148) (lf 352291)) (node (lf 1548459) (lf 963882476215304220) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 8855401037858544992332) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 1130538759554515012) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617434119) (lf 3326251) (lf 7305649318299359805448) (lf 2617434119)) (node (lf 130304007577771) (lf 1135019269370642508) (lf 8707655926492527198244) (lf 130304007577771)) (node (lf 47834057990151) (lf 1134993975838441502) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 698140415009931276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044590043142) (lf 3424599) (lf 9002677717688710758412) (lf 81605370723245044590043142)) (node (lf 7583834161) (lf 783720896249823248) (lf 8707691961886615994416) (lf 7583834161)) (node (lf 8707854109071898083468) (lf 918829986730311726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 1071941933398343700) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 105557613084688) (lf 6789140487533087719438) (lf 118209782210711)) (node (lf 105015777091735) (lf 123153356161040) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1008906378532208694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434528969722038816768052) (lf 1130537658029604902) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1026919682161262724) (lf 1008900885470511148) (lf 7674737328758622568468) (lf 1026919682161262724)) (node (lf 4362575917) (lf 1008923970718318620) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1135024762163740750) (lf 843877) (lf 843877)) (node (lf 925793) (lf 1130534362313244752) (lf 925793) (lf 925793))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 5239505895649074839560) (lf 77978150488493595035746308)) (node (lf 3825606695) (lf 1135014320159031342) (lf 9076536757075279380502) (lf 3825606695)) (node (lf 4228309023) (lf 7822203200455068467230) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 9298239994716249522262) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3424567) (lf 8560081958509419560968) (lf 1006739467)) (node (lf 61026184060967) (lf 1080987066810892384) (lf 8560181053094384680996) (lf 61026184060967)) (node (lf 14027366537) (lf 7822284272944942678060) (lf 14027366537) (lf 14027366537)) (node (lf 68726792478765) (lf 1130534357749841932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10035244958226898321416) (lf 3178857) (lf 7305703363693911605260) (lf 10035244958226898321416)) (node (lf 12282388627) (lf 918833285130780688) (lf 9076870037741356564528) (lf 12282388627)) (node (lf 62128917192781) (lf 9298167915131978907694) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 1130534358420930582) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269899) (lf 105564055535644) (lf 9076590795872761413646) (lf 1269899)) (node (lf 466999) (lf 94566053412892) (lf 466999) (lf 466999)) (node (lf 2056415) (lf 9298077853035035983936) (lf 2056415) (lf 2056415)) (node (lf 135805189939383) (lf 1130538758212337712) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1089541) (lf 3490065) (lf 6493893499862860808200) (lf 1089541)) (node (lf 10920724719606016802824) (lf 918839888039215168) (lf 8781478923887937257494) (lf 10920724719606016802824)) (node (lf 12953575601) (lf 819742001653530654) (lf 12953575601) (lf 12953575601)) (node (lf 15638241445) (lf 1130493675550572552) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 3293509) (lf 8781532959386884407304) (lf 42334217707533)) (node (lf 131403519221903) (lf 138546787582019) (lf 7231916401692590342182) (lf 131403519221903)) (node (lf 44535388921869) (lf 94566053691436) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900154029) (lf 1130512367651176462) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 3162487) (lf 8560172032700990390284) (lf 1220629)) (node (lf 134702322573477) (lf 105558351282192) (lf 9076861034940148318264) (lf 134702322573477)) (node (lf 14430150867) (lf 8855355988668131672116) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 936838887815544859) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14966579351) (lf 774706001822973982) (lf 6493929535256949604372) (lf 14966579351)) (node (lf 12886417588) (lf 1008906378532012060) (lf 12886417588) (lf 12886417588)) (node (lf 8389369933) (lf 9298167925027583557696) (lf 8389369933) (lf 8389369933)) (node (lf 8121032761) (lf 891820488761327684) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 6124994647185017716744) (lf 11074183301)) (node (lf 26941055082509) (lf 1135012667535679552) (lf 7231871364596804927524) (lf 26941055082509)) (node (lf 46734412128261) (lf 8265096195010743402526) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 1130533257969762312) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226315) (lf 3440975) (lf 6051171644292049518604) (lf 25839664226315)) (node (lf 26941189365777) (lf 774706000279355408) (lf 8560181054193896308774) (lf 26941189365777)) (node (lf 130306155323589) (lf 810743598491795502) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 1130500273425743892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3691175955) (lf 3473791) (lf 8559955861018387841038) (lf 3691175955)) (node (lf 1499191) (lf 131948912164880) (lf 8781713156148537688168) (lf 1499191)) (node (lf 9003002017000365523092) (lf 9298167918430513791028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 1130511269750145062) (lf 16309182643) (lf 16309182643))) (node (node (lf 1400995) (lf 878297596391964716) (lf 7674638249566820237332) (lf 1400995)) (node (lf 1564843) (lf 1135019264605519900) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 1008918474770874444) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 1130531063107223622) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 8781388844198808289288) (lf 10134560903)) (node (lf 97318390243469) (lf 123151745400899) (lf 7231952429390097743908) (lf 97318390243469)) (node (lf 12027736550504384708614) (lf 783720898397323308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 1130494775330652172) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 783713206178758790) (lf 3391835) (lf 8707538819708075819020) (lf 783713206178758790)) (node (lf 106114751783085) (lf 94563234840592) (lf 8560172052492199690288) (lf 106114751783085)) (node (lf 44535523106831) (lf 9298077843139431333934) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268718) (lf 1130493676490096662) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 963870385950048390) (lf 5234778128) (lf 8560027918612425900046) (lf 963870385950048390)) (node (lf 135802102669463) (lf 138546787581968) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843413) (lf 954863184614424630) (lf 1843413) (lf 1843413)) (node (lf 139104664330421) (lf 1130504673351368752) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6912663591) (lf 94568939716652) (lf 9076734914359372414996) (lf 6912663591)) (node (lf 4094074909) (lf 123153356161052) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 131949449314382) (lf 876647) (lf 876647)) (node (lf 8389599329) (lf 1130538760359821392) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1335429) (lf 3358987) (lf 6493884492663606050824) (lf 1335429)) (node (lf 7046897703) (lf 954862087988478004) (lf 8560036930209727168534) (lf 7046897703)) (node (lf 516127) (lf 9297942726354516951070) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 1135030259722158176) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3440955) (lf 9076590792574226530312) (lf 13624254603)) (node (lf 61026049777679) (lf 123156242038880) (lf 9076689887159191650340) (lf 61026049777679)) (node (lf 1908945) (lf 9298023798844391161900) (lf 1908945) (lf 1908945)) (node (lf 62129722466349) (lf 1130485979371716622) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090457605734408) (lf 3244397) (lf 8781442889593360089100) (lf 10035389090457605734408)) (node (lf 1482805) (lf 1008905279020367888) (lf 7674737348549831868472) (lf 1482805)) (node (lf 12396716473473078771788) (lf 7084369478396991160372) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584161873) (lf 1130538756467507222) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478164980977407000588) (lf 112163272884252) (lf 8560117990604973473806) (lf 10478164980977407000588)) (node (lf 4362543157) (lf 1008901980485435420) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1080969471202017344) (lf 1728667) (lf 1728667)) (node (lf 1112522164304265398) (lf 1130512370469748792) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 8559928836122088685576) (lf 1409392645)) (node (lf 3020251147) (lf 105558351306816) (lf 9076680872263355498518) (lf 3020251147)) (node (lf 12953526449) (lf 8265006123018195828766) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 1130500272620437512) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 8560226073697495678984) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 95660598853648) (lf 8707655927592038826022) (lf 105015105872015)) (node (lf 44535388872717) (lf 8855401020266358947884) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 1130531059349127182) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3557007381) (lf 3449251) (lf 8560226075896518934540) (lf 3557007381)) (node (lf 134702859493557) (lf 105561169854480) (lf 8707908145663846449220) (lf 134702859493557)) (node (lf 16309182611) (lf 98964100202548) (lf 16309182611) (lf 16309182611)) (node (lf 8892402629997261095088) (lf 1130531060825522212) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15101075615) (lf 819744752982736926) (lf 6789140490831622602772) (lf 15101075615)) (node (lf 499739) (lf 954868679756480540) (lf 499739) (lf 499739)) (node (lf 15101305037) (lf 1008918473160114252) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 1044942876092203076) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3178789) (lf 7674521149379438624776) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 954875276826345507) (lf 8707610890496253411364) (lf 90671650296583557193433100)) (node (lf 11953940565910645915652) (lf 8855401012569777553438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1130537656016338952) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 3244369) (lf 8559928838321111941132) (lf 43432789811215)) (node (lf 7583703087) (lf 918821190502694928) (lf 8707908129171172032550) (lf 7583703087)) (node (lf 121509793800333) (lf 819750797746552878) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 891797948303196180) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691175943) (lf 86865915133968) (lf 6124994650483552600078) (lf 3691175943)) (node (lf 93696104730989123407855654) (lf 1080980466318344208) (lf 9076897092324469669996) (lf 93696104730989123407855654)) (node (lf 12618104422856248672326) (lf 7822284278442500816950) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306159701) (lf 1130517866820010022) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3020201989) (lf 864785697394393132) (lf 7231952420594004721684) (lf 3020201989)) (node (lf 1466523) (lf 131948912164892) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1135019264605880396) (lf 15101321431) (lf 15101321431)) (node (lf 1720439936224313406) (lf 1130534361642156102) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 6789149491433807593480) (lf 11208351879)) (node (lf 130304007577741) (lf 138551552344142) (lf 8707691955289546227748) (lf 130304007577741)) (node (lf 15503777927) (lf 7527082324569524437036) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 1130504670935449612) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988614) (lf 3539291) (lf 6789140486433576091660) (lf 95668115988614)) (node (lf 105564995961004) (lf 1080958476085461008) (lf 8707755012281399296048) (lf 105564995961004)) (node (lf 43435743043599) (lf 1080959575597367342) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 828747553654112278) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825393685) (lf 123151745310736) (lf 6494001589552452780046) (lf 3825393685)) (node (lf 135802505322663) (lf 86866653331484) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 9298122883533751631926) (lf 761931) (lf 761931)) (node (lf 1103514964915290292) (lf 1130512369932877872) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 127005875364007) (lf 1135014320024813612) (lf 9076861015148939018260) (lf 127005875364007)) (node (lf 8389107741) (lf 138546787581980) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 963886876543598676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389402689) (lf 1130534363923857512) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 8559919828922833928200) (lf 1335431)) (node (lf 7046832165) (lf 98966986227764) (lf 7674638250666331865110) (lf 7046832165)) (node (lf 12819292335) (lf 810734802398773278) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1130480481410842632) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 8560117987306438590472) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 1135030262339436640) (lf 9002947946860493013028) (lf 97318524510375)) (node (lf 1044949476048404616) (lf 8265060173910305767468) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 110016824881924623630630956) (lf 1130494775464869902) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5570207763) (lf 3285391) (lf 7305739392490930634764) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 918834384642424848) (lf 9076689898154307928120) (lf 93091568025198314593337380)) (node (lf 12396716473473078755344) (lf 7822284277342989189172) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507192107241) (lf 1130500274499485732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 123158389325852) (lf 8560226076996030562318) (lf 1302559)) (node (lf 532537) (lf 954862082686615580) (lf 532537) (lf 532537)) (node (lf 1810525) (lf 8855392024062220468288) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 1130531062167699512) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 6051198663690790535176) (lf 4630814725)) (node (lf 15772000427) (lf 1008913531800387648) (lf 8781695096670051434518) (lf 15772000427)) (node (lf 614467) (lf 8855355976573503766558) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1130511267736879112) (lf 1892455) (lf 1892455))) (node (node (lf 94567463469188) (lf 3375437) (lf 9076734907762302648328) (lf 94567463469188)) (node (lf 7010555477762724118670) (lf 112155286536208) (lf 7305739406784581795878) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 1008900882584829996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 1130534357884059662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 3416479) (lf 8707908114877520871436) (lf 46732801187861)) (node (lf 134702859460773) (lf 963882476215304208) (lf 8781695123058330501190) (lf 134702859460773)) (node (lf 51132995510293) (lf 8855392017465150701620) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 1130534359360454692) (lf 1990771) (lf 1990771))) (node (node (lf 15033958558) (lf 1008913529518686238) (lf 8560027921910960783380) (lf 15033958558)) (node (lf 352283) (lf 105561169854492) (lf 352283) (lf 352283)) (node (lf 16980353229) (lf 8265096220299510841420) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366077) (lf 1071964473856475204) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 9076473698983914684424) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 1080976068271767587) (lf 7231916400593078714404) (lf 90673421238057828838834188)) (node (lf 117111747289221) (lf 1008893186003435550) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1130481581190922252) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3424597) (lf 6051198665889813790732) (lf 43433863667727)) (node (lf 7583703085) (lf 1008893184392282128) (lf 7231952435987167510576) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 8265006131814288850990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61029808201775) (lf 1044920335634071572) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 100615985488019) (lf 107214061027344) (lf 8559964868217642598414) (lf 100615985488019)) (node (lf 101717107957927) (lf 1080981565829988368) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038103) (lf 7896125297933001785398) (lf 14967038103) (lf 14967038103)) (node (lf 66528305913909) (lf 1130533259983028262) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125905692565637) (lf 94568939372588) (lf 8707691946493453205524) (lf 125905692565637)) (node (lf 2056347) (lf 1008922871206674460) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 1135023662652096590) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1024065) (lf 1130531063778312272) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 8707610875103090622472) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 116559172272212) (lf 7305793448880598712356) (lf 6936768500368374268044)) (node (lf 13356277897) (lf 8264952087519248678956) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 1130512367516958732) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 3440993) (lf 8560027917512914272268) (lf 44531361898509)) (node (lf 131954281685164) (lf 918829986595848208) (lf 9076734929752535203888) (lf 131954281685164)) (node (lf 100949364644900102929432590) (lf 8855392014166615818286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211049) (lf 891797948437413910) (lf 7584211049) (lf 7584211049))) (node (node (lf 153935386165268) (lf 10939727888) (lf 8781397854696597929998) (lf 153935386165268)) (node (lf 9076653869361651925142) (lf 1080950779503951900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 1080963974181027894) (lf 680011) (lf 680011)) (node (lf 8121147479) (lf 1130531061630828592) (lf 8121147479) (lf 8121147479))) (node (node (lf 1035927981531652258) (lf 918829986596020270) (lf 6493992586751244533782) (lf 1035927981531652258)) (node (lf 12685058221) (lf 7822194193255813709854) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 9298167936022699835476) (lf 1876163) (lf 1876163)) (node (lf 7584096321) (lf 1130534364192292972) (lf 7584096321) (lf 7584096321)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 1130537662861443182) (lf 286725)) (node (lf 3825524773) (lf 1008913530592428078) (lf 8560027923010472411158) (lf 3825524773)) (node (lf 4362592303) (lf 6641611579735509680158) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1008923972329013334) (lf 1892515) (lf 1892515))) (node (node (lf 139273) (lf 3424565) (lf 7231916385199915925512) (lf 139273)) (node (lf 8707709976289488437388) (lf 117658683899990) (lf 9002893903664964468772) (lf 8707709976289488437388)) (node (lf 15637995657) (lf 819749698234925100) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 1062934733606715404) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3195235) (lf 6494001588452941152268) (lf 44531361882121)) (node (lf 12282405043) (lf 1080959575597105168) (lf 8781713125362212110384) (lf 12282405043)) (node (lf 62128917192783) (lf 9298122879135705120814) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 1062934734277804054) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 221195) (lf 94568939094044) (lf 8560081961807954444302) (lf 221195)) (node (lf 3825655861) (lf 94563234840604) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 8265060184905422045248) (lf 2056413) (lf 2056413)) (node (lf 7986667575) (lf 1098975076504469552) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3408145) (lf 5534662808028219293704) (lf 1335443)) (node (lf 7046897713) (lf 1080963977066709046) (lf 7674674279463350894614) (lf 7046897713)) (node (lf 11806208975238779568176) (lf 7896026205547059920926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 698140414741495816) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217674763) (lf 3195205) (lf 7305793433487435923464) (lf 42334217674763)) (node (lf 131403519221927) (lf 131954482544752) (lf 9076843009546522525732) (lf 131403519221927)) (node (lf 1053954476615417994) (lf 963864884029276204) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 882790748645785614) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 3195253) (lf 9002839847275296391180) (lf 14161207443)) (node (lf 101716973740181) (lf 100063611633680) (lf 8707908139066776682552) (lf 101716973740181)) (node (lf 131956429430988) (lf 918833285265195060) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507191877809) (lf 891802890870751259) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613777399822) (lf 138549404860444) (lf 9076842997451894620174) (lf 10551960982613777399822)) (node (lf 105565532897460) (lf 1135006070465789980) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 9298122889031309770816) (lf 6241820749) (lf 6241820749)) (node (lf 8121131113) (lf 1130537659237564472) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 8707529810309797806088) (lf 10000375941)) (node (lf 26941055131685) (lf 105561169879104) (lf 9076897045045469675542) (lf 26941055131685)) (node (lf 1728707) (lf 1080950779504345118) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1044920334828765192) (lf 7986864231) (lf 7986864231))) (node (node (lf 112161729912964) (lf 3539277) (lf 9076861008551869251592) (lf 112161729912964)) (node (lf 8781505959233624260750) (lf 131948911755280) (lf 9002839861568947552294) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 7527082325669036064814) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 747682760227078164) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 116560313360516) (lf 3359103) (lf 6493920524759159963662) (lf 116560313360516)) (node (lf 9002839869819446395028) (lf 116553870327824) (lf 8781713142954398154832) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 9298122882434240004148) (lf 16443416773) (lf 16443416773)) (node (lf 16443662515) (lf 828753601303609382) (lf 16443662515) (lf 16443662515))) (node (node (lf 417827) (lf 1134993975838007326) (lf 9002758786880050085908) (lf 417827)) (node (lf 1548443) (lf 1008918473160097820) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 963882478497087564) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054703804) (lf 936857584546742342) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 7674584199774221926408) (lf 4764917767)) (node (lf 95119232770189) (lf 116561319460942) (lf 8781442902787499622436) (lf 95119232770189)) (node (lf 12027736550504854511682) (lf 6641611587432091074604) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 738675560435449868) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044522893318) (lf 3490135) (lf 6051207673089068548108) (lf 81605370723245044522893318)) (node (lf 7583703057) (lf 810742494416699408) (lf 8781478938181588418608) (lf 7583703057)) (node (lf 61028331806795) (lf 7822338317239982850094) (lf 61028331806795) (lf 61028331806795)) (node (lf 131957436268774) (lf 1130534358286712852) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 819742003734659206) (lf 107215269134352) (lf 7231862345302922264590) (lf 819742003734659206)) (node (lf 135802505339063) (lf 1135030259721961488) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101255893) (lf 100063611830326) (lf 15101255893) (lf 15101255893)) (node (lf 139104664576213) (lf 1107976778201088038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8560226080294565445652) (lf 8412526040113556504708)) (node (lf 4362575901) (lf 117655797940252) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 1080987063388209230) (lf 876645) (lf 876645)) (node (lf 925761) (lf 1098992668690514000) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 5534653800828964536328) (lf 1106053)) (node (lf 3288653833) (lf 819754099167117364) (lf 6494001593950499291158) (lf 3288653833)) (node (lf 516151) (lf 8264925058224903012382) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1135024762164019286) (lf 1990851) (lf 1990851))) (node (node (lf 80396297311661228071944203) (lf 3506487) (lf 8707655911099364409352) (lf 80396297311661228071944203)) (node (lf 61026184060943) (lf 1080987063388209219) (lf 8707755005684329529380) (lf 61026184060943)) (node (lf 1908933) (lf 7896071249239915102252) (lf 1908933) (lf 1908933)) (node (lf 59930564993069) (lf 1130537656284774412) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10035389073414974177288) (lf 3211625) (lf 7674638245168773726220) (lf 10035389073414974177288)) (node (lf 16308953267) (lf 98961281417232) (lf 7674728341350577111096) (lf 16308953267)) (node (lf 53331750395921) (lf 1080959576134516782) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194641) (lf 1098963531296833558) (lf 7584194641) (lf 7584194641))) (node (node (lf 33537050976269) (lf 105557613084700) (lf 7231952417295469838350) (lf 33537050976269)) (node (lf 8120639543) (lf 864786790262095900) (lf 8120639543) (lf 8120639543)) (node (lf 1826971) (lf 954868679756595264) (lf 1826971) (lf 1826971)) (node (lf 135805928259798) (lf 882806692436803640) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 872488965) (lf 3522833) (lf 6789041405042750504968) (lf 872488965)) (node (lf 10920940896786848202760) (lf 918839882200670272) (lf 9002839852772854530070) (lf 10920940896786848202760)) (node (lf 106115557171377) (lf 9297978755151535980574) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443613413) (lf 747682759421771784) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3342661) (lf 7674737322161552801800) (lf 42334217805837)) (node (lf 96218744414351) (lf 138551552344184) (lf 7305703377987562766374) (lf 96218744414351)) (node (lf 59928551710789) (lf 8265096202707324796972) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 936833944174329870) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946329107) (lf 3252619) (lf 9076680866765797359628) (lf 1946329107)) (node (lf 134702322573461) (lf 954868679756480528) (lf 9076870042139403075640) (lf 134702322573461)) (node (lf 16309199059) (lf 918833288083767348) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 936838892849070116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819095695) (lf 878296495940796446) (lf 7674521155976508391444) (lf 12819095695)) (node (lf 516157) (lf 100063611633692) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1080969471739166784) (lf 6241755165) (lf 6241755165)) (node (lf 13872496543863466164280) (lf 1130512371275055172) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 6493929528659879837704) (lf 13221666949)) (node (lf 59926672416805) (lf 1135014321366990912) (lf 7305658340891777351716) (lf 59926672416805)) (node (lf 11953940565911115702338) (lf 8855392005370522796062) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 1071941932593037320) (lf 6912794663) (lf 6912794663))) (node (node (lf 43431850270731) (lf 3457359) (lf 6124958620587021942796) (lf 43431850270731)) (node (lf 62125695688749) (lf 783713199668314128) (lf 8560226090190170095654) (lf 62125695688749)) (node (lf 114912724033677) (lf 819750794927980590) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 828747553519894548) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 3506559) (lf 8781316789903305113614) (lf 5838659603)) (node (lf 31339772796967) (lf 8053702672) (lf 9076861061328427384936) (lf 31339772796967)) (node (lf 1761367) (lf 1080962874669400116) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 891803996086911014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1466531) (lf 810742501865848876) (lf 8560081965106489327636) (lf 1466531)) (node (lf 1564827) (lf 116553870327836) (lf 1564827) (lf 1564827)) (node (lf 778319) (lf 9298167931624653324364) (lf 778319) (lf 778319)) (node (lf 974959) (lf 1062958374113345606) (lf 974959) (lf 974959)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 9002749773083725561864) (lf 11208302727)) (node (lf 130304007577765) (lf 123158389325902) (lf 7305739405685070168100) (lf 130304007577765)) (node (lf 98531217821735768159698950) (lf 7822203208151649861676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145191) (lf 792718755963994124) (lf 16175145191) (lf 16175145191))) (node (node (lf 86871016292486) (lf 3440987) (lf 9076473701182937939980) (lf 86871016292486)) (node (lf 132503030849709) (lf 954857684640038928) (lf 8707746005082144538672) (lf 132503030849709)) (node (lf 52232238784527) (lf 954858784151945262) (lf 52232238784527) (lf 52232238784527)) (node (lf 131957436235950) (lf 747682760361295894) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 963870386419851398) (lf 13086867472) (lf 8707601871202370748430) (lf 963870386419851398)) (node (lf 100617327796375) (lf 774706000279355420) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034138836) (lf 8265105215404137693238) (lf 15034138836) (lf 15034138836)) (node (lf 1135041812513980628) (lf 882802294390292528) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 30239724199943) (lf 94566053601324) (lf 8781695095570539806740) (lf 30239724199943)) (node (lf 8389107765) (lf 1135030259721961500) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 1135039055815114830) (lf 942183) (lf 942183)) (node (lf 8389599297) (lf 1062977065811017832) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1597573) (lf 3457291) (lf 6789032397843495747592) (lf 1597573)) (node (lf 7046750217) (lf 1008905283517022260) (lf 8781397859094644441110) (lf 7046750217)) (node (lf 12953575607) (lf 7822230222052832739358) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 1135039055815180400) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3473723) (lf 7231952413996934955016) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 123153356161091) (lf 8560226089090658467876) (lf 91276186993368266130636814)) (node (lf 1712265) (lf 918828887218683948) (lf 1712265) (lf 1712265)) (node (lf 68726792429613) (lf 738675560569667598) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1204243) (lf 3309933) (lf 9002803818478277361676) (lf 1204243)) (node (lf 64324987412517) (lf 1080962874132037648) (lf 8560181064089500958776) (lf 64324987412517)) (node (lf 12396644407632502292496) (lf 8264961099116549947444) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584161841) (lf 747687708499165220) (lf 7584161841) (lf 7584161841))) (node (node (lf 10478164998020038606868) (lf 13086867484) (lf 8781478919489890746382) (lf 10478164998020038606868)) (node (lf 466997) (lf 1080959575597105180) (lf 466997) (lf 466997)) (node (lf 2056395) (lf 105561169969216) (lf 2056395) (lf 2056395)) (node (lf 135805122822326) (lf 936849887965347896) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 8781289765007005958152) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 107215269249088) (lf 9076689879462610255894) (lf 90068884478223274941366282)) (node (lf 869299194305118384) (lf 918821190637289502) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 828747552714588168) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136398098436) (lf 3260743) (lf 8707800026287440527368) (lf 81000834017453136398098436)) (node (lf 131404458746023) (lf 98959536390160) (lf 8781442903887011250214) (lf 131404458746023)) (node (lf 59928820162573) (lf 963864886311043116) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 1062934733740933134) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704491029) (lf 3187075) (lf 8781587004781436207116) (lf 5704491029)) (node (lf 101716973625493) (lf 1135012667535654928) (lf 8781695121958818873412) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 1135006070466002996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919390896) (lf 1062939682415673380) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1573022) (lf 918821190502998046) (lf 7231862348601457147924) (lf 1573022)) (node (lf 516147) (lf 963875879145439260) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 1080976068271784012) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1130531062973005892) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 8559964864919107715080) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 963882483530252364) (lf 9002758795676143108132) (lf 90673421238059478307651620)) (node (lf 97926681115943859833552900) (lf 963857189729648670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 1107970729612066824) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863553039) (lf 3342673) (lf 9002650696090946486284) (lf 43433863553039)) (node (lf 35737416622097) (lf 86866653331472) (lf 8781695105466144456742) (lf 35737416622097)) (node (lf 130305886822541) (lf 7527136368864564609070) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 1130512368053829652) (lf 7449960527) (lf 7449960527))) (node (node (lf 5838921751) (lf 94568939094032) (lf 6493929531958414721038) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 116556286296080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996332616565440534) (lf 7896071254737473241142) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329415253) (lf 1044926383417786406) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274414894044026257412) (lf 864785690951942188) (lf 7305739396888977145876) (lf 88255274414894044026257412)) (node (lf 2056371) (lf 8053702684) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1008922871206674510) (lf 15101321375) (lf 15101321375)) (node (lf 1024121) (lf 1130537660177088582) (lf 1024121) (lf 1024121)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 7305658325498614562824) (lf 13355835527)) (node (lf 103915460010125) (lf 963886874261880899) (lf 8781478931584518651940) (lf 103915460010125)) (node (lf 1035945575395639430) (lf 810742496161595436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960491) (lf 882790748511567884) (lf 7449960491) (lf 7449960491))) (node (node (lf 783713206178758790) (lf 3318163) (lf 7231862344203410636812) (lf 783713206178758790)) (node (lf 1080969475564880044) (lf 94566053412880) (lf 8560226095687728234544) (lf 1080969475564880044)) (node (lf 61028197523471) (lf 95665565319214) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211053) (lf 1130504671606538262) (lf 7584211053) (lf 7584211053))) (node (node (lf 3825393673) (lf 123158389325840) (lf 6789149494732342476814) (lf 3825393673)) (node (lf 135801968320663) (lf 954849988058529820) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 8855446061760190873654) (lf 761883) (lf 761883)) (node (lf 1135041811574325428) (lf 936845489918836784) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 127005338427527) (lf 810743601377476654) (lf 9003083046053221351444) (lf 127005338427527)) (node (lf 12953559221) (lf 6420241643651337650206) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 9298122900026426048596) (lf 1892581) (lf 1892581)) (node (lf 8121098337) (lf 1130537662458789992) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 8707493781512778776584) (lf 1597575)) (node (lf 3825508361) (lf 1135006073083625524) (lf 8560081966206000955414) (lf 3825508361)) (node (lf 12819292319) (lf 9297969747952281223198) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 698136016694919176) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3440961) (lf 8707691939896383438856) (lf 1155085)) (node (lf 97318524510351) (lf 1135030259721961539) (lf 9076734923155465437220) (lf 97318524510351)) (node (lf 5302231115) (lf 8855355984270085161004) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 792718756098211854) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 3309935) (lf 7674674273965792755724) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 100060793061392) (lf 8560226100085774745656) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 7896071253637961613364) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107217) (lf 828752501791981604) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 34636696838159) (lf 131952334995484) (lf 8781587005880947834894) (lf 34636696838159)) (node (lf 8120705081) (lf 963869282075574300) (lf 8120705081) (lf 8120705081)) (node (lf 6510321749) (lf 954868682172563520) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393785) (lf 1062950677531951160) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 6124985639985762959368) (lf 9463472261)) (node (lf 11745452171) (lf 1080969474624847936) (lf 9003056025554968707094) (lf 11745452171)) (node (lf 680003) (lf 918821193455861790) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 891797947497889800) (lf 7449944167) (lf 7449944167))) (node (node (lf 112159649513604) (lf 3391821) (lf 8707908112678497615880) (lf 112159649513604)) (node (lf 8781505959783715651750) (lf 5234720784) (lf 7674674288259443916838) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 9298167914032467279916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 1130537656418992142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 98966046916740) (lf 3441021) (lf 9076842996352382992396) (lf 98966046916740)) (node (lf 134702322458773) (lf 1008918473160097808) (lf 9076861042636729712710) (lf 134702322458773)) (node (lf 64327135043605) (lf 954862085102796852) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1107975678689460260) (lf 7986913395) (lf 7986913395))) (node (node (lf 1835200) (lf 1080950779504255006) (lf 8781388850795878055956) (lf 1835200)) (node (lf 11584834534455200006170) (lf 1135012667535654940) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1135030266232471756) (lf 8855392030659290234956) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14020088509751603462204) (lf 1130534361507938372) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1543626759) (lf 3326247) (lf 6125057697579801018376) (lf 1543626759)) (node (lf 90673421238059478307602444) (lf 1080976073842098252) (lf 7305703376888051138596) (lf 90673421238059478307602444)) (node (lf 8412670172895966150788) (lf 9298167906335885885470) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 666609712476880908) (lf 16577781959) (lf 16577781959))) (node (node (lf 81604190059559036492267526) (lf 3539285) (lf 6493920523659648335884) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 1080950779503951888) (lf 7305739412282139934768) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 8855301942174068244526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 1130531059751780372) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171532435) (lf 98966985670672) (lf 9076473702282449567758) (lf 118208171532435)) (node (lf 101717107957911) (lf 117655797940240) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650887) (lf 8265060179407863906358) (lf 16577650887) (lf 16577650887)) (node (lf 68727329169461) (lf 1071947981182058534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810742502000967812) (lf 107213927071788) (lf 8781478922788425629716) (lf 810742502000967812)) (node (lf 9224227824150015983770) (lf 1080980466318344220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 1008923970718318670) (lf 1843423) (lf 1843423)) (node (lf 991345) (lf 1062963871671484496) (lf 991345) (lf 991345)))) (node (node (node (lf 7305658333200028598407) (lf 3244337) (lf 8781397851398063046664) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 116556286296131) (lf 7674728330355460833316) (lf 8707709976289488486564)) (node (lf 1712327) (lf 8855247897879028072492) (lf 1712327) (lf 1712327)) (node (lf 16040943819) (lf 936833944040112140) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 3473761) (lf 8707601870102859120652) (lf 26939175854089)) (node (lf 1466419) (lf 95662746484752) (lf 8707908134668730171440) (lf 1466419)) (node (lf 1712209) (lf 954858786567913518) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 936833944711200790) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 153935386165256) (lf 13087211536) (lf 6789194530728616263694) (lf 153935386165256)) (node (lf 9076626847213796245654) (lf 86869471903772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955020955674) (lf 9298239977124063477814) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8121147447) (lf 1062946279485440048) (lf 8121147447) (lf 8121147447))) (node (node (lf 1035923583015338118) (lf 918841538044854318) (lf 6789140491931134230550) (lf 1035923583015338118)) (node (lf 16980091061) (lf 8264916051025648255006) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 1080980466855444564) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1099008061853302892) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p38628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a741ef94b921f64ea4315927f0976114c45688a511ee24dc42e87ff116207c42368289029e0034a349420a97703c48b553a98ce61bcc392848f253649fc3dc867509764ea2a5cc0470126098c05e54a380ba10ec0e5865727be08040ff920506d60d8c94f8381116624e4453843b293205cc8dd949f292e3cc47978453095212ec87d8047028e05049b580210189524e945805d0876084c112925124c2072c32b81ff2926528c144929b0cea192423588b911ee247c37b86e0a96f189c33954b58cf21b1aa59c28d0dc152c61b58200a95f10e40198454a95b1c7432886eaa9571f3c94d94a98e3a4eeaa53c82d1095529612083dea947524c152929b09ee45aaa10d42122d5528632b93dea93f14e42a4845524fd527632b949b83960802a4cc033292f123c93f5495808e031aa49c2a727b9524639f8788a91f003c00d948d8a920502a45d47f29131e9c94e548784e2098c1ef5485a8ea0db42b18792a9074e74459548182ee4812a3fc00f003651f62a5833b028951ee21a83aaa8f323dc42e5471917251c433654778b16136aa3ac7a1253d51ce30486e88abb1824378455b8aba156c2cd547191ee2442a37d401121951b6304876e82b7056c0bb819d24e251ae21a81b6870319342a9846c86ff0dfc1e58380a8d3017c046800ca8cf1dbc18586cca8cb24bc41054638026003c0b35461801e05a21a5c6110c060a9403a81fe868f0d2c1e18346a73701f49cd416f807e022400c80c082d705bc00d816aa8bf0e4ca2d545d839201240ef545b87420e746915115823e04fa3bbd111221e1bfc88a47738ebe1d6c5f046cd8eee17ec3b946c98d9a17e436454598a3e16d42724941928221b6491886ca8af1d6c3ae8da090e3228c438545584660a62a29c63903cd514633c86e8a89f024405e544d883a0de2a25c11f02d151262fc86e8a88b142ca225447917e24f4465544581ae1b548cf54438a16144c2888db4a88302b45e3543f8c624e32a1ec11f028950ee33c86caa87302440764797812203023c9c7930c061e5aa1bd2f925f61bd497b44c38832130a446c935111950d613f8287047602faa19c091017d50c60c680bea85f14bc3a7542d9272249aa15c09101dd50a60e6823b0055509e00e8612a84b193ca11c43b08d5508604580f0a83f10ec034846c92532474494541d860e0f7aa0dc04f028150660e5865d0c25505e02d805d25995056093855b0a6d504e32e806f03fd50461458afea81f503c58d87591621503e3ad875d16b121fe497887ea81b500446853d980364f62a05c79d1fd9502611c82bc91bb24d446e54078c261ecc3a4859a8c3b070401b861d03ad5016328867290ab003442a89370ffd24ce0e0939903ad20364068932a80710e422944678876119aa00c93711614ffe2c4859909b94fde3d993f6a7fb0ca41ef53fb8872186c22953f984ca0f7a9fbc7450b354fd63b687c8818f047c0a040c38186004406353f3830a10340a881a4a7e3061420880dd034d4fbe290873a898708e417682c2897b12f42ba84c2a7db17340c2815303464fae2ac88e510994fa63ec87d71c214f9e3ec8c5aa7cb4f946d487d91b594f963f387dd1c251f2e2de87caa7c71ec43e487cb0e8618bc30941438286004c0a340058016001425a80b2a7c30724021863706720792402c00d100a200a41bc935106d4f7e0e5836904014f760e5865703fd4f6e3148672a7b3008407753d7861e0f7a9eac30706f54f4e0d580ed004205a29e8d357179602b45c6492b88820724028802a867b0cb419e83de923324dc48c4809901224aa75dcebd1d76166a9e7c8f711594f360d580f2a7971d0c3ca53c982420f7a9dec1ab277902760c6809ca78f0a8c14e83dea78b026407753c38c7e190498653c18cb6198c15f53bf883210da407c80f109d4ef6077802102cd4eee33c86e6a773198410042038396080a9dbc12502cd4ed608f8166a76708e416153b18cbe11de2218476a75f110c3318476a75b16d428f84dca75722a440dc92f103523264a488c8a753114c473869a922b24bc48a53a7a74e384c35c8cbea74f1ad43608cbaa74b16d426e53a38b6e4e861ff939f8f621f2a9cec939114d4e6e331820091cf245449788a891c3252447048cf905a23ea407c80f119d21a649e886891cb2034472488f91ce24044475399915a23dc42b539787f24dfa9cac887126a21029b0c5f526c222929c9c8a71272243a9c8c189031a03ba9c7d387271b19e4362538b84720afa9c4c6030c121b9a9c3c5f70bf21b9a4a1d35f12854e1632c8790a7070f4c1635381839a073c1ef537f84720a0a9bec4a50b354dee3d884010d821f329bcc01101dd4dde03980eea6eb203c4158110907f2274416c93d107d2046408882c910b24f44425373888a111c2cd53718a5215129b7c5290ab14db61929368a6d70c1c9b4c23907fa0f7a482c1830b62065a409c81311c21562377c30106ad1bb649b885881eb1bb430086ee81e703cc00c80f49003200448285f4a6cf0a644a6c94d10f3248c43c4873929221ca49dc93d12754d9603580ee909325244244851920221424a3c949128d4d8e1fe827ea6c324dc482535f902221129aec183015206649adc11126b320fc49e8826a6af4d5c65080ab15ed4d5e05480af1685143625184da8a0f141c6e885011bd9141e283850d1b71) (ReplayFast.packedGroup 6 0x527c21a9519253e5404005801b001e51fc0a2929d062a186439f87630fb219b2005d06705ee08ac938821724a2540c93084352a324a7ca8080872516190c21d83270a9e11b445b891d106222d44978821117223dc4988911054645ac2f48289054e4a6c27b80e301ca002c0a8815a8bd3419c17b822b24e2085c928950324c210d4a8c929f039607fc32e94c08547072c15281fb05f60d3437987890bd219b2045d06705ee4a2c321843b064e153c23688b5125e208410b9251039608ac938950324c23cc47979511240a0da403c93df03f6197414482a3054a4a6c8b584f7010e0394071819d01160234a3193b729e10c9e17b90672516085c92881cb045649c4a819261064e0da403c820103f619741529505253645ac45a84f7125e2084a81926105ee419c10b925100f2072c115927106d207ec152916b05460a247988f2f02d605b40ce80210026049407280f929e343eca4380bc864f0bdc833821724a20c9c007801b240a54448dd928b087608ac938950324c2021421a9519253e53c41c0551986d60eaa1d2c1cb06d619840fe4327a40a4a2c21d82f720ce08ac938821724a252c494f8381116624e445395112376072ca8192610cce3cc47978085293e10d424e804f028e54640fd83a5064e4f1aa8cc2f720ce085c9288f2f1e62540c930822b24e254448dd928b087652c494f8381116624e44538085293e199c2a98803010e127402781472a26197494d88b5125e20841ae836303ea0f7ca5c90fb2a2a45ac27b808d14d20034a8bc14b01c1545604b80f0aa27072c10081ff06ba4f1a0a3c333028d54460b99066a963072ca5848db927a236a41fc83f084d543e330836b2795049e9fb859b024e14daa39d4730f1d543621c8454a98719f4a61550b87fe0f7aa84d501253d541e1b483aaaa0b0a94153916b29da4a6aa81d06704520bda9cdc1cb273553fe02d94ff03964942a80c7a105ed53fe02d805924a248149cdc369273553f63d682f6a9f701dc23b54b18cc252c2a7cc07d275d53d63dc8e16a9d3108c0db49139272244aa63c6230a7e1d92a4cc19d02d1207649b881c923724bc48d53a984a2188425d94cca52f06ac0b448ad8022531a448c94911220efa17bd29709060bda42dc43505f90bde94b849b05ed1a3e25480be8d131ee4651462b8c0219ca17bd29720ce5264344868f29d24944945864f2752083c930807322d6070c02a8f311e5e10d41d683ab060e0d341b282f706660f7c31581f110be226c45d94ed25361c9415082fa8c57498494b8289052a4a6c32887250d021baa17bc64f038610ec8dd82f703e2216c42f89391136229c45d94ed2536194439286730c2a18ac93f88ad08a90bde144829525361944392867305ee18a41fe8348a753419c902868f02e646eca3f929d293253a403f928b24a2193c0e1843b00aa083c930843507560d349d4846d116622e449c88f7122621740f8828905ea0bec12286f30e4a1cac94d94f525314ea634784352516153c2a993a9253d53de0e1834d29960e8c0f8828905e953d633a861f0f721a729d4d4f705f61cac94c8f2f1e621a3c1d582f5299643ec1b083ad0ca64a2c21d94f528fe1e3c94e861f0bf64ea2a7bc0eb036d53d632982f507fa0d24a79c7430f1d22b63158629115a49faa74d4e920cd53be27b94e529d953a603a916b00f2481434786572516015400e800f003652640b991bb28fe53bca79929d08760d341b5929f0c9a0e0439f94e8a9e710ec7988f2f07520eac0fe8327066610641ef82b1253653b4a78c8b31272229ca4f8140a9df153c2a9929f06d61e4a347c49b20ce49c4347807904264942a5fc6270cf21c74363549fa97e527aa76c64909ee508aa75c1cb27351a26344906709364a5aa74c8b911ee24c43cd8788a9cf508ca72c0e328ca22d2a71c6530ce553861e982bca9bf010404454dd8ce6184c12086e30585536e01f8088a9b30f1415e54d789ee1b82a5fc5490a9652fc93f54d58ac60db40b554d386da0eaaa68c435297206dc1d683ab083e533e199832707bd533633a869ea6c319d49b054cb86c20d9ca4354c9869a0eaaa63c1ab01dd531615293dca92f1814303802aa8f351e445c548189aa13242cd48ad8a7e4a72347d48124e11a2694b8689115a1a3ca4b54c3853e099404b8242915b22b4a4bd2990c42525aa5fc6232539524e3a383de86eb0dc41ba83de8d134a5c34488ad0d1f524c328868ea95710d417d49079272241c2fa54a38d861b1c3e193f8a92722b4a55929e915b189c32986730e564984112820f24e249441b5949a90132024456492d926e24b2344c4830d1151ee027943ca84322e437088f7123d1a269459299292649c434486510ca61a3e94d87cf253d1a2694c94a324a2083c930947b25325264a5192510c9e070c02e843b069a508494f94c30bf218ac314927f253a1cfc34488ad11ee242c42e85f503e219d43474689a53e4a7439f834d24a2193c0e1843b2532114c25d90fb0d1217d4483893910b652fc0f8868fa5360a2439286ea8d134a7494f92991e6219d4344868f0d164a6c392879b1c2e330420087c6a9874a64a51925128424a7c339872529831f3c94d54bf8c9e070c42d81f105120a548b594bd812203c2a10c34d2932193c0e1805d08763cc4797836d06c20d9c9028173237610d41d6833b0666)) (q (ReplayFast.packedGroup 6 0x1bec9d4438188760e02462c42328bd228e3d893f4832f060c0cb41a1830a06820d3c185034d075e0e081d68333060c0cc419b8306066a0c9c183032506560c18194889f10e422744518872114222bc43908ad06a60c281a8834b06140d241a3830a068a0f8c1c303e111b621d846c88d310ec234446f887611ba429c8a310a5211e4518846905f228c417489b9202231241dc901107508de44d82369017226c405480791ee201a45cc8f71171208e47b88228fff248c3ff48c39246230a431c92310c520ae491882a910f24d44434861926a2182449c93d1125205649e8814917f24f445f489592922252047c949011d22264a4888891ab24bc46a481992722062006c93700191d0649287408beb242c2fa48eb921217d22bfc8f50afd2266477857e912f23c42bf489591d615fa449c8ed0afd0efe44c83be90cb22541df4817912e0efa40ac893077d08de4328236811f205404747ff902e023a006c7ff0019201e403800c9017202c0064f2d8c9e01a4276942291e7018ca7648b180da536a457c1c928a522b60e59412914f1ecca17485f888e505242cc06928491f2e3d887ca908b17449f8483180f24f7a095c18b02551d3e3d9874e8487073412141ff839607fa0fec1cb03f9129e22284a683cf07240f341e5839207920f0c1c903c1078e0e481e283f7072c0fd445f8882117a342c7b50d091f263d887c88f8f1ec43e347c58f621f12189c1cf062514de223853683bf07240ef41b3831206ca3e6c7b10f9906b603c81ac900701e4a5045f3839a530a2dfc075298915462de937a8547018c034916081470f4c1e6837a8017154494580a300160a8c036806322d622b40444551890a002a29ec81d114914ee0ce80e4850f179c370428185020f1414342a380160a8c005920500ce1214945446b80e2022222ac6f50cd904c62bf83bf026223ca229c79d29210d7e04680e285ef008405e42a3890a028e1af927105ee028ca4282a2885f19e436142a381460bdca3a80a3240a11548dd817524e210bc930846b086a0eb41d5830706ce0a8c229916a88d710d41d682f7066a5222229c00b00d63cc479783df053e545215bd48328450a8e7978f31240a11548dd817524e2002c2179261086a0eb41d5830706ce4de415b92510386124493f803b253a046417b928b0c8610ec151889b1016217ca3494f721f50a8e945843b117622bca76845325360a8c41842b78146481422a91bb02ea0ada217d20508aa46ec0ba927101460bdc005842f24a2419ca3a4455814653f4005927100820bdca458088856f0adc938435fa9fa028a15bc00b20ce54220a7c04126d5028e005808101460adc1c2817f1066252447585f324c210d442291bb240a124493f803b253a0bdc945864308763cc47978f2d0756534c1d6836506be4a7c9bc86f30cda243c4868939126e229c458845508a611b4235853d0a76127c2a8857e814721148dd82b7253a028c17b928b0c86002c7988f2f02320844930843507560eb4248834d060e49fc01d814f0cda1bcc17d841d26f1053e0e182f72516190c21d800b121e243449c893710062164458800d03e211ac14485bf05ee4a2c321800b0112004401f90fb029e52ea9bcc2fb26d20bf2422c00b00822114902936b80da0222422c00b056e17cc930849124fe2114035916b2516028c94e81c305ee190c7988f2f086a53441d583ad21f600e40a7866d0de64a6617d82fd126310749b54845a9be002a0a7c43b121e243449c8937100622c4a34814f08d917ce051842f84220bda15bc2f7014608549384201908a0efc098c9011131028e92880a30261056e03781cb2826197415882b7040104c600591bb0082029e03780888147494417b928b0c86028c05388b911ee244492882f7253a19b40e5800b05ee1c5c37e926125360a9ca0940a78016419c94f806f05ee4a2c321843b08da0e042a7920506d210ba051c00b00de49c40ba9205035a49c494e8175240a002c03782f72516190c21d929f2532498424894db011249fc87d8011005a056c2a7846d116622e41c6839d127223dc4538803126211542298789026217cc00680a7011a028c57b916b166a0bb40d580eca53b002c17b861b092249fa94cc22705ed419e03794b0924f226c42f491d884206f245bc4a509c120c6390929884030804410c35d07bd1f0e03585e98112004407845bf81b616fa151c00b1e623cbc25484bb054643ea2dfc06b22d50c9e0368326885f002c193c16d00260222151d48702dd06b60e583772771056e005806d0112004c00b94db21f600ec17b861b0c8610ec7988f2f02d205b420f81ad03560dbc8b5815b116622e449c88f7114e244422984550cda12a425d85390a7e1bcc94c929d0c5e528c304867d0cf650541ef859b0f8617842df415b83965414a7681ff0cba4a6a045d3790111021640288b280170bdc833822b24e2002c02e94ff2515002e83382f7045649c4a8192611e5e3cc410b9251001601f43319513085e4e6c902817323760ccc1d6400b811646ec17b928b0c8610ec83383270a9e11b445a892f1042085c92881cb045649c4a819261001648141b4807927be4ed40fd865d033a0a24152929b22d613dc04380e48017419c17b822b24e2022c8dd928b0c8610ec193854f08da22e447b8911116624e449388a7042e4944a819261010a) (q (ReplayFast.packedGroup 6 0x9d477691ab0f4243fa8d5c8b511aa22cc9ce844f0a2a14e42ed856ea1ff12a4259943125523ce4a7b4f2b84ea1cc2776cf251e4653dc3d092888d4310d40318f2d1176249c32783ab069a07c414482fb052a0eb445a88d528ca13b4350833b1dda4a0c3d391029ddb1e9c94346a19e5a22d446a946511664e740e1806309da045c94190dd220200ec39093fb096643fa08bd39d00c610ec8db90f702320234a50880481bf3bb47758491240213bca6891ab2411036e79688b3273a018c276821509220adc936803f29b6186c00d80db27f6113c01d8539028246d206dc4a9096650bc0b740619e5a22ec49388b511aa519432781c300c613b403688b126d6004c022816d069a07c4335821505120a5415b843506da0bec03080fd0f424412030d36b008a22c403686a1282a146488084b30e4243fa002c117001603640028061090a4a32030d28f00c24ea42428f291e56480c3d6926f086a532406d91b929a243e407e929b0296037a06dc645087201840e1811900764a6c87c949f27f62294376800d01b607c29d4d28f090a3ca479592030f5a49bc21a94c9276e46e4a6893a921f14ede322843900c2070c08c803b253643e4a4f93fb114a22a4376800d11aa07c433580cd0a314ea607e94c2800b22c400280fd090a43e2904d209254712cc9fd5293a7f621762748518800b001408bc485249d00169478439089201b40e18061090a4a3487c93a9011a00e4a0a929b10ba045c10a800502da49bc020836d28fa4a543ce9292a51f1214a0940d989360362941c0fd295523de39294048d4301b4458936b21ee004c04693df02d10366005848501b23a5c74c916122da45a49d484910546459c30d945321f6433445893b722a624343769401042a0e048b29173086a0eaca7b83ac81b3121400584910d4213b403192a31e5a036445980fd273a23dc94091bda1fa00fca6d8019003646f49508275017946f62598621089e500c29c803b028246f247bc4ed00c64a8c7969401121a22d448d93a9290a51fc10a928f086a49f4941827505fa0bd43798721051219b494285e711ed51fe276806325463cb4a00890d01fa4ea493e90f6a547494c92686430c36508ca00890d276d0366350806309da4ea479688b51176519446a892701b251fc9409207295643f495180e502a207c2951c289052a4a8ca5192a109661c3c28c54ab811a12d40708517033a52462ed81b8a8ff1a8406c8f2d2802243445a94652752018c2769485042a4a3c21a947f28be0394144829505f652ec379861b0cd946ae01d91aaa8ff13bca6280e101ca0234144829521fe0bec3909100a51f49b493ec61b276d03667969401121a22ec49388b528ca22cc9d481c300c613b421d806d1162524406c948501c203940468289052a43fc88082150e4252ac15b46a1a51a493c93e864500c2085430d926f086a4a3c07e86a0a51f493c946864524fa085493784350c360184a609203298a037c350d0f929b64edc487890d12264e7437694c903e20a2417a82fb048a09d4379928f09661a849fd87b900764a4ca3f91b881bf023487d8039096a2294454881d1036037c05a8289048a0bd2a62c15316bd530e030853d02964a6aa60d27d0872493c03081c3251a191403688b126d643e40168041011a505442e8004a9774a0c94294a384ea1c8417c5209a40248249fd8275095205ba06cd39d00c2070c0ce816902d6512c08b834d03e2036440294a121ee00ec86e54a1a1f600d48db549f895212cc0b78275251d4a6e21c806103864a6a29ec08d0a7a43eaa4ccc4302a2358aa48c06d29b643f404680e1033a05a4a258117237a00d4405548b8b6e1f12a44c6170e1651c242ec0610386067406e816902d6045c1a6880710ba07c2a42c6170e1619b2a3ac06d289551ce32d8476a8d3536c866545f833a06daa0ac439011a43ec01c94151149514e9ce890f276d50be13a9274a84b225441e5415903a003407081172931504e248927ca7eb14e40a153f18b6a136a9efc19d01c14a6e046803925350ade93990f5056e49b29e9d26324ba0adc87950fb807243ea9dec38122e54ee6311950ca76f1c5433653a98c8a193c946446f82a611ba8fdd1fb240e08448fe537b8ca653ca9aec30d025524de49b92732496084492d529ba53643ea94fc0390c8643ec873d48308d90ade01c90fb0c860ada793c06f126913be87392072406480432184ed00c600e415b90fa89d323544544085810a508a149c4f109da4a42148c4a5013906467948f2b0b35063e25a9402823b500c2f294228237040c07e90f2800b13b427484ef251a3c9c87c927d2372493c046843921f6070c03088a51152003440e881b023a046c00280df0322063c148829302614a7638c86ff22c624d48b8529b801a2292798cf3124dd14f629e80e0a5174a34927821124bd49fe87884b5249949c693684b521e949868dd8858a4a3190ca1148d7924e235a902c6430e32508c8ddd40d0a3545ae38c8707254543ee25a93fa9e63497c113928c9e5f24e48b484f1252125269c4878e927b19449dd493989da13ac8b84937926e498c1069252926f08541139248926b0a9c497c65d03fd249692f87192519248e1a6816a921718bca514127a6e6049a484c3f126b9240632c947291ef1924a6b48f580e64f4a478c073277923be035808891db) (ReplayFast.packedGroup 6 0x24e61af930b1272089c9a750f780de13ac2769353022e46a244cc8dd11313c9631b81e492730d7c9859005200624e410c92a89d3301bc1494b49860e10741be494987fa4dfa49cc04300de17aa497c62d03c52496276920484ef09dc0ef485d807e23ba2f5c6570c5a17a6a4d81ff03ca24c40f144e58c7207921afc4e525b63c9c9a9806f06be46a4242933f00c623cc27b88b3116a4e74a3285e92282023424b934901fa038c14493dd269e43ec492933a8bd313942f3d2db0b0b01bca6d453d8c72078a29dc26d03c513961af91a909ca47d42488485092e126c99d933f26924d3c01d8f2d11664e749fd90fb095245040b7826d04164aa2277c04303bd13962728485267d139602080a725b6124499d849b269e125c9a4835f2352018c32184ed284622cc9ce90fb2282010410a932d04164aa4136833703bd137e21a81be86bf01ac044835f25b6010c954820b09364d3a1afc06b054a17a215bc06b0527010c044420389be1614272415b8d721cd20a3c2b90cba080a08bc2b9125d001620f837c800700140378003022e4ebc8b44117822e000c002806f001602240098045007e459c866810922c624d48b88939028e126c8b641478c921bfc30d90fb114a4e74a00890f284619b40339153035a05b48b983690f4a459208dc66106ee4f2a08bc00b000a000c42e91690236454c033806f093612448b69167022e459483391730aa64a7ca344117800612448b3849b22da002c002885d22d2045c49c8f27044e458a08dc00310ba45a4002800b00de126c248916d22ce045c49c865d1e4e526c8b18369044e459208bc06f29b6433425a90fb1152235494e85188007126c00140df8e361462001c00500de002c06f84ed00c60adc83394db00064a9c87e864d01fa508c45a94650a76481c2a98b4880070adc002806f29b6419c06f8063001613b432194232802243400180fd023602244a49105008a1bfc87b861b0525000e00580df09da018c3219423116a246c46a946511664e7415b800500de536c230853b092213bc8db851b0bb614f49e981170ade14e40a388ad05120d7c07180032a19051e27680630c86508c459939d028e43dc880950d000646aa0a3c4ed00c6190ca1188b3273a023487d91ab2509045e321806f29b613b42f385eb0c32186c74c92871e4a3c8c08b928502b601042a581468a7b002c06f84ed00c6190ca1188b511aa001415b88b328ca01bc29d8491236e146c2ed846129b613bc833843529be06f45a4896d033a154c08b853d220946de03794db0dfe46dc49a894929564a128dbc71921f243cc456808d0512038a87fc67d0d1d0ade00582b7000a01bc06f849121fe498c081928100c613b48db91b929b643f28dec417086d46e601c84b5023b146446988d1273a500408e51b780160adc002806f01be124487f871b24c543fe03184ed0c86508c45a88d5236e46e487f81030a32089ca6d9270a3731c6487f51b78c86508ca00890d236e1c64336861b044e49b28dbd4db27a546ae03188f3051e539287cc7190dfe499a15bc0df00c6002c276800500de537c24894db056e43e407e894921ee43f432194232802243437f861b0f5a19b287cc38d073a0e5c58f8b2d161e10cc798c3070681249602280a68cd319840ff40df800a01bc0058485251e19a430d8f3120ce536c94a90f90c8243ec9ce890f01be2494149c7a10cd9037e03789350526037a798c485000a01bc00591ab05263c9c79851ab890a19a4947800500163cc406fc06f126a536c94890f90dfe03f406f435fa40243dc02f835ea2df09043094293a75e0a4a8a2c90f0cd914ee1b481fb02d60a2429d50ffa4c61eb492d50f1a81a508a776d47128453a6614786e0929301bc49a94db22012176002806f275d1a3e04982428cd3121424d928c81bf43ec25a885c80c34e4c3364005800a01848b091630936037a072c6591291037e108916c80c30014005866909da018c06f92490206126c24892530c861c64a1188b3116a2064a3288d501ca146401f94db09520182072d24d020643c493f808d0072146405a82cf01c5037e24d866900163cb445d8927116a5194327806309da00143478103051603940f880df02a247ea347c0050cd2002c796926300c65004486864f09da124492e93d30c3600fca6d801924fa19ac34791aa81bf037c072492389d243ea350c621011a00e412880b52756500a334c005090a126c9454367a70e501206fc19d124607c206cc6512951001600580d9000a3a5c74c9161090a45a4151864f093612448b691670f5a459421a83ad07561a848a980df0cd224e41b394d1228a00ec9fd88a50dda5004a7b93bc86cf454c21a83ab069a0eb4183864f1d323a5c86690fb253e22942a986ed22e607c432c836705124de417a872107fa0a1434086f081bf12d406f90cc8d4310d4a6987a122e519a630d88590e2a46aa06fc4a9096605bc13a916e800b126c00240db807e536c030c019017d001606c800b000a13b403180611e2e3c649298643284622d4a3288d50922493430d928321e21c543d687a12356492c92c84a9086a0eaca65816e80c3018c00584ed1e5a22cc45a939d28ca2354030849125024a0c8de406180163cb445d892711664e74327806309da118403080db086a0eac1d6834d03e219ac334828905ea037c24886a1007e)))) (q (q (ReplayFast.packedGroup 6 0xac22085fd09c61c8c74389eb03c63cda4f5c24d2a451c8e2c485990882138ca8f824f13b627ac3919525843a3a0a391c5890b321104271824f13b627ac73b84b30e4639fa4f5c24f131202aca9247238e461c444f55525849e2562a8fc5fd2a3e0944a91c9db131254860558958aa3f078c73349cd831606344e689cb005554761278e668347054c0d148a38b760ffc451551b86720782a8cc0af03311a9635286b10c25542628085a1015e06649449508aa2f1694954551382be058c015433f867e12aaa88c23f0585542e220844509b554262d093deaa0b1abc3518612aa071da43b58612aa030b6ca7fc087022953f630185f70ee9240e35a84e2905f1694a7b425f905e240a12cc25f07660962a7bc3f101520662a5ac71f296953c633d84a6a9db519c1a044ab8c6e079a162c57d0956150a160c2c5079a0b02a72c2cb0466096aa6bc6b509b553462948894a997028c15f54c58efa4dbaa61c0dd29831b7c14c54bd8b6e4e7a9b3c6df26ce1f52a5dc66103f952ae1fd939ea94701d40fd54a187d6074c1cc8322a82b18cc0f1529587e24a543af8847128a5052a4fc7c9273e431e31790c70d8d51fe123831aa76b0da403c93b4a8fb514c14c547180f207eaa34c63303c1514e428887a863b0eec18e419b90de4d7c0cd542f84660b3c12d54158d3216b43df54138776091c18e53df893e12fa9e9c1f328994f2e40385f4a77b1acc353c6a70c2507de0fb82bea75f10049d753b9860e0d129dbc5b70f914ebe2db932ca75719740fe53a980ea0b0a9aac90711654d4e10492b291bf211c46f41a98ba203740d4534f84fa4d2631981e486ab07ac1aa533f893e13ea99dc07500554cb635b939e901f203c27d530b8cb21e3a96dc77f0f0e382a954c135032d4a9e1e6827ea53b15ec25f529b88320b0a18bc15706ad097618b825ca52b0fac2d380af252304f40cd528f8cae07f2945c4bf2513230c42152878c6e0782942c4a70b354a0e46184bea4ff20b441a527d84fa08f43615271809a077a909c62d03c1414e0f081df0bee003c0ff504d9056213a032d21300ca01a4033904c80cb484c83b806520a5484e02c805b00ba484a926c62d21f9490e3ba876f060e542a098c52902610cce28585110665482619b8142a40314fc9dc433d8022025c19e81e4822f01d408b50c78c121dd2802c04903c5400e31694048667500ca418858828f0ccc9a785e725b6051c10b90c68667051c86385e725b60ccc10492a886670ccc316900311ee4c2a801c147218e179c10792da8bcf051c8639201269e482499688032486179c900934f24124cb4801930b028e431c8029141809a4502904c147218e400c112930aa40f0f7c902c747062548068019200a40718e402885e8a403051c8638229261547d600781e2a2a718e4028845ea00b086c9545003866619740a390c7200a400c15381ff03fa006400791f50e4a4d3c1158223265a4aa41b1835d22a60f7c13091fb8d02090a8fac333054e03d419951b78c1217e43ba51a9823e0cdc0a25173809a0cfc7925171867207928b3c2a52979137e2f184dea28318b487bc33703c917ae3129402831f18940c7442989461a121afc30706f90cce9a98147218e0ccc1af934f0852450402492a90412086c10f90f688530d7c9a78147218e10a4985820f044a086c96d932d2552200c02685e7248510a61af934f005a003c0a390c708524b6c104821325524cb4028804d267647d4241933f092a4d2427584b510b222cc9ce843508a20eb429f833926a910a60a390c70b7e4f748d4828900ae023407c94ef09064cfa1afc00f028e431c10b822b0452088c96d932d26164aa4026804923ea45041af933f00ba10a4921836903f60a2415291a9011a03e4a774429828e05cc863435f828e431c115932d042e4b6c9cd817324850cce9a9835f2282051c863802f200a400c041808722ce4d3c21492a90382082410d821f25b64c2c99686570b7e200c8d49243011a05cc8fa848f086a4cec1d684390666544c03e933f09ee23cc45988b5100a5194a8b4429828e431c80290030c5a07940f183fd22e2490c2f592db0426083c996930b04c210a22f5c0790bd510a68b89243200a400c19283df08520d941d55171828e431c0bb8173265a0cdc8fa5167828e431c8029003042e08ac114822325b64cb498592a922ce006c03c924302e647d48b4c337027d459e8a995130bee07940f1832504c24f1c1ef836303f5454e135833103bd441633181fea20309841ef435f828e431c1af92a90446082410d821f269e43de96d930b265a200c9218147218e4014801817329a247d258fc5db037d24e60a88b1e86bf051c86390f7265a0d7c96d8217041e24e287bc147218e08941158939a6164d3c136892e86bf051c863900520060d7c9858229269e18b440181e524860cdc2f3c17323e90d7e13b826d03c651742fb85f9064a544c9e3801903fa090c1b183de84ef0cc413b4147828e0d7c985849b269e08442f34147828e125c9a4414789220d7c98591410212051c921933b007212d41af930b090a126c99f934f00ce1c64108811d21ee4b6a0a3d14112724cb41af930b00da124499d8485092e126c99f9349269e042425a90fb0e3222a446a82110a324b6c27584ed06d24d4c0a391a8a1fb010c0f1493986be4c2c49c820d25b5) (q (ReplayFast.packedGroup 6 0x122e24d8e33091e3dbc7378457092a3ddc08384831ee60174245448d852a3392245c48b01b23e0a245c4eb0e0646e222bc48b091a115c7b78051008a3c6c7198223091e3dea344c1731de5115e2468e6f1efe122c1e383d9050616642c484490976138c22b82531e36013476584490b12165434481e10c6e3e1c2a6853f1a5204d45e14689809a3b2c0218e33031606240b981791de63daca318169074615ac0dd44578b12166422484e3091a39bc7bf84bb09160f1c1ec828308ae010c0268e331d961a240bc8f6a8d131a2476583392a6a31d2344cecb089216242ca8f870a9a54ea22bc5890b321124271848d1cde3dfc25d862109160f1c1ec82831e36115c71980531fbe2e1419d87cd0d123e1a7efce331e36087c7b54b85897606245fc814304123d0c9da8ef302a615a464d44579e362e1401680411d9604d40eb8857279e54cc22b4933aa6a24cca01448d89160f1c1ec82830b3216242468e872a72138c7dc94dd1c96010ca8e8f372a963f7c24c821d1fdd552e08484b515d555269c88eb6aa8355147ef54dd891a0f1c1ec82830916005c00a94dd2a6308a47f754dd84363cdc316859907b20f3c10782251eb63e7c32b81ff2a62184c342811729b954e602880451e6e086c7255533826e2e127b1c08d01f602d2246c3c707b20a0c245848d1ec654cc12885990b1254e4aa484e11c8612dcaa055499ec60f1c1ec828309161234a9c95332a924e4470f80fb0d4155261e383d90506122c2468f632a72122471d5547843a550e24a8e46aa7354cc2cc8589008a138ca9c95432a8b0624a9e5543808a09444ef95411f6154e62c48599008a138c12884bb2a7155060848aeaaa730624a9c953d8bc606e2a9cc04309362baca8f80fb0212045c75755339c36010c733821d09363a0a7b1cf63091a4e441148e830ca23a0c2458015002e0f1c1ec8283079e083c10d82251cd6399ca9981ff0c5a54e27b1c48b1ec654f411493911d6554f6114953d1f6a0144a9fc21b1e6554f608286a0aa6f12eca014f6384363d8aa9ac13517093d8ea9a80812a4e094424583c707b20a0c2cc818b0b1216540c6892b009a18b427182252a6e546c2a6820f1e963b1c7b184bb2a7714fc64c5537841e3d1aa9ac225091a194408282510916005400b83c707b20a0c1e7811703fe54dc31695352a731824a6e5537892a0f1c1ec82830b321624270800b096e2baaa9ac117002e062c0c6892b0c5a5064a988ea31f1e1a8625d86a0aa630f542ca94b12a6154ce1ea85951cce3a0c739862d0cae52c4a994917922e4f3ca0155338c2654c6a8d874eaa5f03bc161552daa5a01440228e2aaa5b38ec0218f22891b0f641e7848d2a574e4416149dd86d2518a4d7c18b031205e40b98f1f1dd60da40b3448d891a26bc4ee8e609ccb013c7624e619c56549c11481ff0cae3cca4eec9af091a549c10d821d03fe195c72349cd9cc205cc73249af891a26bc733821d040a3a0c9ee8e6a935f16242cc848b008a138c1e383d9050612344e6951d008a27744d78f2293bb011410e820513ba12ec7da93dd1e95277663582d315d5273679d821d040a2732246c48b078e0f641418599031616240c6892b0086138c2468fbd1d16393c25d8251020a2baa4e6cf5f27ba3fca246c5890b3206340c5892b09c6122c02183c707b20a0c2468e1b041e39ac0ff865704523a0a246c251091a26be25d8c6b0dbe325a246ce3b041e3d2c0ff865704523ed2245c3c707b20a0c391848b078e0f64141818b079e16240c6848d13ba54744d782bf039600ac9cf89f50fae27c24d7d51d031a06244e689af1ff60a3c0768eb6935f27340c6818901ee062c0c69529039600ac22089aeaa3b54aca8e8e8693bb123424583c707b20a0c2cc818b079e16240c684e3088200ac0e582bf13d654a44e6952b13ba3a1aa95c24d04a23cdaa94d529051e0a2c7af55298b32163c2c485951d360a3475d49eb831a062407b448d89160f1c1ec82830b32062c1e78589031a06247bf8e6f1f063c6ca94825309c6110401581cb057e3d0c4e6829501ee3a7a245c3c707b20a0c2cc818b0b1206342458f7f1cde27ac78d952909c2123427155299e36094c0c5818d2a5212dc25d8f771ede1236220802b03963d0c2468a0d841238ca4f5ce6f1efe0f1c1ec82830b32062c2c4818d039224ac01584e31ede12ec4ed8995015225aa4eece6b1cb6399c145824f13991c8e0c5818d13b9122e4f583c707b20a0c391818b031a122c12782511cce07240158251031a062c1278e67125616242cc84e31cd60f641e79391057a396c506828b0d3227fa506ce6b07b20f1c1e78589057a396c145939f141927760f181c90bfa00aa245c3c707b20a0c39189eb091616242cc84e327222772a94c18b031a27644ed802a93bf277c25b84b31ced277e73f84bb1f6127761ec818b079e06340c482bd139a26bc01589dd135654a44ec49af8312277c4ed89af2a53037475384bb1cb5122e1e383d905061c8c2cc818b0b120634220892b005627744c3848b09c227644ab8505015639faa93d527040a086c71755279e2e083c715448b8916547ea8f821d04223c5aa8fcf33040a3d5a4f5c3c707b20a0c391818b031a3d6c4f5802b0392547a4f5c3c707b20a0c3918f5b13d6547e1028f3693d717f40f147238b32062c2c4818d0396) (ReplayFast.packedGroup 6 0xf1c143827d00b6016424585890922137446882a3049a552a151c1091e2e0a8c74b864f09da023414594e691a33c8c7538f4b049a13b41458c6c8e470934791428780b6016424584570b320f640c583cf0b1206340e4892b008613745c2802b050e4e4415e872302122344a9494510de61c7448c8e9b1e9613b403191b892330a2c1088eb291a327fc50184b509da3a9a391ce6b1cb613b41458a02850f110c2458e7b1f5a042406fc4b512d5016e73f848b00b603ec9c88eae816f010c391405ba7223d4c73f805909160f640c583c7079e063415e8eaf051625744ad802b008609f4005824d15c9016624583d9079e06340c48cc72a5601647218fc72a72016c7f180b7057e3d4c07b828d1d5e13dc57f40b78916331ca9a952b2ac60164721821b044a002c7cb914110063b640b98efe80b7331c02c8e4308ae122ca9a952b2ac6189c38e820f2aa23d4a02cc05b2a5601642458cc72a6a558c107821b044a39ac7338e732282200c4e6405980b601642459535198e54acab184b5016e083c10d82251e963c8c7c7914110063b3a05bc48b198e54d4a95848f2ac5016e02c84a9091654d4663952b2ac6115c1ec818b078e063470d8e3f021212d471d892b04fa38aca5f824d016d016622b848b2a6a331ca9595630316063402c8e1b00b638ac4958e3b01b2037a004c0390a3246e44698009103202d206fce3f007204240c681891c9e1c1c27586492356398470f88d311a203dc9ce891905120a1ca01405b80b20f1c1ec81d104fa386c245824d021254ac71f805b016f393c2758aec80b70f1c1ec81d104fa386c245824d08ae54d4663952b2ac6062c0c6871d297e4ffc220845b00b600aa02cc48b198e54e422b95352a56558c313818b031a016473d805d041e086c7358e6712565544aac8e770de61c7408e84eb1d150166245821b00b1016e38d89e880b301642458cc72a6a54acab1859907b2062c1e3858f0b1216540c6805b04fa0644a9395530396200ca588eeb0aca3cfc2a989e3193626bc0158e6527fd016e2458cc72a6a54acab1805b041e08945d88f4e80b7331c0c6818b12560164017848b2a7254d4a95956300b622cc45a939d103223547b180b7041e089406f84eb014a114429c81371f0e2972052cfbd014a3a9a52eca5d1d8e045c749405b998e016424595392a6a54acab18457044a016a052c1171e95016e01780a500b53b4e38e86e69d9f553c76940a5a28201740c6818b1256083c76788032962029477c83811f853b3e0c581891d8e05cc77794d502d23d9c2a7864d2a39029602e86271006029427595510e3a555c52e40a58e36047202dc05d031a062c495802f1f1e083c7a3805b11a60294454881b1ec63a8c08b8fa31cc31c1c2758518814b06340c5892b1f1e0624a0184510bca14e4a8e8f870a9e3b3c0b481731de9016e9ce881928063d8c2f28ea32846045c2758fa280b3122c1268245198e54d4a959563014a017402d80591e9e3ca477e8723100601347c981791da90296245824d198e54d4a959563041e08940528f4f1e522ec67c9880322823bf40b98ed4814b122c16e82d9059608941268cc72a7254d4a95956308ae062c0c6843b17621464468940128461924052892b01b23cea5d8c43b09160b7416c82cb044a083c126818b031a13ac27680a512563c5c79d8e6105723a5a052c48b049a0914a9a8cc72a56558c22b85990b121374a5f8fbd014a297679d8fa322823b92052c02f07b20f1c1e78173014a2e445d88bc90e3a10dc15f88031e1502960c58189014a04dc0978451114a003452a8a5d0ad21c740b48f0a82674e74402813308a1558e723818b031a086c799892b093954ae24595350906391c0c6818b088654ac0e5802b04363ccc0268edd2ac206340c58443039600ac10d8f33009a3b749cd81791f3555860b98f02aabb06240dd552b890654aaaabc1731e1554aea9a9556998f11fca9a8495198e0f641e78fcb2a5655728b4c18b009a45a2aafc2251f355576a9a8495198e3fcc741848b031a06248d580f71d65555e72395570915556e7358f5f1e9e46ac74d5559805e00cc73b55538436089478f55518cae19ca19fc04d067d331e22b95350916331caa995510cba555e1078f56aaa7554c22b55558ca21b9aaa9c6512aa31c7c9dd4cc7aa6a550a4fec135198d27ee4fd89fd1009553e0b98ef8aa6b122c1149534aa9b196c37355398216041473f5535aa9a122ca9a8e3b1c3611fca9c8e42aa9b54d43339545093946ae04680fb09ee46aaa9dc65d0dcd54e638b861b21f64e7448795390cda084411387a11c5e38dca588e56aa7318f432086431cae38fc2af8476aa6b122c0c5818d125654ce10e8e2aaa3b01742364f87831601340a049dd8cf25062344c3c7079e062421b81b68917122c7bd8e6f03123e1ca8e8f730c861a24719804500863dbc78d8221041655147b58f431eee419c87d89dd1f162294779940100ce154c2364689844608ac10b8f1b1ed63d0c0268ecb03122774344551d9f0e122c7bd84851c66088ca8e8f1b009a3b2aa8ec22b042e3dac7a1939b0d1153760c481072a7a3ddaa4bc22b04463dac87b8f1a9f0f55147c354638aa62a229dac18b02813e1e2458f7b031606347c3802b0392072c7efcf1b04163d0a7c3c48b0882110c63ac08909392e160c5818d292d))) (q (ReplayFast.packedGroup 6 0x23407e812f103e4e7401789ff10163fec07084791f7243ec2418fee81c313c402b8fcf29de23cc14488b5074a51942f380e102963c1c03c836903f5052e2c785950292154c0a5856514d22012405c0570b1e16540c4865d054e20c443e83a51e0e15947e785e709da0e042a988bb188629a40a5880a903f015c45980e31ff61974153883110fa0e947838fcf0702179a071c8b3103e015c27880e3051221f44798fce93ff10ec21c8fcf08f23ee2097cf5b038600bc02b80fd011a03241ec83cf0426272410782091f3e3dfc79b91410c5a3b844ff8a0301c6207c47b82c717262804097880494070a5447b8ffa93ff13b42418fce93d313b441149e384163cda4e6c5d3034d27267ad82171fdd26be49780b692db13a4a0140f7831a062403a80f692bb19b49c990fa926701ac9c84923857e03ca48cc919041e3d4c2758f4e92333ddc2758f7291a305643c38f1291033e0c1078f5e90ff122c27884ed1fa521f603e910490472afc57680af16711c8e9ab8ac88d431a8439180f901fa390a391ce1b020239fa350ce1f1cb6041c757448b8b32163c2c485951d5e3aec2758eaa85d70bac7a782111f9511be75982111d350bae2378fdb09da0baa237c211124a3d4a175c8d11dba2e4c09b8cee8377062ca4640df831206da05bc0b71e8608a47ab40b7841e085c7bd40a5831206e2042c059001e38cc0428e1f00ea02dc1e383d9014a38cc06f81bb0e0a393a0ddc0d9016d037e05b8059010a387c03b807500e6016c3138e2f1c7e38cc00783d9079e549c0f180d91c9e0afc14680df0ca619cc39486b71c8613ac93087db19f102de02c80851c3e38cc05b8e4681bf389c7178e3f0b1e0f3c1ea85951cae0e0c2b2855306a6334205bc075042238ba042ce3300b2021471f807d1c5e02dc1088e46816f02142418e3e814b0a0c4979526810b38cc0428e2b2a8e0292058c4b11129029670d8e331c5609341e383d904fa016c72184ed15d902162458e3301620a3c727805900f2389c21d8e1b011a016c02a80df1c8e190c0dd8e23023200d40528e4309da25b404240a5891638cc058828f1c9e0a2432e8e1b00b6122471d80a5016d06ee8b482271c6d037e02c800f07b20f1c49780d9050502c6aa280b0814b38ec38f80a48163016424580b103e601e4713805b0312390c276893915ad02c602d80df0bc6016424580791c4e386c046805b00aa06240dd84230162038ca3288b505d6393c324846f18150bae02c805500b6386c04680e3104622042458e330cba0baca288e331c360f641e382831c96094463640b18bc606240dd842300b2122c21d8e1b011a38cc02d805507b20f1c27b8e4f0cba1a8471187230e3e0bac1418e4b10fa09444e480b08e47386c71983d9078e51441418e4b04a231cc38695428d43003c9da948f0a9614e471d8e530072188c35088a9103621fc17594511c96094425d8f6285d71bcc38f82eb04a2392a350d50d1c75122e0648e3300b60f641e78e2f057a0a2c24540b1903200d4402812f016202cc1228251049a12a47258e2b0c6652d2245c1890372178c06fce4309da2bfa05bd451014b1a84725405b814a016c05b8e1b2a8a54e205bc0a500b6062408481052a7a390a052c05b00b201acaa280a51cb6042475740a581f6040c73f405b80b239bc02d8e9f01fa55147bb405b80d653747194059aa8a115c02d80b7014a01644918fda80b3016402d81cb050e02947d880b70cba122c22b818b0b1e16242ca818d01be18cc02181e50056110c7e382271f2e52c441893e1066e3fac77f85651fce3b642a685530f3a14fc6fa41918a7204dc7c38ed881bf029448c848a814b2574499805b016e19740ff828909161c8c08486cf00b2072c14381e901be3eb4052864300c6023427694e681bf06340c5805b03960644015848b0e4604242cc858900b20a1c26e80de8323257424589330e32115c02d805903960a1c05b8923022e1c8c0848043032212d487d88a911aa146410e8e9709da3ca24aec48b12661c6422b805b00b2072c14380b712461c8c084818b031a0624221802b032212d487d88a911aa524428e419180860642499c45700b616642c4805903960a1c26e80b71246045c245872302120f640c583c7031a3ed425a803912ba110c0158043008209f47998edd049a1894499495d9d663f2c2768b3892471974a54472380b602dc32e84570cf21c8c7698e828e47122c02d80b7022e396c08180590396062c0c68723008600ac2218e7b09da25ba391c21d1ccd02de4d7805900b6072c245818b031a02dc7ed8723088600ac0218919843a002a391c0b71fc639fc245818d03123f1c8d580ef1d5d02de02c805b07b20f3c0c68189016e010c5c2895c816f122c02c805b135e02dc2cc858903960a1c26e83d9078e09f44e6954b03233ed410e8f22816f091405b891903961c8c24281908e470a1c3918923139b549473349238212093425a8f331e76248c73049af80b60f641e7818d0312195c4aed52f03fd246673f824d00151c8e3918e76801312d400441918b32163c2c485951cf609340c848d19d660a2c7ab42a38cf252b2143c18b031a1104022802a80b7122c02d828700b216642c785890b2a547c2438f4f040a064202dc05b09160f641e79391057a0a8c7358e5b020613b4a0842a3879e0f649c882bd0b32) (q (ReplayFast.packedGroup 6 0x3bcc7bd82231e3618cc13d8059001e525c0b98eca879f0f3c11582291ed50f3eaaf8f7a80ff1a2403f8627140609ec02c800f03ca0154071808500b60364a718bb111021bcc39480df07461e4c2398919091e0f3c1078e6f1ee63ddc8dc8f6e879f39ac7a98f4f23723d2a03fc6a7140609ec02c800f125e189c0f2801f01c602140e483d50b2a01fc7c58225041e3ea47b383390cae1d3c1e746a781c6280c13d808500b201e403d807301b2220402c805500b61a9c1078e6f1d3e0a5404694ef1ee51a9eaad8f42879f189c353407f940609ec02c80e307b20f3c0c48a5d0caa195c328892300fd2976501827b00b2003c497862703ca007c0718085079e0f5452e837d198e03643e78880998f0f641e7807503fa03641614a5d8392189c1ea859506721d3c353c6a70ce509ee024827a9407038c5068a031c6638ac10c8e3701b2393c5d887cf1cad280e0718a0d14ba3c6caa980d91762280a52ec21f04363dac06c8a5d17630f641e783a5275252c252ec0d91f061f3c7c54a0daa4e3d0c5068f1a93c701342c7482380a2163a40cc0f70165134613a84d10185179e40c85e713c5206671b88191c8d18ae37e8dfe81ef038c2cc85892a8a0a1c5d886330b1e09bc024805109ba18ac40f80f7104518ae395862b05d5207e40f8e471c5e085471b4823aa8a2ec42c780510092003c026826f03a20a1c071893514ba331c66888231f2e08ac7ed4cd19f4608ac7f9482399a213c44114cd19d6608ac751482390463e6c0bc8edc90471a842cc858909ba08ac4118e72998f1a840168e432a5a387c70d8e4f096a13c472386ff252529763198a5c97630a1c07189e9176238dc40c8a691c8d2ec6071828713d22ec453489e29763038c14389e90bce29a63138a5d8e565542501cf3f0f9e3cea4f4c9e91c5638bc1038e36940336544ffc7e31bd9272627b88f3116a2354381851883771f846f6404f809e06ea495c9c91256391a499c809298d207e40f893293d327a410f82131e2d27a67a382091e3d278e7cd82231e3d179e11585e6939327247ab82091e65272610b82231e2d24ce7cd82171e8d24ae717820b1c55207e11582131ead2066110822b1c55179e723821f1e6509ee319827b03c5038e071806d031606240b4856b0371038e07188190082126c2f348198936038c40c8043103e24ac7cd8f33040e3d5a495c92b0442085478b492b9e3e082c7a3481f801e00fc02c80450b321624793881f12563e3c7398fa32a8a24cc26e8f971d4613c425a80fd167124ae02182211dd605d4762481f9e063b740ba8f9a9033038c2f3c8191f36179c2378f33040e029c7ab45e781c63e6c2f38f7b041a3d5a40cc0e31032179c40f8f43042a3daa40fc22704223d1a2f3c06f0bcd2066071846f1032088410580a71e8d206678f8215014e3c5a405c53f19dd179ea6d805888df010c2c742eb8e56189c36340e381c600fc00780df086a01620c8c18b031a182c306802a81c70a1c071808900de126ca8f8fdf1ef5038e24b863303ca163c0f1849104f601640358071079e0f6403782bd00b60cdc9f085890b2a153407182eb01b254a455a8b0115fe21fc0c842eb81c601640358071079e0f6403782bd00aa016c0c4846f05d606e2071c5990b12137402c806b00e2016c7bb8e9f1cde3dbc7b984ed01c50bae2ed82ea8b1f09bca0a447d8082050222bc63722e10a1e0c4946a816702ccaa0414b87b20f1c0c680bf0186012413f40e18a8e1dd2059c14b0166038479b84931fde11f4143806f08ad11f60a580b309263fbc0708f370396115e1058f5a8297392c0708f370166088c2478fee816703840598e8709fe0f641e3813309fe16242cc84db01663a1c0c6814b067f00fc05f414b8312392c0a5946b1f3d052e070858e826709fc097c5990b12063406180bd0096136a070c0b31d0e13fc2cc818b0b120634024812f02963f3c0998f5b01663a1c1ec83cf01c23adc276833f1efe0af40819410867f01240c6833e81c302cc7438049031a03847bf833f84da02f2070c06b01c1052e0388e4b02663d6c0598e8709fe052c136820f1efd04ce0598e8709fe04cc037814b04da3dfc070c33f091e02cc74384ff0b3201242c480e0867f54c4725414b809216642c4818d018a14f426d413381663a1c0c6804909fe16242cc818b025f24ac070c4db286102ce04f80b31d6e03840998f5a81c3038472581e9025e02cc75b821313923e7c8a08ee1029601cc0b98f06829702ccaa4412f81c2392c79b812f04463fba099c18d031201d422b82a501d903de15280f6825f02cc75b809f025e3d6c2df807500b104be79b80e10412392a070c0b312663ada059c4ff0b32162404f84e10316063407e80b31c9603847ad812f09da3f3c221807108fa3ee424384b51fde04cc4b4802a8267010c4f1412f8166392c07e84ff0b32162404f84e101c612447dc40e3896a2ce2070c0b31c9603f427f85990b12027c27081cb00de0a1c22b8fb91e4e12d47fd84f1167102ce07e84ff0b32162404f84e107b20f1c09780b300b20a0c03e89e91f9d02ce097802f00ae03f404684ff0b32162404f84e101c23e7c0a58ffb09e2038c9ce88190b1e08ac7f7848f1f7210e425a8a51280602cc05a8623026609147ff833f1dc1163e10f8f36829703847cf812f126a01e40bb8f0681c3) (ReplayFast.packedGroup 6 0xde7698dad220a0e8c70a80871af60e14686929305a6102c01b8c5f1dde0544427884d10c6223411787a106b100de7698dad220a343416983a31c2a10d40438d7b0efe00dc78f94bb212900de7698dad220a0e8c70a84352526343416987df1c2635ec3bf8bef03120e1454f8a9b07fa091418a8f452576539c1ef8231296a102c1698087052e45d443b887b03562184408920f045a08bc0868155029a028401b54e786160ca43c892b90cde1e9c95951059da636b41fe94e718be53bc1838417086e0b2417682f31a1a384c20885d31e964414369885103d2253c1bd87790fa953bea738c5f1da636b41fe8d7b29de10dc20c8d0d2526034c169838d053153bea738c5f1af610347698dad05920bb41798d0d2526384c882c0d31e961b4c882884ea9cf3b4c6d683fd083610dc17994dd9c261f7c70a54d580de19a2a63c2c3057a1974a5fc06f29351b8e30e86e30dca2494a5ec7b31f353b4e21181be83ef1874177823903b20c949b487b30f6a38d4492861303ee022242ac42126d118763598ed2806f187401b885485371b7c14d54b581ae37aaa56c15106ad4f2e2e993f28537035c14d47858f0a4f2aa54c1570f0e0d62a4bc04106813bbe6868c5f1dde35ea949d2931af552365ff8f4b18e151f619c827ea8cb04341098296a8a30ffc954543181ae37a2a13c83f032550563f187e71c213b661fe8ed90681504e3f18e14a8231a1c3e353eb8d720a027ffc50b1ffd4ed62828de69fff3c5c06a8ffe9c7714442d38e3aa753529c44b539383a20d0a9baccbb1cde37e29b6ccfb03d635aa99dc0c9052d4aa635a87caa53b1ae413f529787ce225a949c1eb1a1949865f688971b993e7e0e78f9ea40312ec987517187960d028b7c7b5047a0f7a8b4cf371399459e3eb8cbc9e97174c7a5510590f20a6a880cb7b01a62e527ffd375109d069e20881a69f73062c18493688db303ac7dc44e78d6218ea14cd17f29464aaa0f7c8b10365023e06b840b04660b341f981830b6202a44848edd107a210c4398891105621b414b829906060c14086825b04aa192c0f786d909ce1a5c018808f27953bce06984111de53fee43688429fe714847f7c6b90e610d565d681eb06aa0eec14b4feb975a225c6af4fe7972a225c674415b8a42056a7efc73f0f3a24ca7c5cf8b10953f6e3b7834491cf239c34f4fd38a7a0d0277cc5ad0d323be27e7c67904fd3f2e2fb94489f8f027c7254fc387a60f141ec8f6e9f7b0f4c1e283429f7303a40154fb584823dfa499c9331d2d3ec61a183451f5b01340f14fa993ca279c30948a182fa20ec4504a8d951a2a443094fa38b5a16c45e34f9f861200aa7cdc3fd26d24e0418586129f2f0bd439b4f93908a1044a3e4e6b80de39aa7c7c8bf104d3e2e4168edc9f0f2a5454c86a49f0701241a44f7f857e3d4c1614f7b894612941214f73847e0b1a097c5890b3204bc2704f6fa70245bc1ef4f6b809224ba7b3cc9d195231c40438efc9ebf0124a274f5b9aca035c6694f5780ea52c27a9c07529353d3e18583de9e97034c0d341a182b206826decbdd112e36f27a3cd0b01a631727a1c5fb0bee1e5279fc3df270208f43094f0b87fa3c2a79dcde90a0a373279bcf3719e603546074f3781a6035c6224f3387fa0c948804f298096117a791c02102d91d263a486129e3f01bc0fd4f1b84720ff4344936d04f93c5e06a85d1034d3c4e0ec82809e1709fc783c32507bd3bfe19282849dfb035c28281129df302b477ac50527bd10a611e84289de717340d34eef81a605440d04eeb883e0f7a772c39d084d14ee024853a9dc3164426d4edd8b6253da31dc4590c753b661e982848eaf1d5c4834005860e0012769c3fd1da53b562828eb69da70bbc0ed8ecf847209fa762c08702253ade0569500924b1b8c3728612867b063419e457582062492162c57505893ace1f895089d5f0faca0944558c7e115243fc4ff10fd3aae02e9422834717340d149038b7a240a753c3ed2551063e0399296830f00dc0c7408f830e023a3ffc1870ffd08de0e282369d470fc47414e4b87ea392a74fc07522cd17ae01e85ea9d3718dca8d4e978076480208dc56302353a4e31681e484ef012413b438180ce0e02745c4f70df6192414786750dc114f6028853c9d0f0feca5e48af80a222ba18ec31d04a93a0e2d795189cf716bc41f95189cef16a409b83f5032d39ce1f282df084d39be2d594f6912f16bc44b4e6b80d60b02733d3eb034939960d3904d022539862e681530349395e17089089c9f0afc16180912675392e2d881989c7f1ae41414e3b822220944138849117e4a740d34e2b8d821f2a44bc0ab0331134e26384d30b350d6e31789dc86b30d6c1db8358876b0ed444b44558c2e1152713ce271c5608a410b91749c57461c107917a9c4f40ac81682112069387e8158205205133468b19175041240b2663c15302ae30b2353c18b031a1a9a5d8c6792a992ade9ce93fa899b13343614a43884a290a52ec6b9017d280e27b8fc6924701d4a154919803e509a440c6c301761b1240cc13b026e2ada353c1c9009200aa344c0b310320f3e03f86a7110218cc13d8059001e0f3c0f28337016e01e434482292ac23b72344c07f0d4e02dc440827b00b201e4344488191023dec1118f1a910308a4a9f46a780fe038c0428e331c8e09eca99468980fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1974a5e481184720af407581ab29b6149c5d8856510213816176823908320e8c15f84c329d601d47ab81ab29b615942938811810e218c40882e72886422a408c8111c090a664808435209603d448083fd006e38ac82583a31eb6528c0fd8f1f0032003c14c80bf0a4e4746043952c9eb7240494583fd014a00dc71588a320960e8c3d88245062a3d6ca3e829903721b8c043952518be539c00781871aee2eb46b586d3026e4742a92d54921221b4c6bb54e7811201ac6ef8d771aca149ca22547d87fa0c94aa04f5b806e0ff44808e2b20960e8c12283150f8e3ef4371833904760a04a1a803f001e3d6aa18d061041641ca7adc29901e23344aa18f5aa09724041d1803707fa0c5435b92a9114621dc3e38fbd06761da419c81cd047608f41409435007e005c007861303f60914a188651270a03c47138f5b2096550c68580870efe4252825c2d301fe342c67d8b95026e1dfc82554318cde19da680ccfb172a34049f3c13726e14a2e21589009fd7117c8a9804b04f93ef61fe947d0f8d24061fe89011da7106417684369c7f181430586e698b7005c0148140920306e420d818918b60bcc01b87b107fa228c71588771da60c1ca4383df1c7e098462f86e31fd624047de81ab0a4e4846043902f202e03f484d4901860e0dec43d81ab02ca2404043907521420a548174feb860e0ff41a192111f7a55440d58feaa4230c1c1bd887b035605949bd8feb810e0e84a1895189da700dc45186e318ba3b4c7f593ab294607ec00d800f0282539c043902e9fd725344314ed398ba3c7c62f886303d6471424d92c11da619ac7f3cdfb026e2fb2769cbeb026e37e271fc3fd07be09841a04c5fa9be010400d814098bb0e34a9346e38dc6342262dc3fd124306e420d8436923b021c84849058cba1ba243bc3fd0ed61af43e348639aee1f7c6bc46e38fbe342a370cc5b0fbe317233bc6b70e650d46055819485330b4c1738d08806f1b8c01b8419123908de1fa889683ef0894114820f258107b6aa6884c81970fd44824037837e1b8c21586e3082e00dc0f4886303fa528c0fd8f1f0cae01e420b841b03da334c61480d3019507b60f68f37019507b6a988c0e81970b4c14c403790ee218c371841b082e100c1e6803707fa032c6698c291e96212c4168bad07ea392c62f8fea819721dc43186e308360f2c0659525181e0e340438151242207dc83a40cb90c61b8c20d8403079a00dc1fe81eb03da303c2e981850de609145ca8e3f07ea20f49af8849128e273478b81a501960d4c1a887d5077e19dc3708237124138fe5ca83f51c963f9c62fc09f1c7d21de01b86e3082e106c43b88631da64f9c62f81eb01a60b4c8ba4ed38dc6106c07948118f0e055c82e46e38dc63b4caa546e38372204417686e32a720e8c01b94bd0cba195c9f487330e721a1c35c84ff0fae3e8c6f48bed1b9a127c1fa80ab2516225aa5ec189047220c47a9949b1efe06cc00f953d297a163433c8f0a9adf35e43be8d6ea97b52f4a0c46e38dc606e2a9ec00f00320ff40ed827f04fa1afc05f46e390220bb401b818927164fa43eb8a9515321b8a43dc30706f1215e852905106a641d2408ced3006e21eca9e8857045e0e8c0fd94a300f22044aa282d30fae35e47a38c5d02a2455a408c1fb00f2528c0f481b30bb2551416987d7082635e46f488111c0d553641b817e90af3b4c42b954b845e00da42bd53d10f600dc1d188572a9a552c04387d72a9d554e16981eb2a924ae43d3849b2565553e6858f4705a607acaa4806b22e955361d1954b2a8a377e04382d303d65524036806b241e06cc8ba81570bb2035c6ef4857806e21eca9e88570371550e043818690af0e8caa188572a971f5c6bc4857848a0c540439545030f0b4c0f595492492536c0449107005a0114956862503ae215c9e78187092e4ac2aa4c2d303d641caaa3c9450f7d550e0c483fd03b20ce419280892a860b4caa25543810e550aaa2c7d71a15550e71a953f2a8309a41ef553fa1261ee48474a5d94ba09f2a9ed539037d54961699524aa7321ec1fe8436aa6b035c5e95533aa5e38e41138e48aa570e84a955531810e0e340a89050aa5f38d47b6822b1ef954b6816901501fa422aa95c08721090a6681682990456461aa94d07322ea03e4883433d867a03b2a93c3a11af154961c692aaaa3f0f4c13e551b922a1a7aa8cd029205e088481a4839822620ac41c4fbd83120c1c1fe837d0cc207fc03a81b30b1a17641ef826129e63ef2a84c5b11cee04dc77754ef8cc201d40ff54e79eb6035c5e98dd7071a04dc8ef86d31bcd525e0359497011152ee0968340a96b194c3c85497802203b2882c5370b353e3e725935902193bbe46f937098bf1f64684432b86560f7a54dc30907bd253604380a090f706fc431c863006d21de3ec8d7690c70bcc9f44861a04e4564115915c83ef0ff403681f7011120463c3822c845f1f5c6d5422d8dbe173c14d894d0fa907de0ec9496814307ac1c69074806f3b4c6d69105085606e47698dad220a0e8c21a80370472021c5508a9d03122fbc05082e71c261b8c6f582bf09863dfc06486570e721ccc27f85210d0e373c2d780ab1dea3e3c08740a183120ff411c83a31af638545508a9d01421f7c3bf8e1303ee1b8c13e84c301d63d5ca6d90948143062470a8aa1153a4e2c37187df1c25) (q (ReplayFast.packedGroup 6 0x1ed4a525565830e39c2ab1c6010d89554e0b0815d005554b69498079057954a6047951187ee4efaa46c0a917d551062078d789e9f1ecc7a7541397da1dfc5d6539385b60b9c65d5293a5260b0a9b6d44f017a006411f951125270af48fdc65d293543fe65e80a917d936b69498b8b0156327267dc09723f5205e2748514867b3cdc05488172a9d08b61178dac830f536c01f80190179023e0df8037067a0e1404788a319f6021c0dc8187114654b4052843508560e8c1ff87b1045a16f495487cb0f921aa419483df048643fc0088019012e07ec044952903d6218a116d52d018608b4949c0a9288108b680a8f1f18be441c86f81eb26da04dc5d64187aa5a10d421583a3197a32140c3877f03d6021c78f822c99f72e546388cfb1bbf021c09b94bd1cdd36b6a098dac830f0c546388cbd190a021c6ef95530672061a116d073074a4252047c037067a06fc1d18f37011e4e4c209948d2a5a1f5c3bf9293045a37aaa46c7d71af54e4e3eb8d0c811f342c70a8bed15262a5c6bc808f1bd10c5e3c08316a6eb14cc2cd5367909a45a641b817ca00b3bac80283409f631d449c94eeb868218dc1a2422f8fba08ba4a0c3f304b625043df4dbd860e3baa1d9c233076534261a186331f6133a62e79366917f253c3ea46e1a09a043219ec1bf117e1b8419e83ff0f9216f45e38ce917d600dc5c580ad0f8e1a1c4518bdd172a0b342098d0926ea2dea674c6e1067a0ffc3e386af006e22fc5c587c90b7a2f1c05680c3172a0b347d88307175a07ac6748bed0efe0e3c8944ce988261de41168bd2917f06fc01b88bf19d21b841ff833d11461f1c3e486870b7a36f465d80371c771f7c65e4d0981a638ea674c03718e222fc68482e101521b841ff833d11461f1c67d86871cde210c436825903a20d0c1e59168917f1b841ff833d11461f1c954868719d222fc6dec3f101520b341198dbd1ecf3fec12d48bf99d20cf437083ff0f9216743e38687255200dc20988bf104e212ca46841b086e0b247b348bf806e327405588bf1dea32a2674c33d0dc20ffc3e4859d0f8e1a1c95488a3006e31c467480a91b7a210c4618ef519e53ef60f4837a8dc31b847de553582ca21ea370c6e1037d53061d08087030150e6054823304a9459e025944e9bcf17640d94dd78b0e165c26d4daba82a36aa19ec33d037d3406a1c8c29801e513a1aac41301ae53021a7c3a121a10cf68b3833d069e2e545f6841318520d543ef8bea86ab2e5401b8b8b059a106c1fb92a901862f1c05680870742043480b90d1104a126c0d594ef10e6222489087a106a930a6a9a8b94869f459c19e841b0eda0fdc01b8d011852375c6f3834f01520b34ab15561896617aa6f3c0a9059a4aa4ab18dbc9baf32f465785ab026e55849548437193a0b24055956306a130a61fb80370192035c61482cd0466375c6f387df1bd1375e05483f108364aa46de8843108221b441b825b0d0e4e7c2c081b30292375c09b808702f534068b3833d08361db41fb8751006e31c46858cfb015216ac09b8e6f10862104415883711ba34042ec95650366032421b82c92a8955960a4816502fa0e446695563908620acaa2c087021954e6420883702f54dd620d9168a3eb0e840bf516985f210da8b3c6e11f7b2fbc40bc7d717d91b8637083f703063d1c166823307e202a48b38413010e043441588271086205c434819305fe3ef412a51678dc2035c6f587d71bd144062ec816503653d1e01b8f37a2ce32fa614c0d719511b86aa28d0c87671b547c9433d876645a43b5876d07ee00dc209833d0dc230a47a5884b105a0d3a614cbeb0fbe2fb21a7ce6f26ea1f7c6fd433d882608cc16687b12552030c1a78c2916f644045e38f4b015a213c4158879021a0a5c109820921a243d48fa833c98534aa42098233059a0fc40548dbd107a210c439882b10da095479b8297041204321a7c0c3059a105c1a78bed175a2f1c056838f2ac50d3e20b80c3082608cc166818307e202a4ab18f471b7a20f443982972a7230a41a788909b7b0fc47378dbc9e8f034c7a3838f185145a61d9876d19f62e54737883d1092303c20a9168aac710b488543b3806e32f41d995618fbe32ea2acc7810a5205642ac43b3806e31c45ff8b8b07ee4aa40618c9d19520ecc4224e058cc21e421d9c84b105a225c1d9884f10f220ac055803718e22ffc20880d30ed61ec4a96810d052e38140f481eb0412442c8688c8521ea10b443d80730679557e7fd8254aab708849595547908e551aaacc0a91f1d53be183887b29de0df2aabd02d22fe087c8b1554f997e02a45f7554ba0ea417c110907aaa87210caa0c86d04b154f6209953990923d2aa98c23310da0952a96c2d305b631c2a93c50501ae044201bc037037d399e29485cd1ccd54969ac8114a9cf0d44a5ed27f03014a2e2d5928aa8630b8c1738da8a6a750c49319353211950c6a18821704464922a5dd36b29b601bc1c154658cde1cd2953c5ab07ce4a2e09b81969f7b0744a5d4dab9f7a36aa825c06b00de0af27dec7df1b513d6e1e9832d04fd381644b80ab0766519266ec0f92109240617182d319b920467088df917d60e442d5818124fe065214cd2a7086d00de01b890105320bb411c84190f620ff47158fbd014a1a1c35b93691e360c2c19487c90b0616040dc82ed08320e8c70293851022) (ReplayFast.packedGroup 6 0x537412c431d87f62fac7088cbb07da02a41cc81d310d6372c7418843108221b4443831d04b21d44a08486b9976074c5f580a907f616f43e587c90d0e1d4412c886b110e575e09a94a0abab0fb409a8397297a4a2aae9c5310b35501e32f9406aba34f2c3bf884d111a52b2ae7c23307d62052a56c301070e52b2ae6c6df2b29572e1f787beab93180c2ae55c7910a0c7aae2c387063d3ef6425884f102a21e417f8fbd052d4ea69d48f16ab8710041ef55c18c6a1dd2adfc6330d8535de1f68d77224956f6011801d01d956ee04c84a6ab73008400d80f086af0e1c1ab55b78eba4dc2adac75d1bf956ce9ca8ea6ab630c0410055af87be074417f8df987da04d46fc8ea6ab5b05cc84255ab8d6e33743e355a9861e0dea29ac5350e9d569e0108013017d569601080beab2f565c6a555a3870e0c6aad0c13b17b9567e2008e2aab3b0a0c11e86f0ab37106caccc3a9086d565e3ef8d48ab2b127c28284fa9aef04f46bb5593861a0df241dc83b129d564601180150179563e2d78ef4ab1b1a1ca55558b8b761f22ac4d3950325561e1fd87c8ab0b19543095583801e03c2880c41f220150bea178ffb1d0521964438864ab0308040c9557f81aa068a8b4d169108133ee1598cfaa8ff221ca3f548d872e5232aacc6332ab155f611c937f2af709fcabcc0491d2555de42489ccaacb088c971555980860792aa7c2db2ab1551e36f9196aa5318a433986030ee1539e3168280a9bb21bc9af8135032552d610f916ca873074ca1c54a58b623a9aa46c5b12887021ca09c135297a3a9a9dfc83703014ed632b8f52a24b0fb42d5813d032d3f9e020813e9f0f01442724df99082221c18d4dad85e24efa6bbd395063d35be009801b011134262d883f52a8e392a66ec28304fe32be0248f2498bb008c00a80be952301240238340902335bc3bf87871c0d0cbe88f909b01f2464a181c3e504ad07568858cdd22fd033e33c953a806f00dc0df408fa1161c548464037806e0c0c19783a3019e228c9c98435011e10641ff88110f9216f40618dad03a9204601b8303065e0e8c06788a310224e4c21a833b15220cbc21a80cf114600dc18193930676061c62e83a30fbe204262ec0871fce4102548c7df21fe3f9c86f4811997635dc5f580a91021242ea15885780ee01ac24e476b801e0502197c32f019e1dac04747c195321f7c548476b883202941ff87b1060e0f7c0dc876b053e228c880856e8ed70ffc9df46f7868a01341a144d18df24b9a197c303011e106406783ff006e228c21b832f0f921f1c2de8dad0186149c37b84d1223d1bdea2193b51b9513462938f87288613441a38c5f06791346237833d810e406a060c019001e0302197c0cf12160cbc3b5830b06061edc01b86f709a20cf46d644d18606023c20c80cf07fe10dc485830b0ed60cbc37b88a3006e215c06184d1030e135c3e0886381b22ec424e485798ba43844318fe70fbe20423e0c0cf0606023c20c83ff086e242c185876b065e1bdc3e081b918ba0c241e988a30f6202949c08037018613440c3900509ae132c3549503195e0b1c0d881ab0b3614dc238849d0ca6218c0438856995f53ac534849c8def317406788a307fe00dc3e586f7018636b4a02938521c2448489487a11fcd242e06783ff006e242c68487c69217023c20c80cf07fe10dc05287b107be0a84a5288a306061edc01b86f70d0e242c657833d18ba218c89288110e061bf488f91210932021c80b46f798ba033c45183ff006e1f2c0618dad224a448c43186f710232fac0438df9026e2042802c025002e02f219ed0ff067a1f7ca464e3b8ba610540d24d6b87fe1db42dd87cc985330a4a1549cd882a2732657d00529721a241ef433d9c764e9a181c08f0832033c1ff82f1086e0e8c1c292a9114600dc0618dad195e0756043901518be437c7f3833d03aa0c0c3bf9413026e35aa657c037010e0b6c6578c9d171604dc2d594e6a88316e427185910a994db642388e89f1f01141014f87871a35da7a3d56b00860d02067c1bf1e8e023c06782f129b93e0e3848e4c9e8f06fc04780cf05e24fa279dce550f72393279bc82b2a012a4e3168629068d25069f494dc819f54a406783a30459033e06781be8f0b0afc160823f26c91a5e30486010f29045641b884c819f54a4067832906163d1c01b81151af6553c0438e150efe07543d3833d211a52d484a433d830e1a5a0ead117030e424a08ad5290856033c1e9832906163d1c01b8f37011e00dc19e93e9010e1f5c5f68edd1f1e210c064882b25260af416181150cba01bc79d8f872a7d033ea94843108563d1c0478037019e35ecaa780871c2a1dfc18181d5222e405434bc7a709364442181c3390606405488c90f320ce1d0c88387910416194c8884303a6da061c007909529621d0ca5a9352819f54a4218842b014a3d1c06741d5a6da011c7c140cf806e3cdc19e80872aca0f7c11883f30fae033c5f687b91ece3b72067c3f30fae2a4c54b8d7917da51040c18edd0b623e3c41e8843128237a44a38891105621b434686970b9e03440678303060a045412a84f103aa1e143ea5565aaca38d27a3c2db1e8d55d631786c4aae719843ca557180f20b02ab7c1cd03960afaab6d2e524b6094c88549238586248c15f556b86823bac0f1556980d650aaab3c6330d8954a6a9481bea94b))) (q (ReplayFast.packedGroup 6 0x3922b51c7a10f363fdab50c2171ec95a7e24b8e54ad3b083c7b0569b8f9e3962b4cc7cf1ca15a5eb4a85970b0e599ca0f84e2ad2b165c2c384dd04f6136ab49c3db0792077c0f2863305055a46ac281c90c725a3e3cc968dacfe3d62b45c5970b0e208cb2684e0acef1ecc3d296771f891e963d2879d1f2254647e05689a0121e7480356878cea1bd434f56859f76599c7b856839c62084471a5681924e07c2ac2c1c90c5a5612b3fc20f1ef95996b328f9cac3f00cc95147998f6a1ecc221961e8eaf244c3ab869a86ef158c1bb468b8d16001c48343778f6619841bb8798acfb1eccb3dc6610f1d46a602691a8acf31eccb3b44cd8f6a1ec437987190e1a39142668e4cacef197c2af878eaceb186ca5756739fae1e747ec55198f661ec4a8c56719f1a1cfc7c4551986725462b37d3d9031d59b62b1878eab0b1ed43d984432b0959ae024826d0f2d599e3969666805f00bc30b9536acd3151c3b756678f6a1ec41379566accb05dc78256639ab61f746c05661871636bab2fc7ad0f423eaab2ec7b50f66072422086390c25596e32186451ea1596630d86191f81595e28f9152aac312cc310896d0a39205eab084b3102d2d06b2b8b6b0d322d02b2bc6950d262d12b2ac5d30826211436f8851117d594e09b91692515594635c8736876703741d94caf867232bab27c4a309c15936136853ca83f09b47b549178c9e507a476c4bb0072245c47641d7807a075ab25c20720f1592620880d30b8e3992b23d64720d6427c103907cac8f591c10f821324a9591e93a820925855916112821f24c9590e03781fe8ed7006c3b5429987f20a62b20c1952c7f233c2ee563d87f61f1a77fc3fd07a63bfaa53c0cb294e0692b1dcea7294e3982b1cc3fb2551578e2d295e31591583e0e9800aabc71694af187f7158d578e2d2960f2bc61ad4564859d29561fec55d560d87da065aa18c07527b94596a1891648ab317342ac467785e619da1a8c5af06a108be3ed822ea82b1fa4a0a457580c615d27d1c3e72c19068620681a08b47168c7d155178c52554229ac3ed2a2d0c461888534ac6f0f643448687078e0a0aa4fc5b7293d393eab78e4e9cf70fc473d5635843a081496756058886072cb02563380420502b18c3f1033158be1138225043241a2b16c3c106f958361f8960cac57422c10492b0ac5318d422f562780f2512a0d3c0d3034d58968e880ff01f6040c80d56238216042480656218032003c05e561f8cc6184a318c4d70c6158761118209259d586e1ff87ccac33048c0a05617840a086c83c560b8392582ab0ac49d088211643095613a6a63c1c7be8e352a67085c7a2552faa6654bab01c0752c055846548944eac1f168c2d28acaac1b0fd464a55e38b4a168455e4dbd831236f2484c5a5121154cea99822504523e720fbc1f72bc5582e0e6827eac1318cc36556078d0e1a22b02c6630d49580ea51866906bd58068458213256151b6317946d0d9557fe314862d068557f63bf87871b49167e2d285a10b3e2f0a5d5c77f175557ee80b90850212426a7adc3fd1eb557e680d90b7097642a2ab5c3ff2a061f320fbc1f72ad608441139074aad707dc83d820d213944160a0956a86130c2488255f78d5e1ad422f510587ae0c2c88255f581562dbaaf9c2df05ae272aaf8c5ff0c1a1b2aaf7c63321f957b62d185a50b422f3279fc3fd1e7d48062d185a50b3e2f8a794d2012641277e4168ea28167277c05946318c623ca2a76c3fd29d957ae1e583c1069101060208348abd30f041a04b73815a02a45b94f0786623c1aaa5d5e92bda57ac10582232a9557b6af4822b042a552aaf5d063042e492aaf4d5e92bd6081c10f954aabd74b04104909cabd349cc929821320d1579e31a876eabcb0f4c1e28348abc7578495592b3045641caaf0d5e1211a085484255e1842e084c9714c6980e601d443d42d985b2578463482db15f50b6617182d89fb7180c2fb876e9dd73bac7ed42d985a20b645724f2380323c8aaf0c2d305962ba2aefc60f0bfa1dd2aa1c0af0d2a550c751542f815e1a54a1755dd88223982aedc4352369576629e946928ba080aae6c5892b1a1a22a24d4050ca25122a56d4ad0602573c44555b582a64d9c7304d778eba35daad0c0af21c1565e1ef835d05790dc61b893c6ab07054c0f655418c4e4e32a8cc6370ee13a0e74195b51a993a0e3ad8e82a88356f4a208612a9ff428c3d3909c811701ac04554dd9e4a079431987c6a96b0044ac154438022003c0774749a6e61d242cd5441923200940765431aa3208aca5a5165a2ca46541119518a82347148ed820b23694e4e8bb916504164652948d28728d21f1279bcf37108549862e780d72b993d2e2dd939e9c230fb47084e2b855e0e0a708c5ab25210c7601b831d2b2d25061a681f0873302aca928896863b50541cc8941063a4f925dcc20b21690c7618e959f1b0e1444a188bb907da225c0558e1092830c741fc89411c560b9c3ef8bed1b9a0fb40558511112e3846421882b29fd36a62098f4a97d704d4ad043999b520c741fc8beb128238ac6e585af1c220e64a2150ffa50e51a4a2e88af24e25102741c7591a7536ae94394690f8d32eea6f804100360512435c39720c50c7601b9597128236ac9c9831d0fbe2fb487f8cbd07da074c43592611b9a210c34a954090d70fb41fd87cb0d0e) (q (ReplayFast.packedGroup 6 0xbc7d996950c863a7c7648ea91c5222d445c88d512223b447b88ef11f761c2ca4287a51f8a3bdc73c853b0c6e3f043d58f911dd23b3471e8efb842e3d3277bc4b701fa1462778c7b50f6218cc13786ca9dd311bc9f08fbb1f821e9ca424ed1844e08a410887191f2238f47a693e100de52c4b2c8fc50f4a19b2764c667005e1184761c2b709393a7e0178fb309d613b47df8ea9022e3d3410b82b71c7938a603184ed24a11b563da87b30f62072413d86331d0a184c33786c286ef1ed43d987b1039218b430986530cde1b0c0a3416f8c36188c7fb411b84da05ba060c0392a6d019625984b51dc609ec73140619c9a08a47c0402f892e046c03086190c86019424a87b12a5e1e9cb3396a70f721c243368e17121e2434290939d280237540178e391c7a085471884a9097638741368e9f0182388449a88f31ca100be08d80610c32019411582171f223d24019802f280639d4254826d1d3e0304752893511e63e92030c06500c212547ce8ff9092e392471483770da938a624b96651c911c9e39389048dab084c7ac411b80ca018424a811b1f3a3fdc8b98edf0daa3d6410995e08dab05e4714411b80ca046c30d9685044e3e4208dc0650daa45cc31b864300ca01843d987b11d863eac7c88ed100761dbc29c950d114a5004764811b2cfa3bdc2a7806708d93b267a48217092e38e2761c22b042a38a424b8e309c5345cc24b8e591c4a046c0ba8e288dab3e9c115969e80cb018424a951900ca3fdc8058ecd1eca085cb4f4065aa32018424a80651ff23f143219659092e39643d38ec30cda243c9ce8e97295e3ba429c91a90da93b0e3848717028e599c7c646d5892a3fe43218f15092e396436a81731dd11b5624b8e592a32596402683370c66051c3848fc50f4e3c4433645638e1219b2032c4950ac61b541b680651dbd0db61b68fb68dab3b3437995190c86596436a8f4d00ca3b0c7644ecd8f6619841b587908dab1bcca8c96590c86019410b8efa8c57596432188b912221d822b1c4950f6a1ecc0328ecd0c8618ac3c787910a9e158c1a6836b1de201a436a89170dd222ec14496809de33d347648ef11d2e019c873462b892a01942c385932a32153476686610cb23e0c7a68ec91ec214fc3d3862a9f071964a8c849500ca3b34b2c86430daa0d343c9854f122e22e448890f68dab54649fa80692cb2190c36a821124a222e448887a71f0619b29fad6590c861bb448690f78f4e19b41088f838e121bf47fe96671f091b5603495192cb2190c0f882170daa3bee3b0890f273a3bec74b953a9df7125c71246d58daa125c7284ecd9f6e3b7c1b6ce97114a1bb4a00836d0c7a198432c8f591fea01a448b88590a9e3b343c9436d8f661e3c3c8854f06d6245c7ac4065892a1ecc026833724e218542fb863307521e3c1b6836b0a9e125c0328fb71c923fc47ac8033122e083c4598f7d273a09b4a0184bb1d09019632187b30f1e153c230806508da22e448887611f06085c3848f5c9d9b0d3436f81f09d873a5c9ce890f0ec31e9c3364061ad320184379864d092a10eca8c84971df63b0c7248e550c361e74336890f121a4e74a008e9707023894714804d235214e43b04ec380c25a6477d864d092a3b0c02683370c2a3b3487b8f119e22243a766c04d0c2a0cdc7668f05070222cc788d39d27ea52ba766c04d0bee0cdc93888311eb20eb4179967e9d870184b4c8efb2a32149432684950b0e164c2a68ec31fee3b7c74b88a5280254742a7856e9d875464326861b21ee243c486939d28020e0410b82291d863a5c7888f651f1220c41b480790cba599c2fb81fb200e5a848004ec38452085c7618ec91d9a20c41b480790cba599c2fb81fb1dce3b8cb50c53b054a23cc0178e5c9df7125ca8c86f30c9a12547db87a51c7a5964336890d28020e0477d82171e9a20c432e87cf1f7d59d61148f70a1ef1bcc87b866c8ec317dc31988310d165a8472a468b8c361cfc3ce866d121e4e74a1696752a1a113c3b0868b1c995a660309699092a5a9439387cf1fe95a6603084952d5208ac24b952f0e4e5a62b54c7cf1f4a1c9cb52c4972a5d54ee24b8e3c80c31f3c24a87b100c23edc7fa96a51fe254ec7be89051eb2125c72496a92d5a5464b5194f51fed5ab6b568f58ad53125c72496a90f723fdca8c96ad84263e72b54c4971c921ec43ef808716d954ee24a87b52d5254ec7ac56a9892a5aa2b55c7b91fed5a963da87b104f618ccb3386c32ace3a147be84a9048a00e4b52940311525aac40d8f591ec6045c75a56a58c465a947fb56abacce3df4b54c20f2bc3125c72440618f9e19343da87b10f4257847df861b2d523ff413d86332cce1b0c7468f85095200e438b806128055aa630d87a10c9a1c24336890f273a125c7288033005e08a4a018e8d1f0a12a413680c29ddb3ae47dd80630c363bb2482c7b5054e2412af0c7a10c9a1ed407a93870dce0a2432e95e1121a5aa47a6861b0cda1c2438b8f5d2cce3d12b54c7a10c9a0844b42866d0e12085c24b8e4d2cce38d2b42c61b0c2e5a12af0c4952d52186c30b96591e9a3eeca8c8211092e599caf056a9a8021bb43d0864d2d5201a40f88787122d5aa67a684971c6208a47a296670a763d74736870900c200ba87bc7792d465464b2f404d809a43dab53cfa104563932b52d1732a323b7c7ce849702f2) (ReplayFast.packedGroup 6 0x1b0a030c7a5016a12cc25a80611fe209ec74240618c5600243d280b5096a1ed43d987b11236018413d86331ce2244472e94190aea13b474f4061801218ac3d280b5096a246c32184b302de1bcc7c080611d22089c10884ed1f423d74776906727c2051c3ce90008c5700243d280b5096612d40b786f3005e5a547788ff11d1214ecb3586371d7240043158e2882df00bcb4a8a671fe23a2474e93870a7502d600487a5005e5a5423087b1016a299c0b78ff1120a1e5c7be81170e263d646e9820d093a3e749f096aa920b299c7f88905055a03d2482c9051eb2188475a93871e5a14ec4598e85273a03020b7c02f08c2127402188ef005e02d4b4a871500123a849c38db70a7613b40b78e5c9d4302d40048e9d92361e5e3da83db07a21b9c07a865d057902d600487a5005e5a5437980b50f2e09ec7788e851172246c72e4e918c863ae42288ea10cba08a41138e211d4a419c9f088311d823afc74a879d29120e0248dc11712363d1411482b71c61246e10b8211056e38d2488ce71042239b23cbc0b50de600243d2802f2d2a1ed439d8e8f0f2e22e4488966b1cda085c15b8e1c92233a7472e82170236388245cc61b0c8613b471488b51172235448885150fc219b23cbc7b11fe23a14024826d0a761e5c31b8eb51fee13b43dc8dba816b1bcc3d2802f08c21b5405a873b02de3b0c75a416f8f6a002474787a50daa43ec48d88a5273a5004487816e9d1f0a9c52bc65d0de105be3d987ad122e153c0b7930b2cbd05be3d682170f4a186c321951902de0adc3b08e5482df1e9c75f40b58f4a1bcc36a8039001200bcb4a86331de202d448d8f7d021205bc75a81171eb105be3d2802f2d2a161c3d88593041e08347248f9d27c201340b78ff70a9a3b7ca01853f1152370c46a87db0a39246e321836d8c36257205ac02f2d2a3bc43198009016a1eb41b682172cfd0db63d6891b04220db472447ad9eb21e9c3d68f652a323d221b6c211041a3e749f0804d1fee5a8c76f836d1ff1246e7be8f451c6a08543d38f6d27c23e2236ac06309da03f48dc44519d6a3a841088e9c816b1ecc3d889dd0fae2992004c7a5005e5a543da87b10392114405a86f30daa3ff413d86330d963bc474682451f0a12d4084800909da3af448d8e5114ae3fd4321861b21f6089c108939d1f4a3d8448793e120ce5a243364a578f661ec448f866f2779247e53287d714c5246e23087b30b1a164c1148225041e3fd47d28f611006195c7ab85651e1a4ef4804855314ad1b5605a86f308a200bc3d296950f6a1ecc0e484b30daa394448d862d1d9213b475e891f1f0a08941078fa51ec245044018ee702e63c3248fc62d006612cc37987b10a763a3408385bf2ac23d842ed82131f4a10d41178b449237118424e46d58f4a12cc3108687016a114401796950b2e16342c385930daa3fd439a82b71d7638a4459939d0182046c74646d58de61ed43d981c90c5a3b2427686d4816b114401787a52d2a1ed43d981c914ce3ff4259891b1fea18b405a8f850e26297c30986571ec2083c24d8e50816b18b45338ffd096618843d8853b1d1a00e406088a91036247c7288107016a3af42df8f6104263e948a08ee702e63c340d5946a816b13b40468db71b761a4c05a491f8c5a14ec74685970b1a161c2c9924d048a0adc75d80fd011a02d248dc7a508a200bcb4a8a671ffa12cc23086670e1636dc276849d0dab0adc75e4451805e1e94b4a84eb08a21b5448f8a671fe21bfc6db802f2d2a1e94230845109d61b5448f8a67093a12d4744811b0b0a246a533c7b50f6256fa36ac02f2d2a1e94230845109d61ed43d985870f62164c0e486f31da209ec31986cb1de2091478886d5277a294c24e84b51ce2089c73a804d27c215340328e8f0a7e299a36ac7a509d609ec01796951de21ed43d886330d96091478886050daa12d473882270452084473a8e1d1cda01349f080430cc2019474781e51d223ba618a8fde8dab1e94275827b005e5a5477887b50f6218cc36582451e22186c230849d0daa500c9ce8ee89e233a147be810900111b56778863304f600ec01c8e630daa39c402682271ce93ba627586491166508c02a82929da300bcb4a87a50e62114627587b50f661ec40e4862d1da218b427587b50f661ec432b866f0d86247c7ae88591166246c9ce853b1d1200e425a8451280614e4311876f2001246e1ed83d1057e246a48fc4b30df236da48dcf5d1f021c1c1468cf48f4b00bcb4a87b50f661ec40e48fb30f4a3edc316891b1f761b0c38e8fbf09d629d4745491b8f4a3edc0178fb30f6a246c37986f92aaa3efa48dc02f1f66246c7df84eb12363efc3248ee9123e22e4a11805500ba3c4248dc91b0d0e1e947db862d005e3eccb4a87b507b61ecc1e481c90ca2184c00b81e31e2a39e414184b70e4a297a78ac7a51f6e18b43d987b50ca2045c7a689190a763dc41078f11852638f2774c7a51f6e18b40178fb32d2a1ed43d981c91d9212dc73c853b1ee23ba431e86510cae3efc7a6867529653ba63da87b30f623b463098a7594ea1f5c5394ec99b6e294c745c66f0c25246e3d28fb70c5a00bc7d981c91d5213b474588b511aa246c77b8f710a7639e2745c0630f66508c234863d0c9a153c3c78fc49237040c27687b50f661ec446a891b0a363a2c7df86510c263a7e3ed8a748f4b)))) (q (q (ReplayFast.packedGroup 6 0xafc024952f00ee4e6ca588e4f2a3204ac72c8e55066e1a2c3af8d2c838f010c235416f85921b3c1ed83d1058621f4675828f08a104c62788ef6805f0024017837702de071c0988fcc838f561424c8e4082df0ddc01781c700121ed43d985870f62164c0e485631f5e3f3421c86210c5a16148a095191dae15347eb8e970a7e22942c6816f0c25163631e86510ca6195c7ea8fd91ea219d439f81c3100116160048f950b0a00247ca81c703921ecc3da862d0c2600247d7822504263dd47a896970b7e14ec7568e7d097603e44b545858cae084c7a84377805e0ddc23f8009092e39021bbc377005e00242b18fd50452085c7ba87271ea1158e23f802e897308a4a994377805e0ddc23f84970c7e071c37a861700123ebc7ba8e410972158c9ce890f042e19b47a88ecd2a3259ca2b1c0c11cfa09b4657945d1fae0cdc74b8ed6897308ac7ca4377805e11fc1bb44af85120a3443e8e3086ef00240e386171f5e23b473e821104523d442c28e40838f002423f8faf1fa218ccb338f75038e3f341bb8e410086079418a84af1faa1c0411382111f2a3d4483393e1066e3f647eb8ed70f3a0182257c3771c8257bc122827b1cfa00e40e38fcd2cce3dd438f8a6709524fec454881b1ec63ab408b848184223d421bbc1c71f9a599c0eec2291ee9071eb338f7504f639f431987b50f66072439484991c8204141078f510cae184c71f896f12f61b447ea41c5aaaa3f52098c4811c9100be00481c92d2a3f24ac28fdd005e3f843198ef10f3202d67bc82111ea900be1bb8fb300123f24ac28fdd0c3602d47f4802f02623e640e28fe508aa243c9ce80c11d0209b41138f78838b04c47cc80091f9256143b08fdc826300247e495851fba02d47f4802f06ee09147d98e1903ba3d54a75807d069a0dac7f681311fca24d47bc848504523912098c6410e7e186c21c86750dea1154487890d0fa61f44489939d120e24b4b43869d038a001c0e38789095e12e43de81312a1907760048fc9016a3fa41bb8fb30ac60774ac28fdd042e11ac7224563ab0a3f7432281c30c3610e422187b50b2e1ecc1ee858d0b0e0724a03804d0c263fb476d865b0e7e3a5c9b08fe4816b00247e495851fba072431b879901690dde0048fc92b0a3f74b4a83771d021a347f085630c563fa23b0c227045608547bc8e451e4e3d52346c7b50f6258222b1c02f1f66186c060939d121e59e47f686410ac50dde0048fc92b0a3f747d9827b009251747f081e3062a18dc7f4802f06ee0cdc76d870900c10dde0048fc92b0a3f74b4a87aa80c3186c74b8933273a17bc8a2402f8f3a59e47f64009805e5a543d2800900c23f74321861b06ee3fa44738fe110161a34740804928ba078c3d583371db63a5c452939d2802243c3b08f79045208443868e451eaa19b4833940a8ec3190cb358eb111e63f949c386f30ec11eae7cc822b044e391408d8f788d1b00bcb4a87a5001201847ee83771fd2239c4058fe10c36190c21d87b501824e74487868d24e20cdc7cc8215044e1eac7aa8f7908aa3a3c7f2468d8c3603049ce890f279e12ec7f485870f62164c76d854d0a7e326452a8dc30d1a17d434987530cd9239e13d86331de23de41148227042239147cc8f550086419c02696931fda3ba476d480b848a1e94017800900c23f7430d8fe110163f9433a86f5122e3a0425d88e70181245e004802f00c23f74024826d1ef208a41088e45014e3d52405c009005e3f84b4a87a500c23f741bb8fe90c36190c4058e8104da3de4114822704221c347228f991eaa419c32e8fed10621e74780866d28de0e02405c009005e01847ee87b507b60f242c683d1013e0a0c7478f55042e08547228f9900860adc9b581b328d50dde30d87b50c6e0ddc7bc8ef10a763f8474084bb018222a448a862b048a5a1c7f28e8f016b3d5410b8215016918ae31b81e31d36010c7cc8425845639121bbc229044e02d672293e11f310186004802f2d2a01847788f79016a54647cc82250936391205ac02f00125a543168061016a3f947788f7904f63a048d58eb10f6a11843d9858d0b2607247f483770cae184c2128f5710063fb478085650f36518a212cf7907920f447cc8437084a1ea45244377801200bc7f496950c5a018405a8fe51de23de434387a507b60f442c385931eaa0afc146820d1f32450476d854d0a7e28143e7837680c318b400487a5005e1ed41ed87b307a2161c2c981c91fc201847f286490cea18ac30986530cae3fb47aa89171d023dac1368f79057e0a34107820d1c8a3e6415b93e122823ac47f48edb0a9a13dc40549178386188421d80c1114a50044008783122d18ae004802f1fc201847f286750f4a18843169695002e24bc122862b0a763a0425d80c114a622a4368951a8c5700240178fe100c23f947bc86fb002e24bc1ed83c905060f4431587371f3210dc5214061801200bc7f0862d0f6a0f6c3d983c907a21ec40e486510c26005c49780610e4a3de4141862b1f3210dc2128905949e1f5c524462b80121e9401785870f62164c8a08caf1db615347f4853f02df1ee454240618f6a5552004c7a5005e5a543da87b303920024030862d0ca224643098017125e02d437383db07921ec4392828302de12cc48f416f8e4a3e040b781171eba083ca6d8e4c82df1ec475c84ed14e902d63da87b10e3a) (q (ReplayFast.packedGroup 6 0x374a0e2c00709fe5a2c8a9853d05e615b40df416f968614246dc40c19eea083c7a8407dad3a3e12030c7130df23df43288f84805f13fc003965d0f62123c017865d00c201f4b26968b22a6151c38780c1042e3d943d694f481831c3c3d88e851fee12dc3dc8dd280fb001c017965d0cba123c7c3968d00cb02041ed83dd07a254bc114961280c3001c247868709fe01842b691532d161cea030c007091e1a1c27f853d00c2593439d406187b60f2414182f3037d00be003848f0d0e13fc017968b22a615b4032873100c1019638586f91fe901863d880611c2e1f847094061a7d21fb4283402f800e11e427f848f01021a1cb2e863d0a7a0f6c1e482830e6a00bc3898229041e3d64330952f195e3f347fb8ff51ff210ec02e861f09d619d439f942314e24d52017c007091e13fc34387350a7a0f6c1e4828308f20204b2e863d1f0e0f741e88f751f0a3df421d805d09d619d437c8617284629c4a979613116632bc3309671120d00262b49152800f072401784ff2d2a001c004958500c2019443e866329d601f43cc834d0c2a18dc0608935054a11dc2a7855f02de07147df8ea92cee04042788b4e838b1c2c259961f114a22a49ce892d11aa243c0e281df200e13c475f41df83be13c4804864108a5077e75e8ec10f3a11520e2c0870a3105be7db8ff71fea3ad47fc8439006612cca0186750c8e13c439f93cf14a217d2060c00900ca53ac03e86632b0a001c1e883d7018211dc2b0855f0ad23c141be817324123b7a060c1c9001201943cc86370c2a53ac0309585000e0204017870b0182587c9ce890f04523e24a97836b1f1a19043ce866c818359d40034065800e0024ac2806509725a32032c06100125614003802f09fe5a540328fb71eb212cc06082131f3a54647fb87b10f722d12060c0092b0a001c01784ff2d2a04040838eb52cd63a12032c0071df600bc0308009000e587c9ce890f042e08ac7a495191eca0304a42879d00c903063208065acf23da2030c0092b0a001c0b78ff100c2085c7ae406182de00240308ffd00fa24d4032406180ca05bc7dd802f001256147f886ff039207147ae87990c6e400403e94eb0cc621f406084b51d12012413681df08ee0c542b0855f028e2d243ce833700c107160b780092b0a3fc410b800682df03040049585005e13fcb4a81c904f618cc778879902de12d44888e8482df072400486330f3200bc27f96951de256140b78fb6818300bc27f969501823eec778806481830024ac28007005e13fcb4a81c901823fc43198ef12d1d04c61078f588183001c019861b27f64e744878009000e00bc27f969500ca08ac10b8ef11f423d74a8c967900fa24d480081471ffa19043ce86ff0cd9019603280092b0a001c0e48f7d1f02085c31987991e89019600495850886001c01784ff2d2a1ecc0e48229041e3fc47ac8a670d1a198c9de4009801200bc27f800701021272004c00700123ebc019802f09fe5a540e4862d01823f4431084b3280622a448a8065048a07140988fd4838b1be4a66406580123ebc01780c11fa212cc00380330c42500c452862d08721ed43d981c9242624bc00b86130cae16347a88fd704260ce47ca4007805e13fcb4a80090f6a1ecc0e480070c5a56147d78e4100ca03047e884b302623f5476482b7038d04c63da87b30ca2184c3d8891e81830024ac28faf0c5a00bc27f96950f6a1ecc3d881c904f6299c73e84b5123e3a2a032c009000e56140328f75005e13fcb4a86f30e26299c7e84065800e0024ac28e41249a09147d7862d005e13fcb4a87b503923bc429d8fd11cfa188425980c11152245403286f30df20712032c7b50f6653347ea86510e4a297c30940078012001c7208fcd0086019473e8089001204c47e8806f1ea2596c1bb406580ca0a3a1bbc02f00123ebc87d939d042a243c7ca94852a321e9c7eb428f80123f347ba8e990901071e2788eac826300247d7861b005e13fcb4a827b1de2299c3468e7d1eea1bcc1228039096a43ec454939d1036243c7b18ead0902045c7ea863f0cda089c7ca951920ce59ca003c02f09fe5a540e480070262121472686331de21e64b41411b842238c2032c02f09fe5a5408d406180c201920b7cf7104223d32098c007088600bc27f96950f6a0f6c3d983d103923fc47db827b0c663bc474287990c263df425a8f590cb604247fa82bf051a2bf2003c1c70262110c01787b50f6607247248e511c7a185c385865b087212cc30986371caa05bc1478e1d06ee5214487890d273a24b49518e97089e001c71287570be2114471882111c6a09b4a2e8337042a38e2228c65b29d601f41a684770a9e157c3c48e5886ef392432286411c62396403e8935296254ba147c4b30e16185c87d88a9273a2454487866d0bda191434f8e3104a201f449a8e3482df1e74b3c8e58826300bc33a86f9038e392471e86170c7e12cc0b78e35051e387487d88a511524e7448a88d5121e1a6ca4281311c420ddc71882a510f90dde71e8439038608544008e390ea6546472a41318df204c2147c02f1c7a12cc36784ff2d2a0f6c1e8853b2cd617dc31b8e211caa13c4147847700fa38c4163848c851f157c72c879d1b7105be01781c71c7a12cc21c8e490c7e185c37c86cf0d0e110c27f969507b60f443d883d70b260b2425788ed0e6a33ac70e8dd302de) (ReplayFast.packedGroup 6 0x1f84384869f08a2005c0128189083602fc1b187b104861a2c9b985bb18b626949ab864515011a2e2c094ab0d0e298c4d289f11d6629ca121c451004a005c05f8e3f05e61adc9cb94ab0b021a7c71f87b126e616ec121871d0d15090e1fd87b108a2176c71f80172c7a090c179943512420ce430042438bb6182c012824307be1c9c49083292bbd1c9e71f85fd003e005c3928089126a10d40f1954a8e1311442c246c785b6443a266c3f709991a7e34f86c68deb0b6c86f46c78fd21f84524469f8cce38fc38f94ab0b7611442af84ff0b8a1f844d28a6312fe183c540469d85b6074c879469b8b8a58fc75144519c7e148471f84510ccd1a362e285928d17007c2218017088231d2333c7e106c5191e2e185dc8c8b04dc8714641800e09fa31cc13706a118ae1f8942e8c3f001c1ed83c905da09fa30bc3fb086d0f7617683dc8c1f02ac2354605a51604dca5e46018802153435b8f4b2bbd17c6200939e8bdb108c58f45e994262744751898a8b27177446785348b0b1614529850912d516361c681d3060237e22c2c50f0a0225ba2b1c13502f9157e2d285a11329069e42481a689bf45c421b42d78fc225fa0f3c0070bd1046e2d595b6805325dc08d81e70f82137c2228441133a00a41f68a3d08120e5416b889d105a064c44b809f1206296a2a6c4010d6e1f1a28cc401265911462de845087d3449446f854485af26740148a3d084e0b244ce8029147a079c3e0860b0c0a17f400b860f004a25dc16b8e73140e3ea411c959f08021adc05f828283cf25dc04381e7147a0b8c08d839315420fa426f8409084e4efc44f4507846603747c943b3886a41820f3c0291339066e28193de805300a40cd854d140e141c28c8a990c1e17f4302860b151a137c33982d50cd6473a014c5070052005c09f81e7033615342838a1b09be18142fe801f002e07940ff8a990766157c8e991c7040a47022afc5fd0c1e1dc43ba84b98b76111e35b94aa83cf066c2a6850703cd0ece22084470ea21d6c3ae8aa1097229ea167c8650635079e2fe801703ce279c5038a1b09be00a40e982cb027e46ca0cdc4350f820b3c164856315421534503850714360fb426f82f32c7225dc4f38a5b287202a42d7819a859f158c55083fb0a9a281c2838a1b07da137c16787c10d6e52ac2ce855f032d0b3e2b18aa107f6153450389e70b0a183c2fe86050c162a34167843714de106c1d989bc8b0b153450382330ac62a841fd850714360fb40c19639086e296c20184171d4656c451245638fae2a622afc83d109210dc20d89bd1b5225da2a6ca990a9a1f5c550454d87f6141c50d84df0bfa00a400b802503ca1f04b1c82f114b6151c4f380c503a602bc09f90dc8a8f1adc76745198052005c09f4507862a046a26fc99d026a046a266c3a323790d161fb8344897316ec2a644afa4d2495c107906e893312cc0a34345860e0e8c1a2448d860e0e8c20b837889035654464883c88d704dcb2044558fba1f8c557445393524ebc4c44451888a1104a6b43778b6e1ec4222844706ed113e22784f709d645e2227d2d109da45f2212c2ed272d0dde0c4837687bb1064a0443778bae166a1b1c7db155d0ade32190e727f50a362da950a83bf0bbc4a441dd81aa2732073c81d01cd071654c856d150104c642088dd0a85046e4bb8037143503061b18820816b19e433e82c280fb17dc30086c680cb16dcac340619c021f746ce402f8f4e1c24a7a4007800e122403e802f1fba01840178f99000e12442124061805e001c7c38339016a3fa4032965d00c219847f6879d0c321cfc3da84410f6618e4a0c8fe50c7a0c5437e866d121e50b43b2853922a61244b458e4504523de205ac489000d0196003965d00c2195c01784891fb901860178007091201842478fdc80c300bc0038061091202d2030c00700fa0194244806080fb123c0034065805e137c7ee4061800e00bc7aa8491042e3912017c007092200bc003806500c201f406095852d22208c7f840c1800e59747e88fcd1046195c060407d80c2001c032802f00fa3f4441181dc80fb11e40034061800e019401786390392393472088232b0a0182032c02f000e597403288231c9a01f47d096a704263fc432b8f5c80fb001c411802f091e3fc431c804d1dc6085c0b98f5d1e1210d4a83406580fa1ed400384410f6618e403294192cba198432b811b04523fd43e78ff882373e143e78f8c80fb1ed400384410f6618e40329419056e5972032c0072cba18e408d80651c6a13343838e490ca23942032c11b00ca1c64383807d000e04c4b2e40658236001cb2e8f87038a01947be41c58ca21c0c7c2411b800e046c0e2848f1ef90716003965d0236077c0e241318ca204c20efc007041e123c7ac41c587b60f4471a8e311c92194415f8e5109d60a343378cf48237199c0038f8700ca5a0a030ce351c921e6408d402f838a00bc03081df1c9238d408d802f03be001cb2e863908821ed43d99419056f1984b4d8e5083bf12440034061800e0714017965d0c7a199cac286510cae018424981de851f13b42758ebc83bf390471a8e511c6219d4275828d284221620e2c02f09fe001cb2e86390f6a1ecc0e4964d2d16071424995850ca2390470e8e51096e1be42758ec8838b0714003964d09fe5a2c8a9802f0d0e1ec424885471c3a392425b870b1e76))) (q (ReplayFast.packedGroup 6 0x1a2c84282092555267e3ad875f14f9265e344938107ee265c4ce8027002a04fc0e581c905b62564043903d040a40fa4cbc60d0bfe265c36295f10a42005401180bd039607244ce8431133e43cc88382072215267e0e581c90486041c8429061040e41ca4cec015003a02224cbc1cb0392499495a8431040e4b924cac015003a008c05e8058932707340e783f92c16581c1ef4991952a285c3ad8a9c9317106c1fd93809313086c1029080930f0fe400a81cd0392008c1798a5d2c1525ee3ee897a9307269c3ec899e92ef25dc525497f802a009c09f43578f0e0d5a4bdc7e7155125de3ec8a3e92df261c056899292d7005401180bd2b3e31724b3c2e9084d151e177854692bb27b44e7875b13e525664e78135130d254e1e083789293268405489ec86af0c041ab49378caa53ea499d1d12c4a588c819810521a524b65b2877f164524965a08aeb15ea1a4457c491f923e41549138179235d247e48f904502ee476248fc17502e6426a48dc2c310160af2377c2c32ade1b6200cc019001e02fa1c4c15907121e0420686ee92330c1c9e944818902225a48bc75d0a89244e0548f67105d240e9b889031cc1244611c82bd26fe157c13e490da6ce0692483c3ff0f910fa62d5813d07d124160a98e669207237442648f386d23c7a13cc26904f20f7a476c515281a4942473c53d2bde080a467c659273e19e43d5489f8cf2196c3094199821a4d640cc4017802e3cfa43fc0172ad5219600b8f9e90b3005caa946d9802e1b62410c0171f35207600b8f6e9037005c7e146a7802e1a9a405c01713b90d6e00b835a9003005c9de47d3802e24923e8c0172a251f0600b95048d4b005c35247bd802e540a3d6c01728511eae00b93e28c27005c309402b802e00aa26fc3f709bd1e968dd8e288f331524a3d4789808e513a3b0c7b514ad19a6334837d03f51d5e00387610eae3c823b0c0070442085478c47578442082c7a446c38f6a1ec431386c28c8b001c3228f1d1ce2094c7c04753800e08741088f188e7f001c10e82291c591ca6003821704463c6231ac7b30f6218d4b344727843a08147ac46cb98da2b9406a8bf68d3f0c64731466793620b2c4d54645800e199c3228f388ccf093c1268e888c8b09447344641840a086c718461b800e3d1478e82091c69182e30586df0da2340a305ccf10da63782300c7b307a20f5c1bd83790ca659b22fec5f70f1d065609b81948bd31ec42c9d5cd07bd13961e983c506810146028853d129213922c2c1d304b1157e00b863313b9115600b86a700b10dde009946086bf1d0cad4401786be005c0df435f86be0ddc00b81b686c7186c3d0895c86bf005c22a428f8cd64d4200bc017051d0b5e2e285dc84bf0b9c76240b3882e0d7a014c3a327a9007e20c82ed2715005e05980290cce007c17980b3002e1adcb1c963d0c020fe4a1a83391241007e16b895313120d8c1479639132a02b405980290b8a157c00f84ff2a02097c2ee42d7816600a400f84ff06c60a3cb1c855f0b0a0b5c2ee88fb105a53dca91859308d617a445189e08b0b1714014428f81660a3c0144363803e13fc059802906c616144d489f509bb169426e458581661f6c01444dda9ee02a479b444587e24a2a1afc3a306bd110e221926524ea089483544438886427c10d92e48887591410c908e8883105473042eb926e0bac10c821d040a4b02175c645040e556a147c7e10fca2a9a00fc0b30052110400f9005088a13742de8666804b0864005401f8886007c00b844118ea02cc00b8025018a00a4147860b0b0a0bac2fe82d70fc2298c05686c68bfb1f844f84585851e1614a5585bb016600a42af85c50fc225fc53189f1134a2a04056846a8b0b02cc333802889170abc060428f81661614014428d87b61902059c5e10bbe02ca0e3c1c70e2a1bf49a541c7a68a1c0c9a840b381661ec4ae693728167178c05981b5003e00942ef80ef051a4dcc53a81c7051e3f9427b8eb0838f02cc2218fd5038e3f22146c025003e03bc53a80b3088621fc2458a031fc5090e00596172c5502ce12180291c7e111422080b30a4616d414684dd0d72401222ac4551209114621a954a81671a7c39480b3123d071610d8205043a41ea059c73f0d3e071412180291c7e182c2fe8017088200942f085df017e1c9c36580b326e61144057952088a311042288e89096639e239fc69f038a090c0148e3f002e009439485e10bbe02fc4a9873f0e4f0bcc393473f9352182c2fe84410d9626240598699015a3a249b94729848600a42928e3e838b071439489950b621a7c5324729838a16b42d7869f1351071600b8025038a28c44c880bf12ce02ac1218029146e14142284727803e01649b983c907b61c26003827c8d3f090c01485df0bc238fc00f8017004a1ec49d79373018a0f1c02c8721273d1a2e925925b041e418a322d2ab04164b8a229c4b52279071622981c50fc625fa0e2c2430c8a07143f18a62838b0f9c44b883d108223743f181c4858b14a409b82c4838b060c014856b038a2a2409b85cb0a520b1616288948c8b2654282899688a7009400b80bf048600a471f87dd08a2114c4b58953130602bc9d7895888a7090c0148e3f08a6265453280a9275e276a229c243005238fc05580ad08a511462f18e7f1d0217842ef93728487090c58f43638fb6260a121c5db0372) (q (ReplayFast.packedGroup 6 0x1ec40e6955d037a0bec2109380839f1ec43b841cd81c207340e785e901c21ec4aae9381050a06f2070c9d1004e00540e48023086610041ff896305fa255c05e895f12a20e4c0e990f5015e25a407087e912e50a1621082f512d60a124e8c027086a25f64b187e312f905c6013897d02e2258a4e7c42112b5219639c86790e750e060ec886486e70dcc1b783de80bf12d42f594830701003608c805f001916b62d6849f0afd272e177937e9383004c007816c937b0a047c38202936b10741e9830f12351c9e284872684f3001c13c41958b56065208dc13d023521560c4885493671c74aa049b187f23b4a014c4170051075e31281d687b70f341ed428d87920a32214c6ad085126ae0038f18933f001c79e4997800e38b24cac0071e69264e0038f1c9323001c734498d807e52ea4c5c41d2b2d25fe1fd949e86130f54184431787220c5a4bdc00728f925de0038f328537104c14d496f882633a24b0d65d2405206e0038f0687b70f6c40d495d861e1d3a396c4010e59256e3d895c292b3173c240494992f625da345c68b040a086c83a48c593260312445c7f912f91cb635b960a8a8f10042a34285839a072420086b70509009e013872c8e4f0b3406b8908804f009c39381b88bd310b42f4481587da225a3b8c42d2b9a4e02396c027037d1a7e1d5954a835f443c3879112804f06bc2c98a45004e1f7c51f459392d61ec40e681cf07f61dc42168592804f25ac3d88015039a00740e7869f004e06d41fd8e870ee236b4ade872d085a022435083de8d3f25ac34f8027835e25ac01380e1145a4ebc4ea8a111466149428281c92c1d009e9d781af12d616dc0e781c907fe228c9cf92a90d0e0d4c01383410d3e27544c68a2d0b5e3a8c42188c31dea28ca34fc4350ee1009e00a802702810d4e1a9896e81c316dc2ff86110d6a148c10180e10f8907561ff8dbc835f06bc1ff88c503a919165048da9138107560d783ff0d3e4ebc211896b03921f8c4a489ed143a074c1d690f4835f1a7c9d7842312d61ec406f9381102a108c00a801d036e0224210841f035e57cc32283ab03a920563d884230d3e4ebc06f938129d2108417a47a5826a43823c8c41d07051dc60e681c907f609f4062472783121ec44c5469f8fc61f9c5514667a0ee082c858425187f2072c00f82ed0832582c4c980d904a1191e0e581c908a119161cf838b1451100e20f953487130a14396827c86a702a405589d8851713b43d242538fc61f7455541a1841638c20b8c7f912f1059e054819281db142432340c58c22031420b86070f2203b420c841b003a009c0b381710cce072c0e481a10efe05449068205243106864f682cb141105c60e581710efe270450481eb02a2483a0b8c1cb257648840f58151136103b607680c5082e274c20b841913f20b2c0b884170c22181c3c881c924d628a40e487d703421f7c3d087cf14563a1c5139263049f1c749334171882e28a430886070f2210644fc82cb039606840b892bb0efa15ac5104171882e10644fc82cb078200740e781c90412081c215834129be4212076c0c5083603b420c89b1135626cc20b89b50396072416581eb03a64922076c171018a10640768253139503b601380c5082e007420d81670832008c07684030c0e18443c8824f13a628a45078961059a034c1cd842b22fd093e0e5828b01a60d4c166824f139d0d4e8ba918d06a6455a145c18512fa257c4ab877f2959094e20b841913f227dc0c2841b003a009c0b3815104a6212c71d4253882e10644fc838706020fac2018885102a3abc215921a849f57444f641a194521f8451141718ea205c403281a113da1f844f241a182e2031420b84190836100c0d08a1d138228a450481850602573c4258da912f906863a8806507821f843a88a170eba562c53c4171818a106420b841b080625744cb81711556287c4e28a2b14160c040c295cf11161f841c489910ace2a2a0b8c4170832106c3eb824f030a094c4cb86110c0e1e4420181cb003a009c50e8a090602573c42587db1322159c0b88a8702b21e1c0d0921905164882129ca290eb6283a127c9c10eb626ca062c24f04a6031400a802312fe02f432286870e4e1a7c3a9c7d712f91a7e34f87d714391a7e0e487530152342434f8e688ea71f5c4d047278f62287c4c089a7015204d4731424f818a1ec41274253818a0f2421b8253018a072c1d1872713da1d4c24d861a8ea70b6c4be4727818a184430387910e4e1ec43eb877f14551c9e0e581c91f1a3d041028f6884a70314128c1cb039209447be8f1d04163d12128c1cb03921d4c3938f34849f27cc3eb89ec818b00540e6801d039e008c12783fb07be1a2402c86870f960312127c24f039a00740e7843104a1093e4ca824f07ee17fc308877113da25741fb89cf12fe25641cd91e0849f26544ad83f72b22093a128c3df2b220162127c5ff0c2207243b8899f04a2094c12789bd21e9094e34381c9137a55b2128c1c904a6094492d89bd8f721ea4555499f933e094c1289268933f440c1279116932b07340e7899507bd265e4cb8aab143e1d745414997933e28543ac8a1c92b71a249c0899712b526261089068895f12bc4c492b90412424a4d4c1d32381256e4ce83f70862257c0e481cb05d618342ff81cd2c8e1b1438e82bf12ae256c0e982cb20c21a2c1099248934b) (ReplayFast.packedGroup 6 0x1a04474897d0db23b744c0883c91d30bc41fc86b90472186439d827f013e02ec7258e9312fa20f4266884912d50bde17b81688d0325e44678949036a10ec4b183f50b621a044be86d912ea02a44b946818876148c0da86808db31f5c65b468187f20bcc35c87370e7619444be86f111d21a044e682830db2212a4bcc979119e258c21d8237107a06d44be8981909207743eb8de292fb1f5c62b49798fae371a4bac7d71a0925ce069808705a606624b5d3cb03ba358a4b4cef51bc5259609a81371a71258e3eb8be692bf16a43af95ca92af06d446746ef8fae36920efc42103121ae41fe823905de18740ef8f4f051a02ec1298fb90ddd2556206815112a304dca5349498fb21f5c70548e981a6035467848d9939a413408748cf8afe382421d8be5006e52346a148c5908220dc09a87aa9117034c208808705a6399243fc1511ae515fe3f087db1c1d150662b877f184d10fe0599627005110f614286e8887710f45b0843b087e4ebc5ae87df16bd10fe578843f16621f8c5af443f887a2d8421d8e8700ca06d4343875115b6174c5af87df16ba58e459e8ac307e202bc751883d10862104424886d110e539458182f127e62c8426695d7162510f63eb8b5e88772d6c3f08b5e86df004c29b416d9db20d0435f9466824b0dbc092807902d910e643f843b0b4a10f421f88e90b8a060c44a88d90afe211c44588cf118a58e453084391d4627bc223854d0b761d442a08a7e91d31f8421d48c5918a10ea471c8df1d45233e21d88cf0fc22ab2467c7db0875227e338873a91331abcb1e488b88761fa444c843a8aff21fc21d85a5030610fc21e85c50afd10ee21d8a970876222c3f18a3a911710ec43f8975111616c42d78a9f113e2962445c43d087e21fc0c1888b112a20f443f843b006e233a445c43b1115233e7538a189197176412881b2918b1f843f28aa4913f58e454b87df151d222e2e78a6c90ff222c43f48998fc2291a445c7e1134521fe21d899a86b307ac1ac485985da1332400c8990a851f060ce94e88f7b0f9c1ca883f1d4d10ee21d856d0f7a1f8c3e08a7e8fa71d741f447c1887210fc2d5813702624a9a3dec9a30fc610ea36cc82d1f8d10ee36c81b508761ef44aa46d98876259227cc8df251510ee3de843b09f21b640da89c68db31f4c0da87bd0db215b44dd46d98f7a16c40c1843f087a39dc41e88950b9e26e227cc43b149a28d44c785cf0b6210fc21e8183112a20f41fa85b1032e04dc3e0443b900228d4400843b087a173c42c8a410da2142c27c86d9119620b4acf856d13ae28e4222898e90b310fc21e93af0ada275c51c898f0b5611140c1942490031ef421c8e87036a1a1c4dc8801275e58e44d689b7015a141425e88c7108e3a8c4c24801836a1ef44df87df13851b6621d843d145e28d452085cf0da213e446586d90b5e263a36cc6d90306263a3e9c7bd036a26123e8c07129b51f062b68a388f7b15ac2b687d111b61f042e687bd11d2214c22047c194ee1f4c3e047d18ada15ac47187d10ae21ef453b87d38b5626623e8c56d0ad61f442e885cd14d51f464718185087e10f43de8a7711321f0621c843f0a8604dc4cc47bd887e10ec0a985568f57021c1cb81808ee30fdca0e472d8e5a035c0698c468e5b33d406a8c10845b08b43f4822d0fb61cb23b2d1010f1d1d5e133881a8ea70d4c0d94749806e2d9a396c7e11b651ba611c83c3061a09fc4e5804900551b6621e843f11251a9635481708cf70e1c1c58d228c8f3a0c6a58dfb0ebe3852322c0472b4a050230cc6b90849184e107821b24b1027611f809c8c2308e4163460d87964e0a303c62f0cf605c22ffc6190ec9005600a889e8bd300544674593802a21fa2c3c0152c29141e00a87488727005442c4353802a1b62142c0151001094e00a87d284a300543e841cf802a1f020e6c0150d49072e00a87bc837b00543d54171802a184a015c0150055009ea4987c8802b072c0de8171002a06f40138978839706f401389630b2606f2062c6df0a0d005600a81bd0e5a0314013897c8393387c107821b22c106f600a81bd018a0724128839305a60b544c38978839300540de80c50c0e17fc0e581c9039a0bac4c38672839b00540de81cb133a186c21588c481c3083410c905e80470ffc3ba401da4ee428410492c4802b0074011801505e203840e7401d8046005407082f104a6292a00ac0e11292181c2ff8015003a0a12011c6070bfe005400e8023039a0a1604486730c8d073617d802380460bcc07081bd84a6073c525402381c20bd42198393085a07343068607002a008c05e81bd13061ba4142938106a627cc55480a90da63a321a9c1bd06a60732142c0e10bfe18340de8015004602f40e686070c220624a20828506a717a43ed831c837b005417a8433085a10d40e5801d039206f49c0808913d106f617a8015004602f421684330b0e038421a8393039a183430381cb003a165c07886f1037a1cac39784e106a639b44c882071ce906f63ab81bd1eb20a5475a45878b0e16249c045e985ea07340da87d713da19147c589a08727282c3eb8a08850b282c4f989a7138a02a40698e5a839f094c3eb8a44839b03843a98980837b267c7d282071ec105c6013888a81c303840de85b713a2072c00a801d039205c49cf872b0112552a0b8c0e1039e05c20dec0e1039e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176c0dc85db145a2c7c1fc89210752016c9d5841b148225ec4c44a41963e106c2ec81b302c6232c2ed8a2d07f224841d4805b27560a3478587ad03b226222aed3850cb2157251fc7db1ba928f63ed8df094771f843f2859e9473458c8c3820b22e928de958820b25ed28d611e8fce9467105c4034a31893a15a47f545c78b8e261a4a6c7ed0fee3442307c5690edd167e2cf8dd117e2183c6ff47f194621fc46c0894d1a2528c6687894d1af928b658f82f301e928a651487ed0fee38022e3c5c7145a222c517cd130fe2343a516c5c70fee1fb44458d1094574e7c3e385bb29f928a670187f11bfd10f60f9843d08aa0f7a4eac2ed04720fe44ea405b8d12016c0a5c687029510f618781f50879289e0f983dc93cb1d74629436186c22792512d4fd0ce5288e17382d31a1d183e2e2860e944316942354a1f8c4e539a2c0c58128ed2876a6f8293068d286e113822b211525768c992e101fe426a298c5310f16257250cc1b30dca20c24eac42513aa09fa4fbc0d313ed232e01080132b72232a4f8d57b050527464e89601044a27c250bc7db1bdd28560058a152136082495f4a15843e592a509c0452c5128460058a0f941e088410392ce941f4c7c10592be865b0cb41ef4a0b85da08e41fc934f08492826149827c940f14b422f4a05a20206e2501c1ab037127e6a1b870d26821c049a3470d8df61c349a149f781aa33e20c5c18b279127d693e82809313021c4c449f38e722194378473f8e7e39224c4d353038a262482f49f1841a41e24f7d08b20f2084485a49eda096536a4f3c2830c6609f24f2d16f02e1278606b80d318911ff61f783ed177d1fee18081352b891fd64f087fb0ffa1fd470b49e193c21fdc3f88db293c336bc3f68db093bb1f843f28dae8b07160c77049db8fc237fa2c9c5bd0b25276622e80bb0405266e20085830a621f244cd939e939f08e44e749d79b1602ac5de49d5809250ca4dfd40f137d26f605d89bc937f26fc5ab49d383164dd24d1c9a3017200aa40cc819158204d458849d1a1364afc10792e0938f034c06a8cee81f344ec85e80f92345271633f95ba8cf7271c33d89c51ab5263e4c78c50938f19ec4e349cb99f2035460a49c7873e0e5468c49c5873634524e1c9c31a4636cc3af8d9e9387515c69287591a3914062808b4e937f2db43af8b188fdf2b4c57087ef15c519ee1c8867a93770c1c1c149b98d7e1ab40b849a3934600aa4dbc48f092a080a4d6c7590a89269e28985090a1e36da195c00706551d4e210875293471eb414849a1804214cc942499f99ca267642481dc93371af43ba499984720bbc13e4991850a187a4c7c75f0eb230724c3c98718ca1fdc63149878fe21fb463049738fb61f845b64963913a176c0f48427088e23a62dd856e919f0fb49d448af8182201c12982be913b1f843f28e0a8f7b094c39b442783d206fc4b193af0876233c0f481bf12c61ef42db8523275e1ad43e292a907fe0f8421d898f11d215b4a7e88af013e261c2048427113a20b40c98973132122be2708203094622bc248848f0e761cc437882a7075a552a4c8c13518f5263e95483ff07c24ebc6478bb71a3e02a409a8985832621044b4c8370f551ef60f481bf12c610ec3de93af119d1ef60df843b03d2258c9d7898f087607a49d7829b0b6e26144b48687273e0ffc47487bd081239ec4c34969930e4a5c2d788430fc6230c4b447bd971231ec20487bc931f36146478bb71b223a8c282896b1085261e3f18be6930b1f8c6e34983a26e1f3c89d4981a27244ac29f90e28f2307d43c8497d85ea1ce24bcc395026a509a4bac0a91ffd25ce0548e6f032604d469c496392c625cc3f18e0a92e71f9c4b1496b90563ada3dec5af0f79258e6d187df1b49255e2a8854708021ad44e5804903be3c924a4c30d290d12061f6848084b702b434a825a8d571af43558170922b57f46ab48cf85c60b6c64748a7a5b635c2402c2e705b632d23a5c3750e9655ca3bfc019285510e621c94cc8beb20142fa468197562f9a203c26104d60f7a14dc29b015a02ac5c4429b993602a45e241e98876233c340891503d20a6c1718da685370b9c70682d31a0e148c16481b517d231646f281dd109620b44a483f904721ae430c89b104fe1cec39b809f017619c422b91412af2094c0ca8345064a37dc3c988a683d31a040f4829b1b4d07a621d88cf0d0207a448a840705e2148c0da8be918b2379420a85d301aa0774427884d10a220ac41b894f1c1e255c36787d50efe35d42668d47026a53024abc7370d7232e40549544880f1a0470687df1c1d0a6e3f18e0e83d31a0468381e9080e233c5f483e70ada37dc70792a7073e20fa0f4c6811a0e2454467843b1b4e255c62c8da9109e21e44b185231bca0314b2a8355053632e43bc823103d20fe435c82f30e760a0c13f8e0f0ce202ec0f2877f005235d24b1c6811b4e255c683843b122a233c7068de501e603d428f9444922b1a0421d89151b4e0b8c340843b122a369c6e48be907ce4a5c416889d08123b9248ac6811b9210ec4ab8c59122a2fa24a4c2db197124560558de50a0a035404388d891d7511c77a48e9873e0e546a248078f664f5a21cc915100d003621c800c900f10e447545f5887217d2402c439100d1bbe21c88048db31dfc6b146818fba233c21d86ef12c625e44a481b50a46) (ReplayFast.packedGroup 6 0x52a197cb1f002e0bb41fc84192b31052e2a38972822708e421e404b8d12052cb1b40178ad2176c0dc8009065e2c7c15b82f30bb602941fc841b086e578c4b987b12b3e1adc2a6887702260ca43b494350502005c04f80db009617143f08b57159211ac27f866f08e21272197c5db037200242ed8b1f056e0fe44b9959f0d6e28ac2a691b705e60fe420d8437014a0ea40b28a050de20cba23fcb0901ba2d3a16bcb09108a2d3a15bc00903fb1f843f28b68822725ec19c87c6818328dc0054009963e176c00480c102260adc0dc86b90c3e186405c841905da08e41fc818903be03ac1ef86e92b35044ea488b1f00120bb402d80c11362106411c83f90bb2044c06489d50d6e1accaf681fd050a094c337801f0e7207d427f83a912f6266404f8087021e20ac47f82d683fb201c7a783a8822710642618a1907b903062ed81b90bb62c7c0048113056e0bb4acf81fd099a030427f856924020d82060cb1f00120bb42ed8113056e07f4266818907f210644d880352b3e08e427d80871c8a030400f89ef01b255f20fec1ab0bb20624acf89b108320bb411c83f9075229044bd8f4f0d5a1afc13e89b9110207f41a9853308e2159215bc9b10832130c1ee865d1062379c0dc41fda70a381400f41138bb606e458f83f900120bb420c89b1006a044c4d385db0a4e016c11c89d503fa0adc00f80c10d8639147bc82291fb90ade06c9387176228c20fecb1f00120fe41768419136200d408989d501d2176c293805b04720ea44bd827d017e012c431801f1efe53ac09cc657093900d611c904b0069044e58f8009083226c41ee84c30cba20c46f3949080cf1cfc71a4035847227b45044009963e002408981fd006a1ae4290873b0e6e19bc1fc80f3296a062420d86f1047a28d45208e92806b07f43e180092b3e00d416981fd022612a42a785db296a56e427d8a030ad2021c8278a290282422c820847f092a122409c9089211a421c03382b683fb044c0048b1f0bb607f427e80810012044cacf8b1f07f200d427d848105a6176420d81b3086e05241c287e1147a05fc06b883889fb0024089959f163e176c27e81fd8d7207f40dc44fd806a0b4c043902d01ae2912240c035130e13ec169964883fb0fe42ec841b220206cc465959b02c6268c05d8f1282db07f49d586570e65044e004959f163e0b24179803509f6044c040816d2c92261a0b6c1130012567c58f82f309f60fe42ec841b0f8606cc21a81631162053c2b4920102da0d82089c0092b3e2c7c17984fb0b8e0024acf8b1f05e613ec16484810192021c089882b11fe13ec2b4920105ad13ee2848513142d1206043841b0bb200d488081b3086a058c0fd87f101421fdc240416d852605b450e44818fda35fa22fc45b09390e266f686df1a1d00262ed800903710cb63ed8d12806b253451740098012016c58f803507f2106c21b832d090206ac19784cd08be528c3e184a10a1e0e2424a898912f61cca250c7e1147d0e2639b897b04850cbe1fc841b086e566c25088cb296a50cc19787331d2650d2197c6b326920cbc1c483d30f5a01d41c144a18e721cdca1886270cde0cbc346828489030cb400480350902126c24b873889032c7c20d85d90366058c88081fb07f20024acd843700b600d422f80870fc21f6c68995491b01117e3d8854d0cee21dc3b483290cde005a1b0c7e10fb6183a196cb1f07f2002420d843700b6176c4d38527065a03243e18361099a528c121833912f61f1c043908b216e42ec17382d30f723442196cb1f0bb6149c4d383f90012106c21b85d900b644040d9959b02c607ec22f94db0526002c51b8a1f13ea228c196445f92661d5c12143618fca17143f08ded1a9e343c6e88bf10dbe1202197c78b0f1a0d82195c06f27b90a8e4f08cf701aa304a004c5db03722c7c216843500121f0c17989a70bb6149c2ec910103663c7c03682930016126c5074009963e0bcc4d385db0a4e0fe42168435014a0024adc94b5279a0a8c19585bf14290cae508807510fa07fc24e85f70ad2117a151c261123e0cac09f40098bb606e40048b1f085a176c052843505e6269c29383f90bb2232c88081b302c607ec50a800704c209b431683df065e19cc3018653062603e40ec87a30545002658f842d0bb610d417985270372176488081b302c607ecaa5856100121272151c2a30fe10cb64d38a3a85471ec41378261065a537201acb1f07f20a8ca5a8a2d286600d432880d92b3900d658f82a301e652d451680f50bb60fe450194330f86176401a84cd09421c7c1419435047a07942fb86f0894303d44f98659140d00d62ed8b1f07f20a8c0798a2d296a50cc20d8a0301ea10dc1c287c30bb256e406486cf0a9e566c2ae8a0709fe1c7c1419435047a1eb419c86f100aa153431e95ed010e29142e185dd11f223fc47e88c9105620dc52184fb09fa044c087818102fe128423682d3006a04644fd88b2948b1f8451e4a438b864cfa503c0f50e7627cc359865b0aca281c24e4a37ac6a28da346c30f0705183e5fa868d1aa50cb619687c68547183c32882a3145a016c58f83f90de208f413f82832af2290458f841b2921290614683f91e1610da307c5db140a28b402d8b1f07f2176c07a95c91482248406d83a9092e0fe4490873b0d661adc0dc842b0bb206cc4bd814f04fa0f4c30783489483)) (q (ReplayFast.packedGroup 6 0x3604118878712dd28c61ff959f2552244a21cc0b10fc21f9452283ff2b3e1f2c9548cc10d0e07f41668438852308ec14847f5807e513a33ad2a90fe910e61198480881719d421c41a9882206a2167c30108160b3a34ac3eb0b5e1a541dd8df8945f28543879646945b085c8b04a2b945641bc952821724ad28ae515820b04464202515d2d90412430a514ca291456088410392d494574a8410a925494534c9c93a820b258528865108a29042a08ac83e4a29a5aa084c85f4a21a64e427c10b92c2943f2ffc0e98c18943b047ca0d4a198cb205c250bc9c1222923e62dd88f8941f04dc2d58eee889b172c2264a09882a1df4482495384661df44b7470d8786254a2eec3f10e1905f609a817d0bba1ab2503c413298528161d183072bfe19ccaa886530051280e0e991be8bbb1774419413d8eba04f48929395294127ee0a883912ca526b600d800f2209117610184e108ba129401548dfa8a651523c0c3df05620e0a2c9c6bb0b251566a708382871f0f2c1e9830b12350d6624f87c682b31e041c781590ab2223c1ac411b9c22237c08d4991a9fa4f6a3e9c5290fa5214e29489ac8f8f1724a68477f85e6012c11c841907f21f1c519877f1246262c37289908b0b0b6c7fd858487d31d7c1f445ad90a616b24fac769039d27be2db81ca91fb130c49188fc93b708e420c82f307f2111c35b854d0b12290466e4695815e557c751419b8b5e1a540578ea32512066a4adc307069123fe0328e870c5e0fec2db87b108320bb411c89b10096256c01381b50652246c3bf88fda886282a47cc4010f9a35ac66e48c59eb63372314c4010d7a18a43e64863875a218c1d54813a5ba4b8425a910a90030e5c356c8fd1d4d17762b988128af3055c0a98c228a0314045cd813b1785140609a81371a5102c635680b10af10d861b0883c89430e846ef40b182de176c0588501094115ee4e080c68af302c42bd87e10af234bc4628b428b432c740548c828a1f08fc01544ad858a065425a84ad10010d86470936e816305bc1b080b10b42227448987ad0b823a8c41688fb0bba143c0fe40b186c223fc3f280b0858b20f41628840816313f42e085a103fa143c2ee88f911f620b446d87ad1d4e02c44f388a313b5279e3f08d4e91ff0d843d148fd826a45a2225c44b176523a61fa869904661c322e2c15702a630822bfc2cb2a6111360ab878726dd0b1646e818305890d861b0816f0afe176c2268501914615ba226c7e10b8a11342e285a1171a23a4564444d8b42113441688fb0a0217722bfc90d0afe170447e47ed8fb61fb247ec5a112e623a628788fe8a330f1421b436186c2176c0b788e90a310d862d0816f0bb608b417981e912e6143c2e089730bba23f441b85db045a1f843ed8361099a0cbc6c049e18fc2354a4eec3fd1b7927161708c92934f0e8c79849a1810e47d24cdc3af112d261e0ab815315a125964b28b9f02762f6a4b5c26109c9215695f8217263d02c60c18529032a04dc0584831847e218a384c3fd04721c2442a478b8cba20c218dc3bb06351dc6a1e959302890cbe0ab832e816302c42a144b18962150a34dd5fd0efa356a2cfc77d198d14b660986df189105be0b78b1e865f021c1c6817e82df05bc19787e10fca37420b7c52d065e1f840b7452d80120cbc2e287db0fc23754a48852d179637049ab8a208af32f2c7538d2e865f0cbc3f08500865f2c7c19780090fb61f843f2878b03fa244c6f6859f0f5a16ecac68eb2865f2c7c2bc94910b8a1f8434d852d0b420cbc47f8ac8865f3a8c197884312d62d5a34dc5c50d361dc42d088ff8bba25ac47f469b8b421a6a2bcc00929221f6c3f089870a5a168457b8cb10af22e324c3c00919851406287850092c7062488081650a660abc2464241938a0904253452d8f6217640c485bb0a5a52ac35189a0929b0b6c2c249138fc21f94660490d8fb61f84661488198021a646314863883a507241cd4df1e8d1ff655880af15991fee55c80ad1701183e372860e8483090415f4113800e044a3fbc7db177d1fd62ed941513b91fc61cb945a8fdb1f845fa478b8fc21e2a226cea71d463202206c151081a11323e3c239133258dc4f38007115d1eb63f087e517e11e8e3f087db0f171f9470b47718fb62b2a39fc7e10fca343a196c7e106591ab62d085a50af71f845e545798a1e02ac09b8a21032a15ec2bc88431082230c46e84bf0d5a1512399c15107222432356c6870d591c3675180af1ecd09761f986991d4602bc41e88431a122244436825c8403060ca7b83f104011ba61c683588a5b0fec3d885d90836062429688a30b764e7c3e4859b0d46129c04c809b2202481a361c19d03711ab63a8963c8d2302b4afa45c38b86129a346c6910d2a3012307c66f0e71158e1cd85628beb065463745c7957e3a8c57645c38d060f7a2b0c52d1335096e170825a83930724668455d8e261c322a3c3ed0ff514ce20b877086af103c1ab45278fea4f921f1c3e30ff913f6004896289f70bb4a884489851a3c2a1abc15706ad12061f8891288d716942ee444d826a529a225cea31915072e1ff81cb0f9110f6226844b0be90cbe2d080af08d50ade09b8d1c82972d343698afe802f1b4c6ca4009963e005c17683f90472002415b814b099a56ac4b9414b802e0adc58f85db014a0bb41fc8419086e08e4004832f1036) (q (ReplayFast.packedGroup 6 0x35e253fc0091af529f60048b5294f700246264a798012366a53bc0091bf929d60048e0694e700245bd4a71801230d2537c00915b929b60048d8694d7002463e4a67801234aa532c0091629298e0048d3a94c300246a44a5f8012352a52ec0091a99296e0048af294b300246424a57801232fa52ac0091951294e0048c9c94a3002465e4a4f80122e2a526c009178d292e0048ba0949300245ee4a4780122fb2522c009158914560048514948700246f54a3f80122f4a51ec0091ac928ee0048d92946b00245a54a2780122d9250fc00916cd286e0048b94940b002467949f78012342a4f8c0091b95279e0048c4493cb002469849e1801237a24e7cd330012352420a8ba31e2e212c41689cf026e15b469e49cf81960d446a88d2d2b3e31fc0b3c3f102cd272e110821524ad271696c92a5040e4caa4c7c07b00da12723f2c7e5043a088c71a47e59c92086c7be41658fca0594b3747e581d20e4a0b2c165036d1f2e3f287d70f9525ce5df87d7177925be3f189638fba2fd22edc6870d661a242ed4913873605f2256c1370b5614a42e681850959243648289030f3e56d245fc8510ba622fa217c627085d24263c3838d24611ed63d987b502e120fe1f3883f254d0b4616a82d11665171e2e38b3891fb18b433948eb91d6498247dc8fb182e1d6460f48fb8eb627923d6c7ad138a36ba462d08525c2041c8854853820245fa417c009143d20464ae8103021640ba3f6c71d13e11fa64c78c648f471f743d147e58fca1f743ec8dae8fcb385c3f38db28f971f7c3f18db08f5b0ba416f8cc08f471f8c6a9474980121d2201bc009006d1c2600488108dc700243eb8b648b4b0024371431d80120c7200bc0170b490e0611c83fd0e120e0413e47418c3e062420e823907f210941ef80bb01720c341a98a2700551a0671588068bb708e420e880704a60a161778239083a201c42981f502260a1413f45a599be1b4466c40b195c602c460a452b93ee14aa2c2c23905da23f206ec0dd01a62afa076c9cb0163035c0698c4a8013002405880ed0fd228d20d4c185035107f63a0860c81db002407680b10fc9045608a89a081db25bc00489e10163176c0df80ed0f5a03b43d183fb016207f407687cb2b3e1a1c48980a90b0a20ba076cb1f12de03b229ac0a90d3903b63f689730b4a14d441688fb01da29122bfc57f108519d633a86808a5714ac58548afa346456c2a9919a913f01b40b4489d81aa034c67b473fa33a08848c9450f8a1e1cfa429c2ef27151f1e3a883eb03a60e5c19144f587ea054c0c18529026e4a2ca53883d109223843e384f5034520c61e1962c856f0adc2dcc13502762ed21f4c52907d111762dc845c8ff71074a6547f787ee28123f0c3d311891f6e2d488528d37153c34d4741acfa1d023dec5ab27cd1dee358889e8eab172ca624407800e101a3a6c3fb1b590cb60c489ce86270cb4665412982520c4a148c0b905211d2e20e88ae8e830f4c3a540278f66009a39fc7fb17510c6e10e821b2169095618d82548e474d0499984bb22691b9e16181f507b51aa69e887228897112c6c1469195761f8c564414b82961b7c3688b068ceb1e1c3fb45f98d0e1a2426944f5833e13d42ab45c18d222dcc5fc45bd83ea197c01445ad80e655c22d0c18d1061164e39282c68a4f286c97b82252169144e95c9093042e4c0a287c0ab0b41142620e81f313750026004949089fb0fc47b3963089bb021c84544818bee17e42c9432f8a1a1b9a116d2df211208ac979418b831605020b7c85d1f1d0106021804080130c5419685db001205bc24088a3045a0bc40588973099a1fb40ef8741121a1d54197448181620c54196816f0bb6077ca2884fd045911ae290860f039a227c3de41bb8a1e4a4a0b7c16f0012170418a832d09020bb40fe89130f5a1694417882d11f611ac0768513037512062ed86750a4d05be58f87a301621ec41fb8315065a108421b81890b7a1f2cacf87c90d0e0ca41ef823103fa244c16d848080132c7c26e874d0ad22c7c26e816f2c720c54196800909fb0fdc6d6838512e624343f68ddf0e7d1376058889d0f462c7c27e84dd0b5a032428481fd0f5a244c16d89088b5b16f43d894ab0d52072c2388687062a0cb40c484211bce058c0a489630ab6131c2d682c90ef629a41b382c7046212060fe87ad0902244a3bdc49d01021dec284c1fd0a2614240dd477b83fa1eb4489882f015254922d6c315065a0fdc2ed89210b5a0e1424e808103fa1eb4489817f0eab49fc41744dd89fa13fc0fe87ad09ba244a2d6c367293a0b020d4c5ad03511d364b781e88e831f843ed8d808e7f1f6c3f08e028cd30734286452b81ba034c5a843058eaa14ac3bd83050e8117b6b3d887a865b0cb4a4844398cd21232134c26904ce080a196c32d08721cfa196c4390bda02c4b1c832c8bdb10e42f687e119c10c4e3a68312887310e451d87e58fca279a51dc4390bda27844b78a358fc2348a518c759173927863ed89e092df58e4058436186c24a2a44fc521113d005e36f8016922b1a6c48a47f78efa2eba21cc4390fee0fdc05887ed25521eb23fbc7f70ceb0ffc33a47f78bda10e43fb47278efa1e1c59346758cea02c221cc43901621c9c4b983ff255207f2393c72714621c9c3d187db0fc2035c0c485db045a243420d84fd05e61ae42668a4105a6) (ReplayFast.packedGroup 6 0x21bc44d8a3f1dea15dc448c40f1121281659f96390b1a28145418a8514b22054421882b1daa28f2502cb3f0b1a58e45028a6b14a6205456385af1086210446188870a8e1d44b1e86871dea2952502cb3f2c7216345028a671d46210c4158ed513c928161f88b3f2c7202b40e985888b1b58e45538a8b14ca29141808387026a0fb42d7960d1082221c18f87510a9a163452d493b81a603545024869927621a41f987bf1f62095a306c41f06fe0dec0d5860c967f0c7433e49e18fae278259ec2af06e92ce617793b29667554400f4b31a5b635f2592c1471233246437d86f925f91e360a98157184915e63c685791ab92c8e3ec87df18c92c865fa875d17c52c7e09a813b17c21f5c5f145fd8bf617f258dd0f924c52c163ad875d1c0120763da881c93570e5c58249939356264c1078996962f273c0e98c00962b1f5c6284b138fae291a583c7d714bd2c161d08a5e81470ac40514559883a1562581c13b0f5502b60568a8b015e2912056c0ad0152293257ec4b521f613a428e4af58cfa2bc43f38b348b731f5c6c642b7856e16e45cc46ad939e04d43564af395961f5c5644af18fbe19f2576c7050e2e47ba572cb190fae2c6a56fc6cd028620644df91e095bb024c0154ad3826e298a563c0ab015a2202352c6bb0d492b0e1ce83a11b5d2ace3ee8dee935b26b483f4a4f8d7e293a516ca2d206a45ec104916c945b28b4815820b205128b61118a2c953b2a74966820925192a761118217249d2a6eacf87ca8cff19fc2704a4f88b25162506c05713e313b48788aae93df002cb0e8bb920f127a6994820b258926bea008e28935b082c836495b87fa256a4d0c349060e0eaa42ac855213525fe963820b138918a62db862892f30e741d0838d1ab524be9889321096a448a3c6c57902a230ea399c6d119ed175636986d119c915961b994708ac312dc259912c894337442b289f10f1a36242b081b51146374461e8dbf082a174c33e8bc9026e1ccc6b084a1193e23fc4b345658fae374a2b0c78d1b1227c44978149036a30f40a981511b8a35842ea841712f2374c2db8065295618bc2b3897f0eea23fc2b087430e8e159443e838292f31f5c6e8492f939e1e346c489f1036a30f45e484151c7604d41f6884b105a4a2c6df8dd1073656d42b38dc490b30e6cada478d8fc637423b6c3e712f11ab64e7813b17bd19f654e867d15be06d44978b3282fb05f42b886ac8cfb19f42e9876d0876054c5b4839b0efa05f4563476d8ad62a7233eca9d139e2da42e98415125e2ccc33e8b250f1a2dac032876d16aa2b1c09b87328f1b1f5c5b4467d925e2ccc5b489cf153a1f5c5b587b10b6e0194a55876d16aa282421d88590f1a27bc33e95cd0a65216654e885912cf105c18383f70f6216dca5584cd2b9a4fe417c49078b6e241a497c7e316d1249640f853292334c34389934a8db31df436c48df806e296a440c88116de293c0da8b830fc62e32202c4050716259a0f6c5d3082a07b40d24881833a22045598b6f1712054c5c3957f109a20dc4d08b8c910315ac527486d8eb61d6463c483994a2074c52f425584aa0bc418e883904a90d4e0c4829f15360d4a41cc2f10b4b2a743ef8a2684ab169412a8aa28d1b414ca34921309de28822d2c2f30b4909561648aa5006e0c4c1f581d3143602a409a83970326210c420886d110e09522c4c1352b122b0a1ccc5110731143e2fb956289c7228c4e744cf8822034c46f8ef288ab48e498f817523cd0f661ec91b1245605e482c43d987b247740b9909e87b305dc0ba904687af23ec3f4432fa7760cba1e3c68d17f21a4c6204337910230f205bc15302ae30aa042c5230e7500be1eb83c7083210dc1eb86890d0e0f641e38085009658dc13f885d08aa01cc03a8ad3066e00bc7638ecb041e388a017ccaf0d121a1c05b84cf091e1cec34486870b120f1c3e684db02e63c3c0178f0289b71a1c2c483c70f9a391c0178e52816f1a2434385990b12136c24a80b6810b06340c480ef07ae003c03a806b2c4202144d78a0c87af0bb4178885b27220a9417682f107ae10644d684e300e624643c944e395ba16641e3858907aa4f543448687125e003c41c89e90a7a57342718925010e38dc70d838d0a1d24be477892e95bb0f1c1ea9610935b0f5c17683c707aa4e444d6856701490f5e17882a505da06340c4936510b60f5a569ca0d15a6003c22a4adb80ea03ba02cc05908aa04ce1ec83c70d121a1c0994ad3941a3a4c05bc0b71c8e38bc1088e32925f27a4497881e87af27a4909881e86830f5c003834095a3410429f9086958b0fe4179929c95870c0409a95a286ab0d544f04aaf89da145a2aec55d13f21c1c38c934c955b494c107906894c30f0ca8f478d860e133420b83a30f1a0dec0fa82f8939f29844e78c1b155a1f8c6a74aad836a34824a8c5cd02a625424e7c9cf162d00260048bea8c8f002432348ed801223b2496c00912590a2e004828a95570024ab048178012205a480c009120115d60048574955300249d34971801225c2553c00916452a960048b04954700246384aa18012303a54fc0091a19145e0048516953b00245b14a998012385254bc0091b9d2a560048bee951f00246da4a8d80123732545c009167d1476004851c8a37002428d4a898012334a543c00917592a160048d16950700246af4a818012)))) (q (q (ReplayFast.packedGroup 6 0x247c2c985530ab647fc40b92228b274264912817323ad156e2a984eb245913560a3931d264a49ec997931309d6205a128c15f02c61484379842104a2175c0da8793084e0eac4bc8187101a06cc0648789289e459c016815506221c9c0a3932515564c4a188c7930f5e0b8c48a415582aa56b48e5425182be058c29081bb818e00dc4d583a9018e1e4c384932525d6061c3a4416383be255c1778239075207a43c98163037626ac38481972462055c54041bb85de08e40b180bb12ae077c2eb87530ada11ac366831082c71084478952c82bf1324379815f008e15a42b580c7002600dc3db83a90d9a191c4d5800923c1057e33786f308421354478816302be0944a4d81bb047e164a26ac8770ad615a40638013006e1edc1d481430d9a191c4d590a323c205cc91744c990ee176429086f30312127422f856b0ad2132426a80c700261edc01b83a90d9a191c4d58fa70ab6274c3a948778bb2108401f936b10ba06ca434c7b52ba5203679189c101791ffe09a94bc870f2a041c38a5e8ffb44a408493248fd31f745de86051b3d1f1e6d08605177d1eee3dd8b6d0fc62cda3ddc7d70fba2cd2082c10b020a447a3d7d3250e93042c85246f78de607aa028c05105011b8e081810921a11b6e497911b0966447a340c7470d011b5e18e80c68d874e840a146b7826a216234ac0ab2b1d021635c80848d1b1a343cd87a723e51a368f887a123f119de09b9539251516960ab838b2ca516362e087fd15a915de5638bc3015232622aec1f505e9153629281be801300245698a4a898306cc0db44b1ac7a522c0df44aba2b248949148575244d10f616d8880887327e42ae87150e1e4bfa201c739167d0eee17683f92afa03643138b32868700dc063422f860e105c21c41978fae08ba063c1b9037e289c3eb80c7144e065c1d1822f8fbe004a0cbca1f018e0e145138a4514ca16943798013026a58e454585af07da0fec0cb8841110e08bc53e84b90b76296c3e387c8845f04d4b1c8a8b0b5e0fb40cb8841110e20f4439875d027a1f4c6bb832314b6181421d83bb076e276c104821b22024cec55240c78836289c52286e3143e0fec21b80c714ca0e6c3ef82c9143e19f4b1c82f3151608bc52d40c788361b8c50f83fb086e289c52288a314fa04dc3ef867d002658e417980c71516238c52d41e787ee269a063c7b1148a16ac29c841b031214cc1d180c70ea24dc421d9101080631a41579514818f0e8c18383fb0f62106c0c483450dee0d0c3b580c7028212340028661087a17f40f3443d8312440459e88ca85ff0bfc21e444da24a250c4af443d8b6220b443480cb1c961a1c096809f1fa6080a1f5c5af11b604dc29484b111250cfe03b9472860b0cfc18287e8867f0c7c190875f17ea0fb4945883d109207746f8432197c2380c18f86470b623a9c41e88490fba270c0da83d7082a3c5c6ed431f86420c7c4e143218fba354a18fcd351aa61eec69f8647174a06d49458b1907ae267441e4305836a191a167c9cf160a385c3af8dfe859743d4943868d0f72449a141c7d713ed092e54f8a57152a2a5c165822f83a61a520f5c22f002502fe0f580be84930b4c50d423b919e29520b6c93b1542035c4f34155a2fe06ac90d4013802606fa094c09b07bd02b656380ad14a502fe226888f2951004e00980bf14fd044604f80ab01522a5c52b86b905e60a0205fca1f167e1d2452e8301152a0fb409a8183081e02fc54f8111077e4d7c0c98351013e02a454b861914ad044659f874914ba287c05f8255152a08c45218111015204a41fc8a56822308c450f8a5d07da04d40c98589108607444618111029b074c52b411187f22b1413f8a970d0e563a05fc40f070e0c0454a83ed026a2cfc05f8a5705e60fe408882310252064c2c4883d03a223245628a9724c2290a094ca57013e02ac1418aa9152d04461f68301081e02fc52b8183077e0b3c9af81d103260d4404f93eb152d02fe0c180a904665602009c6c3167e58e400988a3006e29f44b88aa7151629bc2d3841b148a04dc20780bf11be030c05783f1088a20f4421884126be251c47088c3101a113421d8a27125a28d41c89653060a127c2e78605029205540a687d51bce1b6c36f86d701922a9412a874d022258f434384c1087a08d43ff41118ea20cec3d7822921bd02fe20d8189006e2a9c1fd82f30a9a1adc43b89db148224843b4892d154a08f419d817102da19bc0f586770cb24722009cb3f002604a42c6811114960c0451f84b9149600244ed8a1b2c7229341fd82f312420e140a1854d0ea21adc2c680bf119a498205fca1b01ae0bcc443832103a209fc140823b017e0cfca5a808720490446223859d0a9a1d444ed84b92c7206c45338a63062602ac0ca89e51086141406b882b05a604420d8d5b30a8d04a659f80132c72276c2c68a83150a2a1c54488150156210c4158a3d05a6549a009ca0511022a1c5028a4b167e58e405683870602281459f86c30b1a58e41fd87b114e6062420d8a4d01860c7c118823307be095450d8129147e141424f8013049252ac3e480270d461abc902891b004206c4942424987d616742dd84bf02860024460947f21bd004e343824b049258f48799205002612aa18fc3eb070e0c042bb86872c7a52ac3a885bb0286002472f831f1122220a2bbc94d2c7229341f5830110ce) (q (ReplayFast.packedGroup 6 0x20f46648435085a212412a93cb034a333c0a480b329aa21ea195d01b226a082c1109109223e419c7938982852f021c17980c5158e030c178872f0e561c947438297292e121c1958505226e434c27b9130865733e43eb8cf6852f406c80f84b3091e406212ad0170442407211dc2f1018a0bcc0618ac7034e021c21a823b202e088410383a1203a404c39285bf2042403423f852c84772b1ca4b823b21a2088410390d50656433a11dcac701a6035c5ba82c90b5e2fec11984fd0d0e1a647438c4a834f0bcc06282c904aa00dc417841101a6069c1048297110208ec53542978466074c14b8a4b13be21d20d3c25505e600dc41780d3018a2b1c164810d2a7a20920ccc1370fb503160cc81a705e60b242bf85f50b8215c406288808ae30bcc0d3819901ae15c42bf82f101e617d405482f3086a1aa41d087d719463a1c39095468beb15fc0cc82f101e6021c17980c3034e035c164810d104a10d442490d1108a0e8461f457f85e6069c0da85708333069c17982c9151e325c0438bc107e202a40cc81b5186d15c652980ad149a0fc4128813503a615fc0b341a785e22e441788255036a30240d3899f1079069e17982f118d602a42fa8e4b19d90666069810d033220942b881a68beb58e417885f51cde3a8c0b38ce7114627f22fad63905e60bc4635881518ce228c2fa48cb85e60bc468048c596da2d0c5648b57252a2bda013c02718661f8c6284027962a314c6288ad9010e23145fe82db2b9a009c3ef8c4e804f29ec0328e870c5e1a1c1fd85b717fa2b64b1c8c390b1a2ddc2ee85af07e2066411882330192303420c82f1004e246a462c8c5189e1f7c62848c594f64ebc58a8c52918321f49478f1f0939226e1fa83f31101224e3ec867c912302bc34c84be911f1d0c50c48858fba330a413c0ab01aa14140878825104e2124416899b1e2d0b4629782d115f5220e66d82d3165d21de96492ed040a4a021eac157121107f61ea81fc82270bbc0894413a782104a439d16b163508be1d1822e899f0b34267458987da16220d4c5d1035111fe44e847e90d3040455747e180662aaa168c2d305a1195e1e187e0885f1c7421744738cae23f20e5c47303950d061e4834090a7241c1a1483b88e6586a162c5a705891e0620e878082271074089425d83060972120c0990481141e3da850690431ed441048178fae365a408c7e30fba3752406c7e30fba344a3fac7e30fba37c2058c52b01611f262d485b114911f1697092e50e164b8a011d39f00461f123d7c427295607a23c4c23907f210641ef45c38b86166a1e3d02f2052081c8154337878e0cda3a9c735087219f23a4c07b036d1d06845908d0dfe4242399d187211a040497b47099022257442990848e03040c8134105918a0414afd46f7a082411408190248da7167c828452f85c614ba34fd099214a154c828461f8016426c10d92e08bb70b6c1718c8885470a8c23f8ae08bb327a493b452f85ce0b4c66f44b9897214ba2ddc1371b3d167636987328273198c09c455ba14248b40b991de8973156c25c92e08ab71c6438093228a9721ec4bc452fa63e1c0c99444d9a122082495b44d59bfe04dc5f84395939e0e6c1ca8dae899312dc79444b98dfe4b9a239c5b70685104ea7c94fb05790d5610e90f4863b22d446a87030a29000628a88ed11a6000455b423d84a204d405683ed130904fe1fd843521c2050c2dd854b0f91044616d8a56814b0c4417983f9082e094401b96390d7202940dc89ab027e044454c89f70b625294169827f107a08c44398354822300dc4d581b905e61ae412883ed026a0444290877b137a08f4043831c822358e40dc813f08e600dc4d58a430826094409a86df0b9e12e408888350f5504461f6882d110a064c19181d1022112e63cd87ab10761f52239c283153d08f62d88311006e1ae40c482f307f2105c12889ab04fe08f40b885210cde1cea18ec5fb03ca0a0404f94bd03250c461288135063a58344208837010e0c440c0431d8b3a16c42d78447152d0c4617983f9070a248213fc28d2b5e09fa09fc18905e60fe420b8251026a00dc11c8a3313560c441898087027d0c4e11c86b30bb603a448d413f84720fe4212861f04fe275406d95a70092262c09f904286231ae43a04251806e279401b81bf04a2297418e963914ce02ac2d78505062229ac25c89db00120c4c1a880d705a64d6a188cf3729ed094601b8b0683d72204535948d14ad06ee09a813718f1058e393843a82bf2c7c3d141558ffa4baa03dc6f302be01ec2eb81ea80f7058c0af807b09ae132c26c86b90d621ad42908189037607343da859b0a5e1084b10880d08ee06cc06487890fea3d7c24e872b13660eac4bc8f7f09ca05541888ade837710843379621101a183c0d9853b29b60a9434f416380f6132c26c81890bb2058c33784710991058e35888690399057e03d84cb09b21ae43588521031206d4178815f0bb21484307886908d5057e17881ba80f714840af825129f201ec178816300ee0f74b10407b82be094429084210dee175c03d81b3067e24dc398407b8842203403d88f128e62ce2128c15f08e653aca6d82510ad6031c37b82f1006e0ea40fb42518906057a0b1d47328ca11da0afc25105e2057c0b185210de61e4c4bc83ab084e10840c3880d037e175c0d9878922ce3d7c15684d507b2) (ReplayFast.packedGroup 6 0xa2c9d78c8c88d300fc0218a6088cf08fc11c80bc888b0b8c44144118fb21282201c2e705a60b6c63943c78efa2cc21a7c2e305ce0b6c648432b85c63472145c2e305ce367208cc119284505ce03184ed076611a208cd40d0a3500ee01d849720c2021c01d85e3018d00ee1e3926300161c5408c9061007615ac00583c724c605cc8b181010516497ca7c83c726a505ce0b9832b24bd05ce1e3926302324d4c08b81731eae4f0c933906100160174275834f28450cae08c83c726a600ec2b594f8838706d40794119878e498c242925f0c8600ec2b58003092249740b9800b10ba43cc25a90fb114a1bb408c8117249201a403580890f86510c14481b5299207c20b9c03b0ad6002c1e3926302e61244242800324ba497c175885d022e43cc87c9267096a00020b9d25b078e498c1159060819b13ac476403b8076497c242906100160f1c93193530656002c08b90f9080500ee0b9925d00160f1c230849d0076000c066885d21e503361e39263096a033408b8119a1f2499c000c4eb000103361e3926321f62294376864324920bac03487c306860a244a083a8807715a42a78173078e118424e92630c864974005841122c6018c714929f116622ec8798927007e029c92481c3018e02246b7803700da05144d591fd2366496c01d811907521bbc1a680cd03e110462a783c724c6190c42e90f321f64a7c452806928024924233811709d6499a0b9c49120c205cc92d817702f247f48d983430f3105ce2488173082211141e3811726a51116830800b06570cac8b144118922418423c925f00ba0f1c93186430a9e11b445a88d50ad2002c87c9267167e13ac39a851b0c62041c8794173892241841e3856f0a9246cc0b991fd0dae1ce43c59352878f093c24d9060849f093c24a800a877f1414281867c8767503428b424f849e120c92f848f24ba0ecc31392650e1e021c3f043b3a80a19cc933863d09d61c0c755834f916a2354043851a849f120c92f848f24ba021c37987e1069e4994324824e869f1bcc3f092650e3a499c275851b281a3aaa195c101018d0bfe1b294ce85e319ac17842f794221c0c38a9329040e4b5a179c7d9185d0bc691e870324710b2e04594c6846712d425d90b6835312cc80c41a78fae2b2a0ccd0b5096e40720c5c1b5018d05664d690c081bb1f5c57040c5818a031c17982f1059215b406e81b502b23a1c343856b087606140c58b0116122824567418b8466062c56a85dd1561062e11995dd1096213c4168879140e171a0c2cacd15ee2824577415985e2031406381b501e610d406e856d05e60b242b5843b030a05645778b3b158223a4580415982b205b20c2c0c316da2d1457c8acb016202bc1a741598a52056455f8ab1157a054c0d44159826e39dc41e884110922374aee87db15c1037606280c70ada149417982f1059258e40da856b086610d4216843b02da03745708ae315622b643ac950881bb5774425882d01ba2be45ac844515950376aee884d11ca21444258153082217340c2889b03162b244408ac102b24dbc1198ab90ef203747de418b905a10440c294a51cee2c44577823305fe0efa0b6cb01156a2b3c57f8b0b0b52173427a40c585e60bc40629639027e06d40d3816d01a603542958c6d17263b742b688410ad6271c46e81e903320a8a0b6c13f0ad60314b1c81e9034e04fc0da82c902a6068c427882b059605ac2198435085a05b404f88cb021a3a548ac81790ada450c02394b9031505b617880c5027e06d40d3963903d2054c165816b0a460bcc0b6915b2196041c81388e700063c7c24d915504164572165c0c52c7207a40d381a3109e20ac16482cb013e5512165c2cb018a58e40f481a702a604fc29181b505e60bc421a80f322b6432c8ac8107204e239c001849b04424572165c0c5027e148c0da82f305e20ddc14b8433086a23d49b586a10596165c7bd85330aca576404383c68597031409f8523086a16d4179824b09c21cac8b2429786ee588417b41a7834e031409f81b505e258e412ac0ed042b1f5c15141a7818a04fcb1c81a7018a04fc0da82f12c720bcc16482150fae300c5bf80872a9d092e29e93f104f64e920b6c13f036a05b210acc15180a31944a98c4a834f15ac0f4416d85e203ca09fc16d027e0c54062963905e6074c0f5416d827e0c5406282f305e205b4aec8087034e35bc7f383972bb600242b487c30005069e09f82c9076621aa0b6c521018904fe1a181a4818b0bcc17880c501862b1c0b68433086a0d0c0d28215034e36ac4d590f503a604fc11dc1351101085656381a5010e0e5c165901703a635bc7f387a51101069e52e8397049506961288a4a82db06d40b682f3018a2b1c0618087034a14f40d382f1086a405c2929019203612cc80f872b203a127410a887d2025069e17981a50a7a05b40628ac701860bc4277846f249a010c14980a70a4a263c21a8731091a1b3c2f0856b0db60e341d087af19aa30b42678c86834b021c0d282f3018a2b1c0619011034e0bc4a4b41a7834a0bcc0628ac7018605b404390110a4a15ac001416d85e603140d28ac701860bc4079816d219a05b407980c30686414c2778435219e403410990d0834b031417980c3158e069c043823b052e14941958505034e08ec14b808705e6031456380c305e22e4c6368c0b0b5e58c40e984150ba6))) (q (ReplayFast.packedGroup 6 0x25fc93c41298252170a283d10b25c203f48bf41a19c9206844cb40bf96162ca405f8b5885a30b44172867c86030c0412444f58032569c0b444c9a8f2508a229d33508a64d0223fc553243511be3eb80ec88db19f45b687f9166d11763f58b4e888b1ce419f849c876f26841d6439b82a6173435b81350736158c48983b7106a1e6cae3443d8ea2214a207cb21174d04a6094859a80fb180c2fb807d00450fbe15b8143138647821e3c3c7114d0fa649784c90db50f961f383e511010e1e09b813b16e10d565f1813506a3350409b8ba6837706ec4404199833242fa196c5bb17790c0609a8250849306fc0dcc0c706020cb412486d72c7206e2124c2e7049210f44ed8b3e865b2c4c54a432b8b5e3a8c94488908603031436b42859326190430d412fac0e04ba141c2ed083208e41fc84c3124600bca21937f04fa206c9a442818d121c443878f7684ff1214241954a84bb0f04a6c4247a34a1c548cf423b89d613b48cb41118de6004c54a80a5022106c629285210362153406281b983720d0c063823b147e293450d80871dfa209446492608477031c188823a83730d0c06381b9048e276c11d42478de6004c0638247014a2a520dcc4190686031c12383f9047206e40528b12848f0d0c063823b818602b4100c0c7034a021c80a8d6f1fce13bc86f869d047506e602580c70b4606e41288ea713c2065c4218387118609fc3438695151906e60cb8a468363149429080c7062608040d885210a4a031c164805b018e06fc0dc80a5087a09241fc84c301d20a12100c525037e1494140834308360b2410083f92b3108062908525018e0d0c0d281970de6004c2d180ad0402091c12e88c7108e392c21e425d8a4a031c77c8a50848f28f452a8a3f081e1624123825c840302b45418a53149a0c042078589048e0802140c525037106c614086cf0a42149406381b105060cb411e832a865b0294124432b94360b3444042838de6004c063828313c2035c1a18197034a291c54683ef12b106c62908525018e13fc379832b0026168c4f08343032e06945408a47151a04d405580cb0362127c42187b925050cae14085210a4a031c164805b0e3e0cac146c3f9051a26c411c89d513150cae0638313847a10f2140c6cf0a42149406384ff050229b451d849f00a229c4145c5cf01aa203c0ee428185c6031a108c10b0e261f8208cc64909d61c1c08c416182c2425408190bc82c303fc08092fc82bb107411c904a81df06dc028c051037e0b8c17382db010e03bc1a7815d192a2204237813707425304302883507c220b495483510bb505763eb8c9281df021c17181bf00a214e40878073083e0624164816101de4ebc0ae8bbf1262050c5cc82b70ebe0844343895f12d224fa108d3af0a721b3411c90492096022402189ed0501058604382e705c606fc028810f031201cc164828b04220a3449883131b6216dc196840102c10c4e9d795d51a49084614581bf021e0b8c0c48073059208449d7815d1b3224c41aa83e31a490846343828b05ce0b8c087818900e636c43d886c1126212844e788151086084427a428b821e062403982c90f6e0a2c498815d0f950a2e02882e305161f5c691428b9cee210441b81370f55058632b87cc80a306fc171810f00e60624164805102c215b41458bb502ba24c4a46832a82bb107c1e487b302b9058616d82e302c1014616d82e300a205862b68c8c80a30b9c171810f00e6107c0c482c904720c4c6d881611b32021c5df8d25072e0f8c09a835507d2225c0c98d8d013e148c028820287d32efc3ff8d2486ab1a1c35c8d8d112e4a2434a4313821e08e4039841f03120b243d8846d275e0cb420088f9061e218c35e86ab136a07d40d5938b0ace03941bf416192620ff47a7815d86260a32087c2e3120201cc16c847f0a5e4ebc2eb82d3010e338c0ae8cd7015608dc421882b021e109c0b0856d088905861fa841f0cee05241aa81b2821f4404064810f0a0a33620aec90105b211fc29793af05a6338c1fa808702ba109c28d83a10ace1814222415d85b214bc480807308fe4ebc1698ce307ea021c2eb841f02ba06cc1aa816108890d561fa860507d20e14a778cc482c315b4480415d85b214bc35c89010a4601cc0a4816102ba19dc22289d908ba0e4c04889a28423230c34a4073837e178c03940ef85ce2eea039c1bf00e615ac07794db042103be1d5807300d615ac213897901dd01ce2b583ab00e6109c4bc835481df1e4c077919902064c921aac79301de4c92108c9790756109c3c987fd01df0b8c34d4073837e15b403982c909fe25e4082407392f2084427f852b021606fc2b5842701de01cc03b90512132154c3c990a481df13fc1aa852b012200acadc84ff0a5603bc54d834e86ab02ec16c8749069d08464bc85070212126c10886e3224201ac14983548423126c081885d007e4654053821122ed141e0858507091e454c84e821d20c5141e27f82c90a0e1274a7581f68a0f042c16484ff020a14ac02d81bf09064264048856b0bbe178421388f120a2154c85286531e861a5c253850681df024403d80ee83df10842eb81ee8a570b24295452d8e024152295c3ab12f21c2228dc2e305a6338227ac2e71b29138616982db1545133e64987d7192912ee3eb8ce2890f27d4429447f85a62e3a237cc93275e36ba236c2db05c6) (q (ReplayFast.packedGroup 6 0x21c1cb83a1028a3332237c3bb2892567ca94827508d203cc0a18435012302440bccadf072e2b92048c375012211bc44e4091a42205e404887a903150bce0a982f28e6b22dc56d89328c230bf430882fa8e5f03149f7472d836a06ac38fc7bb075625e490847019e560bea37ad639088e030a377c7d91be11ba61d0839d16691b8e564804b16d91b8606287388daf27740db455981ea03942ac46cb8d9a0b3c82446c382a60f5a35ec4590b511aae3eb8b508d332b8c0258ab08c5312d431446978fea205c6cc468f875a26ec1d5468b8ae206f2341c7d7185d19fe3ef8d968caf15c4361464b8dfe1c649784647a5da1c1c99b4643859e1ab48f546418e4e4d4c30981c520e118c6396867c852b192c14a84f103e2235c28a42d785ae1282314c0fd0279025605e80c3012a170a30dc0271b822d5c5f088271bb50b5e3ec82d68beb35f43f38d5a8bc732440548bba8bc34ad4104908e8a3b1474274c4e90bd5177e28584a0831b15bc0c6937c8a07140c09e84a10a16360a281c5df0cfa140c59645df8a2214146ca45db93de28b407e8101203a404410590128123435c8d0810720710026048800881db03b40044111822200222ebc6290011173e9d1800883df07bc004424b849600220e1c1c3001117169d280088b874fc400445bfa76e0022042c085001116ee52780088b73259c00445b791fe0022032c065001116d6b2b80088b673a1c00445b1a75e00222d4d4590011168e9d680088ad715ac004459d8b6600222c4c5d7001106d60da80088a3f147c004457f8bc200222b8c5b7001115be2da80088397072c362456d8fe20eb425c45698bbe00222b3c0090cba16d4405867f02e115962b380088ac701742a6c4eb0c920d3a2a4d08920e6151e034864f03e10cbe00485b50ca20cba2a1d237247648842ba915e8a6b02bc55d42ff823e0bfc0238adc8a5b0e8c40c452b87d21402174c42705d2148a292d2332672154c998407180e251ca174c79302d6149491892eb0b8a0ba405b452582d624541e3859f05d2486a0dfc1bf0011148e39389872461146e2f1800889c34e64a8644698ada0022226c3f706910d5e32584eb00d20d3a0bcd197229e05e481b40e181c200ec1ab89a481c31a2c11280e086af081c10f907284a30bacaac81f6849314f49a9420589d613b4973811722fd065e78f860f297d031e8388205210500de25984b7225d004e9568209210d0026063824904a2004c2d88ea71082221c41e88890f6e00240cb80371502151c1ab86470ad229d2009c6d70de60024009440da6923a4c39d43b38e72005424e439ba0ba040c084915f2ad243ba1bcc4690f110bce0ab82f3016d0dd65918c610fae318a0fec0e503f9051606986e11de5048e1d0838d185901de03b93c481ff048c07f81012399048e8a5810b228d048602381450ee250f4091812106f259f41ba859b278e521c341868e871314b482740cf8986033c1ee434f8766508a048c09901224eb21a1d21d0e2a487a191c79b0f4248fa188ca79275e0c446ce43138dc22732188c7df1b3d0c0653c85d70292055c0d9841f1aa90b5e3f38d8c851b146c4e589c4847b20442dc8d8a84030d3c0dc82dd0cf9062e2ce838881bb26fc1eb8759138d032e352883a8097012c3ec867d027a032c3eb8201018d032e063819d0ba61f5c5938955081a4f2c0a88b571632212c4268567105a223421d816b02c61e4c7518e4b11a206e404f80cb0dd22c22025c7d90cfa062c06e84150fae031c06284cd027a16bc58c94a52c7620f421d88490ace2d5c462844d00961a1c14682d6840306d457041eb87f226c421b80c501e906fe2f1849c827b04f458681bf16562af40f58ad5018e2d0c3eb87df168a19f445193af018a2cec57584cd07e227ec58e413d96862bc406381eb15aa2d0c55e813504022d1420a885908764ebc5758567027a2cea100c7d7168507ae06381b5165606fe3f18b428373031c0c2856b087506160dc8ae9037e031c0da8184837f2bdc0dc8ae9037e2b9c45187d715f106fe44083ed018e0e6c0da8acc83731f8c57b41a5965a064e3f18b4e829b1f8c5eb413f958e325c0548bc081db0354069819d1726339466793cb0156212c4168ea31c961b2c9d780ec82371dfc4d84111a75e1aa2074cb45159602bc57c40cb87f208e427d841910362662056c0ad0fc6354c6618bf5015210243b640ad815a34946d98c95177e04d40548167108620ac065910101925512065c009015207a408d856d1b4102b60da8008814b03a47b940098dae06fc0dc80c7014a0d0c00481bf018a26ac0dc80c7034a0c041f680ad2c72032c01d8111294a210444383230eb60b6c52840ad868606fc06380c5015a030c1898200801306fc06280c7001251740f09271250e43fc44c80ad03d60c0437a40cb907206943eb814c80131b5c09f87b704921f241fa83430012050c0df80c50196031c42389450d9a191c2b791d30f7e14c40d880a50d0e1cec39b867104a6138209fc0c7037e06e409f8193014a295a0c9c1bf037258e4188823c827f06fc09f8037037209140c983fb2c72030c6d5853504a1064e0df81b914ee02a401b8a5d07e200240c98841106e2c0a1f5c5ab026e14a42e58183082a1104b1d89051206212c3c1882d11b606542a183eb0c4600e4a0188090ec5148620a89508a37) (ReplayFast.packedGroup 6 0x11a462f823d08d20b5c208856b090a06d4062868d0a02133419385790646150c920460b9baa2f2c6e08c3f0a42371a208c23d11de06d4a21434386861c6c38b923885af06c416b81b1082212843ec860a8823104420a813d0362128427f8dbb01aa3c5c427882b04bd10460d884108c1706d4620459d89421f7c3ec8dd481d31f64074439187225982277c793078e4172271c62f111d07260e487030e2a4c020e4d2f70dfa4bea06ec6530bfa19ca058c1c9095e0a8c06e80b0888f02c43ec8630881f1b344df92a52606086c86142df881e1dcc5188ba4829b062c3be860a827f1e34a4c40d38ad6034c0da82df084e04fc5d98b2d08d2363c3a487d30b62346c64588531cde1d44507413f8fc60b7a069c2df029a034c3eb8c4a81a7053416f87e31862031456b81b10ae216c4b1c86f517f6034c09f86c6829b0b7c0a687e3165a138cb1c86aa829b0b7c2b5814d08d213ba0a6c56b082a053416f859d084e1f8c35b84470d3916762d885710f6215ac06296390dea01942d983fb00b6034c09f86af0ad211a42ce8417099a1dd43a2830f0251167616f81b10f261b6489d414d96ea15ac55f82df03622f443be8a0909c22f3c3eb87e30d9e16745ec8bb30dc258e42d886f500ca4dec0a6813f13051a766188d8f14123642277c1e909de1f5c6ee44ef8fae282462544479146346a16fcbd708d20b7c6cb8ddb088e2d3c3ad8cad015203143a5928b107a21243ac84cd028634d409b8c490362273406480ff0dee061c277869c8eb70b7c6cb80c50e96376c223928b107a21245a78759099a34d42d8948d1be11d6662493cb1acd111e16f8d9707ea0fc46f88cad0ae2111a3a5c2df036a365a16fc7dd1be216c46568409169e0b7c5eb80a90eda34d44518ddb073a20fa3a4c7d71b3114660da816a879b0f3428c40e981d21d2456380a917991d260748ac71945175e07787ba8aa3175c51285508d87172c0a9868382ae1a0a34bc7a3026a25ba336d2bd25be083c84c45ff80ba041c8dc87e109d6051c06c92448bdf1e9c38a85ff0bde19b231ad5f713824904906822320b90f261e4863506910b1616282a28d27455c361918a8cf713c48c8466789d613dc8c945df9f4618122e5ccc710fe315a2e3c087071114e66b7889e8a6b450c8a687a1198d140e33d83ee89c3105445f8440896f0bd44f944ada99e050a243c589036d075e31284e103ad112e08080fd201d108e5bf8edd18050ec63eb8c40862f2a7433343138a6a2ba2162c7d7016108de4e8823d0d2e06a628287ba834b03e407e81072075064e25b81a881a7064c069814d058a08dc1898d970a721f5c0d28d98862706d461b8c49015606543eb884118962374032856b0ea21ef462142c595ae06d45964237832608dc2348d8e846f034c0da8469004d064e0c9814d084611a434b81a588ba16c42b584270b9606946c18d8f058a112a0d2c5cb0fc636e46ed82c5252d05360698b75036a05345d940ed890e173a069c19d036e069407680d308ba08dc166c56b03d108de06284151cc2212c426882d111a0b3411b87d71b710b366dd8df1112e20541d88d37062e13346b440ed81a62f643eb8bd681a7034c5eb856b17a228242348bce81a715c422e8447082a034c64b8cad0ad6329c25686b7194a228c63b40d388ba06942b886f5088e04fc2d986af0d0e0fec03287b1018a13fc069874d01da117427f83a90c1e121a076c0c500b613343a58e9b046203b475185dd107a040cabb40ed8d3a349a069c5710dea111c09f85b3018a0674079893301020b3406980ed099a57bc34e8cc8859b0fc44e6831310960b34416889719c9069622e81a509c72afc27180650ea215c422381b90b8e20f44208849110e38ec49c8b4f018a1334aeb8b0e89c7012c5a8445d877e177c5ea85df077e11742b58de088bb177c25085af077e11742818c47095a10546ec963b09c5140e2ef83bf036a27fc28145df877e1d643a485df0a22117420a86930b5e15ac21d84ad2c762d1c4518b0e8eb3177c28883bf036a140c3fc8b4e8bbf0efc3ef8db8877f0efc2ef813c8e932b5c2888c368d272afc2888bc088bb1d241df86930a2211745a846938d261d241df867d1bde311c5ea83f5112e20f4424856b088207a2349c1b50a061d241df8ab3036a140c3a483bf0d251d26250813d0a161f646dd46938a221fcc5a846678cce4192328c58903650c6e18d908b04464bda098c529026e06542d5813082a32f546ec8def07ea181205bc0b71ae2054462a44898a6e5202237c81905b606ea20dc6ad02761a4c0dd4351883605aa09dc13b06a10d568f38717239904ee18a813b06a9109607983bb87760fe420c802f05da08e44918651084a55f43f693ba884b08e4176841909f6036424443bb81e6510c505827d87f20bb411c827d000e109434384191e3613ea0f6c16b130e058c0a59244828b17ac9cc81d6812311a424783bb2892567ca94851f028a050c24d80f301220ea421a89330a5a26fc0a591f6812303cc0a194492a5202420a2c51f07f207b42378417086e126c0a2446f8a3e07b4abc83bb251e126c0a280e083db0ea43fb83bb2892567c28f856b03d254a40a181ed0a5a19f44df91eb0e0647da0f6d59f06ea054c043838503d90516acf83bb06ea0b24237820308d2027c2b5843503d2054c0bc808703da))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c15e82392bde0304001815d0112536c020862f04a608041188a3915ea17ac07e88a5221a26bc888415d8a3e005424d856b002205541d5841d057a08e4af7800301820e14160867904ba028c213856f0952263c284865909c617a40e68765076e0804b10812d046228e42f588a52802057407e910d1c5244420aec67d0fde0d0c0cf95b482ab0044160825d0a3e126c2b582eb2bde09ec149815d0d7224444c789790f26108417440a3875a0942008c0e30a3e11a403794db0b8a162c0088155075a1fc427a80a3078a0b0c48d835b0d621afc35d820125d2141c4df40a38a3e126c03784f5075a15aca6d85c50b2e162ca6f81b70366095c19381ad01460dca0aac06f29be0a4c0aa834709ca18bc48d838f2bd105561d5841d06d21302008c51f00de536c2e28597014e0044a6f829301c6126c2b5846915b6045c15782b504ae05541d5886303ea0ffc12cc1cd0f9505562cb83470c5e181c921876f0cc225e4a2884b90cfa0f1c0aa425788d20eb43f8856d08d619f43568051239508fe2a392b28463095c43b41e5828a4b220d2c253065d03e607c81a521b2040481141c580124d92029d05d246e04044e440498582107415f83d3047e4ddc3c8401588f2071400a80530092147c2d193ff0b2e08c4331851f090a09fc0f283ab075a4a640d04231838a16a400a80530092147c4dc81db090a09fc0f2823083b715aca7c40ef85fa21dc0ed867d01de00ec12bc20b2559076e325864680a7195423d94b70b510056241847903b60714024851f0b464ffc2d48597094a1ac400a81cd0d6a581432f84852a960eac23481b7083e1a3c1c98053095a1ce43dd85f30bb507163e881c48453147443b820b043a4ab20e2c1c50452096417a82570906012428f846908f215aca7c892b2a9604ac1d583ad083a0c1ca28826909ce094c398851f08f215ac20e830728a209a4273825329f215bc26581cd0cbe11d43c8885f05fe166caf2858912160b1a134d4f90ede3f6c2fe8477131e0e0a12cc2570452120c024831f075a51442b594f90bae4d4a12bc51f009207142418229090a0bf42b594f9034108c617e84e126a508a63e8848303b6012428f856b29f2552c0f2c4350341076e28f86e1018a196c23589f283b30b9c16e81b883a315bc0b886690ce5071624187d108f2012428f856f08d215aca7c81c50a1a07442d88ff30cb605c4378863b0c3a1b320e8c12b2a9624ac0d0843504c609c443182fa838b09d435c81a1838a08a2095c1a10e5226541048f5880ef15bc0b889b92c9d012623c844b00ee076c2fb847108ea012402686630cbe196c28f8363000e0744230848502563a6caec832506620764032852f2acd076623486870d12147c1d5815b01a6514439c82c905ea07a443187910b9208c40a487bb03b2133c3f1888483b3076412c830304ae02a41f98bbe83b3219c43788e126be155c2b9852929ee2f843f18bb482b7214c287412b84f6168c25285910d0e1a2428f857902b61b0409583ad075607644bd836526ba00aa095c01f03d203c471381b5126618c4151814b0efa0a3a024c04d0a3e16a42e1858300921a9c25281e503c600ac192875702560d941a883aa83b7147c1b1844b00ee001c0b886330b52170c13b85990ad611dca7d81db29f2167413483dd10c5167631996210b51076e28f844b00ee0d8c0b886330b5215aca7d8477090a21f4b10851f0c660d8c2bc81db075a02140da8e270dd610e431843638ade0d8a225c51f0ade195423d862d02e20d8e251850d04f6171203bc48508f215aca7c81f70af201dc2b241cb8da6429203bc51f08f212142b594f903ee15e4aec807705fa514437982f504f61c840e6863d0cbe06dc3dd860d010e25e442a909d202e42941b1909680ef147c24284790ad653e40fb80c50af20be412595d9094606d403b856504f6163c4f1863303960ddc00a865f0b7a247c2ce921108960e842e5444b889621822cec67d02c6071a2b2c51f0aca16a22bcc26f04da16a22b2c049012914be0d886e089eb10840db44e181de071433e42d18a5e0b420e2c9ef26a6071438c8aac885f173c3e54229931219f2033c7e500ce00ec1148994863f0c7cb17803b043e0884846431f863e418c01d822924e50c7e18f909d043a421218fc21b2ac90c660438505213504ee0a18065095e0b3c4df808705ce00ec820831902761fac18f4425811e0b5e05b84ee848f50ac212962081d304f41d8849b01d106be191859c81d308f407483f9076206d40d78419006906be19184a105ae03cc07a84470baa091a074c0c306461b2425082d7085e0b8407481ae885f0c8c25087d919450ec609e832309420b5c1d8808709c2422c381870f212210bc84744e18e361c4438290b7085e42e21d8c32309420b5c1d8408f811e1c6c38b90b487630b9c043808e864708f40da813d064603242b581e908d2182c1d8811582a604540d14411a7b2510c0a0432388d208f416b8323018a24cc2b584f503d210441d881530b8d03fe07f86f68647126c11e80c5027a016c16b86e10e761384191862f287611a4a33876f0f661e24ae444e18ef208f40da82d70dc21b3c27083b1027a10542e987d5129e21440ee80d289c308f40da8dd5187e10542e987d509c2252c0f4882d1796159473b8dc0864708f40da832308d210462b5860a8647) (q (ReplayFast.packedGroup 6 0x12a42a6805f0cce0a9442a8a15091e15e202fcb4f0ff22cb2004c97900be002410080730cfa0b9459a867d2b3e1fac23640098a3e000400a84a9210a4b7c970805d015a002497340ad8a3e4b8400a92df00024214254856b015a123c0d292dd0c2a18b47a180332806038497588a5040a1934a008eaa815b421402e92e1063e07dc971855f040a1f14476405f92f2147c000801505a2421496f92e100be4b9c7e593ab280a07da02fc05d095200262758649010e0d3a000c015001200042c487c3036a017c0d9841f0ad625e41d584270f2602b417d82d125be11fc97540ad800216240c480090f86017c0d983d10ade11a46b7856b0a6e166c251851f18be06d420f83ab12f2124424d8f1f07820f2c04692a90de23bac2fb8fdb0a0602b4021840d0a7615e447340ad82be504202fc56b0a3e00243e1806d0526000c000936b08b622c42d481b5002a126c02f80d30d721ad404682f505b222b451b8a390f7613b407e910c80bf126c28f800100121f0c9b5845b116216a40da801505f60b4407a81c9158619f428387cb11e6534c33286a4800315ac00080090f86017c379851f0952124404688ad036e58e406280850ef643f40c38003018208a412a8a39043a042486a408d8a5e3fcc4be406b884e58e40f4405f8a3e124c006403f87ea36c2000c49b0012147c00a84a909221f0c01f805f00d619f43188403230e03d4000406b83b203d40e4405f807e00242b5849b08d2147cacf81e900d603d402f406b801215ac24d8469092200fcacf81e90f86147c00a867d0c6212a407a806b0002461a035ca2305a630445048cfc80bf072417382d502d900fe004856b093612446b7889f0f8611a428f801505f60be421a85792b3e317c00181e9007e16ec07a876f068e01aca6a815d011a071c020805f115d0236318805f0c8501ae17b82cf051900fe17c8579048a1f0c28f84a9007e09d40538a2914221c3c3189393072e088410381e480831df41514001a31246048c2800123050036337867103a100262b5804100120b2428f800d0b12108403581b503de06cc036832726d6053c149845b08d2080c24d808d05de073435a81f51fb60a341a387bb13861f74056408d95360bf2035c49b0a3e217400488ef08b617142cb806b29be11a40b78293053e0ab4152800d008235bc0c78421031200540da808d0bee19943c9870d1e62490c3f885bf01f7504407bc15f07dd02363528258801b022c0048d6f113e010428f84a908d2126c24880e3036e031417680fb00de029c153829d0526536ca6f802d00060704b3d80f70e7e115411091d9223e489c987808d001a22942f540f78b8a165c1018419002a12a40ba843b03d2019435d924301ee142c09f82f11bc505d60ae805f01fa19f40c281d302ea0884335852316922c620bac5250bd622a446a851709da13c499e405f80be08848a6817522b9017e8cc918f22b2017c8c8415d82a20884874911d0aa644a20a8d13f21d6154c89940fb836e002417680c50a3e126c6b7889f008200540c388e70006284407d837f289a1c340fe40fb8f2605449c980fb087603dc07e8715224103ee07d852301fa13b409f90e882a30e8410382210b96485207dd2250b3e4c7207bc3c71bc202dc62a80d522bd010600484350081038e2cc80f70b850106004828700820eb41d58307083a15ac248851f01c60bf40e6878f131a080a071d3691372375a020c0e3075617dc0048287075a0c1c20e849108d20e1428f8081007e17142cb937928a21dbc02080ef87c211a407787e30fae1f1a077c4690fd2380c3028bf481c70eac2b4841d11de4dac26040cf8582107437340b5800e3e1c7dc853c811350fc362850f1f6900262488009011206d40e24089801211ac28f849b0ad6022406780b5043a000caf78564819f106411c84c307f2412ca6d8910816b35bc0da889f03b219f416d8011100a30040a9915c806b10641fc80348023106408180fb002244d2044c0150a3e126c2b58d6f001206d444f846b08d2022405a92ed25e64bdc8c3921f09da04fc26695591976000c8e7803d0c4a259440c81750d5a154c9718333260a419c95940b58012106424d851f08d215ac04480b51ade06d444f80cf1cd60b0416184c30526537c001822101c607a4aba95e50d2602040e4867d02a2035458b40e380ca1a940e483cd2a1e07d41e380b72441033e00a849b0a3e15ac00480890832033c1fd80652b3e10dc74d835b0006030451c8231030e082c38a92af0daa441a067c0090112033c9c740898832147c1018011807e536c233904a8013005428f849b0ad612a40048203007e2174a6d81ef014e0b044c7846b0ab20eac4bc801125c64b7496f917f25c21f1445c4011884e01cc4c384aa8013005428f849b051200440518315011221740358009038a0a4ca6f842107020bac06083ab069a038c1e283ff066a0afc23584a9271a080430a803b046217ac45288ab273a1bb4494890f01de082c95c91c30a7e17ba077c23f25e5038e00a851f09360044044806b05260bac1d5834d018221742e285970012028c0e2838129be038c234828909520edc431862f0c0e1dbc67d863d28a20804077803b039217ac45288a90dda235428a8155041607c403492f282ab4abc27592b68113005424d851f0022028c2b584a904ba0b040aa83ab083a) (ReplayFast.packedGroup 6 0x7400081b502d600cc01282d6806705ac23481e903960e341d081231ada2ebc2908d80804b021c2d981b514d205ac50a87030a1604fc82d401d800218b4020848f0ce6501428f856b0ca60074a0f8579001e26dc0f081e31f5a143c03281b50fee0ddc74d9443123e007c07c9211078e0e341d0850b1acd007e33e843b02c6261c3819244803b00cc012862d00825014239848f006609ec01e86c10a3e1a24000801d003e0124168401f803e070c499867d05aa2c243f58b0a807b18b4020856b08e600cc00081e103c6007410081d90fee06d40a789c105ad00ce3438033283e26da019c6870c5a0004020848f0ce611cca02803d0b52147c2b58653006655e47b5891900b21fdc00f8163029a2472020c1b1091e003201ec62d0002123c3398473280a16a428f856b0ca60164abc8f6b0fee007c1e381c3029e19f40b0903a806718b437986fb0e2611cca02851f2172083c96840258c5a001c344851f0ad6123c006820308e6538ca0f95791ed6051c133801d00660b9c0128162806715ac1e380258a66016200ec01d029e0074344801509521bcc0268025007a4bd495a92ff00ba147c247862d280a4be410192ef260e32bc019854d2612188c199402580020054254805f0a3e27440438083004a084c957854d256d00f63198001002a01040f0853d1d3600f40ad94b6808318cc23486c100d20364a71856b0f96007c043843b0386052c0da918900824c32034c9b90c7a09ec0008015095200f4a0b92f3222216d47c392f712f6041c2a68a0d2602389c15d80f4809b007410b851f0e2a4ac200ec46900020054254908920e6423c0348633003a16d429e848f0d721b044dc81f7211a1dbc0268513208201cc32c90950f3a023c26a4073a11a422c84887410199007600a8001007a00740d8800c807b147c24e401da11e01cca5b90910ca61f3c84a40138de613fc24e80730076007400986250bd600f445294010bc252dc31e8077211241cc199835680ef082495781551d5501ce06c9405211e4ad43168209049d0166004842f075901562cc807f0b85012628f800f000200241d683ab083a0a141839369002a127402482031ed6090c144834d0952080401d80130bd622943768549029e082438792b4809300241d683ab083a000400783070a3e005424e862701b252dc06794e3070606ac024401d89b200ea007c00907560eb4183851f00020bec17e841d00aa037c9bc800f0b2e171413a85c2801f0bec20e830726f2123c09540098002002400782fb05fa015400e845b08b201cc40f805880e70bec20e88f70ce61844329816506fd0166aa5812b12623e1a00ec009001e0bec17e8055003a000400a84690a3e1274071860112621fc42a8808715bd015620e851f054e0a940fa81f308520a444dc81710d7a116405d80e30b8600ac2cb8948801f0074004851f00020054254800f00e6045c02a81f503e6016403b955108e652dc22c8443028200ec10f80830159045e28f8001002a12a402f865d03e6016403b805f022e0364239848f088604740a0c21b044a002c108926c823b00ecaab821f25c24b7c96e84e910d101ce28f8001029e0b9c039805f022e1c2410f822b007611cc3994073829e0b9c000801500aa07d40f9805900e601de24e8961063d01ce23994b7088600ec10f84d125c1015620e81f701c21fec15f862d0ca60f6a007c01d010e000428f800f13a203d400e801509520b44012807304260552012c66d00ba02b2007c0f500020054234851f09520094aa893dd2862006c007805500ee1fc438482d1015b4b7c970854d25cd01de0a08a92804b03d400e80090002005428f84a9093a54bc18f802505a208b402e814f09721ddc1158527020e153498040258a7a3e1c13386d6803b002400080150a3e00743f88ac300e600942b58077015a3f2ca02808e815b00743f8851f000200540048073004a15ac03b805f022e1e5c20e82b1060e07cc02c83df07fe1f2a03bc30705f60a9c155930b06f5009656187f1004a0bec17e8077015a037c49840ad9c8213ac72840779c8a390c498402580ee02b44e88527211611cc01240ad89d61c1c8444077a1220864113820d20da4304239907e80e70e741d08d96803b00241a68001002a147c254909b21320074850807309d642143838d9505c619f200ed09921360074842805f022e1c2481784ed00c615d484e80d9091e11cc84f909720c61c4c01e811c80bf07dc80180e0803b0bec15682a70512017c817907509da193c26481f08013147c0008015095225e400482fb05fa007415682a7015a01dc84d805f205e41d4276864f069e508c90888b504da09d446a8a2f0a2901de00082a700ee0d9caa54077802a000415380ad0a3e15ac15684a904da15e413785bb00ee484424793850c7a19f442a8a2102c6283438591a6815b426495e821706ce4c5a00ec00905fa25e428f8001002a007484c9315263602b40a7c0870cf902b637f86f9262e4c641378a6924de082495e401d801225e4000801d00e70bec28f84a921364284275864900be0c74a11405f80d2018c83a82a5205d00764bc851f09520174043805f2646007411d9197069e05cc31e864d0a9e1e54997401d92f23e9400482fd05f6000415282a9003a09ac2bc845b1f0e0d4c0db405f8012021c33e805d05fa0bec4bc80010a3e))) (q (ReplayFast.packedGroup 6 0x1a1c34486af07f60194b1c85b10afe11a42b4842b1d3601dc1d4877527ee01d44034077887616cc3578065018a06c407684cd0ed219bc3c98727130e18d41d94063818a16cc34386890d5e0194b1c85b10f6215fc2348569036235bc24d8c5f21fa27cc30194fd0a6e137c2cd806300eb026ca78406980d248ea039d5f90326407c11990aa80d7405484584b5210d01a682e9237246a17fc877406788d21b343f892e9210a021c4df40638ae2008c34387b100ca0fec215868927fa1dd2030c20b0f424b4c24c92ca80bf1d54013405d82a61a0c663405983d21b0c8d791ad0212436a02ac0610fce1f646d040538b9a054c09b85ab121a0ebc00b96530f3e0d82027c7dd0fc6380a026d20b20b6082490b404baaf21d5c7b5404982be0ada023c0d3008e4c543339322808f08ec33d931a807f0f9c01f40418e461584229403982a2149401c824d110218140eb402989da00a428b85e512d900f60698d9480671964a79402b872235f41cf8d588053018c4f84025808e58cc05e4021ab92000200fd5830345006e55c804b1651005e27c87bc802b19bc07687f08027107c2f68004801f20346704009802e4192003c5950e9d00060008015002606fc28d80130002001c004800f00361144095853d1f0e09841d189248037001c0078417001211640008013002a117c00d82a5053a07d40f982a70b0e128c342819109ae0274015830d0866207200dc007001e002406280010026005422f82f901ea10a42c381f9170a070c06282f92b3e105c009800113460c3420381b5018a10d42239164801f001c00480c50ad600043c9800f05da567c07a81e9036a07b404384350065003e00780070ad61e4c00480c50002005425482f9054a0a9c0da816b003610ec4c38727248a457c029923a8037001c0078009018a0be40da853d0ad61e4c0098469000215bc0438569086a10cc2f380330f6216cc03293c7098e0c24ae0400f800e15ac3c98009018a00040098015001e0bb429e885b2a95003e17c80f5085219942c34009800e11642b5801308d20004004806b036a11ac3709639010a03cc985872f0ede14f426b880b126602c40148640801300040098049000e005422f8009036a003c234801b009e15bc2b49619291e134ca4091fb0e6a1d4a00dc4cd0285003e0008013000e002422c801b063e003c20b835d003e159c32e80f5026610c440e401f800e11a400d800f03ce5704032800100260c7c01e8049001206d400f8021004a10e435686ca804b00041e784d7126603cc218848a8043019429689bf2091007e0a7808710e6088c207400f8002004c00d803d08d215ac0038009036a003c22c8793004216cc4058425010e007a010c0010ad6001c3c98469002600240da800f00360c7c1d484590ade07a43b780212bd6579401282832536248c04488b715b50096405856723f64d8cb10401b800e000423480130ad6002402481b5001e116429e8f872b3e07a43b783450f26006c192802108324da43448281029e136a010c0f503da021c212401b8ad61e4cacf81e9000200cc27d808701ea07b2007c16b00f2049420b836902d2512c18f80b50a7a3e1c2dc83f91dd5002600080130ad6001c0d081f70a7a3e1cacf83a3036a07a40b582f30686053c2774007836e15ac21384590026000400a8009001e006c003853d1f0e14ec13085b11fe62774985897907561eec39680870d3d006e0098009001e16240c484590ad611a40108025054e24d42b3876100361222012c56b00120084009800f0002023439882a50d6a135c012871e8043034c0098001002a552c18b89ef07560eb427584ed083e514451687bb0356021c347930b02b1003e22c800108d61ce4042873b05b2202c12440098b1206240008013002a117c2b5856f0012003c1d583ad083e01040d98021009a2a6c29e404d8092068403a80f10f960ffc2454049800e019a010c589031211a40108099012e14dc2cd881b00cd01062c484690002217c1b48393050a063201ec31b0015009606286b90aba0732009c041002500764df80d507ad005e275906c8027005c009808715e9005e1b3801300120eb428f848f001e015400087cb0902554402482d12122062c3f18016802715ac28f848f003a000400a856f095200f43fb879306ce00940098139118252749da94b727b6032c2d681b50f5e1b0c02685c702c50136592814f20b9004e121804d078e058c173808721221be4009404d809a184c063404d80764aec1049094807b013401e856b08d2264403281e9004a147c247801d000206d40a1813b100604e4a5b89b7048e0164043838902a60dd202cc4690cfa26fc40c81d923a501360da8090807b009428f848f003a00040708139296e0a6428f848f0002009400e80e1027252dc2e184a5088611a44c8806508d206d40a18adb02f2106c07f40258ad6037421a856b08d200944c880650a3e123c07180010ade00f420b81b5009a0dfc4188a69136e1604090891f07b2024420d8179010e1c3c365404d804a06d4234899100ca0134a5b80910a1d013601281b50ad626dc0488296807b11a401289910ad600040da806508d205ac01e8087006500f60f48163137e261c923402586ce15ac28f8001002a12a43fb80250876058c0da816b130e48dc922905d0ac648ea012c4350ad6021c3fb83670a3e) (q (ReplayFast.packedGroup 6 0x109c01082ef0e561c9401b834d00521eec043803b00ee1414006856500160c3c40193c7008e0f841ce83a1177a19dc6cf40298cde06c400a80ed075a011a010c48f093611a433781b1004212a402085b1002a1ad4a2885650406195c1d680950e1200b440c861f23ae452401491d48083034c0d887bb00a2021c84580412111008606981b100421eec03b805109b900862d880ed00410106276902c806f06c41d58979008d002e241848f001600dc2f588a50dda00ec020903120ee42cc06882948083113c232846303e100ee81990af09ee42e201bc0912151002e797800a806714ec2fd80008043030c23481b1075a1fc40a19211037204f434888192b41003e04387ba801306c403c8009001e0bd443287390de201e400782d905ea00cc0d880090e7657bc01d84850922061c010860301a61f0c0008231018228e431484ed221900ce01081b1001201e400782f50e760b6401986030bee09241d940338362002403c800f096d00860d8800900f2003c17a87390cba12da007c0090ad6003c0d8806308d201e40c485b10f76043c04380210e7600cc0358075211a54ac20f83070f4209e484a836b131100ce0048021010a16c40d8873b035e1ce40318079001e1eec087856b074211a40c48d6f08fa124445680db0146204c1fe83ab083e0c1c13c8349007603040198231096a44443d091188043003c03c85b100120e840d8806308d201cc6b7847d09220084398827304de0994359803729aa2304b218fdb0d1a256c0244037806e0eac0479411068e012201bc189083e201c3b7895b076e03ea010c00900e6124401081b100c611a46b7847d00f2003c2d8856b0742062479387210b520c8c02083e90f420eac1d68eff083e0ff420383b70066051c03080370015008603c81b101b60084380407380f2003c2d887bb010e00242b581b100c611a40c4806b083e01d418380730e02521c3b0812a80e7018c0c48079001e15ac00485b10f76021c035841f036211a403a8307080e0ff421383a100e6127403f80830f421e9c04b8f3124222874b014097883e0da41d2865121920d2caf34083a13a42c41b483a520ae154c862407f80c6062403c800f0ad600242d887bb010e01ac20f81b108d201d4183840702562774132873100fe066401081ae80ff01e400787bb001206c42ed954b0ad6018c3d38a2b006606ac03f407380f2018c234800f001216c43dd808700ea15ac035887d00e501d61d083ad0d9a53fa039c12b083e06240d8830713ba101c13285db067e1cc2035c3a107561e4c84e87a12149002633786710936123c3da800900d601cc069406b8cde003c1d0807903620b6417a80c300d6021c3dd813d01da0eb4409406b818601e417a82d9036201d4035832280e7003c1d0807900c606240d885b10f760c8c03b810f010e0c6484583ab075a1cac20f8307290e01ca004c49b0906123c00781b100c611a403c800101a6572404187bb021e021c04682f50012203425d408da11642242759090810701e40d885b10d6a3e5a03fc3ab083e1a3a007c00f00f201fc2d887ba80ff01e416c800f00f211a459a8ac916ae1024374883e801f021c03c800f0b620bd4031810f036201d439d88650e721ad408880c3202a444437885f70cba441c87e820b007501d603c85b105ea19bc24d801501da0eb4842400f80c601e4087807f08d2003c043800101a6180cae480750936123c241800905ea1b7c848400981a6035c000873d010e12a40d882450d7259441018579013e043441488370106023404881450011024685684eb214d023658f87aa810706c437990b9215242dc00586dd0c420704205407580f206c403a407f80c601e40878087010601fc06d84690c8a0234820407f8106018c03c832300fe021c087901508d235bc23e90df011b022404681370fba367a046c7dd177902265fa81371c05020e0318079064601fc0d882f5010611a40468d6f08fa022404b80910d9a284c1fe834112d61b6c6de897881230c8c03c81b101220ff476c93b922a625e436d409780f20bd4359826f011e0d1c048c7f101ee4382047d4ed0d99022603184691ade11f403c82f503120eac1d6841f060e0ff44bb83491fb6284cb2180890d6609943da8dbc81130c8c0d880892212002c105849b00810236191807900fe06c404380832036022603b80d2810701e417a8087064606c406d801904e209b413182750112020c1d687f10632034a044c00f075607ec05096628107018c06d81b1060e36f47228e4d096611a471e8645079101fe055896313ad01e60da806380c606da03bc1a9047901d67f784b680c715ac06280d308d2018c0f4807504aa01dc1d0807900fe33fcb2a8787072e35b42668d3e80ff07a41d080790346213441b81530a524fb4043839702f604dc33a84cd174901e65bf8c65291a048c2668c1c80ef0314234806303d201d403b84cd02d603cc0d8805d0b8e01e4040801f004d01e63c9846901e6171c8af849b18be19d409b853480ef03cc0a186cd010e095400f83d722a2462c58f82d3180d01d60798075070a01dc26681430d9a26fc40c82c522a101de0f480f30f2605ac3938987017e08548af407583d203cc0bc84cd00ed018e2bf80c501e606c41fd86f500c624cc21d8075086e105c03bc79302d61c9c4c3852322be0e8415140758b66) (ReplayFast.packedGroup 6 0x11ac3a78f7f0b22003c2e180d90939003e00280c5091e0c7a006c005018a13340da846901a60034007801101aa0e1c0134011800a0314266800d0022003c234800b2c721b340da808703760b6c8c5808b2125004600280c5099a11a400596390d9a06d4069830507ae00740008531022a07a2007c005018a13340068469001658e43668143036a034c007830507ae0b7c00e80010a6200440f4886d00a632ca008c0a905b6437c6149146801f00140da80c50362474c8f58103021645440459048801b11a4002800b2c721b340d895d9028606e440c89bf13522b92005c005036a0054006813d000a11a406280110372006426681431032003c36689bf21ca02bc005400f88d2002400280c50032133420c87b10ae216cc03283fb0d5e1a1c3ba8689001d00660088015001a002400280d300321d340028009018a06c41d4860f01d900660dc813d0d32006c2e893f3109620b4751800a802300540048011000900560048005083203140618019047226c40da811b050647eca1582bc801b00140da8009000a0034008c9b1023609f41d4400d802200345638322801b003423480050b6206d42e08577141215ac14d4011800a06d40088009000a03140d88469004200d400a946d09361cea00ac009000a004406281b10c1e016c20c87b10ae216cc1fd8014804300440048005018a06c4307800d00b611a420c80d312660e84a2181050862115c4cc80210ae216cc351856b01da073c0de966f0d020ea2010c1b11266016c366946d07620ca439b850505663a041ef4011800a031406981b100ca00441d8850506790046010800500ca003406280d3001206c404580e90a0a443c89c90d30f4e126c0084021836a0012006c005036a0014062805b001210640d8800d0f6215c42d9806507f6183c00ac1cf001f1d1c3a28569025100360698005018a03a4282849f00b6002420c800d010e003c5bf80d505162364367809f158e09f42c2400f810e002400280d30a0a127c2348419018a06c409b882718ca0cac6018035047226c472284ad2089003623480870c35002e0d386e2800b11a40068009000a0eac20e83ad070a002c0db8189002a15ac213800f010e00a42ef804f00423232014c96f12e500866d08bb5010e553c76e80c910820c04aa6400f8f7600360048005075610741d681b10f62228c07685cf28a2214c1ff86a30c1e168406f84a710c60a7c243856b0ae21ec40938651036d001600481b7031216242108469001a00144bc8307001e1ec42b8856b01da51441ff86030252217c009400f801206dc2108469001606240068015000a0e843dd839d010e36cc5de8c931b3e226caa7928b026e03244208651106e05240bd4005800a003c0028081001a06dc2c48469001210840c4800b03621ec42b8856b01da173ca2886a30c061b943078021014a552c253858f06de166a010c1b129f20a9402340058012002c0db81890842003400a81b1000a0084016860f01da1eea010c7bb28a2030c09e901706261f8c08840058012002c0db81890842003400a80d303621bcc014802d213a426c019872121420084278863f205e03ac152954b1ebe208c80b90970ad60db40d593b1000a01aa019c02d0012002c00680d303621cc42e782ad054e01dc90880332a9500b6004800b036e0624210800d002a034c0d88187005a1cc42e782ad1e4e19449b58043008a28442d48076805b06dc004800b03121084006801501a606c4af78721005a28442ec84eb090a49bc98b820b257900b600481b1054a076c0234029836e0144004800b03121084006801503621ce439d90852bde061c17582b90a0d00560d882ef0c3a183c4328820801b11a400587f1002a16c43dd80870019005600a87f1036e11a400580d3001206c4014881900a20c64043800d0a0242142b892910d6a552c153873080531fc423481430016476c00a9043010e088c3dd91b50ae24a4200ac01508d2050c3f8800b03621bcc3dd88190b6247648ed81870922438457e91d4802b02040db846902861fc400580d3001206c4028800d0ae216c49488187092200a400a91cb23b2476c8da90e101fa082c8a482a5238900560d880150d6a1402014c505158e447a00ac5a90a55003636683ef02861a5c3d191db23c20f8c16f87a70c0a0c82005c483036e002c3388009001a1c9415c871d04a6005400484210b1206240d8849b091e00a42b884b127ee0d7c0168240805300240d887bb00a2019c070823703be159200ac6710012003438e800b05660ae439284690842062433787b5075a12b440d886301da0cd42eb87bb010e126c24784af2a7e2b440278da0801b06c40148737001606ac2b5842708d219bc069849b006e16c400a80ed0d6a050c06183ad123e164c2ad8105001a119408c8204806f034c0d887bb00a2021c046400d8afe126c0d880290e6e002c0d58009084216240c486710cde034c00682bf00420f141ed800f0d6a16fc12093f68053002c0d5858908d20624338866f001206c4152872b005215c401180ed09624e7c2478609075a4fdc38695bb005b01ec10140298012108400581ab054a003414f81b1031219c433787b501a61eec043849b004203bc4314021a136426427590a0801b0e142a587f08017002421081890ce219bc3da80d3051206c43798651029211a42b5849b091e)))) (q (q (ReplayFast.packedGroup 6 0x344038818323d214a495385ab09e6509200ec00b0a9e034c0ab801d00c600ac02b80c7007605f403888a300c10076005854f0f26004c006805108d200748f680b78fce0cb200ec00b0f0e034a009c51b002602dc06b4013803a004c04bc4690285004e005854f10a61da419d8012803b107c28d81890f6206ac08f84690286525423e8307003a025a05bc00d00a204b4005854f0f26034c0ab80b7247615ec4518a16816f002c06981570a9e02da06bc00b01a6055c2a7879300c600ac02b80c7007601c44518a17074e48c205bc6750d360f9c05b838b1141012e343804a8017002c16640bb836a032a005c00b015315ac213407d801a018c026806107ce01fc204804b0eda1a1c01480b0808b00a4343800d015201f402580bb07ce231c188884703290036006804481ab1f9c02640b59b2e018c6c5819b1925025604a8bbc815720ac055407d8fce362a006c7e70cfd002e0da800b000e15acacf800d00f9002e005856b00f9002e0da800b2b3e15ac006cde317ce315c65b84150019002e28d81b50b66002c01082a301e602d4027919e81531f9c05440958fce015a025c095251202ea00cc0190095004631c804a801b00440254005800a0032005c04b000a002a069c0050be90156002805481a3001426a403f800a00fa015c0050055033e00285e30095033600283be819700141ba4047800a011a064c8270095031e00283c6818b00141ca40c382ce012a060cac7009502fe00286ac81771a5402540b9800a0cda05bc405009502d6002818a8163012c00287ac815f23ac02540adaafe012a055c25f009502a64eb804a814b484402540a39116012a050c8d90095027e00290c6813b2054025409ba982012a04cc1dd0095025e499804a812b225c0254091800a2ec2047c6a10095023600295168117001407240898ad24fda043c0a90095021606a804a810700149c44081800a4e1a03fc0ab009501f60028e0a80f700143644079810e012a03bc101009501d6083804a80e700146ce4071800a37fa035c0051be501a60028cb480cf001462a4063800a36ba030c005139d017e0028bba80bb00145cb405b800a2fca02cc00516f9015e0028bf080a70b9c02540518a16012a027c00501e9013600284a0802b00146308dff002a2fc2025c00515ea001433e81b500a2014c3ef804b15c201342b5843a809b1054027813d0b5e58ec021804c80a7001433e87df159101460028892809f001457a804f169e001433e804f0da2012cacf806503722b24234800116ae4e243b4813716324a1c0a18a02809f0014578404d9632228c5ab404b800a19f43ec87df16d901263d881d4808f15c403e401b883a006a022c0d31401010e02983ea804715c40114041800a2c5a01dc3e70b4900e60698dd8806f034c655403581a633d2019c0d317a900c60698dee805b034c6f640298ae217c2010d59f0b6d0076002937880371d0c34040198a161b448f440158a420faa008c2e112e9003e00287ca801b245c2a2843d139d002e343800b09422fc46608ea31086230c34a8dec80171aa43648687018615ac234800b0a22003c4408cb7196216bc0988529032a112442088dd0019003e34386c90ad611a400586a90186003c5f3801117c2169c29485110d521a1c25f88bd118e230c4388bd70b920ed412d83bd1129004624f8bd6801f0b8428884690ad616bc1f88ea30c56550c0cd85dd1cae0e6441e8843108200c41dc823500ae212446188dd097a12fc22486250afa0034a868df5114a3984073400d826e15143a888530286146c4c0400b8d5232845e58dc71b820b841f880170b561d4427e885300ca0ee4697876d1b15002600485cb0fbe001405b4009801205ac3c9843524620e84007800d0a3e002c91d400f886a48c41d0842d018a0bb40f5818b2489002e0b580090f2610d491883a1018a002c70583d51af9003606186a921dd002e38787030e2a051c92280d9248100263c9816b001248ec910800b02160e6a005c79302d60024910923b000a19f438c87070e264904922893d028d00260b58793244206c424a924100121c5c33e400982d61e4c043849720b9001e22e80058362002400280c50832002c0da800d07f2021430c8239136259441dd80b9057a2b143f6846b0ad6044c19c832500961e4c003400d8ad60014062800d001210640059639036a06c40f485190f26003c040808b030e0b2c0cb878500e2239c1e68003070a0ea418a80110372058c4c38af307e248842a1849b092200e2008c00500160314004800f08d2003420c8c5f036a0b2c0d88187079a0e1404085192c7207a4069805900ba05fc419883510922384416957f00be108c044400f800a03140068009036a11a40d8800f028600941fb8dad241200642088932801f003400783a9000a0314004841908621e4c0d8800b025e15a4307877b08d61ed47a780111d361d1400c8015091e17e439740198f2600140628519001658e40f481b502c6261c910905d0436483200ac00d000a031428c800b2c7207a40da81b1002a5884a15805d0b8d00560048005018a06c4307800d0f261464005963903d206d44998f5329f61114159805d009a1f3c0d886f300d10046185800b000a06c4226874f0b22092a007c00d00121e4c00280c50832002cb1c8469036236b41e683c307ee104caec86cd0c1e) (q (ReplayFast.packedGroup 5 0x512c007801100c9005627d822f00110046023800929e610fa007c0010006163405c807b21da407c0bb9122800700040078005002215ac234800500061e4c3a18013002a59ec2464015800a000c0098793001e01b4a3a829303cd004ea7e80128007003c2b58539000211a4002800f0ad6002420b80b3236e1b34a7e85710f6216cc1fd81430d0e18bc0b8830f06fa0e0c21a93e1014e01bc04681ff0d120de400d87810112027c2628003008207242378aec80271b348db83fb0d15004603280ca80130024000800b0efa1502007c1b50009001e1d0800a800b002c00a80050fbe017a002c00b0fbe11a4002800700aa004c0054007800a00fc2348835105a4a2c02a400588d2001400a8073000e20d441680112b3e0132003c00b002a11a40098072800b002c234801500e6033c2d58137032a210446e80050a5202a2000c07900160e840078001000e032402684690ad6021400f806b03d21814acf83f100d100563f1800a8003002c0078001009a001c066945f010a174403c80a300ba1f5c050805b00420302000c00b28be003c1d0800701321f5c426805b106e019403c80010ece1da405f8180800f001c00587df0065001e234800b000e005c00a80870fbe00da00ac0150329005e00587df007100560058841106e004e09b809a801b00bc4f540078f82002c00387df00161f5c0184007801a001c007803d004200d42e980a2801f1f7c005400d80161f5c00587df2b3e00c2005c00b001a004c3db81b5001e31245eb84410086212c6ed882d114634d409a809d018636e4acf8cac801f003400985b30d0e06d40078b7f002a567c0108c3f182616bc03f80ae802b003400981b5001e2dfc03287510016300c1f88469002e009a009c01301760032009c00f0dde00b2007c00b015a213c0428469033a005402880aa801b003c0db80130032025401187e7001a0fc4649959f0089003604a801d0019008e4518019001a1f9c69183ed003b007428f80b4803b567c014804b1b15006603180570812006403888a30a3e01f200cc06300ae0f9c00580170ea216fc4298401018a02c441f401380260034005802b0032018c02b87cf030611a401d80d100e247a495385ab010620f41ac800101a90066234800d00a200ac00e801300161f9c6cf832d177a00642d580810106013c011809101b247941aa8553054201244008d228057004c234803b005647b405b80d080770034005800700a2567c031805700e202c41f28409002e20fc3a88853018900ae005854f011600ec005800d0b92018c02b8071005614a4953936d0aa900ee3f38019801a0cb400c402b801600342e4806300ae) (ReplayFast.packedGroup 3 0x1400684350002009c00b800f0006410c28d91d900ea01dc870942b2291004e000800b004e003c00b856b000a2dc45bc875d23c2004c3be91e2802f00041c3400d8002001c0658005001e0d140f3863707460d0418383f7000616cc3b4826f001a005c29980151522024c05e401780061a9c00ac51b0149003620b85f3001a490a007c00f012d0046000800b0fbe019a007c56b001e00141d181b50011003e2b58005036a11a43b5944b001e0054012400f8ad6003c28f800507ee06d4234876b2896000c004848d087e1334117967d06e20a94047400f800a06d42b584690ed6512c00a856b08d2191400281b50ed6))) (q (ReplayFast.packedGroup 2 0x4524224824710ad006e00c8435000900660008027000a105c00d8017003a0e1400c401d8002002c0138017001e001430b80070d9a23ec8f0401b899a0012006c005001a1334000800d000e009c00b8019803216ac03c800f00064104a09851b00c21c6c82240198002003c001805900f2014c820400d800e) (q (ReplayFast.packedGroup 1 0x3400c80010746079c634800707420052003c26d2c410006000800d004e00140078003000e005c00d8013208615ac28d91d9002201d403b90e10262) (ReplayFast.packedGroup 0 0x5036a00042b58008800311a400281b50016001420b800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38628 : (runProg 6 (evenMask 217) (s38628,get4 s38628 0) p38628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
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
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h63 h64 h72 h76 h78 h80 h84 h100 h103 h108 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z6680,(R u1 Z3 1)⟩,⟨(R Z986 u84 84),(R Z4391 u103 103),Z7310,(R Z986 u84 84)⟩,⟨(R u93 Z1535 93),Z5218,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z5848,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z141,Z3550,Z6815,Z141⟩,⟨Z1144,(R Z4664 u124 124),Z7525,Z1144⟩,⟨(R u100 Z1851 100),(R Z5440 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2720 113),Z6072,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z3763,Z6955,Z360⟩,⟨(R u29 Z1255 29),(R Z4819 u72 72),Z7674,(R u29 Z1255 29)⟩,⟨Z2032,Z5572,Z2032,Z2032⟩,⟨Z2847,Z6264,Z2847,Z2847⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4042 u72 72),Z7108,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1411,(R Z5090 u78 78),Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R Z5705 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3009,Z6476,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,Z6727,(R u65 Z28 65)⟩,⟨(R u20 Z1004 20),Z4490,Z7341,(R u20 Z1004 20)⟩,⟨(R u93 Z1593 93),Z5247,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z5960,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z249,Z3618,Z6835,Z249⟩,⟨Z1178,Z4704,Z7552,Z1178⟩,⟨(R u45 Z1886 45),(R Z5478 u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2760,Z6124,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z440 65),Z3825,Z6986,(R u65 Z440 65)⟩,⟨Z1331,(R Z4843 u72 72),Z7707,Z1331⟩,⟨(R u100 Z2068 100),Z5604,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2870,Z6360,Z2870,Z2870⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4178 u78 78) u124 124),Z7149,(R Z745 u16 16)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R Z5122 u78 78),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u45 Z2331 45),Z5736,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3057 64),Z6516,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z6752,(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4539,Z7386,(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5283,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z5996,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3674,Z6870,(R Z296 u72 72)⟩,⟨Z1197,(R (R Z4761 u72 72) u78 78),Z7582,Z1197⟩,⟨Z1949,(R Z5503 u124 124),Z1949,Z1949⟩,⟨Z2780,Z6164,Z2780,Z2780⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3877,Z7029,(R (R Z507 u76 76) u78 78)⟩,⟨Z1354,(R Z4872 u72 72),Z7803,Z1354⟩,⟨(R Z2157 u44 44),Z5636,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2916 u61 61),Z6396,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4242 u124 124),Z7212,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),(R (R Z5157 u78 78) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z5799 u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3201,Z6560,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3510,Z6794,(R u1 Z100 1)⟩,⟨Z1122,(R Z4611 u124 124),Z7504,Z1122⟩,⟨Z1765,(R Z5307 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6034,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z322,Z3716,Z6906,Z322⟩,⟨Z1217,(R (R Z4781 u72 72) u124 124),Z7635,Z1217⟩,⟨Z1974,(R Z5539 u124 124),Z1974,Z1974⟩,⟨Z2810,Z6214,Z2810,Z2810⟩⟩,⟨⟨Z555,(R Z4002 u72 72),Z7082,Z555⟩,⟨Z1390,(R Z4892 u72 72),Z1390,Z1390⟩,⟨(R u108 Z2224 108),Z5676,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2967,Z6436,Z2967,Z2967⟩⟩,⟨⟨(R Z931 u84 84),Z4344,Z7245,(R Z931 u84 84)⟩,⟨Z1500,(R (R Z5175 u78 78) u124 124),Z1500,Z1500⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5824 u103 103),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6612,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3326,Z6696,(R u1 Z8 1)⟩,⟨(R u20 Z992 20),(R Z4410 u124 124),Z7315,(R u20 Z992 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5226,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2515 113),Z5855,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3572,Z6820,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1148,(R Z4684 u124 124),Z7529,Z1148⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5455,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2737,Z6084,Z2737,Z2737⟩⟩,⟨⟨Z369,Z3769,Z6963,Z369⟩,⟨(R u93 Z1286 93),(R (R Z4823 u72 72) u124 124),Z7679,(R u93 Z1286 93)⟩,⟨Z2039,Z5577,Z2039,Z2039⟩,⟨(R u64 Z2851 64),Z6276,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4132 u78 78),Z7114,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1417,(R Z5096 u78 78),Z1417,Z1417⟩,⟨(R u109 Z2317 109),Z5721,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,Z6484,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3394,Z6734,(R u65 Z32 65)⟩,⟨(R u20 Z1008 20),(R Z4502 u124 124),Z7347,(R u20 Z1008 20)⟩,⟨Z1637,Z5253,Z1637,Z1637⟩,⟨(R u113 Z2550 113),Z5968,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,Z3635,Z6840,Z261⟩,⟨Z1182,Z4714,Z7559,Z1182⟩,⟨Z1924,(R Z5483 u103 103),Z1924,Z1924⟩,⟨Z2768,Z6132,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),Z3847,Z6990,(R u65 Z452 65)⟩,⟨Z1337,(R Z4847 u72 72),Z7719,Z1337⟩,⟨(R u45 Z2084 45),Z5618,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2878,Z6366,Z2878,Z2878⟩⟩,⟨⟨Z750,(R Z4184 u78 78),Z7165,Z750⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5129 u78 78),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2335 45),Z5743,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3065 64),Z6526,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z6761,(R u65 Z67 65)⟩,⟨Z1099,(R Z4544 u124 124),Z7489,Z1099⟩,⟨Z1712,(R (R Z5289 u103 103) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6008,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3680,Z6881,Z300⟩,⟨Z1201,(R (R (R Z4765 u72 72) u78 78) u124 124),Z7591,Z1201⟩,⟨Z1957,(R Z5513 u103 103),Z1957,Z1957⟩,⟨Z2784,Z6184,Z2784,Z2784⟩⟩,⟨⟨Z512,Z3881,Z7042,Z512⟩,⟨Z1358,(R (R Z4877 u72 72) u103 103),Z7810,Z1358⟩,⟨(R u108 Z2177 108),Z5643,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2933 113),Z6408,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4313,Z7225,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),(R Z5161 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2393 45),Z5805,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3207 u128 128),Z6572,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z6800,(R u1 Z104 1)⟩,⟨Z1128,(R Z4625 u103 103),Z7509,Z1128⟩,⟨(R Z1787 u36 36),Z5420,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u20 Z2643 20),Z6048,(R u20 Z2643 20),(R u20 Z2643 20)⟩⟩,⟨⟨Z340,Z3724,Z6921,Z340⟩,⟨Z1221,(R Z4802 u72 72),Z7640,Z1221⟩,⟨Z1981,Z5554,Z1981,Z1981⟩,⟨(R Z2835 u127 127),Z6228,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4014 u72 72),Z7086,(R Z560 u76 76)⟩,⟨Z1394,(R (R Z4898 u72 72) u124 124),Z1394,Z1394⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5685 u103 103),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z2979,Z6444,Z2979,Z2979⟩⟩,⟨⟨Z936,Z4354,Z7268,Z936⟩,⟨(R u29 Z1504 29),(R Z5181 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),(R (R Z5829 u103 103) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6620,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z6717,(R u65 Z20 65)⟩,⟨(R u20 Z996 20),Z4426,Z7321,(R u20 Z996 20)⟩,⟨(R u29 Z1567 29),Z5231,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R Z5863 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z6825,(R u65 Z221 65)⟩,⟨Z1160,Z4696,Z7535,Z1160⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5460,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2748,Z6096,Z2748,Z2748⟩⟩,⟨⟨(R Z377 u16 16),Z3799,Z6976,(R Z377 u16 16)⟩,⟨(R u93 Z1299 93),(R Z4831 u72 72),Z7692,(R u93 Z1299 93)⟩,⟨Z2046,Z5582,Z2046,Z2046⟩,⟨(R u64 Z2855 64),Z6284,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z689,(R Z4148 u78 78),Z7119,Z689⟩,⟨(R u12 Z1423 12),(R Z5106 u78 78),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2322 109),(R Z5726 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6496,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,Z6739,(R u1 Z38 1)⟩,⟨Z1042,Z4520,Z7351,Z1042⟩,⟨(R u80 Z1644 80),(R Z5260 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2554 113),Z5980,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z268,Z3642,Z6850,Z268⟩,⟨Z1187,(R (R Z4751 u72 72) u78 78),Z7570,Z1187⟩,⟨Z1931,(R Z5491 u124 124),Z1931,Z1931⟩,⟨Z2772,Z6140,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z463 12),Z3856,Z7001,(R u12 Z463 12)⟩,⟨Z1344,(R Z4853 u72 72),Z7735,Z1344⟩,⟨(R u109 Z2121 109),(R Z5627 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2887 u128 128),Z6372,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4198,Z7183,(R u80 Z759 80)⟩,⟨(R u29 Z1469 29),(R Z5139 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),Z5748,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6538,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z6768,(R u65 Z71 65)⟩,⟨Z1111,(R Z4589 u103 103),Z7493,Z1111⟩,⟨(R Z1734 u36 36),(R Z5295 u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2602 113),Z6016,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z307,Z3689,Z6890,Z307⟩,⟨(R u20 Z1206 20),(R Z4772 u72 72),Z7608,(R u20 Z1206 20)⟩,⟨Z1966,Z5526,Z1966,Z1966⟩,⟨(R u63 Z2795 63),Z6192,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z3978 u72 72) u78 78),Z7050,(R u12 Z518 12)⟩,⟨Z1374,(R (R Z4881 u72 72) u103 103),Z7838,Z1374⟩,⟨Z2206,Z5648,Z2206,Z2206⟩,⟨Z2946,Z6416,Z2946,Z2946⟩⟩,⟨⟨Z883,Z4320,Z7234,Z883⟩,⟨(R u93 Z1492 93),(R (R Z5166 u78 78) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2397 45),(R Z5811 u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u63 Z3228 63),Z6584,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3534,Z6804,(R u65 Z118 65)⟩,⟨Z1135,(R Z4633 u103 103),Z7514,Z1135⟩,⟨(R u100 Z1799 100),Z5426,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2666 100),Z6056,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3738,Z6946,(R (R Z349 u72 72) u103 103)⟩,⟨Z1236,(R Z4807 u72 72),Z7648,Z1236⟩,⟨Z1987,(R Z5560 u103 103),Z1987,Z1987⟩,⟨(R (R Z2839 u103 103) u127 127),Z6244,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z564,(R Z4029 u72 72),Z7091,Z564⟩,⟨Z1401,(R Z5060 u78 78),Z1401,Z1401⟩,⟨(R u45 Z2297 45),Z5694,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2994 u124 124),Z6456,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z962,(R Z4360 u124 124),Z7280,Z962⟩,⟨(R u29 Z1508 29),(R (R Z5187 u78 78) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2499 49),(R (R Z5835 u103 103) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3278 64),Z6656,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,Z6721,(R u65 Z24 65)⟩,⟨(R u20 Z1000 20),Z4451,Z7330,(R u20 Z1000 20)⟩,⟨(R u93 Z1581 93),Z5242,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z5922,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,Z6830,(R u65 Z233 65)⟩,⟨Z1172,(R Z4700 u124 124),Z7541,Z1172⟩,⟨(R u100 Z1863 100),Z5474,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2754,Z6116,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),Z3818,Z6980,(R u1 Z408 1)⟩,⟨Z1327,(R (R Z4835 u72 72) u124 124),Z7700,Z1327⟩,⟨(R Z2053 u36 36),(R Z5595 u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2859,Z6352,Z2859,Z2859⟩⟩,⟨⟨(R Z695 u16 16),(R Z4167 u78 78),Z7126,(R Z695 u16 16)⟩,⟨(R u20 Z1428 20),(R Z5116 u78 78),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2326 109),(R Z5730 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3051 u127 127),Z6504,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,Z6745,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4527,Z7371,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5278,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z5988,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z3649,Z6859,Z283⟩,⟨Z1193,(R (R Z4756 u72 72) u78 78),Z7575,Z1193⟩,⟨Z1941,Z5497,Z1941,Z1941⟩,⟨Z2776,Z6152,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z474 12),Z3868,Z7013,(R u12 Z474 12)⟩,⟨Z1348,(R (R Z4868 u72 72) u103 103),Z7757,Z1348⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨(R Z2891 u128 128),Z6384,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4223 u103 103),Z7206,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1474 29),(R Z5143 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R (R Z5793 u103 103) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3169 64),Z6550,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,Z6774,(R u1 Z90 1)⟩,⟨Z1118,Z4603,Z7499,Z1118⟩,⟨(R u100 Z1750 100),Z5301,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2612 113),Z6024,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z3707,Z6899,Z314⟩,⟨(R u20 Z1212 20),(R Z4777 u72 72),Z7620,(R u20 Z1212 20)⟩,⟨Z1970,(R Z5534 u103 103),Z1970,Z1970⟩,⟨Z2803,Z6202,Z2803,Z2803⟩⟩,⟨⟨Z531,(R Z3992 u72 72),Z7057,Z531⟩,⟨Z1384,(R Z4887 u72 72),Z1384,Z1384⟩,⟨(R Z2212 u44 44),Z5659,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2958,Z6428,Z2958,Z2958⟩⟩,⟨⟨Z926,Z4334,Z7240,Z926⟩,⟨(R u93 Z1496 93),(R (R Z5170 u78 78) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R Z5819 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6596,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,Z6810,(R u65 Z128 65)⟩,⟨Z1139,Z4654,Z7519,Z1139⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5436,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2708 113),Z6064,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3758,Z6950,Z354⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4811 u72 72),Z7662,(R (R Z1250 u72 72) u84 84)⟩,⟨Z1998,(R Z5564 u103 103),Z1998,Z1998⟩,⟨Z2843,Z6254,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z579 12),(R Z4034 u72 72),Z7099,(R u12 Z579 12)⟩,⟨Z1407,(R Z5067 u78 78),Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R Z5699 u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z6464,Z2999,Z2999⟩⟩,⟨⟨Z982,Z4374,Z7290,Z982⟩,⟨(R u93 Z1528 93),Z5213,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z5843,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3282 64),Z6668,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z6682,(R u1 Z4 1)⟩,⟨Z988,(R Z4392 u103 103),Z7311,Z988⟩,⟨Z1553,(R Z5219 u124 124),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z5850 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),Z3563,Z6816,(R u20 (R u12 Z149 12) 20)⟩,⟨Z1145,Z4666,Z7526,Z1145⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5445,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2726 113),Z6078,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z363,Z3764,Z6956,Z363⟩,⟨(R u29 Z1266 29),(R Z4820 u72 72),Z7675,(R u29 Z1266 29)⟩,⟨Z2033,Z5573,Z2033,Z2033⟩,⟨(R u64 Z2848 64),Z6270,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4044 u72 72),Z7109,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,(R Z5091 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z5717 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 Z3011 63),Z6478,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,Z6729,(R u65 Z29 65)⟩,⟨(R u20 Z1005 20),Z4494,Z7343,(R u20 Z1005 20)⟩,⟨Z1606,Z5249,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z5962,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z251,Z3620,Z6836,Z251⟩,⟨Z1179,(R Z4710 u124 124),Z7553,Z1179⟩,⟨(R u109 Z1905 109),Z5479,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,Z6126,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z3830,Z6987,(R u65 Z441 65)⟩,⟨Z1333,(R Z4844 u72 72),Z7708,Z1333⟩,⟨Z2070,(R Z5605 u124 124),Z2070,Z2070⟩,⟨Z2872,Z6362,Z2872,Z2872⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4179 u78 78) u124 124),Z7150,(R Z746 u16 16)⟩,⟨Z1440,(R Z5123 u78 78),Z1440,Z1440⟩,⟨(R u45 Z2332 45),Z5739,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3059 64),Z6518,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,Z6753,(R u65 Z64 65)⟩,⟨Z1091,Z4540,Z7390,Z1091⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z5998,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3675,Z6871,(R (R Z297 u72 72) u78 78)⟩,⟨Z1198,(R (R Z4762 u72 72) u78 78),Z7583,Z1198⟩,⟨Z1950,(R Z5506 u124 124),Z1950,Z1950⟩,⟨Z2781,Z6172,Z2781,Z2781⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3878,Z7037,(R (R Z508 u76 76) u78 78)⟩,⟨Z1355,(R (R Z4873 u72 72) u124 124),Z7804,Z1355⟩,⟨(R Z2158 u44 44),Z5638,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2921 113),Z6402,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4243 u124 124),Z7215,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),(R Z5158 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2384 45),Z5800,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3202,Z6562,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,Z6795,(R u1 Z101 1)⟩,⟨Z1124,(R Z4612 u124 124),Z7506,Z1124⟩,⟨Z1782,Z5308,Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z6036,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z323,Z3718,Z6909,Z323⟩,⟨(R u20 Z1218 20),(R Z4782 u72 72),Z7637,(R u20 Z1218 20)⟩,⟨Z1975,Z5540,Z1975,Z1975⟩,⟨Z2817,Z6216,Z2817,Z2817⟩⟩,⟨⟨Z556,(R Z4006 u72 72),Z7083,Z556⟩,⟨Z1391,(R Z4894 u72 72),Z1391,Z1391⟩,⟨(R u108 Z2225 108),(R Z5681 u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2968,Z6438,Z2968,Z2968⟩⟩,⟨⟨(R Z932 u84 84),Z4348,Z7246,(R Z932 u84 84)⟩,⟨(R u29 Z1501 29),(R Z5176 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z5825 u103 103) u124 124),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6614,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,Z6704,(R u1 Z12 1)⟩,⟨(R u20 Z993 20),Z4414,Z7316,(R u20 Z993 20)⟩,⟨(R u29 Z1564 29),(R Z5227 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z5857 u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3574,Z6821,Z194⟩,⟨Z1154,Z4686,Z7531,Z1154⟩,⟨(R u100 Z1856 100),(R Z5456 u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2742,Z6086,Z2742,Z2742⟩⟩,⟨⟨Z372,Z3773,Z6971,Z372⟩,⟨(R u93 Z1287 93),(R Z4824 u72 72),Z7680,(R u93 Z1287 93)⟩,⟨Z2040,(R Z5578 u124 124),Z2040,Z2040⟩,⟨Z2852,Z6278,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4140 u78 78),Z7115,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1419 12),(R Z5097 u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2319 109),(R Z5722 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,Z6486,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,Z6735,(R u65 Z34 65)⟩,⟨(R u20 Z1009 20),Z4506,Z7348,(R u20 Z1009 20)⟩,⟨(R u80 Z1638 80),Z5254,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2551 113),Z5974,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,Z3637,Z6843,Z262⟩,⟨Z1183,(R Z4722 u124 124),Z7567,Z1183⟩,⟨Z1925,(R Z5484 u103 103),Z1925,Z1925⟩,⟨Z2769,Z6134,Z2769,Z2769⟩⟩,⟨⟨Z455,Z3848,Z6993,Z455⟩,⟨Z1341,(R Z4850 u72 72),Z7720,Z1341⟩,⟨(R u45 Z2089 45),Z5620,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2879,Z6368,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z755 80),Z4194,Z7174,(R u80 Z755 80)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5132 u78 78),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2336 45),(R Z5744 u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3067,Z6528,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z6762,(R u65 Z68 65)⟩,⟨Z1102,Z4546,Z7490,Z1102⟩,⟨Z1729,(R Z5290 u103 103),Z1729,Z1729⟩,⟨(R u49 Z2588 49),Z6010,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z302,Z3682,Z6885,Z302⟩,⟨(R u20 Z1202 20),(R (R Z4766 u72 72) u78 78),Z7595,(R u20 Z1202 20)⟩,⟨Z1960,Z5516,Z1960,Z1960⟩,⟨Z2785,Z6186,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z513 12),Z3882,Z7045,(R u12 Z513 12)⟩,⟨Z1359,(R (R Z4878 u72 72) u103 103),Z7813,Z1359⟩,⟨(R u108 Z2178 108),(R Z5644 u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2934 113),Z6410,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4314,Z7227,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z5162 u78 78) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5807,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R Z3208 u128 128),Z6578,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,Z6801,(R u65 Z115 65)⟩,⟨Z1132,(R Z4627 u103 103),Z7510,Z1132⟩,⟨(R Z1788 u36 36),Z5422,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u20 Z2646 20),Z6050,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z343,Z3733,Z6926,Z343⟩,⟨Z1225,(R Z4804 u72 72),Z7641,Z1225⟩,⟨Z1983,Z5555,Z1983,Z1983⟩,⟨(R Z2836 u103 103),Z6238,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4016 u72 72),Z7087,(R Z561 u76 76)⟩,⟨Z1395,(R Z4899 u72 72),Z1395,Z1395⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5688,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z2990,Z6450,Z2990,Z2990⟩⟩,⟨⟨(R u20 Z941 20),Z4356,Z7269,(R u20 Z941 20)⟩,⟨(R u29 Z1505 29),(R Z5183 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R Z5830 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3275 64),Z6622,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,Z6718,(R u65 Z21 65)⟩,⟨(R u20 Z997 20),Z4436,Z7323,(R u20 Z997 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5232 u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2521 113),Z5864,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,Z6826,(R u65 Z226 65)⟩,⟨Z1165,(R Z4697 u124 124),Z7536,Z1165⟩,⟨(R u100 Z1860 100),(R Z5461 u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2749,Z6102,Z2749,Z2749⟩⟩,⟨⟨(R Z378 u16 16),Z3811,Z6977,(R Z378 u16 16)⟩,⟨Z1304,(R Z4832 u72 72),Z7695,Z1304⟩,⟨Z2050,(R Z5584 u124 124),Z2050,Z2050⟩,⟨Z2856,Z6286,Z2856,Z2856⟩⟩,⟨⟨(R Z692 u16 16),(R Z4154 u78 78),Z7120,(R Z692 u16 16)⟩,⟨(R u20 Z1424 20),(R (R Z5107 u78 78) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2323 109),(R Z5727 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6498,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,Z6740,(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R Z4522 u103 103),Z7356,(R u29 Z1044 29)⟩,⟨(R u80 Z1646 80),Z5261,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2555 113),Z5982,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z269,Z3644,Z6852,Z269⟩,⟨Z1190,(R (R Z4753 u72 72) u78 78),Z7572,Z1190⟩,⟨Z1936,Z5492,Z1936,Z1936⟩,⟨Z2773,Z6146,Z2773,Z2773⟩⟩,⟨⟨Z466,Z3860,Z7003,Z466⟩,⟨Z1345,(R Z4855 u72 72),Z7742,Z1345⟩,⟨(R u109 Z2122 109),(R Z5628 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2888 u128 128),Z6378,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z776,Z4202,Z7203,Z776⟩,⟨(R u29 Z1470 29),(R (R Z5140 u78 78) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R Z5750 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6540,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3467,Z6770,Z87⟩,⟨Z1114,(R Z4592 u103 103),Z7495,Z1114⟩,⟨(R Z1735 u36 36),Z5296,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2603 113),Z6018,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z308,Z3690,Z6893,Z308⟩,⟨(R u20 Z1207 20),(R Z4773 u72 72),Z7610,(R u20 Z1207 20)⟩,⟨Z1967,Z5527,Z1967,Z1967⟩,⟨(R u63 Z2796 63),Z6194,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z3980 u72 72) u78 78),Z7054,(R u12 Z519 12)⟩,⟨Z1380,(R Z4884 u72 72),Z7844,Z1380⟩,⟨Z2209,(R Z5650 u124 124),Z2209,Z2209⟩,⟨Z2947,Z6418,Z2947,Z2947⟩⟩,⟨⟨(R u20 Z894 20),Z4322,Z7235,(R u20 Z894 20)⟩,⟨(R u93 Z1493 93),(R (R Z5167 u78 78) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5812,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u63 Z3229 63),Z6586,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,Z6806,(R u65 Z125 65)⟩,⟨Z1136,(R (R Z4640 u103 103) u124 124),Z7516,Z1136⟩,⟨(R u100 Z1800 100),Z5427,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6058,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3739,Z6947,(R (R Z350 u72 72) u103 103)⟩,⟨Z1242,(R Z4808 u72 72),Z7654,Z1242⟩,⟨Z1989,(R Z5561 u103 103),Z1989,Z1989⟩,⟨Z2840,Z6246,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z567 12),(R Z4030 u72 72),Z7093,(R u12 Z567 12)⟩,⟨Z1403,(R Z5064 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2298 45),(R Z5695 u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2995 u124 124),Z6458,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z979,Z4362,Z7281,Z979⟩,⟨(R u29 Z1509 29),(R Z5188 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2503 49),Z5839,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u64 Z3279 64),Z6658,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z6723,(R u65 Z25 65)⟩,⟨(R u20 Z1001 20),Z4452,Z7332,(R u20 Z1001 20)⟩,⟨(R u93 Z1582 93),Z5243,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z5954,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,Z6831,(R u65 Z239 65)⟩,⟨Z1173,Z4701,Z7542,Z1173⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5475,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2755,Z6118,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z414 1),Z3821,Z6982,(R u1 Z414 1)⟩,⟨Z1328,(R Z4836 u72 72),Z7701,Z1328⟩,⟨(R Z2055 u36 36),(R Z5600 u103 103),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u64 Z2860 64),Z6354,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z696,(R Z4171 u78 78),Z7137,Z696⟩,⟨(R u12 Z1429 12),(R Z5118 u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2328 109),Z5733,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3053 64),Z6510,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,Z6746,(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4535,Z7375,(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5279,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,Z5990,Z2574,Z2574⟩⟩,⟨⟨Z292,Z3651,Z6860,Z292⟩,⟨Z1194,(R (R Z4757 u72 72) u78 78),Z7576,Z1194⟩,⟨Z1943,Z5499,Z1943,Z1943⟩,⟨Z2777,Z6154,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z475 12),Z3874,Z7014,(R u12 Z475 12)⟩,⟨Z1349,(R Z4869 u72 72),Z7761,Z1349⟩,⟨Z2145,Z5633,Z2145,Z2145⟩,⟨(R Z2892 u128 128),Z6386,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4227,Z7207,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1477 29),(R Z5144 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),(R Z5794 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3171 64),Z6552,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z6775,(R u1 Z91 1)⟩,⟨Z1119,Z4604,Z7501,Z1119⟩,⟨(R u100 Z1751 100),Z5303,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2613 113),Z6030,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z316,Z3708,Z6901,Z316⟩,⟨(R u20 Z1213 20),(R Z4778 u72 72),Z7625,(R u20 Z1213 20)⟩,⟨Z1971,Z5535,Z1971,Z1971⟩,⟨(R u63 Z2804 63),Z6204,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z538,(R Z3994 u72 72),Z7060,Z538⟩,⟨Z1385,(R Z4889 u72 72),Z1385,Z1385⟩,⟨(R u108 Z2219 108),(R Z5660 u124 124),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2959,Z6430,Z2959,Z2959⟩⟩,⟨⟨Z927,Z4336,Z7242,Z927⟩,⟨(R u93 Z1497 93),(R Z5172 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R (R Z5820 u103 103) u124 124),Z2435,Z2435⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6606,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,Z6812,(R u65 Z129 65)⟩,⟨Z1140,Z4656,Z7520,Z1140⟩,⟨(R u100 Z1847 100),Z5437,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2713 113),Z6066,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z3759,Z6951,Z356⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4815 u72 72),Z7663,(R (R Z1252 u72 72) u84 84)⟩,⟨Z2001,Z5567,Z2001,Z2001⟩,⟨Z2844,Z6256,Z2844,Z2844⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4036 u72 72),Z7101,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1408,(R Z5068 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z5700,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3003,Z6470,Z3003,Z3003⟩⟩,⟨⟨(R Z983 u84 84),Z4385,Z7307,(R Z983 u84 84)⟩,⟨(R u93 Z1530 93),(R Z5214 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),(R Z5844 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3283 64),Z6674,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z6684,(R u1 Z5 1)⟩,⟨(R u20 Z990 20),Z4396,Z7312,(R u20 Z990 20)⟩,⟨(R u29 Z1554 29),Z5220,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z5853,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z3564,Z6818,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1146,Z4668,Z7527,Z1146⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5449,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2731,Z6080,Z2731,Z2731⟩⟩,⟨⟨Z365,Z3765,Z6957,Z365⟩,⟨(R u29 Z1267 29),(R Z4821 u72 72),Z7676,(R u29 Z1267 29)⟩,⟨Z2034,(R Z5574 u124 124),Z2034,Z2034⟩,⟨(R u64 Z2849 64),Z6272,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4123 u78 78),Z7110,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,(R Z5093 u78 78),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z5719,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 Z3017 63),Z6480,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,Z6731,(R u65 Z30 65)⟩,⟨(R u20 Z1006 20),Z4496,Z7344,(R u20 Z1006 20)⟩,⟨(R u64 Z1624 64),(R Z5250 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2532 49),Z5964,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z255,Z3632,Z6837,Z255⟩,⟨Z1180,(R Z4711 u124 124),Z7554,Z1180⟩,⟨(R u109 Z1906 109),(R Z5481 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z6128,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),Z3840,Z6988,(R u65 Z446 65)⟩,⟨Z1335,(R Z4845 u72 72),Z7710,Z1335⟩,⟨(R u100 Z2073 100),Z5606,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2873,Z6364,Z2873,Z2873⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4180 u78 78) u124 124),Z7159,(R Z747 u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5124 u78 78) u124 124),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2333 45),(R Z5740 u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3061,Z6520,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,Z6756,(R u65 Z65 65)⟩,⟨Z1095,(R Z4542 u124 124),Z7393,Z1095⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6000,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3677,Z6872,(R Z298 u78 78)⟩,⟨Z1199,(R (R Z4763 u72 72) u78 78),Z7584,Z1199⟩,⟨Z1953,Z5510,Z1953,Z1953⟩,⟨Z2782,Z6178,Z2782,Z2782⟩⟩,⟨⟨(R Z509 u76 76),Z3879,Z7039,(R Z509 u76 76)⟩,⟨Z1356,(R Z4874 u72 72),Z7806,Z1356⟩,⟨(R Z2159 u44 44),(R Z5640 u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2927 113),Z6404,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4246,Z7216,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),(R Z5159 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5803,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R Z3205 u128 128),Z6564,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,Z6797,(R u1 Z102 1)⟩,⟨Z1125,Z4616,Z7507,Z1125⟩,⟨Z1783,(R Z5310 u124 124),Z1783,Z1783⟩,⟨Z2626,Z6038,Z2626,Z2626⟩⟩,⟨⟨Z325,Z3719,Z6914,Z325⟩,⟨(R u20 Z1219 20),(R Z4799 u72 72),Z7638,(R u20 Z1219 20)⟩,⟨Z1976,(R Z5551 u103 103),Z1976,Z1976⟩,⟨Z2820,Z6218,Z2820,Z2820⟩⟩,⟨⟨Z557,(R Z4007 u72 72),Z7084,Z557⟩,⟨Z1392,(R (R Z4895 u72 72) u124 124),Z1392,Z1392⟩,⟨Z2241,(R Z5682 u103 103),Z2241,Z2241⟩,⟨Z2970,Z6440,Z2970,Z2970⟩⟩,⟨⟨(R Z933 u84 84),Z4350,Z7257,(R Z933 u84 84)⟩,⟨(R u29 Z1502 29),(R Z5178 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),(R Z5826 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6616,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,Z6713,(R u1 Z18 1)⟩,⟨(R u20 Z994 20),Z4416,Z7318,(R u20 Z994 20)⟩,⟨(R u29 Z1565 29),Z5228,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z5858,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z6823,(R u1 Z195 1)⟩,⟨Z1155,Z4694,Z7533,Z1155⟩,⟨(R u100 Z1857 100),Z5457,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2743,Z6088,Z2743,Z2743⟩⟩,⟨⟨(R Z374 u16 16),Z3793,Z6973,(R Z374 u16 16)⟩,⟨(R u93 Z1292 93),(R Z4829 u72 72),Z7683,(R u93 Z1292 93)⟩,⟨Z2044,Z5579,Z2044,Z2044⟩,⟨Z2853,Z6280,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4146 u78 78),Z7116,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5099 u78 78) u124 124),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2320 109),Z5723,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3045,Z6488,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z35,Z3397,Z6736,Z35⟩,⟨(R u20 Z1010 20),Z4518,Z7349,(R u20 Z1010 20)⟩,⟨(R u80 Z1640 80),(R Z5255 u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2552 113),Z5976,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,Z3639,Z6844,Z263⟩,⟨Z1184,(R Z4723 u124 124),Z7568,Z1184⟩,⟨Z1928,(R (R Z5485 u103 103) u124 124),Z1928,Z1928⟩,⟨Z2770,Z6136,Z2770,Z2770⟩⟩,⟨⟨Z459,Z3850,Z6995,Z459⟩,⟨Z1342,(R (R Z4851 u72 72) u103 103),Z7725,Z1342⟩,⟨(R u109 Z2110 109),Z5621,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2882,Z6369,Z2882,Z2882⟩⟩,⟨⟨(R u80 Z757 80),Z4195,Z7176,(R u80 Z757 80)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5133 u78 78),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2337 45),Z5745,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3070 64),Z6534,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z6766,(R u65 Z69 65)⟩,⟨Z1107,Z4547,Z7491,Z1107⟩,⟨Z1730,Z5293,Z1730,Z1730⟩,⟨(R u49 Z2589 49),Z6012,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z303,Z3683,Z6887,Z303⟩,⟨Z1204,(R Z4769 u72 72),Z7599,Z1204⟩,⟨Z1962,(R Z5518 u124 124),Z1962,Z1962⟩,⟨Z2786,Z6188,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z515 12),Z3884,Z7047,(R u12 Z515 12)⟩,⟨Z1360,(R (R Z4879 u72 72) u103 103),Z7833,Z1360⟩,⟨Z2187,Z5645,Z2187,Z2187⟩,⟨(R u113 Z2939 113),Z6412,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4316,Z7230,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),(R Z5163 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z5808 u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,Z6580,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,Z6802,(R u65 Z116 65)⟩,⟨Z1133,(R Z4631 u103 103),Z7512,Z1133⟩,⟨(R Z1789 u36 36),(R Z5423 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2649 u36 36),Z6052,(R Z2649 u36 36),(R Z2649 u36 36)⟩⟩,⟨⟨(R Z347 u72 72),Z3735,Z6927,(R Z347 u72 72)⟩,⟨Z1229,(R (R Z4805 u72 72) u103 103),Z7646,Z1229⟩,⟨Z1984,Z5557,Z1984,Z1984⟩,⟨(R (R Z2837 u103 103) u127 127),Z6240,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4017 u72 72) u103 103),Z7089,(R Z562 u76 76)⟩,⟨Z1396,(R (R Z4901 u72 72) u124 124),Z1396,Z1396⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5690 u124 124),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z2991,Z6452,Z2991,Z2991⟩⟩,⟨⟨(R u20 Z945 20),(R Z4358 u124 124),Z7270,(R u20 Z945 20)⟩,⟨(R u29 Z1506 29),(R (R Z5184 u78 78) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2495 49),(R (R Z5832 u103 103) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3276 64),Z6624,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3361,Z6719,(R u65 Z22 65)⟩,⟨(R u20 Z998 20),Z4442,Z7326,(R u20 Z998 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5233,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2522,(R Z5866 u124 124),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3593,Z6827,(R u65 Z227 65)⟩,⟨Z1167,(R Z4698 u124 124),Z7537,Z1167⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5462,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2750,Z6108,Z2750,Z2750⟩⟩,⟨⟨(R Z379 u16 16),Z3813,Z6978,(R Z379 u16 16)⟩,⟨Z1307,(R Z4833 u72 72),Z7697,Z1307⟩,⟨(R Z2051 u36 36),Z5587,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u64 Z2857 64),Z6288,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4156 u78 78),Z7122,(R Z693 u16 16)⟩,⟨(R u12 Z1425 12),(R Z5110 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2324 109),(R Z5728 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3049 u124 124),Z6500,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,Z6742,(R u1 Z40 1)⟩,⟨(R u29 Z1050 29),(R Z4523 u103 103),Z7360,(R u29 Z1050 29)⟩,⟨(R u80 Z1649 80),Z5263,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2556 113),Z5984,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z3645,Z6857,Z270⟩,⟨Z1191,(R (R Z4754 u72 72) u78 78),Z7573,Z1191⟩,⟨Z1937,Z5495,Z1937,Z1937⟩,⟨Z2774,Z6148,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z471 12),Z3861,Z7010,(R u12 Z471 12)⟩,⟨Z1346,(R (R Z4856 u72 72) u124 124),Z7754,Z1346⟩,⟨(R u109 Z2128 109),(R (R Z5629 u103 103) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2889,Z6380,Z2889,Z2889⟩⟩,⟨⟨(R u80 Z813 80),Z4206,Z7204,(R u80 Z813 80)⟩,⟨(R u29 Z1471 29),(R Z5141 u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2357 109),(R Z5791 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6546,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z6771,Z88⟩,⟨Z1116,Z4593,Z7496,Z1116⟩,⟨(R Z1736 u36 36),Z5299,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2604 113),Z6020,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,Z3691,Z6895,Z309⟩,⟨(R u20 Z1208 20),(R Z4775 u72 72),Z7618,(R u20 Z1208 20)⟩,⟨Z1968,(R Z5529 u124 124),Z1968,Z1968⟩,⟨Z2797,Z6198,Z2797,Z2797⟩⟩,⟨⟨(R u12 Z520 12),(R Z3983 u72 72),Z7055,(R u12 Z520 12)⟩,⟨Z1382,(R Z4885 u72 72),Z7846,Z1382⟩,⟨(R Z2210 u44 44),Z5656,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2949,Z6420,Z2949,Z2949⟩⟩,⟨⟨(R u20 Z895 20),Z4326,Z7238,(R u20 Z895 20)⟩,⟨(R u93 Z1494 93),(R (R Z5168 u78 78) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),(R Z5814 u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6588,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,Z6807,(R u65 Z126 65)⟩,⟨Z1137,(R Z4644 u103 103),Z7517,Z1137⟩,⟨(R u100 Z1801 100),Z5434,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2682 49),Z6060,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3741,Z6948,(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4809 u72 72),Z7655,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1990,(R Z5562 u103 103),Z1990,Z1990⟩,⟨Z2841,Z6250,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z568 12),(R Z4031 u72 72),Z7095,(R u12 Z568 12)⟩,⟨Z1404,(R (R Z5065 u78 78) u103 103),Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z5696,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u124 124),Z6460,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z980,Z4364,Z7285,Z980⟩,⟨(R u29 Z1510 29),(R (R Z5190 u78 78) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R Z5840 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3280 64),Z6660,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,Z6725,(R u65 Z26 65)⟩,⟨(R u20 Z1002 20),(R Z4458 u124 124),Z7335,(R u20 Z1002 20)⟩,⟨(R u93 Z1590 93),(R Z5244 u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z5956,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3615,Z6833,Z244⟩,⟨Z1175,Z4702,Z7543,Z1175⟩,⟨(R u100 Z1867 100),Z5476,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2756,Z6120,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z415 1),Z3823,Z6983,(R u1 Z415 1)⟩,⟨Z1329,(R Z4840 u72 72),Z7703,Z1329⟩,⟨(R Z2056 u36 36),Z5601,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2867,Z6356,Z2867,Z2867⟩⟩,⟨⟨Z724,(R Z4172 u78 78),Z7146,Z724⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z5120 u78 78),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2329,Z5734,Z2329,Z2329⟩,⟨Z3054,Z6512,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,Z6750,(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z4536,Z7384,(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5281,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z5992,Z2575,Z2575⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3671,Z6861,(R (R Z294 u72 72) u78 78)⟩,⟨Z1195,(R (R Z4759 u72 72) u78 78),Z7579,Z1195⟩,⟨Z1947,(R Z5500 u124 124),Z1947,Z1947⟩,⟨Z2778,Z6156,Z2778,Z2778⟩⟩,⟨⟨Z478,Z3875,Z7022,Z478⟩,⟨Z1351,(R Z4870 u72 72),Z7783,Z1351⟩,⟨Z2154,Z5634,Z2154,Z2154⟩,⟨Z2893,Z6388,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4236,Z7209,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1480 29),(R (R Z5145 u78 78) u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2363 109),Z5797,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3176,Z6554,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,Z6777,(R u1 Z92 1)⟩,⟨Z1120,Z4605,Z7502,Z1120⟩,⟨Z1756,(R Z5304 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z6032,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3710,Z6903,Z320⟩,⟨(R u20 Z1214 20),(R Z4779 u72 72),Z7633,(R u20 Z1214 20)⟩,⟨Z1972,Z5537,Z1972,Z1972⟩,⟨Z2806,Z6210,Z2806,Z2806⟩⟩,⟨⟨Z550,(R Z3996 u72 72),Z7062,Z550⟩,⟨Z1388,(R Z4890 u72 72),Z1388,Z1388⟩,⟨(R u108 Z2222 108),Z5674,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2962,Z6432,Z2962,Z2962⟩⟩,⟨⟨Z928,(R Z4338 u103 103),Z7243,Z928⟩,⟨(R u93 Z1498 93),(R Z5173 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5821 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6608,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,Z6813,(R u65 Z130 65)⟩,⟨Z1142,(R Z4662 u124 124),Z7522,Z1142⟩,⟨(R u100 Z1848 100),Z5438,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2714 113),Z6068,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z3760,Z6953,Z357⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4817 u72 72),Z7665,(R (R Z1253 u72 72) u84 84)⟩,⟨Z2002,Z5568,Z2002,Z2002⟩,⟨(R u64 Z2845 64),Z6258,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4038 u72 72) u124 124),Z7103,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1409,(R Z5069 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z5702 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 Z3005 63),Z6472,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z984 u84 84),Z4387,Z7308,(R Z984 u84 84)⟩,⟨(R u93 Z1531 93),Z5215,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z5845,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3284 64),Z6676,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z6692,(R u1 Z6 1)⟩,⟨(R u20 Z991 20),Z4404,Z7314,(R u20 Z991 20)⟩,⟨(R u29 Z1555 29),Z5222,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z5854 u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z3566,Z6819,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1147,(R Z4682 u124 124),Z7528,Z1147⟩,⟨(R u100 Z1854 100),(R Z5451 u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,Z6082,Z2734,Z2734⟩⟩,⟨⟨Z366,Z3767,Z6959,Z366⟩,⟨(R u93 Z1281 93),(R Z4822 u72 72),Z7678,(R u93 Z1281 93)⟩,⟨Z2038,Z5575,Z2038,Z2038⟩,⟨Z2850,Z6274,Z2850,Z2850⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4130 u78 78),Z7112,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u12 Z1416 12),(R (R Z5094 u78 78) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2316 109),Z5720,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3018 63),Z6482,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3393,Z6732,(R u65 Z31 65)⟩,⟨(R u20 Z1007 20),Z4498,Z7345,(R u20 Z1007 20)⟩,⟨(R Z1627 u16 16),Z5252,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),Z5966,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z257,Z3633,Z6839,Z257⟩,⟨Z1181,(R Z4712 u124 124),Z7555,Z1181⟩,⟨(R Z1920 u103 103),(R Z5482 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z6130,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3843,Z6989,(R u65 Z447 65)⟩,⟨Z1336,(R (R Z4846 u72 72) u124 124),Z7718,Z1336⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5617 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2876,Z6365,Z2876,Z2876⟩⟩,⟨⟨(R Z748 u16 16),(R Z4182 u78 78),Z7161,(R Z748 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5125 u78 78),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),Z5741,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3063 64),Z6524,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z6759,(R u65 Z66 65)⟩,⟨Z1096,(R Z4543 u124 124),Z7395,Z1096⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5288 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6006,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3679,Z6876,(R (R Z299 u72 72) u78 78)⟩,⟨Z1200,(R (R Z4764 u72 72) u78 78),Z7585,Z1200⟩,⟨Z1956,Z5512,Z1956,Z1956⟩,⟨Z2783,Z6182,Z2783,Z2783⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3880,Z7041,(R (R Z511 u76 76) u78 78)⟩,⟨Z1357,(R (R Z4876 u72 72) u103 103),Z7808,Z1357⟩,⟨(R u108 Z2176 108),Z5641,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2928 113),Z6406,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4247,Z7224,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),(R Z5160 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R Z5804 u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3206 u128 128),Z6570,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,Z6798,(R u1 Z103 1)⟩,⟨Z1127,(R Z4624 u103 103),Z7508,Z1127⟩,⟨(R Z1786 u36 36),Z5418,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2628,Z6046,Z2628,Z2628⟩⟩,⟨⟨Z326,Z3722,Z6918,Z326⟩,⟨(R u20 Z1220 20),(R Z4800 u72 72),Z7639,(R u20 Z1220 20)⟩,⟨Z1980,Z5552,Z1980,Z1980⟩,⟨(R (R Z2834 u103 103) u127 127),Z6220,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4008 u72 72),Z7085,(R Z559 u76 76)⟩,⟨Z1393,(R Z4896 u72 72),Z1393,Z1393⟩,⟨(R u108 Z2269 108),(R (R Z5684 u103 103) u124 124),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2978,Z6442,Z2978,Z2978⟩⟩,⟨⟨Z934,Z4352,Z7266,Z934⟩,⟨(R u29 Z1503 29),(R (R Z5180 u78 78) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2491 49),(R Z5828 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6618,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,Z6715,(R u65 Z19 65)⟩,⟨(R u20 Z995 20),Z4422,Z7320,(R u20 Z995 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5230,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2518 113),(R Z5860 u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z218,Z3578,Z6824,Z218⟩,⟨Z1158,Z4695,Z7534,Z1158⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5458,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2744,Z6092,Z2744,Z2744⟩⟩,⟨⟨(R Z375 u16 16),Z3794,Z6974,(R Z375 u16 16)⟩,⟨(R u93 Z1293 93),(R (R Z4830 u72 72) u103 103),Z7689,(R u93 Z1293 93)⟩,⟨Z2045,(R Z5581 u124 124),Z2045,Z2045⟩,⟨(R u64 Z2854 64),Z6282,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z688,(R Z4147 u78 78),Z7118,Z688⟩,⟨(R u20 Z1422 20),(R Z5104 u78 78),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2321 109),(R Z5725 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6494,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,Z6737,(R u1 Z36 1)⟩,⟨(R u20 Z1014 20),Z4519,Z7350,(R u20 Z1014 20)⟩,⟨Z1643,Z5256,Z1643,Z1643⟩,⟨(R u113 Z2553 113),Z5978,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3641,Z6848,Z267⟩,⟨Z1186,(R Z4724 u124 124),Z7569,Z1186⟩,⟨Z1930,Z5489,Z1930,Z1930⟩,⟨Z2771,Z6138,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z460 12),Z3854,Z6999,(R u12 Z460 12)⟩,⟨Z1343,(R Z4852 u72 72),Z7728,Z1343⟩,⟨(R u109 Z2115 109),(R Z5622 u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,Z6370,Z2885,Z2885⟩⟩,⟨⟨(R u80 Z758 80),Z4196,Z7180,(R u80 Z758 80)⟩,⟨(R u29 Z1468 29),(R (R Z5135 u78 78) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),(R Z5747 u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3076 u44 44),Z6536,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,Z6767,(R u65 Z70 65)⟩,⟨Z1108,Z4548,Z7492,Z1108⟩,⟨(R Z1733 u36 36),Z5294,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2591 49),Z6014,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z304,Z3684,Z6888,Z304⟩,⟨Z1205,(R Z4770 u72 72),Z7606,Z1205⟩,⟨Z1963,(R Z5524 u103 103),Z1963,Z1963⟩,⟨Z2787,Z6190,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z516 12),Z3885,Z7049,(R u12 Z516 12)⟩,⟨Z1362,(R (R (R Z4880 u72 72) u103 103) u124 124),Z7835,Z1362⟩,⟨Z2189,(R Z5647 u124 124),Z2189,Z2189⟩,⟨Z2942,Z6414,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,Z7232,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),(R (R Z5165 u78 78) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5809,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6582,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,Z6803,(R u65 Z117 65)⟩,⟨Z1134,(R Z4632 u103 103),Z7513,Z1134⟩,⟨Z1791,Z5424,Z1791,Z1791⟩,⟨(R u100 Z2660 100),Z6054,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3737,Z6930,(R (R Z348 u72 72) u103 103)⟩,⟨Z1231,(R Z4806 u72 72),Z7647,Z1231⟩,⟨Z1986,(R Z5559 u103 103),Z1986,Z1986⟩,⟨(R (R Z2838 u103 103) u127 127),Z6242,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4020 u72 72) u103 103),Z7090,(R Z563 u76 76)⟩,⟨Z1400,(R Z5058 u78 78),Z1400,Z1400⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z5693,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R Z2993 u124 124),Z6454,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z953,(R Z4359 u124 124),Z7279,Z953⟩,⟨(R u29 Z1507 29),(R Z5185 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),(R Z5833 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3277 64),Z6654,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3366,Z6720,(R u65 Z23 65)⟩,⟨(R u20 Z999 20),Z4450,Z7328,(R u20 Z999 20)⟩,⟨(R u93 Z1580 93),Z5240,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z5869 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3594,Z6829,(R u65 Z232 65)⟩,⟨Z1169,(R Z4699 u124 124),Z7540,Z1169⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5473 u103 103),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2752,Z6114,Z2752,Z2752⟩⟩,⟨⟨Z406,Z3816,Z6979,Z406⟩,⟨Z1316,(R Z4834 u72 72),Z7699,Z1316⟩,⟨(R Z2052 u36 36),Z5593,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u64 Z2858 64),Z6350,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4160 u78 78) u103 103),Z7124,(R Z694 u16 16)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5111 u78 78),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2325 109),(R (R Z5729 u103 103) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6502,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,Z6744,(R u1 Z41 1)⟩,⟨Z1065,(R Z4524 u103 103),Z7368,Z1065⟩,⟨(R Z1654 u128 128),(R Z5277 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2557 113),Z5986,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z273,Z3647,Z6858,Z273⟩,⟨Z1192,(R (R Z4755 u72 72) u78 78),Z7574,Z1192⟩,⟨Z1940,(R Z5496 u124 124),Z1940,Z1940⟩,⟨Z2775,Z6150,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z472 12),Z3866,Z7012,(R u12 Z472 12)⟩,⟨Z1347,(R Z4857 u72 72),Z7755,Z1347⟩,⟨Z2133,(R Z5630 u103 103),Z2133,Z2133⟩,⟨(R Z2890 u128 128),Z6382,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4219,Z7205,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1473 29),(R Z5142 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),(R Z5792 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z6548,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z6773,(R u1 Z89 1)⟩,⟨Z1117,Z4600,Z7498,Z1117⟩,⟨Z1737,(R Z5300 u124 124),Z1737,Z1737⟩,⟨(R u113 Z2605 113),Z6022,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z310,Z3696,Z6898,Z310⟩,⟨Z1209,(R (R Z4776 u72 72) u103 103),Z7619,Z1209⟩,⟨Z1969,Z5533,Z1969,Z1969⟩,⟨(R u63 Z2801 63),Z6200,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u12 Z522 12),(R Z3990 u72 72),Z7056,(R u12 Z522 12)⟩,⟨Z1383,(R (R Z4886 u72 72) u124 124),Z1383,Z1383⟩,⟨(R Z2211 u44 44),Z5657,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2952,Z6426,Z2952,Z2952⟩⟩,⟨⟨Z908,Z4327,Z7239,Z908⟩,⟨(R u93 Z1495 93),(R (R (R Z5169 u78 78) u103 103) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R Z5818 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6592,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,Z6809,(R u65 Z127 65)⟩,⟨Z1138,Z4651,Z7518,Z1138⟩,⟨(R Z1817 u103 103),(R Z5435 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2694 49),Z6062,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3756,Z6949,(R Z352 u103 103)⟩,⟨(R Z1249 u84 84),(R (R Z4810 u72 72) u124 124),Z7661,(R Z1249 u84 84)⟩,⟨Z1996,(R (R Z5563 u103 103) u124 124),Z1996,Z1996⟩,⟨(R u64 Z2842 64),Z6252,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4032 u72 72),Z7096,(R u12 Z573 12)⟩,⟨Z1406,(R Z5066 u78 78),Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z5698,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2998 u124 124),Z6462,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z981,Z4370,Z7287,Z981⟩,⟨(R u93 Z1527 93),Z5208,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z5841,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3281 64),Z6664,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,Z6726,(R u65 Z27 65)⟩,⟨(R u20 Z1003 20),Z4462,Z7337,(R u20 Z1003 20)⟩,⟨(R u93 Z1591 93),Z5245,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),Z5958,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3616,Z6834,Z247⟩,⟨Z1177,Z4703,Z7544,Z1177⟩,⟨(R u45 Z1873 45),Z5477,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,Z6122,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z3824,Z6984,(R u65 Z434 65)⟩,⟨Z1330,(R (R Z4841 u72 72) u103 103),Z7706,Z1330⟩,⟨(R u100 Z2067 100),Z5602,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2869,Z6358,Z2869,Z2869⟩⟩,⟨⟨Z741,(R Z4174 u78 78),Z7148,Z741⟩,⟨(R u12 Z1432 12),(R Z5121 u78 78),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2330 45),(R Z5735 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3056,Z6514,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,Z6751,(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4538,Z7385,(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5282 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z5994,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3672,Z6869,(R (R Z295 u72 72) u78 78)⟩,⟨Z1196,(R (R (R Z4760 u72 72) u78 78) u103 103),Z7580,Z1196⟩,⟨Z1948,Z5501,Z1948,Z1948⟩,⟨Z2779,Z6160,Z2779,Z2779⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3876,Z7025,(R (R Z506 u76 76) u78 78)⟩,⟨Z1353,(R Z4871 u72 72),Z7789,Z1353⟩,⟨Z2156,(R Z5635 u124 124),Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6394,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4239,Z7211,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5146 u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2381 u78 78),Z5798,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3183 u61 61),Z6556,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3506,Z6793,(R u1 Z99 1)⟩,⟨Z1121,Z4608,Z7503,Z1121⟩,⟨Z1763,Z5305,Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z6033,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z321,Z3715,Z6905,Z321⟩,⟨Z1215,(R Z4780 u72 72),Z7634,Z1215⟩,⟨Z1973,Z5538,Z1973,Z1973⟩,⟨(R u63 Z2807 63),Z6212,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z551,(R Z3998 u72 72),Z7066,Z551⟩,⟨Z1389,(R (R Z4891 u72 72) u124 124),Z1389,Z1389⟩,⟨(R u108 Z2223 108),Z5675,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2965,Z6434,Z2965,Z2965⟩⟩,⟨⟨(R Z930 u84 84),(R Z4340 u103 103),Z7244,(R Z930 u84 84)⟩,⟨(R u93 Z1499 93),(R Z5174 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5823 u103 103),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6610,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3547,Z6814,Z139⟩,⟨Z1143,(R Z4663 u124 124),Z7523,Z1143⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5439,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2719 113),Z6070,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z3761,Z6954,Z359⟩,⟨Z1254,(R (R Z4818 u72 72) u103 103),Z7673,Z1254⟩,⟨Z2030,(R Z5569 u124 124),Z2030,Z2030⟩,⟨Z2846,Z6262,Z2846,Z2846⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4040 u72 72) u124 124),Z7107,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1410,(R (R Z5070 u78 78) u124 124),Z1410,Z1410⟩,⟨(R (R u45 Z2312 45) u61 61),Z5703,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u63 Z3006 63),Z6474,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R Z985 u84 84),Z4388,Z7309,(R Z985 u84 84)⟩,⟨(R u93 Z1533 93),Z5217,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R Z5847 u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,Z6678,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38628 ok38628)
