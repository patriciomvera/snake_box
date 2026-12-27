import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s40673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 127556503011396) (lf 57349)) (node (lf 56628003282983) (lf 89620801880094) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681115943859833552900) (lf 109964048269376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 16845537300) (lf 1892547) (lf 1892547))) (node (node (lf 1122313) (lf 3408193) (lf 140751984590918) (lf 1122313)) (node (lf 11068532865973856059428) (lf 918841539252813888) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 8265042151815214858270) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 140754334679156) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956875) (lf 3342703) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 6715326490739862650896) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 8265060173910305767468) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 129751768203276) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488007) (lf 11678277678) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 105563719991326) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 8265096208204882935862) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 8560036937906308562980) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1335431) (lf 3408145) (lf 127557845188696) (lf 1335431)) (node (lf 8486322021408760414342) (lf 878307491996762156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736542807803314182) (lf 117661435084876) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 137999849930790) (lf 7852564517) (lf 7852564517))) (node (node (lf 900799099506311300) (lf 3342663) (lf 1153056760107286632) (lf 900799099506311300)) (node (lf 61026049810471) (lf 1008918479804039244) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097415308) (lf 1144001175227432990) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792478797) (lf 747672310303211528) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44531361898509) (lf 3375485) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 7084324422609508073488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 8264961095818015064110) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753663525096) (lf 6789149494732342476814) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10551816850382935736334) (lf 13691543628) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 116559507521576) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 963875881695756352) (lf 8389369933) (lf 8389369933)) (node (lf 1693418338057388088) (lf 8560118002699601379364) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 972878680487936056) (lf 4630683653)) (node (lf 92919941079177) (lf 963865983540813870) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 139653010145376) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 16846323828) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652990688889487364) (lf 3359063) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 1080981571400237142) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 819747499480105000) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057627309) (lf 882780299124572168) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5570224147) (lf 13087408144) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322647) (lf 9371756716550672252944) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270019068054) (lf 8855446057362144362542) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389566517) (lf 129752305074196) (lf 8389566517) (lf 8389566517))) (node (node (lf 1843393) (lf 16107044931) (lf 1843393) (lf 1843393)) (node (lf 17114341567) (lf 11543740460) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 963882478765523020) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 107763280150566) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1543577607) (lf 3506477) (lf 972885277557702724) (lf 1543577607)) (node (lf 3154485291) (lf 98966986260532) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 7895981169550786134046) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584161895) (lf 140754334285892) (lf 7584161895) (lf 7584161895))) (node (node (lf 13758472325) (lf 3490145) (lf 13758472325) (lf 13758472325)) (node (lf 64324987412501) (lf 94567664025616) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309182611) (lf 9371954888128416448552) (lf 16309182611) (lf 16309182611)) (node (lf 13503584176538450182190) (lf 82472767504396) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12147925125) (lf 963877532305375248) (lf 12147925125) (lf 12147925125)) (node (lf 3825639465) (lf 7822338300747308433424) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509769) (lf 8265105214304626065460) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 118757322850326) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414894044026257412) (lf 819741998096760862) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559295) (lf 112162266251316) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 1130494775062216712) (lf 17248821471) (lf 17248821471)) (node (lf 141303419248833) (lf 140748629082150) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 90119) (lf 3178761) (lf 15570108486) (lf 90119)) (node (lf 88859811120685952352403462) (lf 819747502097350696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 123158187999296) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1130504671606538262) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 1044953867785797712) (lf 79791760605864921497911300)) (node (lf 11068532865973856010252) (lf 1008913531800387648) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827885064449117683724) (lf 8855355976573503766558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 6124994647185017716744) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671497359) (lf 3482023) (lf 10671497359) (lf 10671497359)) (node (lf 1098977826827436180) (lf 8855148803294062952464) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307415701) (lf 963864886579478572) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662171728) (lf 8707691942095406694412) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 819742003734659206) (lf 12080144436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 117658348077086) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 8855446061760190873654) (lf 1827019) (lf 1827019)) (node (lf 7986913369) (lf 101166076067876) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1597579) (lf 3424531) (lf 17181638744) (lf 1597579)) (node (lf 22542605918217) (lf 1008900885470511148) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 139651667968076) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 1130538757541249062) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3293515) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 1144026466477916236) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14899822734) (lf 9371720700947792756776) (lf 14899822734) (lf 14899822734)) (node (lf 68727060930637) (lf 107761266884616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035389073414974177288) (lf 3473789) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669491) (lf 6641611572038928285712) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 8265006131814288850990) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 9530114062) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546511) (lf 14227767363) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 11275305000) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1144019866925105216) (lf 14832804045) (lf 14832804045)) (node (lf 1007731) (lf 9076680879959936892964) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 1062950674377605176) (lf 10000343173)) (node (lf 128104447402121) (lf 107214061666350) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333810761) (lf 6346436652957855711262) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 138001057890360) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743115) (lf 3178841) (lf 95117487743115) (lf 95117487743115)) (node (lf 7717969971) (lf 1144031966183538774) (lf 7717969971) (lf 7717969971)) (node (lf 12396644407632368042000) (lf 7527172394363048755240) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8855504637150434525356) (lf 972852292208869384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 878297594512916496) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 8855256889685120040976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 8264961099116549947444) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329300533) (lf 972858889278717972) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 352291) (lf 1015875) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 105564793733166) (lf 12819226783) (lf 12819226783)) (node (lf 2089183) (lf 9372026965513663807564) (lf 2089183) (lf 2089183)) (node (lf 141304358953183) (lf 134151559610406) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 1044942872669454404) (lf 2617368583)) (node (lf 11745468587) (lf 918841538581725238) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 7822203200455068467230) (lf 5167996939) (lf 5167996939)) (node (lf 62129453998121) (lf 138005219033158) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3228003) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 105562780467216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 783720901484331052) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 90169349013516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087049461892) (lf 79173159247888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719529) (lf 8855391997673941401616) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159866687688) (lf 1080962874937835572) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162455) (lf 17181098006) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 99517145063557) (lf 900827138461597726) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 17248821465) (lf 137997836664840) (lf 17248821465) (lf 17248821465)) (node (lf 1157564758318907584) (lf 12348604472) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 2097222) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 107213659013160) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 112163608428616) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 140754333909014) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3227973) (lf 1062977062656868432) (lf 92918464454791)) (node (lf 130303739076749) (lf 1144021520621748288) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 954849990743326750) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 90169080578056) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3252619) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 6641584550441164013584) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 9371954890327439704108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 6125057700878335901710) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870386419851398) (lf 12886237248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466539) (lf 139648580960286) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 8265042170506912530496) (lf 2056395) (lf 2056395)) (node (lf 7986683961) (lf 118758262374436) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1089541) (lf 3211543) (lf 134156257230956) (lf 1089541)) (node (lf 57727112241161) (lf 107213927448620) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 14228095060) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 16845930564) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 1080980466318344259) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528078) (lf 7822203205952626606120) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792429613) (lf 127552476479496) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 7895990169053459496976) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653084887) (lf 8265060175009817395246) (lf 135804653084887) (lf 135804653084887)) (node (lf 16309182643) (lf 135249460641806) (lf 16309182643) (lf 16309182643))) (node (node (lf 999903581552427150) (lf 14362001475) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309023) (lf 100067101294636) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 9371864833728054919240) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675347548) (lf 140748494782500) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 9002983986652628320312) (lf 11074117765)) (node (lf 128105521160329) (lf 918833290969448500) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 7084306415907579953182) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1130537659237564472) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3440987) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 1144037463741677664) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7822338313941447966760) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1044909887320621064) (lf 1957999) (lf 1957999))) (node (node (lf 945853788350218387) (lf 900799095143686160) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1515577) (lf 7896071233846752313360) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 864790092823658548) (lf 5973401673) (lf 5973401673)) (node (lf 134706416615636) (lf 90170020102166) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1400995) (lf 17047249022) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 117659421818926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1080980467123880020) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106334) (lf 7969822193439333613606) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 1153040265016705092) (lf 4765048839)) (node (lf 15772016811) (lf 1080963977066709046) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 8264952079822667284510) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 138005219033168) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 25840603766799) (lf 3178857) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740181) (lf 117657408552976) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 810742499248603180) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718443) (lf 7969732107153134878732) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650327047) (lf 10603749406) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717040857256) (lf 1080943083728535568) (lf 101717040857256) (lf 101717040857256)) (node (lf 761931) (lf 864791192335286326) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 140747555340310) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692565637) (lf 954852741804097566) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 109963377180726) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1130538755527983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 129754720993336) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 15972810832) (lf 1335429)) (node (lf 127005875298439) (lf 878297596391964716) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 131954818023496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 140754334023716) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 3211591) (lf 140753863868496) (lf 110510650499205)) (node (lf 1062944631225090188) (lf 109964250021960) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990904631520952460) (lf 9371909846634584522782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15772246187) (lf 1153011673687425032) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745353871) (lf 3506553) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 7822176171160722800656) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 7084369475098456277038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 7969732108252646506510) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1810581) (lf 13423108168) (lf 1810581) (lf 1810581)) (node (lf 4362575925) (lf 100066832859176) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 918839885421969472) (lf 6510321741) (lf 6510321741)) (node (lf 7047159865) (lf 134151425392676) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 135256305746036) (lf 4630585349)) (node (lf 57728185999369) (lf 878307492130979886) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 14362312790) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 16846225512) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740152582155) (lf 3244369) (lf 24740152582155) (lf 24740152582155)) (node (lf 855780147877691534) (lf 116561319788628) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192781) (lf 7379508369780556333096) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 7969822176946659196936) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724123619464) (lf 3506559) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418983) (lf 6715425569931664982032) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068439) (lf 8265096203806836424750) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852679221) (lf 90169885884436) (lf 7852679221) (lf 7852679221))) (node (node (lf 15100797073) (lf 15033172035) (lf 15100797073) (lf 15100797073)) (node (lf 8523341855) (lf 116559775957036) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 9371954905720602493000) (lf 6376054815) (lf 6376054815)) (node (lf 114852565098911132447113276) (lf 1153049058962374692) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 9003083065844430651448) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 954862082686738484) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 9371702681051725103134) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 138001863196740) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611021453) (lf 3375457) (lf 11611021453) (lf 11611021453)) (node (lf 1482805) (lf 139648916504700) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 9371864816135868874792) (lf 16309199059) (lf 16309199059)) (node (lf 62129856897071) (lf 1153049057083326472) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1243039680132456452) (lf 954852740864573456) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 4362543159) (lf 7822320286348798918672) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 8265042163909842763828) (lf 6510288969) (lf 6510288969)) (node (lf 1103514964915290292) (lf 6789149499130388987926) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29140078338053) (lf 810737553727979550) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028280) (lf 139649654702126) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 1008923972597448790) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 1044926379994955814) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 127550328799302) (lf 10134610055)) (node (lf 59926403964965) (lf 1144014371850010678) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 7822284265248361283614) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 1130533264412213352) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961448981879765196810) (lf 3211631) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702322573461) (lf 139647641436176) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530437) (lf 7527172396562072010796) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773452463) (lf 101164465455116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777044238822162438) (lf 11544059948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499763) (lf 94568603549726) (lf 499763) (lf 499763)) (node (lf 1007711) (lf 8855337975369133785142) (lf 1007711) (lf 1007711)) (node (lf 140204310192311) (lf 6789149506826970382372) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526037914533249156) (lf 1008895937332641822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 123157516910646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 1130531059214909452) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 17181376568) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 17181474884) (lf 90117)) (node (lf 56628540203047) (lf 107212987924510) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 112163071557696) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 140754333892628) (lf 1892515) (lf 1892515))) (node (node (lf 40133315338245) (lf 3440961) (lf 140753058463814) (lf 40133315338245)) (node (lf 11068532857727317475340) (lf 954870336271843392) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 8855337962174994251806) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 140754334695542) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387271) (lf 3375473) (lf 96216999387271) (lf 96216999387271)) (node (lf 828761849185206420) (lf 7084261372214724771856) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704470319253) (lf 8265096202707324796972) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856946257) (lf 134149814779916) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532423) (lf 11677491246) (lf 118208171532423) (lf 118208171532423)) (node (lf 516123) (lf 109961766567966) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 8265105215404137693238) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 9002758795676143108132) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597575) (lf 3457297) (lf 129756868477016) (lf 1597575)) (node (lf 8486322024707295297670) (lf 900827139401121836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 123158993305676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1130522264866586662) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812293645844612) (lf 3457353) (lf 1153055660864077932) (lf 900812293645844612)) (node (lf 61026049777679) (lf 1080976068271767619) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 7527046293573482151976) (lf 16040681615) (lf 16040681615)) (node (lf 68726792478765) (lf 8560036922513145774088) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361898505) (lf 3391869) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730988573316399126) (lf 8855211853688846254096) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 9371765740242601426990) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 101164599672846) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960965571011592206) (lf 13690830915) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 117659019165736) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 9371909865326282195008) (lf 15101305045) (lf 15101305045)) (node (lf 1693417238545760312) (lf 1153022670682914852) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 1098979471933358136) (lf 4630814725)) (node (lf 128104447402149) (lf 1008901984982138926) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 16107143280) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 16846340214) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887797121270329483274) (lf 3408215) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8781505959233624260750) (lf 117658683932758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 9371765736944066543656) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 7969876220142187741192) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 82814444134824463330082835) (lf 711647910458277904) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 7084369458605781860368) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568621101206) (lf 1008901982364893230) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 7852564533) (lf 134150351650836) (lf 7852564533) (lf 7852564533))) (node (node (lf 123158188507280) (lf 16107724912) (lf 123158188507280) (lf 123158188507280)) (node (lf 12819292335) (lf 139649520484396) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 8855446073854818779212) (lf 1827031) (lf 1827031)) (node (lf 14093884496544365527102) (lf 11140726822) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3522861) (lf 1044942872669372484) (lf 2617319431)) (node (lf 3020251147) (lf 1144021519816441908) (lf 3020251147) (lf 3020251147)) (node (lf 127557845983368) (lf 6715398556030482104350) (lf 127557845983368) (lf 127557845983368)) (node (lf 7584161893) (lf 16844980294) (lf 7584161893) (lf 7584161893))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 95667175669776) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 1144006672785571880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 8707538819708075819020) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408773) (lf 1080943082922860560) (lf 14295408773) (lf 14295408773)) (node (lf 4362543145) (lf 8855355968876922372112) (lf 4362543145) (lf 4362543145)) (node (lf 123709622493385) (lf 8855446060660679245876) (lf 123709622493385) (lf 123709622493385)) (node (lf 8523800631) (lf 129752439291926) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413531813) (lf 878301993499017246) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559289) (lf 116560312827956) (lf 17248559289) (lf 17248559289)) (node (lf 141302345474265) (lf 16845438984) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304291786976) (lf 1153040263003439142) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 15838576710) (lf 548871)) (node (lf 100617059377319) (lf 918841537642201128) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 131954281152576) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 137998776188950) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152082650513412) (lf 3547567) (lf 1098997064119550032) (lf 9740205152082650513412)) (node (lf 95119232770189) (lf 1080971125838446656) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 918821193724297246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 675614715594063880) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745239183) (lf 3506545) (lf 11745239183) (lf 11745239183)) (node (lf 1098979476296204436) (lf 711647914283483152) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704738771093) (lf 9371909854331165917228) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657386792662138960) (lf 140746884251660) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 963857191810515078) (lf 12215148598) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 123155906297886) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1008906380411404342) (lf 2056415) (lf 2056415)) (node (lf 7986913337) (lf 107763145932836) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1335443) (lf 3195157) (lf 129757942218856) (lf 1335443)) (node (lf 57727112241189) (lf 1008913530458210348) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 117661971955796) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 140754334040102) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3342667) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 1144026468625399884) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15973564558) (lf 6641611585233067819048) (lf 15973564558) (lf 15973564558)) (node (lf 68727060930605) (lf 9127378952) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023080250851340) (lf 3506557) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105015777091751) (lf 6715398548333900709904) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 864786794288775214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 118756785979406) (lf 16443662515) (lf 16443662515))) (node (node (lf 12819095703) (lf 14228676692) (lf 12819095703) (lf 12819095703)) (node (lf 4362592287) (lf 139649252048936) (lf 4362592287) (lf 4362592287)) (node (lf 1810645) (lf 8265060189303468556360) (lf 1810645) (lf 1810645)) (node (lf 2089211) (lf 1153029267752779812) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 1071957873766563896) (lf 11074084997)) (node (lf 101716168319113) (lf 1144021519413788718) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852041) (lf 6420223629252828135454) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 138001057972280) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 3277145) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282405043) (lf 1080987068958376032) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226405969936) (lf 8855337967672552390696) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1080994218401956012) (lf 1044909887320539144) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12013723795) (lf 810727102260609040) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 819734305340571664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 7527136372163099492404) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 140747421122580) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 417827) (lf 1597564) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 109962840309806) (lf 17114325167) (lf 17114325167)) (node (lf 1826975) (lf 963886876812034132) (lf 1826975) (lf 1826975)) (node (lf 141304358887647) (lf 135251071254566) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 1062957271447371844) (lf 4764852231)) (node (lf 11611234443) (lf 954863187500105782) (lf 11611234443) (lf 11611234443)) (node (lf 12175328511995280900106) (lf 7895990176750040891422) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047028777) (lf 17181925446) (lf 7047028777) (lf 7047028777))) (node (node (lf 17043571204107) (lf 3309923) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593337380) (lf 109960827043856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 9371729710346070769708) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114734831) (lf 6789140486433576091660) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 107212048400400) (lf 1237015) (lf 1237015)) (node (lf 106115288703145) (lf 954842294161932304) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866671304) (lf 7527136373262611120182) (lf 123159866671304) (lf 123159866671304)) (node (lf 69826975162423) (lf 9076626829067826954262) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 125906229469349) (lf 918823944785068062) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 12080611380) (lf 614467) (lf 614467)) (node (lf 1153045214564942040) (lf 137997836746760) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564758318907584) (lf 12348686392) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 14496235600) (lf 1106053)) (node (lf 127005875314855) (lf 1144006675268616232) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 116561655005256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 16845668388) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499207) (lf 3293509) (lf 140753058463824) (lf 110510650499207)) (node (lf 95119165653132) (lf 918844288233209928) (lf 95119165653132) (lf 95119165653132)) (node (lf 121509793800333) (lf 8265105202209998159902) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 6789140484234552836104) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 3408249) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 7084306408210998558736) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 1144008871808827436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 90169483231246) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 253979) (lf 12885450816) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 94569274638376) (lf 2056371) (lf 2056371)) (node (lf 1126021967398977738) (lf 9371846814931498893376) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 7852597337) (lf 127554355527716) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 872488965) (lf 3277079) (lf 135255768875116) (lf 872488965)) (node (lf 31338833158153) (lf 1144008874291871788) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 139652204838996) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 2056262) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3539277) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 1080980471888609364) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 8264925063722461151272) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792233005) (lf 130851011411976) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956877) (lf 3408255) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 8855220860888101011472) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 8855355985369596788782) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056519836713138) (lf 17181032462) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302673) (lf 14362894422) (lf 1302673) (lf 1302673)) (node (lf 8523341879) (lf 105564659515436) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 8265096218100487585864) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347516) (lf 8560262117887677497380) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 1153040264211398712) (lf 13221601413)) (node (lf 828755251310133384) (lf 918833285130903604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906181) (lf 7822176178857304195102) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1130538758749208632) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940485) (lf 3490139) (lf 9731940485) (lf 9731940485)) (node (lf 16308953267) (lf 131949717749827) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 8265060171711282511912) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574827) (lf 140746615816200) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 900827137522073616) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 864770301614358544) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 9371810779537410097204) (lf 53332287332425) (lf 53332287332425)) (node (lf 134706416615604) (lf 7231862349700968775702) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1466531) (lf 774708756708950046) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 123156980039726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 9372026969911710318676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106302) (lf 8560118003799113007142) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 1153049061109858372) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1080963973643788342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 9371756724247253647390) (lf 1925323) (lf 1925323)) (node (lf 128108608430249) (lf 17181925456) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603750411) (lf 3211625) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025331) (lf 123154966773776) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 8264961094718503436332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485231) (lf 8560027917512914272268) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836371463) (lf 13087522846) (lf 47830836371463) (lf 47830836371463)) (node (lf 105565532897448) (lf 9372026932528314974224) (lf 105565532897448) (lf 105565532897448)) (node (lf 761883) (lf 9371810780636921724982) (lf 761883) (lf 761883)) (node (lf 135805995245751) (lf 1153049058022850582) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6641602578041397330052) (lf 954849988058832926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 112162400469046) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 140754333794312) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 130854232637496) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 16375513168) (lf 1597573)) (node (lf 6715398561535624495238) (lf 878300894926897196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 13422788680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 16845684774) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111941) (lf 3227975) (lf 140753998102608) (lf 110512261111941)) (node (lf 129753983254668) (lf 1144024269602144328) (lf 129753983254668) (lf 129753983254668)) (node (lf 1062962225558880396) (lf 8855446048566051340318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023324234301610) (lf 91268592222216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6420178585566483398790) (lf 3539321) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407855654) (lf 8264898028930557345808) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 7527091332868290822190) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507124990184) (lf 9002749776382260445198) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1810573) (lf 13422362691) (lf 1810573) (lf 1810573)) (node (lf 4362575917) (lf 105564391079976) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 7896161332227578953792) (lf 8389402717) (lf 8389402717)) (node (lf 1693418338862825560) (lf 135250937036836) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 17181868148) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 918829992434565166) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259986953) (lf 139652339056726) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 15838576667) (lf 1892455) (lf 1892455))) (node (node (lf 42332338626571) (lf 3375445) (lf 42332338626571) (lf 42332338626571)) (node (lf 1071961176664260774) (lf 1144030866671910996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 7527082322370501181480) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307900154029) (lf 8560117987306438590472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 7084360451406527102992) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568621101266) (lf 954858786836348974) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329415253) (lf 9076536755975767752724) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15101075615) (lf 15033983072) (lf 15101075615) (lf 15101075615)) (node (lf 12953575607) (lf 117659287601196) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 8265096220299510841420) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 9076897052742051069988) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 1153055657374416952) (lf 7231862348606289805445)) (node (lf 1044936279962468488) (lf 954870335466537012) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127557845983428) (lf 7084324430306089467934) (lf 127557845983428) (lf 127557845983428)) (node (lf 16577781927) (lf 138001863278660) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758505101) (lf 3408225) (lf 13758505101) (lf 13758505101)) (node (lf 31339638579237) (lf 139651063988348) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 8265096200508301541416) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 1153056753664835592) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147925139) (lf 954842291477438480) (lf 12147925139) (lf 12147925139)) (node (lf 3825655849) (lf 8265042144118633463824) (lf 3825655849) (lf 3825655849)) (node (lf 12691792317210438565960) (lf 8265060178308352278580) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 134705476960436) (lf 747680006213517334) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 88253503491431971867082756) (lf 810734798842003486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223011896) (lf 100067638165556) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401323098192) (lf 1080981566635507798) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358904033) (lf 972868784883367974) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 134148203872326) (lf 11208351879)) (node (lf 59927477723173) (lf 1144021519950659638) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551710789) (lf 7896071241543333707806) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 1130538761970434152) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961448981879765196806) (lf 3244399) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101716973625493) (lf 6198817656675055681552) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 8265042159511796252716) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040911023) (lf 9395814412) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 11543273516) (lf 100615985488019) (lf 100615985488019)) (node (lf 499755) (lf 95668115193886) (lf 499755) (lf 499755)) (node (lf 680011) (lf 9371846809433940754486) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 7231871364596804927524) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412526040113556504708) (lf 1008913529518686238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 131953610063926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 140754333827084) (lf 1876131) (lf 1876131)) (node (lf 3375365) (lf 13153910852) (lf 3375365) (lf 3375365)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 655430) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1144021518340046878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 116561118134336) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1130494776001740822) (lf 1990891) (lf 1990891))) (node (node (lf 40134926016521) (lf 3473729) (lf 140753863868486) (lf 40134926016521)) (node (lf 11068532865973856059404) (lf 963875879145463872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947140) (lf 900806795214782494) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110232232) (lf 76974940848136) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956871) (lf 3408241) (lf 9731956871) (lf 9731956871)) (node (lf 1098979476296319140) (lf 7526983229984559317008) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510599237781) (lf 954857687324721196) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913489) (lf 135249326424076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 13087653934) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007679) (lf 112160789856286) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 8855401025763917086774) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 9076545771971115532324) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1204363) (lf 3490065) (lf 134154915053656) (lf 1204363)) (node (lf 1384489) (lf 918841537910636588) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 131955086458956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1130533259983028262) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294115631238) (lf 3162443) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11142112669538808283150) (lf 1080976073842098252) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040845455) (lf 7822194198753371848744) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930661) (lf 1153012773199069192) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44531361882121) (lf 3416479) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 774698309066784784) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254295) (lf 7527136368864564609070) (lf 65426915254295) (lf 65426915254295)) (node (lf 111830139851395719213236274) (lf 107761669537806) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960982613777399830) (lf 13691805772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 123156577386536) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 8855446067257749012544) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 882795691616272420) (lf 1024123) (lf 1024123)))) (node (node (node (lf 78582687194285503361908741) (lf 3195173) (lf 140749836959800) (lf 78582687194285503361908741)) (node (lf 101716168335497) (lf 1008913530592428078) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166948361) (lf 139654083887216) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 2097403) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 117660831416406) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 8265006128515753967656) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994218402152652) (lf 8560172030501967134728) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10134659219) (lf 878288798419763216) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 7379517363785671557136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 9371954891426951331886) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852433461) (lf 17181081620) (lf 7852433461) (lf 7852433461))) (node (node (lf 303139) (lf 1015843) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 98967723868206) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 1008918475039309900) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 118758396592166) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 140750642266180) (lf 4764803079)) (node (lf 7181017131) (lf 900827140072210486) (lf 7181017131) (lf 7181017131)) (node (lf 1044953874296242312) (lf 7379481342685233922078) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584161865) (lf 138003205521478) (lf 7584161865) (lf 7584161865))) (node (node (lf 13758734477) (lf 3539297) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864357) (lf 98965710602256) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 7379481350381815316524) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 1153003977374351372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295670933) (lf 1080971122617221136) (lf 14295670933) (lf 14295670933)) (node (lf 106115288719541) (lf 918813497142902800) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687700) (lf 1008905280899776564) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986667575) (lf 134150485868566) (lf 7986667575) (lf 7986667575))) (node (node (lf 95119098552453) (lf 864777994370547742) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922744) (lf 117659824472116) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101305049) (lf 1130504670667014152) (lf 15101305049) (lf 15101305049)) (node (lf 141304291786944) (lf 1153049059096592422) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 16375513158) (lf 155659)) (node (lf 96218610196615) (lf 1008898686447255592) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907571875973) (lf 12885917760) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 1130522263792844822) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152083120300038) (lf 3178821) (lf 1108004263508508752) (lf 9740205152083120300038)) (node (lf 130303739125925) (lf 105564056027200) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 9371864810638310735902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960491) (lf 1153003977105915912) (lf 7449960491) (lf 7449960491))) (node (node (lf 96217938911371) (lf 3539313) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 9371657637358869921808) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 8855446056262632734764) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792527921232) (lf 1153040261258608652) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 963870386419851410) (lf 12214362166) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 131951999451166) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 9371954895824997842998) (lf 1728715) (lf 1728715)) (node (lf 7986815065) (lf 11006427172) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1597587) (lf 3277077) (lf 17181769832) (lf 1597587)) (node (lf 31338833174537) (lf 1080971124496269356) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 123159530176596) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 12348489755) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3391821) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 963886881576763476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130856783528078) (lf 7084333443002902364200) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722466349) (lf 9127460872) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225023080250851336) (lf 3539325) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015777091735) (lf 7084333429808762830864) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 9371810776238875213870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 127552879132686) (lf 16577880275) (lf 16577880275))) (node (node (lf 14966579351) (lf 14362001443) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 95669054717996) (lf 8523358271) (lf 8523358271)) (node (lf 1810637) (lf 8855355999663247949896) (lf 1810637) (lf 1810637)) (node (lf 2056435) (lf 972867685371658276) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 1098979471933440056) (lf 13221568645)) (node (lf 128105521160357) (lf 819754092724666420) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 6641584558137745408030) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 972878680487821339) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 3359067) (lf 11610988683) (lf 11610988683)) (node (lf 12148170899) (lf 123156242071648) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078722576) (lf 900812292772921384) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1067481769849749676) (lf 140746615734280) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9371765723749927010320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 7822284277342989189172) (lf 53332287348809) (lf 53332287348809)) (node (lf 134706483601589) (lf 1153051256911921172) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 112161863598126) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 8855446078252865290324) (lf 17114587295) (lf 17114587295)) (node (lf 140204310388959) (lf 17181229094) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 140750642348100) (lf 2617434119)) (node (lf 15772000427) (lf 963877534855512118) (lf 15772000427) (lf 15772000427)) (node (lf 1679563) (lf 8264925058224903012382) (lf 1679563) (lf 1679563)) (node (lf 108807456308923179341512744) (lf 138003205521488) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 25839664226315) (lf 3342691) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593337364) (lf 112159850332176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 7084360466799689891884) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 7231862344203410636812) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238650327059) (lf 1144021517400522768) (lf 30238650327059) (lf 30238650327059)) (node (lf 864792845495992488) (lf 9371900831738748370960) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778333) (lf 7822284278442500816950) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 140747555258390) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 918821190502998046) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 139650057355316) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1130522262853320712) (lf 843877) (lf 843877)) (node (lf 141303352131776) (lf 118759604551736) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 15570108496) (lf 1138821)) (node (lf 100617059360903) (lf 1144021519011135528) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 117661166649416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 137999715713060) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111943) (lf 3342661) (lf 1099008059235991632) (lf 110512261111943)) (node (lf 129753983303844) (lf 963880284506996808) (lf 129753983303844) (lf 129753983303844)) (node (lf 130305886822541) (lf 8855401012569777553438) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 7969732104954111623176) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480967) (lf 3424633) (lf 10671480967) (lf 10671480967)) (node (lf 30239992635415) (lf 7379454313390888255504) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 7084360467899201519662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347177) (lf 6789140487533087719438) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 221203) (lf 13087801408) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 95668786282536) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 8265060184905422045248) (lf 1810525) (lf 1810525)) (node (lf 7852597305) (lf 129753378816036) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409359877) (lf 3293463) (lf 17181802604) (lf 1409359877)) (node (lf 57728185999397) (lf 1144021519279570988) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 123159664394326) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 2056272) (lf 16443547813) (lf 16443547813))) (node (node (lf 909820592747806859) (lf 3178833) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015105872015) (lf 116559172304980) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418185) (lf 783718702461075496) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630956) (lf 134149546344456) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956873) (lf 3441023) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 783705508321542160) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 918829989817319470) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 140747018469390) (lf 2007157) (lf 2007157))) (node (node (lf 1581215) (lf 15033172003) (lf 1581215) (lf 1581215)) (node (lf 4228243487) (lf 109962706092076) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 8265105225299742343240) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675216444) (lf 9076770951952484466724) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 1153049060304551992) (lf 11074183301)) (node (lf 1044936279962468516) (lf 918841538447507508) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502109321) (lf 8264898036627138740254) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 140749836845083) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3539291) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308920467) (lf 131954482577520) (lf 16308920467) (lf 16308920467)) (node (lf 5704933395) (lf 8855355982071061905448) (lf 5704933395) (lf 5704933395)) (node (lf 62129856929839) (lf 8560262102494514708488) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1243022085866012676) (lf 918813493921603600) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3825655861) (lf 9371810759746200797200) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 7527172400960118521908) (lf 6510288981) (lf 6510288981)) (node (lf 134706416484532) (lf 738672806958759958) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1351717) (lf 878296495940796446) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 131953073193006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 1144030862041382996) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099733975230) (lf 9002839861568947552294) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 1153051260133146692) (lf 10134560903)) (node (lf 1417261) (lf 100066497888310) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 8264961087021922041886) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 1130538760896692312) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961376916589078724614) (lf 3309929) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 99517816152213) (lf 131951059927056) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 7896071249239915102252) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040943791) (lf 9076536751577721241612) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 11275624488) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532881064) (lf 1143993478646038544) (lf 105565532881064) (lf 105565532881064)) (node (lf 778323) (lf 7896107283534492270646) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 1153051257046138902) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113757855906) (lf 963857187447791646) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 116560447045686) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1130494775330652172) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 134152767569976) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 16509747280) (lf 1138823)) (node (lf 8486322024707362447522) (lf 819749701120606252) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504451858498) (lf 139651399532616) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 1130504672680280102) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261177481) (lf 3260743) (lf 1153055659521900632) (lf 110512261177481)) (node (lf 1433647) (lf 954875284275494988) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 1008893186271871006) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941613) (lf 6789149491433807593480) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 756683910557270032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 7822239238048180518958) (lf 1761367) (lf 1761367)) (node (lf 140753663541484) (lf 9076536752677232869390) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14765162636) (lf 13423370312) (lf 14765162636) (lf 14765162636)) (node (lf 8389140541) (lf 109962437656616) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 954868682440998976) (lf 6241820749) (lf 6241820749)) (node (lf 1693418338862825528) (lf 17181212708) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 17181884534) (lf 4630618117)) (node (lf 10920940896786378424328) (lf 918841538044854318) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933703852101) (lf 131956428636256) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 16846258284) (lf 7449944167) (lf 7449944167))) (node (node (lf 42332338626565) (lf 3391829) (lf 42332338626565) (lf 42332338626565)) (node (lf 1071952929991475342) (lf 1008923970718318659) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418129) (lf 8264952085320225423400) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 1153022668803866632) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1543675923) (lf 10939924496) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 7822230214356251344912) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878962176150) (lf 8265105211006091182126) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727329415221) (lf 91269397528596) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1581201) (lf 16107044899) (lf 1581201) (lf 1581201)) (node (lf 12953575599) (lf 123156845821996) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 8855392030659290234956) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 1153056755543883812) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3391789) (lf 1153056756886061112) (lf 1105927)) (node (lf 1044936279962452104) (lf 963869282075697204) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 118760746287240) (lf 7379472335485979164702) (lf 118760746287240) (lf 118760746287240)) (node (lf 1108016365787996326) (lf 1130522266879852612) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864371) (lf 86871082516496) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 9371900844932887904296) (lf 16309215443) (lf 16309215443)) (node (lf 13503584177088541573222) (lf 78074720927756) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408787) (lf 954870333050617872) (lf 14295408787) (lf 14295408787)) (node (lf 35737953542185) (lf 8855337954478412857360) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509781) (lf 8855355988668131672116) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023543) (lf 101165136543766) (lf 2023543) (lf 2023543))) (node (node (lf 88255274378863047984037892) (lf 878300893987373086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 105565196386356) (lf 12953575609) (lf 12953575609)) (node (lf 141302345490649) (lf 1080987064193646688) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358904001) (lf 1044926379995037734) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 17180524614) (lf 11208417415)) (node (lf 59926403915789) (lf 900827140743299136) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 864777998195752990) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461640) (lf 140754334580840) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 6420178585559972954128) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 900814491796176940) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718383) (lf 9395896332) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532435) (lf 13087637548) (lf 118208171532435) (lf 118208171532435)) (node (lf 499739) (lf 98966650126366) (lf 499739) (lf 499739)) (node (lf 104576584825608356753915930) (lf 8265060179407863906358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 747687702794911780) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1368103) (lf 1080950779504255006) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 12214829110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 16845488142) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 13153992772) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 14496235590) (lf 548869)) (node (lf 88859811120682653817520134) (lf 878296496611885096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 117660629778496) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 16845553686) (lf 1925315) (lf 1925315))) (node (node (lf 9740205138888510980100) (lf 3506497) (lf 140753998102598) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 1008911880586788928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 7822338308443889827870) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992018976014504) (lf 78074452492296) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96217938927759) (lf 3457393) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098979476296319124) (lf 7822131135164449013776) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134704738771141) (lf 8265105209906579554348) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 17181016076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145159) (lf 12080930868) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 116558836432926) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 9371909859828724056118) (lf 1827027) (lf 1827027)) (node (lf 7986913385) (lf 1153012775078117412) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1335435) (lf 3522833) (lf 135254426697816) (lf 1335435)) (node (lf 31338833174565) (lf 963864884029186092) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 13691224140) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1130534359494672422) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294115631236) (lf 3244363) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11142328850567594852390) (lf 112163273277516) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15973728458) (lf 8264916056523206393896) (lf 15973728458) (lf 15973728458)) (node (lf 62129722662989) (lf 101164197019656) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1224988445433233416) (lf 3441021) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 9371720687753653223440) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 7822284274044454305838) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896691) (lf 9530032142) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 14228414548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 131952670539816) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 1008911877969543232) (lf 1843421) (lf 1843421)) (node (lf 1040507) (lf 7969876235535350530084) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 972878680488017976) (lf 9463472261)) (node (lf 128105521160359) (lf 95668451377198) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 17046683772) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1130511270958104632) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731940491) (lf 3490135) (lf 9731940491) (lf 9731940491)) (node (lf 3691421747) (lf 1144031961552699459) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 9371810772940340330536) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1080994218402152620) (lf 74772159971336) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 878296495001272336) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 7527091316375616405520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 7084369478396991160372) (lf 1777753) (lf 1777753)) (node (lf 68727329300565) (lf 828743700665794580) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 319523) (lf 1335420) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 100067235512366) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 1080976069077368908) (lf 14967038111) (lf 14967038111)) (node (lf 141304358953199) (lf 127554489745446) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 972885277557784644) (lf 1543626759)) (node (lf 7181033515) (lf 918834390481076278) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 7527055295275178770462) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 138004279394374) (lf 7584161833) (lf 7584161833))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 100065222246416) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 8264925065921484406828) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194343) (lf 6125057699778824273932) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136283269) (lf 89619862355984) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974313) (lf 9371864802941729341456) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311374647496) (lf 9371954894725486215220) (lf 119311374647496) (lf 119311374647496)) (node (lf 69826975260727) (lf 135249997512726) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125905692598437) (lf 878307491057238046) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 1130511267736879112) (lf 17248821469) (lf 17248821469)) (node (lf 141304291655872) (lf 107764488110136) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 548883) (lf 3326217) (lf 16509747270) (lf 548883)) (node (lf 127005338443943) (lf 1008913530189774888) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 139650862661696) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1130538756467507222) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152083120300036) (lf 3195205) (lf 140751984590928) (lf 9740205152083120300036)) (node (lf 130303739125901) (lf 107215269625920) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 7896161313535881281566) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 6125057697579801018376) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 3391859) (lf 10671480971) (lf 10671480971)) (node (lf 31339772698647) (lf 6346436645261274316816) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 1008900882853265452) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 82472901722126) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870385950048390) (lf 12885426211) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 10604216350) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 7527172407557188288576) (lf 2056403) (lf 2056403)) (node (lf 7986815033) (lf 11006509092) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 130857722298476) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 94568939749420) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 131955623329876) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 16845832248) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 1008922877850550356) (lf 96218744414351) (lf 96218744414351)) (node (lf 15973728398) (lf 7527055300772736909352) (lf 15973728398) (lf 15973728398)) (node (lf 68726792429645) (lf 118756383326216) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1225023080250834952) (lf 3359103) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135802505339063) (lf 7527055287578597376016) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415315) (lf 7527172397661583638574) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 134149948997646) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819095695) (lf 14362632278) (lf 12819095695) (lf 12819095695)) (node (lf 4228309039) (lf 98967589650476) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 918844283468480584) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 1044925280483328036) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 140749837041720) (lf 10000375941)) (node (lf 128104447385737) (lf 900827139937992756) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 6715371534432717832222) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214782563847118569510) (lf 1130522266074546232) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13758472331) (lf 3391835) (lf 13758472331) (lf 13758472331)) (node (lf 16308936883) (lf 123158389555296) (lf 16308936883) (lf 16308936883)) (node (lf 101553901350691461164236816) (lf 9371846801737359360040) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1080994217999302828) (lf 972852292208951304) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14161436819) (lf 864770297789153296) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 7527136352371890192400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 8265006135112823734324) (lf 6510288983) (lf 6510288983)) (node (lf 134705544077493) (lf 6125057705276382412822) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368227) (lf 17046683715) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 116559910174766) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1008922873085821012) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 828753596270444582) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 8560262135479863541828) (lf 4764917767)) (node (lf 11745452171) (lf 1008906383028650038) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 7822230222052832739358) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 138004279394384) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 17043571204103) (lf 3424615) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716973740197) (lf 116557896908816) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 8264952087519248678956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194287) (lf 738667309400621068) (lf 16175194287) (lf 16175194287))) (node (node (lf 47830836371475) (lf 10940039198) (lf 47830836371475) (lf 47830836371475)) (node (lf 105565532897460) (lf 1008885489690476560) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 8265006136212335362102) (lf 761939) (lf 761939)) (node (lf 140204310421719) (lf 972859988790345750) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229502117) (lf 918841536971112478) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 105565330604086) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 1130531058946473992) (lf 843811) (lf 843811)) (node (lf 3162371) (lf 127555697705016) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 15838576720) (lf 1204357)) (node (lf 127005875364007) (lf 783720904101576748) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 123158724870216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1130538757407031332) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 3162439) (lf 140753326932048) (lf 92918464454789)) (node (lf 129753983303820) (lf 1080973874818842696) (lf 129753983303820) (lf 129753983303820)) (node (lf 1062970472097464516) (lf 963857189998084126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943787) (lf 8560027915313891016712) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3449251) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 7527028265980833103888) (lf 65424633258007) (lf 65424633258007)) (node (lf 9002984002601856041108) (lf 8264952088618760306734) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731837160) (lf 738668408912248846) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220749) (lf 13422362659) (lf 1220749) (lf 1220749)) (node (lf 137451705614506) (lf 98967321215016) (lf 137451705614506) (lf 137451705614506)) (node (lf 6510321749) (lf 8855355995265201438784) (lf 6510321749) (lf 6510321749)) (node (lf 7852466233) (lf 130852890460196) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 17181818990) (lf 2483101701)) (node (lf 57727112224777) (lf 864786796906020910) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 131955757547606) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 16846094424) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 116556554731587) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388905489) (lf 9371729708147047514152) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 17180983304) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731940489) (lf 3473791) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 9371729694952907980816) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 9371864819434403758126) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852679253) (lf 1153040261392826382) (lf 7852679253) (lf 7852679253))) (node (node (lf 1843359) (lf 15033720928) (lf 1843359) (lf 1843359)) (node (lf 8523341871) (lf 112161729380396) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 8855401035659521736776) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050138345532) (lf 9076843009546522525732) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 9003074058645175894072) (lf 13221666949)) (node (lf 1044928033423917192) (lf 954862087988478004) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 756691607138664478) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 140754334187576) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929043885775664726162) (lf 1144046259834699888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 918826691282436136) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574823) (lf 1153040260990173192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1243039680132456466) (lf 918841536031588368) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 35737953558569) (lf 7527172381168909221904) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 7822320306140008218676) (lf 5973385289) (lf 5973385289)) (node (lf 1103514964915290292) (lf 91269531746326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29140078370853) (lf 878297595452440606) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 11677958190) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 8855446079352376918102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099197104318) (lf 1153022670817132582) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 118753162035270) (lf 11208302727)) (node (lf 24741897609229) (lf 107214598537270) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 7527136360068471586846) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388457) (lf 140754334449752) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448974183116652550) (lf 3195245) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322573477) (lf 9664692240) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400518164) (lf 8265006130714777223212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718439) (lf 91268860657676) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777031044682629126) (lf 11543085091) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516157) (lf 92369580261406) (lf 516157) (lf 516157)) (node (lf 778315) (lf 8265042165009354391606) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 91270471270436) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412490009117514285188) (lf 963877533244899358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 117659958689846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 16845471756) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 135252279214136) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 2097232) (lf 1204359)) (node (lf 8486285992611741450374) (lf 878301994438541356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 116561923440716) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 1130511269750145062) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 3293511) (lf 1153056759033544792) (lf 756683911430455428)) (node (lf 25841409253391) (lf 1008918477656555596) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 9371954882630858309662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930667) (lf 747672309632122888) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104703966975552176150) (lf 6420241635954756255760) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106587159) (lf 7896026214343152943150) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753663541480) (lf 91268994875406) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1302559) (lf 13690830883) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 112161460944936) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 8855401031261475225664) (lf 8389369941) (lf 8389369941)) (node (lf 1693418338862694456) (lf 7969822192339821985828) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 7969876246530466807864) (lf 2483200005)) (node (lf 101716168335525) (lf 954870335063883822) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 15033401440) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 16846274670) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 3424597) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 1080981565829988419) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192777) (lf 8264961092519480180776) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 882780298453483528) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422740499) (lf 9664225296) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 810727106085814288) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 963865986091106350) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 101165002326036) (lf 8389566549) (lf 8389566549))) (node (node (lf 1843345) (lf 16107462768) (lf 1843345) (lf 1843345)) (node (lf 12953575583) (lf 131952938975276) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 954875279510765644) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529086) (lf 101166210285606) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 107757508804676) (lf 1006706695)) (node (lf 1400875) (lf 963877534721294388) (lf 1400875) (lf 1400875)) (node (lf 127556839309448) (lf 7822194193255813709854) (lf 127556839309448) (lf 127556839309448)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 11610988677) (lf 3473761) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412517) (lf 92368640737296) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1008898683830009896) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666995246) (lf 6051207673089068548108) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117110136283283) (lf 963849490866397200) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 9371846788543219826704) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764553) (lf 8265096207105371308084) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986896951) (lf 10066903062) (lf 7986896951) (lf 7986896951))) (node (node (lf 88255274414891845003001860) (lf 819744752982736926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744825) (lf 109963242962996) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321433) (lf 1144037459111149664) (lf 15101321433) (lf 15101321433)) (node (lf 141304358772929) (lf 1098969576328790054) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 747680011046158471) (lf 3375425) (lf 1044953867785797702) (lf 747680011046158471)) (node (lf 11068316684945203691532) (lf 918839888039215168) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 7527172388865490616350) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461608) (lf 1130538762775740532) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 96216999387275) (lf 3309935) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025301) (lf 6641539514444890226704) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 9371846803936382615596) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372026984762366017710) (lf 118756651761676) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782145171) (lf 11677319203) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 100066161770526) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 8855355989767643299894) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 7969741127546529169444) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 30239724216359) (lf 1080971123556745246) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 139650191573046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 9932333076) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 118760409858116) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p40673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce2f4856884b309645ce5231a2022262917c8d710a9225e44b888ca45b195c3e391cb2457181437f52298842489e8c588f0a44b1b1c911c6050ea14886407854390fa2284210441f87d2107a2a0c5410b0e150a90fc4d70a7d487639386330c1d486e3198507232d43161f790c4a43300e4045521787d2108c0bb8833113948562918c14a42719242948422901b235c406434d80ea028a1a5c34b07160d32908c0470262475a907c6270d0548363a882cf0d9d2076488881ca417005c0098188a413004c0c548fd838e04f4187820710a705e4429883391fa20ca903c1930f4e16cc1dc87c1215a0692902c5c30a7544262e486eb0fa133c61e5910899db06446a883a319d906461ce8399073633c20c6c191003e0632901c35d0eb548060e6805103e547fe1d585b50ae11d6e1b18bdc8eab11b425446cf8eb617dc3aa46cb8d9e17d436551fd8b4a12828fdc7a50b4202fc8b986b3050a47e6494885f9212217a6cec7410e8a36728fbc4af094e02cc08d48639116218a8fac261055547ce31b81faa3e314042c951ef8e4e1d4a8f6c7270c661d4a8f5c17b02960c241b7432f865e0ca41cb51e987860d128f3c145031547962f991e38bea1bfa85fc2ab0f4e42fa8f0c62f21dd225e48e88970841477e39391caa3bb05140b451db82ca0c1a8ecc0ab0235475e05580e6a3ab1eac3f34785a1c20e5c39782d68f031e042ff8784a3a7073c111c65b044547461de9110a39f24ec43dc389111621ea439c91710e547363b2876117fd472e32b87c70efd47261f785f709c2106c2d5815d0a29471e3d58396a38b1dfc3be83430a79470e26c8732a03b407480a51c183a209ac01751bf8f8e1bfa8d3c065234d46f618882068bdf008430741dd8bda17bc0ee51bb8c9a10861f48420a3730fa40388422a36f0b2c1cb51b5839e196430751b3909a20228d8c5bf095146be122865900ee087a59fc07322f92cf68d78b3f0e7e2cf28d7c7410e8a2daa422c089108a46b648f880aa357213447851a9a31622d28d3c3e9084202248d2c897123a20228d1ce410f0e390a8d0c44d086637a28cfc26905714676277919b924e22fe48b88bea16f1e9485b501da0361e1c80e51998dfa046c254519787de11540268418a32b114c33e51938ca219fa8c8c1c521ee0782491c3a907a51ff649187fd11b6175248ac9270f3e1ffe3ff8914a31f0e743d9518d8b361ec21fec3e707f910761f4841ca317247444b5189838a07723d9c7a50f65461e03a80a0a30b095412e820d01411ec63d287b0a3072bc4573817515b945fe3d6917ea3030f9c30b843f07f945fe3948592a2fb09a4058811aa2f717341e687d6a2f312ec09545718ae217528bbc5a9080612628bac7ab0b8a1de43ea51478752451a8b9c3a30d661eda8b8c5d70ae30f5c246c8e111c6221a244c4890ae212328b7c5a10d5242da8b6c3c10fad14b629688c51075029e0e6804b0c6a0bf412581f8814b029c00980a4a2d701d4052516980ae10523f9c80b0fe300443f987f0a2cf0094057818f22cb14dc2c951638bae1f0c8b0d0ab11b1457e1e587d8a2bb18a4209515b8c56090c3405159839e0cc41238220a2af04940329004a2ab0d0c899515381620abc08d51518b4e070a8a7c2d3072d45362d4849ca2970b2c1a351458352451408d514980ae05a28a3c39d07ad4516012818a866f0cdc1cb5143828a063a3ecc7ab0fb145061f781cd00b200ba89fc4d70b2544f62d48592a27709a4149482b923e20aa89cc63700b2105a449c8d7112544de0d48189004a046a89ac91f108944ce3938782a1fb0b641b7484b828e0e5a3fcc7f91095232e47e88ca906f43f441b51318b4a4432897c1e5005d446688c8836a25b1b4415f4807906e201c895c8d90bad44a63d582230cb2196c3ec51278cb60882892c1cf0445448e0a58188a24305140c4511f836e2e0288ec6fd2237046415f51199262236288bc16302ba00ba88ac6050ea5444e08c911184d20afa887c5a90a2544362368498a21743fc2eb51098f56172437e87d6a20f1a74140482d91fa20b2882c7270ea1440e2d28498a203247c44748c19262230242ec92510b943fe85a88daa1fb24c449048c791c6231a462c7ff118943ee5c890f9836a303a87bc89311ae21223e9c7ab0fa543d6447891f11e543ce3d183110f3543c63a083a10f6943be34786c6920f241c38450ed90de245c49350eb84d20aea874c6530cf9439e13486c303ce0a52343c5f30efd1a1634285f30d0d24be32b877e920f24bc49889029003200448350e5a1562482871c34f07220b0a870c1d103a60e5a86fc269052d43762388592a1b72004411812aa1b343241e94825910e04ac401c8031049435e0f1829290db249443650d587e20fcc2c950d389a614b2482c9050e1943463558284a19f0b2c866c269072d432e3d2835f0e820f4c3d990c9a16a2202863c6270cf943163198418a187210c426c91d1099430649d888987a620164028888a17f1f0c49b88679212219a85ec2ab120621964988864a177051401750b989ae145285bc7090f6e241648290b5924a248a859c19307560f5c0d390b190fe42be4988836a15b24e441fc8e3107d42ae498892ea1530f5c1edc92f126221fa1ecc3db06ee0f62853c1930b6a0eac0d245db88de125a2ecc5db0ada1762852c473094d) (ReplayFast.packedGroup 6 0x3ece7d6835104aa12ac7c68fb30686088c37e87809f673ecc60a4fad80ea02847d691c98366479a7d6d137238a12ac3288f8f1f5a3e3421485690bd2177c3aa91670cee105c7d551c58b0e163425451379f1e3e342198f929f5b01d47c78fad095645bc7d286510c52105c23680a1026e1274387867c9f6747147c840c7818e00ba7d6d1371f5a10cc7d951c58a423e6a8cacf93045e3dda8b9c659043d3e967d28fad08523e9a7d2c43d08623e928b7c57f2251459e33e85670ad2234431385a30a3145162df8754a26f11242188faea253160c254511f828a47aa878c01d22cd434632d91c4926301bc90b49258f4a45ba42bc07110ad247e3229236923b10e490a491780e249fa488c3a323f5243e00b91c8921301e489b48ef80f24512476c1cf225123ae3d7859291d30e8c86848e387de4872470c07124a9235e1f4921291ab0f3c90148d38f4a45ca468c6292329233e0e0911e8343064c0d041a78326069a3dcc7a50f7107860e281e083b707140ed41df838a077a1fcc3e707f10fee1f383fa88030f9c20041a5832606920d1c193034508260e3820888470fa42114205838e08123dfc7a70f7d1f163d387c48f831e9c3e047bd8f4e1ef2445c7a521e11ed63d287b4884b0fa421247b78f4a1eda3e1c7a70f8521064458840904f222c41348a591c62292458c8e311c121f647188b08fef21f43fb481790fa205a407c87d101d1fbe46b87ee8feb235c3fa489f91ae227a41ac8d71069205646b8814915f242445748a39212228a42cc90910b1208e48488228c9f245c3274143922e050a437c91710dd1c96492872490f3249443c4389924a0e22456c9251159229e49888a690e324c44384829922220a245cc9111171204e48f88128ff724743fd4011923a0042392c90f0e49193e477864e8be323b42f848cd91d617c2455c8e90be115f646a857c915323442be48a7919a15f2452c8d30af921e6467857c88d722ac2354829914e11aa3fdc8a508d51fbe454846a871321e41c441439052050a022c7fb008900463f780108feb1fd400847f78fee0042912c62d24494b6e30286c6a5b301d4939523b80e248ea924c439249147ce0e691f2a35f073c8d751c38f5a470a884c7ab221146ee03891baa2d30fbc8b4516d8f5645b28aec3ef22b9456e32a915aa2a701ec8a947338f5a1cca139c1d104e51f463d587d08fab1eac3ea47d78f561f5a10fc1cf043d08760e7821c83f707340fd41f9839a07e20fac1cd03e907de0e681f68437073c10d441587de105220dc3ef08351a6e3d7869a85af074c16b44e387e6138a0f9c1cd03e5105e1f7841688270fbc209512780fa449a94ac5c92529456603e9158a2eb0f1c8ba517b8f5645ea89cc3ef2271215e1f4864d2476215c43e88a12376154421252d780d601c478852d587220e341a352d389ae14ea40cc81911194b4619a9132a59f160c25652cd8dde1c6a965c0a901ed4b26377871ea58f013422d4341868206ac0c452518c5e4942867c3c3219d490e03b824524854b1643e8856a5871f1c3c0524b845e492a960c325072d4afe1f181c2a57b11b424e52bb8b861d52955c657255546ae8d5866ca3e3195c3e391f0a573013422a834ca56f1a3c85245438c7e150a893c1cf0686449a913d2270cd94ad62c68544a567073c199865b04394ac62e592af88da129a921c1cf248522f649288bca5430fa495052ad8cb60ccc899526d88e61b128f8d22b0ef9143628691f087ff0f9c1ff4207838e081a925c1c70c8249b291bc1c724960a8c91b52218c7e4882955c7c70ef9088e03e81cf0686088a954c62d22094a9e31f8420a54b00d404552a3822200ba950c52308454a7e1f18374a53b17a42b252438cb6490a94dc6910b254a662018564a52f0a3c1cb52958dfa457a8d6d1ad011513f627e8592a5271a24473c6df0be223e448f88e691fb01b447e52918b5214528b1c5b322c523de48f88f6895f11b42c944ab895616242574819923a206247dc91111f5214e032813d063214a4429923aa51f04d40e152398c5248e2946c1a903154a2e09a80a0a513172486a52398a1248e243bc93110ee0e22943c5bf0bd54a16393877ca4ff148c93f52838bda108293fc3e9045a193493f830f24754a0602480a08a37012404f45178a2e160428d527b815249ea931c07124c510661f78418a4f749ec91a527fa45e108a93ec42124f703dc93cc81d113549de329867ea37b16342c4853a911f223c48f8071237949d61129273808e04dc04f5271808e04dc050524588ae4912417c91d105d49be19a818ea4db0c3c103526b8b1a14ea928c3ef00a64942934c33506e5499e1ba8373078a49961788396a4c748d4917808ea4c311b4256408f838e023a92fc30d06e54976397877ea4b718a433f5259827a05e292bc4db0b2549561f48319242648ec917d22f113d494e032808aa4a3125420b44938926123c2c9524f83520632926c5c30b25492e32284208a87150c42b524980ca48d2923c5c90fb10cfe19c833f072d08860e78220a48b18a434151bd913246ea325c1c700c6023e32591bc811b0234000808ea4870ccc110524187ce00e41ff523987de48e291fd2230d8948f61388396a35b46b4447523980ae48e291dc1c70c9a081a8acc65522b148e62298418a46f227c9178204a46b0fa432485210845)) (q (ReplayFast.packedGroup 6 0xf423f8faaa4eb175443c88da9f57132c45b88b52202462c7d551fb80d647ec93a8896926324c47c852f19f263e44498813aa5df1c147cb52ed85960c0a975c65b043d4ba60cb830aa5971c4425540679ea63bb403392ca9f7b09c430740fb857e0e44137802f02a203e62c3858d0959002607d800901f13eee3cb87911f763ef4313929d8e2619fa92fc78f1f3547ee7c98f8b1f1218fc3c78795084247ec8c5929ca497143c20d52278bfa1b1290ec5cb03613e0e34b8f15815a09ca498c7990f1a3e249218f9a827704ec789491f8a9e30da09dcf770076247c22b8459084e3e347c791bb11323c5409d8f911f163d442918f8324fe24c48f5c1971e713e0e7c68f8f0076109c78a813b1ea2247c22c8f910a46115c7c591bb113244047c191eb1dd13e0e01e847f1f0615541fd51eb826e2bc248fc03b084e3e347c791bb11424b1444c91010c9a071c03583e91e2a3e4c09d8f5124963e2448f927f23d63e4422a8f8b0c2e065c79c8041027a0ffc3f884e501da159410481c124bd247e01d84271f1a3e3c8dd8f9300d63c5409d8f51113622e444c910123d63e4448f84551f16225c30b8667099a173c0cb8565244e3ce28f5cf930f1a1e4c7cd8f9925d23e7209dd1bb1132071c03583e900ea4b6493f921d1dd2067c05491e703163ce409d91eaa5cf1944312870f0cfd4b0e312867e926319341f48069038e04f402087f101d624c2913c4e500820ffa8a1c47d23013e1687184ca9f0746ec8d484c89eff189c93b4f1d88da125a78dc3c7072d3c6603a809e9e2f18bc20d4f158076109c112914308b219cc1288f151ef23dfc3cb87911f063e149748f869e2b489c78a8f191e2e1e5c3c88f1b1e3a1c9c9738782a44f3e447c68f8924c61e5c91351439f2600ec9619142923f019c213891ea5d33c4425552c3844a109c7898f7700ce247e7c688e1123e47247cd8f97061a4b0c7ce51439e2600ec7a891431eed4b762a78af0a53b23c490a5143884e4b7404a822525d20c348a18f8d1f223ce48dd845511323e2c880861700820ffc272929d1f394ba621391c91f194b76112878d0f26489e7cd80691f1a3e647ce891f1e223e5a8fdc7051f2e3e6c7cc8f111f393ece2108705244d3d3e189852517ed3c4639392aa8bdb11b48bb403b9e263c4401d80770bda09247a7481981ee20641fd4f559eaa3d4c76f806b015211fc7d8cfb101ed17b601d80771e2217b47a7c0a3009a011c7a748979f263e2c44b8ee89e9f3e3c8b7910d18223e2c23f8ee88bdb17b4788803b00ee3e3c7a882451f1a019c60a85231e9d057e0af81509e9f3e4c7c48f910c7e49c42108ee9113244044cb8f8b24361e547cc4997807a3eca01dcf131e2217b47c6803b23f63d3a01dcf8d0bda3c4401d8997014a04748dd889911424b147a88137243a305432681c700d60fa4294816f02ea08240798ee91f361fc496b803d0c523e2a4cbc22504a23e347a8899723f730542918f9124663e1a4cbd2831f1100ee7898f110bda47ec05281371ea2029408e8f8d1eee3054291899707d2019c96e91bb243a2264450817502de4b1410480f31dd23e443f8803b007a159c79c85091f1547ee78885ed1ea2019c1128f931f1a3ddc48f91c911c23e5c1868f9b0cae44cc7cc879323f63e42973c30d23914b967c885251f354b8e2e583c503614b860268629082d4b7e37784aa9e2347ec78852dd8c8219347d74f119e223e3a96bc6530d054a0e18791c890630b340a8482b905620c292ac7130cf948c63299284a4270b440a85195a32a3e2289bc03d0c7e3ecc9188422912f00f47d9863f112d438e45c88909f5b3b7c2918ef09f4b18bc95e4f7b8a1e4312788cf8d08623e42777c5cd03613b9e23880b490370f0c87145ed9f1e01d47d68017006201340238eef1f4a062c0cf8f11014a04747c68f1301eb01ac90e80f5224e195410f829d01f6206c40e9101113610842f686491f523bd423f83fc81eb01ac7738f7b226e02a407a8fb190362074880889b1f574a0c1fe4f119dde09247d68097044a01d400b818f061a062c7d28047009a3e3c7c691c91e2249fc89b8b570b961d527d2cfad009a3e3c7d292331f1e3ec42148faa9ddf3c4c77780a5023a01d47d680170316067c7c7804d008e484c01884ab24aa196410f829d1f1a01ac7c980fb0c7e207444d8420a4ab3e34035921d1dce3dec7c080a91f66206407a521d80d648748dd4eef9e263e3c03a8fad009a011c00b818b033e484c04b8eef24aa49fe0908ee8a4ab484c0358f930c7e108490ec89b103a03d40548ee8a26f3b9c23f8f7a9ddf3bbc0908aea9f5b01d405191371f5a09447c451379f5a01d405080a3026e44dc90e82451f1148761128f8d1eee48748e48f39061a450a91bc54f1829487696b83e91e263ddc77481c723764724054803b11420c343fb813b031d485e23a84aca42b185c33652139f2610fc7c55203a35213328e4d1bb22cf48bc91d4fb388fe46027d6c075014601d47d68fb30492028490191c9023a12ac32891c522de08947c78f8d0ad24b5c2e785df037212a43aa818d03160fc4239830d0056159c8b387010cee133420b860f116a1464426918b0e4e48ec21086491f09480e8e491c522de3e4460a854f0a96305c60985bf0a2a144c3aa8627082d3ece7d991fba4663e728f5c03b0fe1) (q (ReplayFast.packedGroup 6 0xb02a0fc26f057d50761f783f1092d506e2d9932122c21752a0cc5b10b66368aa0bc0cf005d505610591e904b60e4438982baa6430ecc990541388da502c24b54118bb204ac413c82711c9503e042812e9ef706747bd849aa81b19bc22d540b8c663dec20c940981c20672a03c58d0b1214faa02c1a7051344642ea428385120dec1415403a15642bc1dc93d3034e1b4407484b0a803170c95a84b0a7ff135c2e1855f27fb481429e875d02d6481a9fdd0691da210bc83c53f984160af29fbc10509554fd6366871aa7e70e6c9d453f18c5a1b1c3028758858318d40fd42bd85820e3415e53ef82161bbc15f48d38b324d0446953e5a7ca094a9f6c20b06954fae3ed93e98dda4f829f3d2d505754f9631581faa6531f04994934b86be4d2a9f1c65f0f354f861e587d6a76b1d041d186ab0f66249c494886f10be4ed29efc3db0f814f7632d821ca7b7166c44553d984c224429ebc4df02a14f5603d821aa73b4e7449353d3877216ec3e153d18cce40b29e7c5c522d94f3623a80b4a45717fc91553cb8b421eda985c2612615473e3d38763058e473c3e053c9841a08541b853c78e5a138a9e2c72f028d4f0e074912ca78321dc42d8280a77f4ee415553bd8b9245b29ddc63103e94ee641f8868a76f122c2bb85d0a76b075c140838705d54ece3e38346a763195c37f53af8b2e15542e853ad82a613ca9d5c69d27514c862d99320a753098414247b98d6616843dc53a78b42234a9d2c74b05d94e8e106802ea7431bbc08584aca73f152c39f879ea73b22fc279539b88ea040405a5399842a47a29cbc7f511994e56367909ca7271dc43bb93918d7e1ae430753598b6e4d629c7c3ad0f814db63a0936ca71b0e843a587b4a71722c448c538383c60b3418140d581aa4e0a9c3c26902161bf49c3538984d24e1e1e582bea70b1b6c3e15383819200ba9c0c1e304a54dfe1658306a6fb18bc20c537b914a24aa9bcd0d90f694dde3ae816b06954dd61088344a6e716ec991537187a64dbe86487b6890b4c74242536d858e0bb29b5c1fd06350bb61d082ed0f694da6439883aa6cf087437b84aaa6cb196410e53638dda0f2c15d807b057d4d8685587c2a6bf0b449aec4db02a14d6e1148fc69237201448d53598ec21f029abc2930c6207e29aac6670e194d4e48287b0a6a31a743db534f83c60c129a6c4d70a794d2e3a2879ea69307fc18d534780f600ba9a2c6db120d4d0e25e8924a68324ac45885d0a67f1b0406e8296920f241c3e14c65876e0ee4632533d8a9e176299dc3b90f8243b685681a685db43b4176533992664cde85a888aa66b0c24999c39105294cc61c68294a65f167c39f87b4a65b15dc245532ba1ca1ed2994c7ff12694c9e45f84eea64b1db43e0532387664c863b187c0a63f0b1c43b48c7918e24e298ec87d12554c6e49387ff0f454c6649488af09154c5e149931584da1b12989c62d0ea6181436241f380aa07ca7adc16b0eba0d2274fc20b05713a2e411883c9d133d6c745807100de3a22745cf5b1d3e01b47454f5b80c2018c0328f5aa34b018c21c864d0116469421153118c56012c0fb529d8c4e4a7285dc0792175051e0a382d689fb01ec27e529d8ca24a72983c4bd260d4c3e2e087d4a61b18ac33f40f780f603da985c87710b60a12984c05103ed43f687e81dea60f223c1fe52f98c6e4be2982c07d06620882981c63700b2106a980c273072d4bfe34b8272a5fb00dc04552fb8292138a97cc05908314bc614583969f6718f47d94f7b80ae3dea79dc2431e754a9617d81f88c430b9431052a18c460ff2310c62103bd49f62178420a4f719140198125234d49e6237869aa4ab0b2c1a451fb80fa3cea043c64500ca00cc0928421234a021a8d7c06d061e081a8b9c63503f1455602580a2a1ef18ac0fb4fbb89ae49327dac0430c463ed41718fb7912a1fe40ef4fb589d20ffa7d8c04b1e313eb6291843108453ea632892549f4f012c0504f5580960a6a7a9c623231243dc1ff4f3b8caa18ac77ac221043e07e486781f69de718dc0fc4ef18c6e07da776c5c324c13bae025809e9dbf01cc05049318262027a250c06304624a9224dc49b0b06128244bc6c10e352066886846d0afe129a27ec2b70277196489240f7856e45ca07ac4e10e5e0542033c50509f900ee03792a0801b196c8aa40099e2604ec03b8f8f112e0924939927f0276225c124807724e6195410f829d0076115c22c84271f1e3e34035800900ce003477880a908fe00f47d8400d80ee092432a821f053a49cc033806b04420c3407a8fad1dbe107c44d889d103a20cc07b800d02f103d603580a9007a03dc7aa881d0a46226c20f406780d624c40339279083d00267c6806b1f1e04ec44b824900ee49cc32a821f053a00ec22b8459084e456489384ab00123bc47da80a90c9249f2004c06b1dda20648f3819f001203d440e803d113648d477a481990323eec775481980d602a401e80f710322074274889b246a3cea776c06b1dda49ec7d449319f4e148c7a94897827601dc01d84271f1e3e3403591fb048a490c93988971f6e3bcc32481210152108444d881d01ee0a748d784aa912f3e3c7c6806b0076109c8fd813b00ee0914939893108aa225a8fdcf8d1f1e04ec03b803b084e4bc422a91faa5ef0a3c97ac6931e292066054847f10314bce1dd83e49f57) (ReplayFast.packedGroup 6 0x55862c684a6aabf36ec9d38d02aabb16b424b555b8576553415f55538596554aaacc46f08e209caaabc7752533117c94c8462aaab0f340e150f181ce475c87881b0aaa70f2c3d587770ee23ef68708fbd072d55461628391063607f416155478752551aaa7d54f29e60f646dd8881216a520aaa7c39d19e6340c1d390d92905553603d8220aa973bc418453938dd617241e393930fb14a5e94b8c08aa930dcc0f18256aa73065c14d5297aa72070c37585c92a6e1b043d583cd29161f6438a84ab21c2043c08a811903524a5c1b381e323a6095c04d802f059a056c184815109b64aa294bc69d073a0d441ec8881216a1edc2ca85a10b3e36ec0b28373033a0b2c94b5547874e3482aa2c2cf072d550e1f7845aaa8303c40d3463988121d3c31c553f8bee17cc3c1553d8b560672a9cc6eb0e3619d433d866f0b9254dca9c81c2aa770e5c870826d0c1d54e62e487ab079a4384a8a87d904da183c3b88372aa6f0fc4253553580fa23b2a99d0d5238154c60b294e6aa5f014c20d552d804a063aa95c72d0c1d54a60398eeeaa4b17340e14d819b023022a8fc1ff1f9952fe03b821a9b030d441ce95250d3a1fb4a8f86cb07b221fc440886510ba42d43d987b70e6a16542cf926906ce33c480f81c3297e45ec6818d811a721b441d3826127e6048415554bf88060594a10851903861364a4694bf22f5549e0728dc2aa4b0e741a887ed2a3e0f6444090b5206a5494a7086ab1a024cbc2d6846d2a46340aa92c39d1a1a53cc9978dc329d63732a91c403092d49a667887ab06e6070c16583c70b9a52348bd839724d21a5c0d89521816209caa8fc39d06a20f64a8ec881216a5434997951b985a54662d494e2aa2f157c9a65515852a544e1778396aa2317341e687d8aa1f05940ce550d987a542ea708c22aa131be43075507a2f6070aa82c7710c1d53ae2d494eaa9ab1acca6a5503a91a070aa80c26d24f153fe1d390d8a9fb19ec38d54fb8b72069aa7cd0af29ef0eac0d354f581ca0a5aa79c39d274e2444496838129e320141eb54ef878a0e5aa76c85f27e553ae2018f1ca9d305d42dc81a4a9cf078ca448308920b1aa425e890529c153962c68496a9c70594072819ca9c31aa49e554df83d60972a6ec26f1d3d536e0f5860ea9b30b2c9a754d78d5640d2a6ac0bf0509534e155886510fd53460cb8302a99f1b8c373860ea99b078c12e54cb8b8612b2a64c1ef28d709a414a544f8dca1ba43075345876e4d12983c4c3260d3eae2148faaa2c71e9c8b14321885a0c82a16c43328d5502e1ce942c9f6710cc7d951fb848647ea89bc433226d4ed6319940aa70b0edc9c24fa588da3e92869c5b121a54a3632a944ea4fb019493e523786c24ed2250c44f0941021e21a80869f5b01bc7d64f5380f24a323d4c0431ea506562ac9236828706540a147258f521c92414c3eb105111ae1f5846a8fdf0fac3f747fb87d61feaa59c5bb29654c961d99324a98f16fc93054c58b7e525aa61c5a525794a8602192a0a8cf195ca3341f58c6a07d29c6c59f2719530603a91e68f730e8c3dc400d8a6a003246bc06f11ad432e1ce90caa957172ca55524b8c66492a778c0591de14c461279310a5c3115c97051f380b247caa5fc6570f0552f61dc90af215616eca5981a50eba05ac29f54bb8b3212e42eb54b9a272494414954b782c60672a5ac92d100a451aa59c3b90f8147a610591e8a64b16dc99254b18b820f1c3ea54af87360f42a05c4130b5a502aa56c5bb215e42ac0d283130f8152ae1e48119036152a62d985d49f4b3e9424c54a7859a4d1aa52c20f0dd243aaa51c7dd22d952863f68cf0a93f0364867949d8b0a0672a4dc7ed22f552660c292e2a92f16942f5452d8a5a0692a4ac35707b13a2e0d38e8b0259524e2da87a70bae458c46c86d1215e474407481a6a9231754a47d1610f81434e2a490d29d3f0f0c74f548d8b9a0f343ea548b8dd645eaa44c391290f078c14a534785760afc0559346a90b4ccc1825483873a4cbaa40c07b23a551fe1e08c00a8fb015c286937ca8f7173c0e15479900e069aa3bc3cb0dda1f4aa3ac30302b64702a39d1d51ce53bbe1e68eeea8e318b4a2543218072185c31f808b10162024880918b07fe152ca26431f86420dfc18f524b80ae492aa37c0430c460ffaa36c5a908da3eea91fc62d247d51ae0388fb2a8d34404a3451aba35608122f7c0230bdd51a630b83fca8cf1a3c3e387110dfd442e88587b6a8cb43fc3db546380f612a2a30c05128c1515631294549027014c22f40c190260302a30c631052207daa2fc0730951430e8619188908b188c0218845231151762dd81a6a1c7438c1fe545ba1620f52a2cc85f1109515e32b834ea4f710d493d49178872245a8d2c5232349515638a867ea8a71bbc15d5451848619fa99dc5bb2675445688a86c6a34f19148d3544f848e19fa160c055058151360328422a8971a3c8da544987de1182a23cb9f01363042a22c1ed0525510e2fe86cca883109c046543f913e23faa1ec59b287716d4a02525980c24962a1cc655043d50de33d845ea86b0eac1ea5433885e469a0fac2fd03e950c635b86bd0c1d50be317862d0a2150b62cd9370a857046496f542990e6220a34ac7af0d2a164aa13c1d1039e0ae2a12c17d030600baa11c5410a8a135c2b5542189ae157c28942c18602)))) (q (q (ReplayFast.packedGroup 6 0xb340a28302ac130e441845607873a1ed2b02c7790fb1580e37587d8ac0353441cb511b8dde446aaf3c6d12bcd57fe783811f1e65560eac1827eabfb5674aa055fb83c60a6a8afc6f922bd57e63568dc4abef1b0414d55dda7e60e6c42e95dca8b3516413f4cf387b20f5c1ac839b19e557d61389556a81f12dca0755f3aac214f22bcd0af01e20c542bc81a6abe307a418155ef83d20c2aac4c3cb0df20aec32d95109afb56246be9510abdb0f342e693652b125442133c2670daa0aaaaf5c6eb2b9557a62e49260abcf03a493055e58b92529e37584a682b332cc0788c5482af0e2c1c894a6800b05640028156abc71bb4ab255e1a966577e85681a49eb752cc7ad81a4abb7172c37795daabbb22041eb55db82324982aecc1d32a4952b61d694aca7874f4c9e1945ca2271bf488955d787160c0aaeac7af04da0e5a18ac193215e219418a8876aba71b44ae8c0e91dd9573e2d685ab2b3555062dd9540aacf559c09654ad924224b4a568888ab2356446a0550581ca5412ae6c397060607b48e055cb8b921f5a86dd0db10795726095880310c1562e08a958aab8f1a7439a94848f9b21c443281ff06ae1f32ae2c07304a5570e1da81a6ab8342d43db52a3822e4a8aadfc2cd219955de0899576ab7b3f847b8830f209d56ee3bc8348ab730a8460440f5859a056c0a8830701ea56ae26d8750a8130584a0455a59e464f547df558383aa0c0a9e5c0f1076a53ea9b3d3d526cd334e2c1819c8f9b4d241c382a485430a840e14481a3b2004c8eb42a1ab4a31045f382f10f9a56ac37583cd0b9a1eac24082a1072e4294255810f04e50a86ad083cd2a8e0e741ea887f0b9a1baca8895890f4a0b141504481aa8e0e74ad083d5110242d443f83cd0b9a1baca8895892a6e1e94adc84810cde129c236839d0e36560c669869d279512063d5839721c2551c1ce83d5110242d413686eb2b761c9c8ed8305051a0a2c7f58ff11df21204ab2959aab774e44abe860eab730b141e695a10b9a1baca8895892a8e0a861508bd2ab6f1454716c7350f690a867f98e2d1f7e0a8443b55b5ab2a183c3a895b38b564352a68c28b29a156c635f81ef053156b603e821eab571bac0e183c705961eac2e695110eee1dc4a9b95ab2b5956be33a8464ab5b54dc8708bbd2ae211b493085ad2862125c08a810f0b2610142018407005e1d440a48306ab570f1c16587ab21c20e5c9c9826d2afa1242ad4c751060d569e0ad8161005d56963e68c410dda070cad1c119095556861ac8bf8ab3f0e4415d55238b52548aaced0b107ad56663a78490aafb19d438d5571a9e6308aab7c73523b5541e85881a69f6f0d8c5d247cd85e22f9c620957d0fda541c3f6839d0f9a551c1eb8881216a55c4a7095991f6e55baacdd4831b7556661ce95472a3b54741eb55938d1e0a52ac7c39105ea0a4aab8cd8906b23fe23e6d58f0f9a1f3c3f687ab0ee230f4ac99571125a20148a38ce729e61aac7db9034aae30e74a7095711f6f109c36590ef0c2218c420286251f6d564e16590e1072e09b432b8427073a5654ac99597925a20148a38bd2ab2b0c1418381ef033243543075593a9c21cd447187b30f6a1a942ca90d50c1e07bc3138fb6ab2303c464d558f8fda540aac6c15b09c5562e087802eab13088c476807b1ddd560e0f1825504ba02544764d7d89fa23b403e81b099a735f4698958319a5561e2d692bcab0b097c1cb558383fe0d5c7df5581878e55fe2e487d4aafb5284620557b986a05d45c5557987220c12abbc10d005d55d61f884b0aae7167c3db50dd8f5606c40cc90dcaae340d43558bbca1bb509429b90dcaadf40d47fc86ab06b233caab6c305060e01540fb4fb79f3a3fe4801902d2542010c11a8fb6aad71aac68055699b8653cc68655638dfa070c889c3cb2225557e0b285ab033a0a44185555788e61a6a77ac26921d60afc86f8295039e02ac03d81e303da3bd486686012a4b0b34017541784d216b407290cd05320bd40ce53bfa19a4384167860ea52f16842cf8dba85e30bc46044d818b52100ca72851090270ed49df4315854a0c540d046b7a15e069a178cc4117ce360494b956305e21a741ce835110261adc35e86eb2a4a1c541ec8881216a1edc3d985950b3e1cd40e187ab0b9a0f34a8890d521c243c4248955706e6026c04a8c2d0806059428c819d09b6505aa92c71f0cf649a2a82c5ad033943c62d690e121aa183c167872d072e55642c9481385e21a741ce835107b2220442e90b50f6e520c2ca85a12abe34c4680816527e602dc0ce42f1902655ac37686bd05e21c7a248c7772a090bc61e587ab0b5a438487881c30b9a4354a9282f1033a124406780e1092a164c017845b09b6137c2b242f1a1c20bc40b0815b072e09bc0175525841a044c15e50f18f560dcc87887c921aa554a878d52522bd204e37683cb06a21eacab483670cf6553c0b285ab038606742e6915f21e2026c409556987961eac87086ed06a255a4ab5c71519e155a634e839d07b2220442e90b50f6e1ecc2ca85a10b3e1cd45508d012abe05940ce80b728c20a14184825f059a0afc9a392111025559e4018886aac731045f38d81252e172437592af2ac555962e492aeaac71bac2e483510e360f644408883216a1ffca41955f02ca16acab1875d2aaa1f62ab1c65f0f421e742a387350a2a) (q (ReplayFast.packedGroup 6 0x59e29c83e5023a059c9368cbf0596283432a965f043e01ec7984e879d0e3b740928f28941b059c29c8bd3023a0f949368cbf0596561403d807d06922834b358f1eab0b04749368cbf059658fc10f86010cb619641a495851e1e58041cb91532382056c0ce92cf8afe4b3aac2c16b03fa056462a83b5034220f443395951bfa56141525595843e196408e88ef0b8647da65fc1fd043a4f7410d93d50caa01f45e98cbf23e359ac8f84f318cfe3c8e38984aa9e3f3a1c78f8f229e1f378c71782391c7132fe65f81591e1e56941898f309d0b3a1c74281211d59059e29c96410596590c29c9641059601f40d481ad02f6087c2ff86010be61964aca95cd072e47040f681672c171d4418255b5ac1e2e92acac591096149b603b9664a3e33a1cad28f1f84723cb229cc3e50a72078c12982552b32078c8f8934f0606189c0cb816502b6435c14d875103a209ac38a85ff0c163c7a8f8d59903a60e44166948921ae189438a80e5019a1b1430385fd1e3f00bc04a867c9d6701d40c44dab8ce2183a507c4a90eaa49b229ccbd3023a599c16583452c220d1c1f281b5141a283cb00853900f2061c78f8dab1d4e58ac08f8ef89b573acc6d591f09e3f3a6c78f811f1ded36ae116822f1b563aca507d6731c5d14e616595d52c7e4384b0083972a1e283c3b9877b02fe14e48e085f92b69283e0c591e72c160c1c0f79104941b0b2caea875d141e28340ac8c55267633843d584910eee1dc43e4960103de59c4aca4eb3845a3a1c1518eb2ace7386c1168de2ace318b414d566797a6599c5fc566f8ca61f62b36d17d23b20a5ab33d667174959ae0788b8aacd3170c253566783fe0d6c7df56658a3649cc04f81ed0606598e1c88292ab33078c02480472b3159863a88308ac27584c75255f38b8657cab2fc1ef0c4e0c12b2ec3970b2202d2b2dc65b00f6087a6e6cdcd171559660399655013d1f4e33f91930ca61f4ab2bc6530efd595600a811a9b1336245e983af2ca536266c48d20aca730f45c58dcd188159462718592ac9f16e41dc932502ea577a6c4cd8918ea3634b26c3b51b99592e1db9358ac930bd41cb564783da0c2ab08c0752c22027ab22cfd71d4a08cc7c356438692196c10f807b243958460f69610ac83086c9ea807d243958fe0f68161060558f636887d6a6eb037c9ba563b80ea063ab1cc65724561dfab1bc23b181158d6411812cac6721cc18f5631808e0a4ab17c11905711f163ae87c4ac5b3c8c8a98396ac573c8c1cb962980f245f2b13c269057243ac07486d10cd65172b12c6550575565e0f79484aa3b37346ee551ba6ca4f743e9550d80ea01cc0d854f1802e063aa5cc21705751b96a6486e50dd2513ca0bc7ad277d4dd60cb80cd2a4a0c0a983c303252f065c86b518584ba0954856c07723a53dee12a813b80ee04ea6e6c6db2a8219ae85693d28cd306049ba42a18c46010c983423b879e08ec61f423da9e224b211dc39d04760eb411e951c847708ec13482d9023a0a8433583510cd2078c14a962329724a5a334c66b06a2047416c82a104760e7411e83d91102221485a86688cd7047416c82a1047609a411e866b03c60a5486b80e501be461431286c50bfa19f2335c66b125a20147db83d88cd708f43354669900230f45d28c412a1a305c3d583cb282e19a4261869d0e1908ee11d823d073a0eb4a8e4dbb8b6e4e1242cd4831b9908ee16c811d054208ec0f1885905960d9c9a7830302ca0e74acb87350f6a1ecc2ca85a10b3e1a746dd80e51ef5216611d81e3047a0e74aa3951b06a20f5c44090b510b1546eaa3823d073a0f4444090b50cd5538e08e81c290b3543407285ad29c630b42cf87b70f6a1a7439a9579052d19ae1ce950d2906546a11dcfb7023a0b6415080a5047a0f6444090b504761fb43358eb7010a2e9211dc23d07b2221442c811d05b20a845e98c3d174a2fe460b81ff010a19a411d5623aa0a039417d8292ac4309a488d54c98d7e532294bc2950d3a0e741ec8881216a4a5c3d985ab02ca1cd428c851709ae15a211ec11d047a09a4b0fd11b03854a5e149829501ca1a7494b87b6a2370f2488d561d81be0a4a11ec23d187d566686b8db987220c0a11ec23d1b720e74acb836703c60b2c1818165269e1cd43da87b30b42167c34e8dbb20bb0394afd4db9ab42551c11e839d07aa220485a839d290630b42d594e302ca308c2d087b70f6a1a7439a94e6847b08f43dd8ba520ba04743f38db9014a305c0428eb69b732f4c1ce83ad07ae220485a887f215642bcaa08db8aa1f16aca874e2d80e648726dcc3ad17164d64a4185cb186a30b40c29516847b3edc1ec8fb7023a0b641508ba5047a41726d9c5c3078e1de4b014dab8e263ac2335c2cb073a36e43d583c729060e5c6d985ab29c605940ce8dab051616847168308847b221442c8881216a0b2c4dd89b71882305c3d583c7010a19aca418397047a30b413686eb0b9207540b287d92b320c2282ec37320b958569b29614ac3701f4a0056198026086aaf6c0e52b0d4176af6835720b9585e8e2853ca0bb2e945e98bf903fe1eec3f387631fae4f7482e55ed86e657b2b0ad3d50955584e74c822b1db157b61ab811d05b20a840e1811d014a2f4c5fc8ba51882305c0ff95ed010a3a72b08c04906050d5e5fc83571749583e0428c16ac1b17341e68d7cac17) (ReplayFast.packedGroup 6 0x34e4521950e948b16ec1dc8cf69487339c5228a43032e2a2418181d500a207dc6948d31274e47e4b5a4d95ad5a2f4a6b7c921265d34a60cb8a890606090c69494cf1f061eb41cb4d2988da129c38d858b25e933de85790ab1eb52a1e61f8cf70b5a3954b15816729c645eca468657079a17343d586f121e211b42fb8593150e0b2c8ba8a8902ca5632543d681150d33de0b38a872ae22ef2544c3030c6a0c1a543ce5502ce58ac69495ab2ca635bc8bd948d079a173467b8a8715121eac2d68d9521de17dc316863108da0c2c2c9816102ca056c271958b21b936566d394d71b4935be67b8da71b4a1aac1d182610f4a1b2c6ca8e3b017e5a5ca6a8f010e6a216c0cb8d6f060d56aeb158e552916538aacdc5c92b071bac95751078eba151272acc4117a656ac0b38bbd2d1230fc1cd8261076e1e9cb5494f310fe220442e90b5220e0b1416588772b423952883c39b23b6566c2d683052b06075488392bcad1358ac60455ab988230fc0b3962b2ca62f4cb5d95ab187a1aacb5e862d206956ae39a82612d2e0e8c1db87a702ce56acb54887f1102217485a87b50f66573c2b9869d10ee0b14b5792bd2b0702dc0cb9582ab572a245438d950b5a172c236917f2d1256aca878fa50ea156ae0d485ad0b9611b48bf819701c2562c166830302a218d4ad5568988da12b43719688ad7b1aac36d903521de40dab5dc73519ee343c5158a291a220ea41ce914710fe220485590b50f6a1ecc2ca856d0b42167c34e85cb0f86340468186d108da543c0b284ad092e03840d4958b09fe20c2334c3c50cd15ae616591daa9df0b2ca775653a9c658aeb159652ad630c141cb81d504be0a02a6dc16523b60c2c16794daaca75ac40da8bd3193e594ab5bc3a3265d5ad605f86b305055ace12a825d00ee4492b46cc9f02ce2ef46208b8b2d5a0984aa080f1077620f4acc88672d195ac65e981b52d160f941dd96acad5f30fc5de8c2304c25a5ab56cc4117f22e2c3b180f126754bd697a8396ad5718c48775699ad321edab54c3ad07ad5a9e03c8188ad4b36eca368d06ad4701cc04f56a18b8e06c26b7c2c5059621dc1d78d6ead3f11f4950569d8b52125ab4dc6650e195a662b687c2ad2f0e8c3dc91f929a95a562e3818503615a4e0b38bbc9b1b0ebc1db8d8cac7b0ed48578865034e0aac2d7963cad230f04af5568f8cb61dfab46c1fd05491fce3f9808aaa3b377ca8e8c9c9d3b5664aa081fd1d395a2e1e087dd07c95a0e0ff835b2b494ee611a8fc6993f0ed41db8c9ea6030f04b414ea38b2202cc23993009d3b4ee41524e8f9d3a3a3c11a8ea2ad1312b4373860f28625a1e3198496ad0b163c2c28512ad071f74af55681ab423fe2b3fc5cd21a959be328966eacfb0fcc1f78518ac831d94269852d8b7214b29add6411f264d6c758567b89be1512b3cc45f0ad55906b208231046e3ddab3bc1ad030205eca99567580e601dc15c5601ac0259ce1c882f705293ede7db8c08aca7594c5e9567185220672b35c1e329120a54a68829aa6634cc41f256678cae1512b32d2732cbd38b678c8e2d013d597e75b8fcd04523e72b21c2ef05195906748822b1d3558de20d930300a60a4ab18c1ed2c3958be0f69630ac570f041f2562786b62fe2b11cd452b3231b2b08c6590dfd578632a867eabbf007410d55998b760ee416583471e3e1b963ae816b2bc1059e0b386e5077a56561e494e2a60f033405a51f18da24f4a77ac76126751b96b1b816707ba059c1c6838b0dca059c1dd8ef503fa08749ea94bf0caa0eec1df8ba523e22f4a77ac167071a0e2c372816707763bd45fc5247a722555c3074f2988da59a277acba502ce0f8479446e583c64c1a11dc3b90b76577c9e94167ac6e059c134823b2b2a588cacc86e50be617f432c86550e3e1b147228ef48dcb0dac1b282210046073c134955b0dca33c437a8ba5248e17dc0f7877f052a4b9c61e8bf90cce42843b18c40ab330f8cacac23b039e059c134959503c6435c10689bb26e956560b383e50476073caca8217219e1eac3f194c913765662acac167036a08ec1f282692a521f8c37791d12ab603a432d959517f23104ae6c3b128ba20fc49c9372ab2b565464f5599a19e1eb43d7860eab2b315463a835b0ec63fdaa94c6fd252a196caad5417832e0a4a923d417236908ee11d952906ca491c0b35585885a3b1a923d0eb0dfa491aa94c16707ca43ac37e86ef0fc5491e9238c40aa2f0ee4b13524797f2491c5c5547580e65992923c3b12c4d3c7e16583448477059c134962e82cf08ec0b38f1f248e3022936c5810339491e1b5836527aa59045e983e32cd63cca78fc23b1e3e30228cdc0752a51431e0cb94e69e6312f42454f1f82ce0f8c1b2836b1e3d3ca6a8f8bd29e3f2e945e9951f17f10a361468396997f57fc75b4a0f808e027a0b3c23b02ce302229cd58b2439059e61f853902ce078c0da8a0f059608449a783030e6a58fc0cb81650332056c86b829b072a470434e92a9148a27ec86a8aaf069203c42d7859f02d6068c41b87b0941f078c1f28cbf04ba1954892807b1e3e0c0cb2f819705361c543f185c9141d3c7e0f18cbf04ba1954892807d00460e44167948921ae189438a944b01ca065c18590c7247e1f8c9238edd8f061f24a8b4cbf83c6073c03b9599224a18049ba90d7072251d2506d19b0f61))) (q (ReplayFast.packedGroup 6 0x3bf2160cc3f000a0ef41f282c10fc61bf417b8005077a0f9416087e30f56438477185ab2a1e05948ed8d452cfa055a771c2c1000a0ef41f287e305ee5a4c3d583a321c200140b389bb187a30b4355873f265e3fd481889291e121b2c42f80832d62055c1c882cd27450bde00283bd07ca0b043f186fd000a0ef41f282c10fc61eac87096931dc60e4416782bb05ee16ac3a785c9252a54a486a865b2b761e0c2398fba85ef00141c882bf01d20bdc0b39225241a17cc313955b04ba02041d18c3d185a1aac997902f205624a438296349dc75a4c39a8005077a0f9416087e30f5643840da8167247a0e5c12f826f21da3b8c3638f632a1e02dc61e95ab87461aac47491f9a3f21eca7b1c7511ec61c9c93cc5c50fb13b8e2fc8ee29ec706345fc8b8b187a30d435581751ec543b677c92251e123fc43558c3c9e13589c5d24ef9aa1e059467b4ee39eb62a2431a815b2b8a00ba160c00505821bbc4dd8005077a3be40e98391059e56ac15d8ba52ab6589c32a865b1dc53be6b4589bb000a0ef491e8307060a05840ad81cd1df207acadd826f005e083495182bc9df30c140b3956d174a43dc2fb85f32c4e1dfc771cff51fee1e1c7f742c1800a1bbc16042f9a7a60ee42dd90ec858306d4b4589bb02ce2ef400283bd07ca0b040e98391059e0b3417c82f7057e0aecb07807b22463be4107877f24f258aca87920d0c5a3c2477195b5206558ae9a3804704ba1c5433b95f52be149e61c882bf057601ec16681d313761a743598c230b5a020c93c81572c593be615f82bb00f62e94aad96270caa3be47c48fef24e653f611b8ea6858326ec0b38bbd000a0ef4b158f5b29fa05940ad8199032e0b04ae296532d1218342fd8750ad1348f4017826f072e56ec3168e3caca71a7435992bd184558b6017826f08e256ec319849eab8b0834ae282bcac57059c0da8bbd000a0ef41f2811d174a589c717839704be244461180832c46065c1608ef91f1209f47f887151fd63fbc090822b2c5a3efab11c303151207daa7ec167177a583c18181d5039a2a2400283bd247a1cd41d195bb29fa0a1e12f87b323f20a1ab07c0b7017e06742d68c22a9fb00141de923d15120c0c0e695bb04de3d6c0b38bbd023a1a743598c230b5a0674af8874d0336039ca7e9412abe3183caf7c6710e3556ee74282bb041e183a9d1d2a305724f349d155b586262fe2ad5d5ab07220b3415f92a302c257baad5cf5b247a0c1c182815b03d64a8c307820f057948f63d7923cab1b1f8c3d587c7072e556615883468deb1bd437d860eaa8f135c2af95458b52100c28854098c4a19fc97fc5fd0d8d0c5e85591f10f4e0ec40c990af2156517418b80e910ee097c15f519b830205ee0bd802ea27f0464a558d3d00fa0ae277ec2bd283e08540174e9d84165662743d1e903524fe218bc3b30b7652cc18b81a49d0b1eb4aa24d45809e01441854d3d857e0ae469cc659044134462d4913e85e3047461f82f12b6933ce05892fe99673a14743811f02463bf2423d35918691e7607496948af31e7432f871a800b30fc08e8167196606d42bc800506ce0d4416c88470f76173493482f10fda33cc1ec8881110a42d4411969329e62e9461194832c1e3a74ad54d07816e543a679c82d1965211e0b38cb3036a15e400283c505960d443f38e45072e20b41ec887f110242ac85a884719e653cc620964b2b1933ce1e28d112c96520c6838d030b965a5426b85ab1d46164a423cce71a8a53cc1d69359290634c4ae78d3d1a7255642e3913e905b06d46044005987e15e465981b519e61eec16c811d05e20012358c20302c209fe023819c8407466c05040838b5a5022002c1670af20d445e987a506e60894b0685cd05b230245de89b513722fe460b839d2a8e0f44130887f11022214488885d216a208c6119483185a543c0b280b711d24fcc13f8c3d0d461ac4ad5808303be211c3fc882d000a080a6ffc5cd255d080e79e8dff040621dc16485f0ab57049c074846d0dd612b2679ccf3187d363633d871e99e731045fc8cb3036a2f4cb498261122236343f381671c8a3024679887f110242ac85a93252b19375ea368dd6ab1b308c61a948328da30b2ab8c1510a71547e28d8a0f0339546e091901e996715e40b3811d03860dac1ee83e32ae232cc2bc811d03860d945fc8579023a070c1ee83e306d60d94a8d8ba5023a070c1f1951e9967350c6738cb32bd617246a0916d0d56199c81a92e7205955c62bc811d03860d946ca46878e4e1a1c3a8551d879a0614add52f589ae146428a855f24a143c6463852aa1bb137c2c94f5b82c257c271dc3db150f0e6c1eb4a43a15e21940d082a502d607f41a24579950e38ec2bc87ec8f371d743cd4579987e06d452183c11c762f4cb4983a304c21e945c58c3d0d5615e442d892127524cbc74ec0b71cab543c6164579876a03c40c990af0af221dc9e581a117f20b1461a816b2b7538ee61f8bd3148638ecb4982611222173437592af184538ee54387dd29c5369e0e681d30609290e5438a43036a1f9a54fca9f154200ba694d0d50b5a2a8267bca8926120c0a64fd1c50a89290e5438a430fc531b664f951c948704740e181671b2a0eec5218d0f1a86377c64e8261193e31b2521cd952d1a290a636c0f11d39290e1dd82cb02ce339c6368d452c460e8c5228921265e) (q (ReplayFast.packedGroup 6 0x3fd488a8ff0854f07f4153487b90f624b43d951158c5a4452ac6c0512acb18ac0fc53898dfa4e22aaccf0724023e72aa7d0af21d9552e3ee8cf09c5b42bc8558a4507224f0a156c0491c590aa6156838105511f4e31387d2aa3718ac14d4a43876a290aa84c3a707a94da61de9368a7870ee49e1536984d24da2a74c3b129d153c6490888aa6d354a437e90eaa27f0f2489f4ef380b23bca18ec1750b720c749b481a4a9af00145f3545d8c4e1d4aa0fc25f10ed4f4600b801f013d4ece0028d672c9a358a8b9c05122e54e8e6a180f119394c761f983ef0a214b3e028804f060544761e4911ca4d31bcca84511ba23653c407352258d2212c2896c3bd07c9446e00e801301cd443e2dd83b9034943b61dc945ca05f19bc22f502b884e4a827b1cc2d0aae305a77ed5a118113b8e90591869d4b122498e93a69d0f1bf4ab24d298b864352557c6ef24c128ae0b2954b0a3121461178ea4908f1acc6e1435784be44b2178c5cd023209e623686fd095905ee13780cf1dcd059e13c87b2821b0d5c60440fd8c56189c185400d8b86585a002c00502ce0b6408e817b06a200341b283c306ce070c07e8bbd187e0bc460487bb075a0f6478494f310fe4384855810c81fb059c0bd800d06ca0d9c08e81c3000a03f493487ed0dda54441998a2a81fb04740bd800d06ca059c1b381c3000a0f0c3f380fd1d6d04364dd8c23108e061408640fd823a0464a5585cb1a5238b43aa92d9009601343658f071f3a400c81a827d09063402006cc3f02f62abc1b9811d038603f43f687e71812001437695110b9a0f241a88167023a578c08c94ab223628acaa7941f072208fc2d5950f02ca039c258830900a61634006851281fb001467880fc84e31a74368969881fb2abc0bd8351023a070c07e8c4102ce30241ec887f21560eb400283c91e1243841b981192956172caff819b032e43541388bbd29e6213c04180cf284a211a427c6cb29ae370a138d5db22361bbc515839104e2091c11f8719061218b436640fd823a2abc0e180fd0fce1fb4002881d8dda568a07ec17b155e0dcc112811d0386001416c8eb7048a092c1288fcd1f3a40b43208619033e0a7408c8f3300d208144278851226a20740ef800301f928ae08c8a2a95973ccc7838121203d04361e485c70362044c0868083159600bc72ac15b27ad34a6aed911b023252ac3778271057a456498287190be61b32557c17b000a0f8c6788aaf187d2b4636880e905792abe0bd83e3036a2abc5c58bf918821d8ca8d933a955f059c0bd8bbd06d62e941f18aaf187a1aac9e8940920692abe0bd836b07c62b4481d873f1caa3adc557800495a300140bd836b07c6059c5de82ff2c1e3c1c75b8aafa4e601cc03b8a2b8dde0af2358c6050bfa1e0a143c55f09ae0606201910e82f730fc14386b1000a0f0c1658167023a3b8c0e181810e6a05ec3d585cd072e097c5578a2b2d2e34a2557c11d038652841e181810dda3bf20c0cf63059606041e1830702c2056c0cc8197155e17e4ab691e9035206b474f839521a92abe017957704de59720bdc2cb1ec60e7439a817b15a20eb4b54887f110242ac85a87b50ada167c3e18aaf0da23a1c77c417b859606041e187e71e123fe41cb8fb704de47a47ad817a9ec70f0c0e7942703523c7a784c7e71c893b8e1438c08830306049cc4e9d8fd23fe2358c6b1050e30243f696809adf18b436346b18d620e441438005023a587a565c2cd0726074c23c80831a5255da4fdc65b0f051ac661f89fb050e001408e8d6f0f561bb4870839704de070c2e686b1060e05840ad819921aa55dc0178eef00fa0af2358c0050dda54442e687ab072e09bc870811d05b21eecadc81670e4e1ac42fc85f315121e0c0b0815b284a55dc0d846b18e4e17343d5811d0ea216ac77c86b121aa2b2cb37865b04b535be14387e72d02302262ad0c10f852b2e91e89b70c1d27ee143959500090b063e39558850f30fc00283bd05820b2c91e83e502ce0a1c8ed8307060a05840ad81cd13f61f8c3d5839704de2b2c017821527663b8a565c5f914562b2c55786c70d561cfc81849fb85960c140e68307032e056c0b091db000a0ef41f281b502ce5a2c74e969313f61c4c62a820b23d207ac1a3825b289e1dcca604c558746047462a8d6f0a363c649cc4d6f99663c3c159839693f70b2c18281cd05ed0a1e16082cb000a0ef41f282872b1a00141de82c1050e35bc165923d07ca06d40b3968b0e2627ec784944f0ea246d40e682551df13c26b4982cb000a2a2431a874f02c2065c784820b04a93c261d182cb000a047462a8f09042a0adc04f8cb29e133c7c78c935a9adf0b2c39395591d09315666d8c551add0a1e39a82c1059600141de83e502ce0a1c3f187ab072e097c784860b0bf228ac56587511a0e56aa784c7e31dfb338416592952aa62a243a781611df90a1e00283bd19c20b040da81672d1627ec1434ce183a2073c15d49fb8596182c2fc89fb15a21d44acc820b1df10a1e00282c1077a1cd4b4983a3000a0b2c91e816719c2543c0b2874f0e9a3be405b83032be256ec0ea869d050d3386165800502ce3bf40b08a8906061d4402887271d0a06741a382af259d31566708a4518a93bf616582f702b62a24b11875104161c9c1a34ee3842a4e6403c82bc9d3b0b2c2fc89fb15a23a74ab642f7a546) (ReplayFast.packedGroup 6 0x213e32b810d19e20ab43d58f33274631c43a0903b109e44cca368d0c9baf18948774dcf873a42ca6e6c6350ea5370e39387530be644ca43dc87b1b9e359243dc74110f536961b4836b05ad345eb5a8d170c1d36560399655014107ee8f981fb0c62125a690cd43072d31d608e82ad0385204e6af96a68f0b31d46c18d2110264f2a193c3c10f56357c2e4916d0faa33cc3c242ad836a001415683751f6e3fe2156c005036a0c9c15682629a83189412a42ad836a0014193822505591e760f2961c855b0c3408681b522f61b441e6948d0f563fe41568333066a0ca47e68eef072e03a412f8d41203e1e748084d638b56144a6b0c707203d35066d28ddd1a82451c1d494d29a870cec6a14d5f804a007c08d4d49a1aa54ac2c94d178bde00a408d4c7198e203c468b4d438296211e39782d68fa70d5482d436d858e0c761d8831c85d31d04333903b0fa640b2156c7ab06520cd41cb82b31ddd043662094d705d2047408681c284e308c47e6419186ea3fe2086cc3d05d204346048c3f075a0e641eb8881216a542a086c10d05d2211c6048c3f075a0e641eb887f110242ac85a85cb023211b4af682710959043661e819105d2211c00282ad078a0db40868e9c855b0ab46048c3f17a60e6436d934318450ab608e80e52a0a3c1c15696351d6d32762d580df296d0ba661e8847193a0ef41f281b505d121ae03e912285d30d4461f82691c8a0e5c16283a1171658ac435892105d2542a64ec1b5187a2f4c1db8c9c9a6308ac7684ce7876e550264dc3c31c59211e42394d690f71cfc6af485983ae3e72427d03b222a40d2423c847177a064400281d72ab202dc05f8859109e371242cc5ad033a07cc7ce484783222e9213bc39f04ee0b9416d887a83230644620482d8d5637321abc2a31f990646112882d032200141e78327a6d62f9a131c36f1ff102e613180b9050906466ca83cf000a04740c883d91e123a7443f88812156219485a8357038609a41e783c9072e0dbc19394aa86af0f3c42c8f09000a5b341e7836f061a0f141ab8d430db6583cb4a80e9203e4044154879d898647221abc39d29c2573c1ab8d171ab636eca41846d1ac23eec6af4357873a5384ae788470f3a1a741ab4859800a358c6ee83992be21d0444090b510b2222c3d985ab0b421a746e1952729ea437c1ca83571935211e1d690ca8f3b34c4ada888a86af0394a8285cb08da164c24f81490a1a45220c8cd95079e001408e83d910fe220485590b51e123a746eb879d06de0f3c1d6819103860d5c9ac94ab030a35823cec3ad000a211c68b8d49276633bc13083c50f39211e1e78f09215604746739035108e070a673d1152ad640ec81b87410db6350a423c69d108e55a435595fd19cd55a65668acf1a865b1cb074dd787b2220485a887f21560eb46ee956910b24d646eb4dd98d56432a1abc3c3075a42d43d38dd906ae2ef26ecd3591bb15b0602a8292abf3170ca5e42e981ca5414149815303aa0ba2423c8472bf2343a1abc6ab02321edc3d9856d0ae65b041ab87c2ad9b04741e781c29bb33764b52c185295557f6355938d2d4a340a64dc3ad000a358c6a08c9b073257f2b65c39d0f6d5b1e2e185ad08da4af407080cf284a5b1c1c7859309be562c3aa56c98b563eeab63c5c70a72065c26f81510726164a8e7c761213d365660480051b2a2f9c39c81b5077a2e2c6208c3f17f20e848e756c584c20e7c1c44ddf8b42222a6cac739036a36526e6c7410f65362636094f498db17cc31896b2905b20b463694e28dcb0f0c10583b90b7647a4372834698db31b461f80051b120ef41f28c3d17ce31041d082691716545cb15823f12420a4ca708d8b81ca308a6c4c7391b1132766208dcd17a531b600296c51a1e377c6368d65193a350c1cf95ab077a473c6c556c5800a2f9c5de8c3d000a1aac81a91150e8240ea9d9c00518e24ecc68b56c3a16a1eccb60c85d07120b7c140556ba1de1a3cb0b4d0d908e371468786ad1bb9211e42386a92ad5211e4238d0c81c7079407156bf83ce09526d5c6771b555af603d91d8ad7718c436256b5804e008408d56b1878e1724b4c86f10fb15abe36c86610e155ab626c8782891f16a42c9848f0a31373e3a28dcea63f0ebc98f472b8e561d4ab4cc5c90c1e124437b87d881c7038c14956938e62137c16b568d85a60d1ab44c20b0786545ab40c2c705d559f610583c321d531561d68c54acbb138439956539d6e3c1cb1ac125203d58b63d682d5072d58ae85790ab2785587e1cc95f089ef44d48c443f78aae0fdc27b55ff874253826b3c1cd039e09526a4cd671a921d8c68b8d630db657fab0bc5f30dfd583e6ee8dbb1bb1581636d9036abff40dcb1c903caa9f553c43f55f1875a578e1af83d4ab8b21fc8559358a39f1d8c8e74825904a0f62addc67b0e414dae1af8c08a39f0ecc1aa82c7032616eca59933b239e24d4074825f10e64dac15c55b98e4e1dfa3a1c3c72c091ce61dd836907c917c639c87430be156d62b693848f3b1b6c85588651b760aac3ce8d609037082c40d42c184163a7c15e8391058156ae1e1820b06d256ac41f893929664f4c3ae86d127cd56ae1b483b90b7643b40d280e902d656ac74f559fa28e42cc440856d2b814fb60d1816b27da47a43e3959eab570e448f455a18dde4fe2accc3a7295d33ce1598cf2ab2b))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c1cb85c90af203d43ee85cf21de35f40e181051e4d43be3d583c705960e5c05885cf0dd617243ec877121c207a4877833503861bac2e480d9020a54dc8bcc19d005e16040a84d7d81ea1f742e78d7d0dd617241e387d90ee236cc2e787dd01ea1eac16583970af243bc0ad84e3016209cc751911f833223aa877c2cb03d20d9c79685f51afa5482796c1f72cc115e607a87dd0b9e05842bc8f250b06067406981c29e4b1bac2e484ac8af3006c37585c9078e1f643bb87710f5643842bc939103da037c14d457981ea1f742e7928f1b66173c37585c9078e1f64165856500361ddc3b887ab072e15e40ca8f251f7a1034ad74f25802a42941394e558aaa3012716c54f1775370e2da94f68af336cc2e786eb0b920f1c3ec82cb0aca1dc400b84e301061eac1cb80f50fba35f4074801504e63a8c34988eb0b2a370c6038bc90af22e026e1c2ef170a2e3c5bc86b3204535f608581c28af316e41da940485df16d41d5940481eb03d47b241e9860e1c9c6ff40f583d215e41778d7d0b920f3437595110f5643840d480f52a6e395207ad53f01ea370cac54d7d8b920f3437587ab21c235f40b285ab21aa12ac0d4958b059a4d726bec5c9079a444c6be86eb0fba0dcc25581e30f560f3487086eb2a221f742e48e2d04ae59bc38a8f2d2a6e5224396958b02b61c9c88f81509c5b1eac1e690e10dd654442e482512a6e1c6cac592a9059a38b2177c57903d21eac1e690e10dd654442e482cb0ee21ddc87783972baa04546d282ef1e4e37fe54495a885df17246d987ab079a43840f482cb0dd654443b88777072e57546d2857921de0454889875d03661f741a88f272a0a0bbc5748c0d1806301c60284bb0a9e3c949cf42ef85de2bb457b8ae315e24b742cc839d1bfd0bbe1ec8883110e1ffc45882ef0b3212ec2ec85d70b6244562aa8c2a9e4f056c0cc95329b4b0594a8785ab05164354184874f0c1d207645885d88af307a4375951102c207b464e80df05260e4418492a905350bbe6108c27273e307a0f4c81d1b4a1eac1e690e10dd654440f482cb072e15e48778f2722da0bba877c6eb0b9255d488a4f27821e548430385f52b16466c07a42ef8f560f3416583970ee243840d983351dde54848eb86070bea543c17785390ea238b60ad83088af31eac1e682cb072e1baca8887711b661d740d9801521de09cc1a883350d263bbc07480830af22c945768af715c62bc496e85a11bff0ea42d885708af3020c0b08f272a1e0f64028888306121ffc39a857883d31bac6ff8da5036607a47168f3f86b22b9a716c35917fa2ec45f993d9178d07a67b28da50dd654443ae81b301d207a48eb950f1e4e38b272ad58b059a3952796c7ab079a438437585c92a6e562c0ad93a29e4f0f644408885216a208c7938c27277645e2793c59b27650bbe87082ef05f60e5c0ce952103521604303957083d30f346d286eb2a221d743d590e10366006c79391f30eea1dbc79681e91c592c961cd839d164907a63d583cd21c2006c79386eb2a2217246be91f30eea1dbc796851d02c200c407482d91e7e05846d281e923c53cfe074819f2b4a3cfc0d48f5d00da04f40bb882b02a947ce37585c92a7e1ac436695211d0a1e0cb37871a9e4f1eac1e681610fba17241b981e90dd654448f98f2703661d746d28d7d01d2478c71653a38dd619dc38a860f0ea211ccb04869aa3c708948f18081242e130425d9446a3c7478c02d93a304ad4eee5e080bf184d4ece1ce94830f6e2ee43598c1ea74719ec8ae51e3816e014ca1b91e2a3e71f741e685c906e607a40b08d7d0dd6544435895211d0a1e0cb3791f3271706749b5c583094d485eab383d8a3e7484412b51e387b22214411812b2393130425d8c10a22b4454777516d8dd637fa88ad217233543be0b08f5b15120c1c77c8750a18316c42954da5903a36927b2c6eb0955369637585c9255e06cc3ee8da49e5b543c2d58d451f761d3c239860e9e4f0584a8785ab09ae014c7dd851905e63a8a792d38b0bb13a7600e952c9c5b2b9c57b8aef29061cfc2aa83591229370e30586010f0536965d98bc9181a2ba49ec8c029b1742ac857826907864f0a65fc4b52d3531d61d690c126b131c669081b0909f06f457947a99de24eec900849a864f085c37d82bc85d3464c32891e2855b06f40868af282b343943db410d98ea001408683c1064e05641b883e482b304343d583c10b921f548b686f1064e33c415683e506520e5c61e87a9187e213c799815905d231c2427c11d167e407c75b84bd024a362c78347a9823a09cca908f83002a007404f8cbe8f0b1d045f3432798ea04341e083272afd13deabd8bf8864f0ab408683c107ca0dac678832704ea089427b9591274631c43a0903b0e4e1b3c8f6945d1b9a1394801902d1f3a19943d444f7855a1ce408683c107ca0dac67885c922da1bc432b86d1064e09d411287ab023a213c3c2851d0ede370c43d8f2f1abe52044098d171b4a3f248068f650c22079c1cb806d0c9a3e6459f84251d6a226401b84f69b8704342e4916d0f5616ac7dd84a31e651e16156810d0f5606343c1872f072e097c3c2957b1ed1213e3938dc30d9e47b4a2e8dcd09ae13942d5859309463cb47938f251e2610b43d44327821a0f041f2836b0e720434156811d19e21724193916d109e3776367887b2075) (q (ReplayFast.packedGroup 6 0x65c8ec91530416083c742877f1bfe448c2a0969a8d3719c489240b18e3619dc338952105964e8c0588111282a082c1a382bb03d20e549b595a71a52479a058cc5d1a2e3a8c08d80b10d35370eb2a889701d203d4906915d269247242e787e7190e06d462f85b50bae236446d90af216a43b40d38c4706ee0ec43db869d0e36370c1658bfea41b020c23685ad2ca21c6c35e937d241a065c886515d8b9e595444b856b251e4574a698b58a44718b491186cca2bb1c6c8ae8b58a51f4a3c8eb4dc396be1a0cab685ff0ea12d7e313862b06092d668098fff1b863abc77f847f024a2d5a5a2cb4516b22d5c5af859d28355a6e7b090271b86401c2948c14ad2b404c8118fff1b8611f4608565587c65642b28c715092e18a420c55cf875a08f2abfcc310a9230e2a48c59b280b165c6184f17a1fe1ed244bc8970cf6173c22f84632b220dac12e930308da59a42b249f181ea1f9a44bd5cf2afe27c422f871b112e3c5a9dfc54f0aaa323a4f8c6750cde1c54ac8957f2b9e173caf6841b08ba151c2b296690b1a16442e190a52a6e1c54af68c8701d203d41f183e1036a27c49d193bf102615143ae9491280958d665b8c7d18b152462d99491267658761db83b318c550165c885b5280a0ec41da8d22ac1f16642cb8a9cac17278ca0d8a04aaff573c2e7957f08be118c38d85650c5e59a4236841aaaff19d433787152b9e4dac07a85cf2afe0f8c1f0920d2062056c0cb92bd083611742b285c32a6e42949518c5d0c1d58267c88fc5200e3abc8138f6104522382afec3e30fcd573e2e780f526d605840ce87e707c64a3a9b5c57f26d556d62d99490a41b07dc90655a9859a56a2ad7d1831ec156a61c982cf2ca1555eaec8307060a0734ad349f18e2a06d41f183e12062555c8be89f0aaaf40c487b920d02b6569c95180b118ba555a906d623241a0c2aac8c0f52aff173c3f3557ba87655d61dc83b117fd55c6111853aa7671d3438a86710cee57d49d95521839a5482ab4d1390615555eaab93b2aacf035c0175559894e42942c685830d9a1d3c28c415f859a057aaa0c3b51959510e2fd86090d990a262f99442834716d414481a2aa730eac1eb51c38e9a470a9b3c07b26cd2d962cd859916c90c06778851306021442a99c46508061024366552f802a004c08d4d8f8976363aa96c62f0e3554ae2a491feaa4f0dcc185552580560622a90c1cf04a5542e8179124aa0f41dc844843b1d9d4d9e2e4936725d60f1c3ec54d7a4960c12935d26b094d534e3178412a96f18bca97544787160c22a1fc3c70ee25a3288ad43f0db93f4e88c81a49f4316d414481a49f030eaca834f798a9e445278dc7ab05963c6a75dc5b10ba93a5e5cc835917353a4e0d481509d1f3a5c75d8e93045608dc7474ebb9d2e08e41178e8e9d273a4c1188f789d2f3a5c75d822704663a3a75dcfd304523aea74bcfa11f0208b474b4b17898212cc58b54378ab22e727e3c37306093a6ea1b8fbf1f8e08e474d5437a86e3ac41178ea6a86f08c41168feea777153c2aa8d9aa767183c6708d16a74701e403d8f1e9917166c2cc8c8a81eb1bac07a84aa9afb0e6c1ce8a2e8af3166cb0340f58af2543c07a87dd0b9e35f26ccc59b0b3236626d7c4c11b5d15e62bc8f64a73f4384a928396a71722c42eb535da1920f629a4c5550ab22d62947d2cf1a8a483431686270e3547ce2ff85f30ea140c60e681d32061447e36095eca1df07fc7e74c5f8aaa2e1a11ec39d047a581a4f8ce85248d15e64f880f50fba173c2bc9387038515e64f885790fba1bac2e48c5f01b2041408081352a6e447c1b991f3071a0a4c0e690eea3e71eac87087d92b4e07a41c882cd2c6200ba88fc1e32bf6435c38a838d11da095a68cc3b507623462818c60d0bf6582a6e1d0131d5e28ae2208ffe93e3447c1d2838b01d215e407a87dd0dd617243d58c5f02660414080953713e211b42d68593033a056cad396690c1a138a4f8d53713e239546e195a7039a18342fd86090ea21b34182871b06a20dcc33d8a2a9b8706742c196691b862a1c71649f1990e54dca1d938b2b4e18342fd860913e228044f589d30ea21b3439f86b320614366a41839d21b1370e43f8881215e42d46e185b5034d370e2a791f2990b16d41d5947898bb1814a908e8494570f6443f8881215e42d46e18a2b18ba4e9c64251f3991e520c64b51e3874e0c6a88fc6eb0b921eac8708c5f02660414080953721df569c9c54f27a15e21fc5434f25a8b6069a63ec3b52875317e07a87dd28f5317662e855718bd31de63e8b0318ee4f6462d4d2f898212ec6974dbf897633226d2c3af2691321e2cd85990b2e36fa642c559190928ae2aa8c868af303d43ee86eb0b921eac2e782cb078e0e5c87087d90ee21ddc2bc950f1afa28acaea8da49457172437584ad0b921eac2d590d5078e0b2c1cb950f015a1bac3ec90e10b1a11cc24882730e9e4fe45154d7d8266070a2bccd7d1e4a17243759575078e1f642bc87770ee21eac87082cb072e03d43ee8f2702b60bdc877827309224e440f79538a1df35f42bc83c70b921bac3ee80f51e4e056c3ec87711b66138c239911e9e4f3c942e486eb2aea173c1e387d90eee1dc43d590e105960e5c0f4836706660af479395d5272212440f7829b1e5b03640e14f2588ea3c92793c2730bea3cb26bec7ab078e) (ReplayFast.packedGroup 6 0x103c95f8da70616536c0fb4289a576159200ec3e30a8e173c1f0801d0596214ca87816523b60a24544874d18ba5344307839707e2162c25448538ad6117c98194d706050a26a8781651df2476c9678a8904b61d34073802923690076368801d16ca2d6200ec6d107c20a249b2912529be00742f78e85299a09ca144ce9b04b6214c1444fdb8c66106a5acd0090baa23648558fdb15f10a2614485b50baa236485593d316b258d2974c0f118f940262d985b516193f4e07895c296b303c465b4b15aa421a0a209c5c30a7908767e98413016240249da87110dde1b9ca4783e3299a0f84af68b15043e087403e82cb0692003478892ab032a52148ed8e8525f20a2c5ac4b159d362c52925d24b2af12c56a1b8b149fa702c47914b159d362c52252cfd30bad104e25280b101ea173c20993b50fce1bbc389871107c216ac0b2950f1f063a149d992e908da5074aae840f299e504e0e681d306054ba68e292e8a76751242328403081610240738027299d4ba628a85130e9e014c20b4413a76a1c4436884a52ac203d4a4792e9190e104c62f941527660ee48b152e988da16b4a098497257a4be4974441388265a52a47d3b50e26118aa0ac5591839125624a94b6a76b02c425553b3a3922bac2a984b3183d3f7611b82291fb94026ab0947a894b55842525001a00210bc80450218aa615346154eafa0423abc11c8feca747059499a52478c1e09b492342fb85f659c29c5d415251f3b0c9478ed4a6eb3ac4754842d1d554d86ab48518a69316342c18514a5074e2c49c5233a91e175a8ebd36111b1470e236955ca11b16cc9c74f6fa24e4b8c9ee4f2b88ea12a258ad01320423abc795844d02462c52629c5b3075a0e6c8b84b458b660eb48b844818bb2105624683d8816302c438886ef0dce1b8c24084152ac23dbc252948503de345c16791da894b173c95f4415816203d438887130dde1204ac884a5094657b464383e3299a03dc74d94cd2bda03a41f081b52a5e59b49d18b45082a314c20d4b459d36117ca1b8b449fb74f4c3e18afd075e2c0262ec1cd26911a4e74d8b1689031204b2a80b10dc61b9c377871101ea33cc25185cf0fce0f840da8f6f0d265a742078c5c9edf1d3c3a68d168903595405886e30dce1bbc389871101ea56441f09561090131767428d16890340c42518c5d1a2e537c240955d0b5a3cec7d28ef1276a4ba2240cc870902129425180e90b9e03dc74d8c53082615aca1b8b5898a7118c22f854707ea4c0c319963506160c142d9815303320e4c2ea859311b2236c2689403117a13c46294f3b88be0fbc202860e9a8b4c0c22f4ce3a6b6544c71c8de3198308c470d4c4f875a458a144cc4f28363162058c0b12caa173c14480f50fce330408b83bd19c209a415d81652a1e32746718715052253349ba83030c02556a671c71b052a3d2479d4cc18b9e02c414480f50fce0f84b2a8d450e2a5334360869d2ac25ad4a87955f23b21cd43a6802300f201ec9d193911d3619743c095f30a8e157c58b85d911b2236c85590b5231a33049908ce29a8b0a2405895612caa1c6c9b58f492bda173c07a87e72cda01e401196b52a5e0f84a8796011a893d262c58591094d35160b280fd2a1e4cd48ed94e705160b3c923866f082e145c28c85872a65214e2cd859919ad1a4e6a2950e8513595405880f50b9e214c7a4950f0222045c38d87e707c23384349828908da470c201845e85130a248eb92cf00a20974aad4693aa1e16ac0b2869324a2144c1f9858709b600bc04195588d27550c3494f498b9e02c442995610e3605942d5950f0902125423684a708be161c2e185690a25214e2e780f501625584b2a87150fce0f84abd846d0b524af4b4e941d01561044201816510a6045caec955727663be2429c5cf0fce0f8425391d90b8601e403d93a3246606543c095f5044a4a0c83b8f6f1e92423476788531fb54a0ead78fc51ec23fb480384c1250557d60ca8ef120261e040ca95af09825822abdc5cf01ea02c438a87e707c25954abd95f52c1558962e19536ac1733840b2950f01fa35148eb874d00364b3c30783912c49556e1c882cb2ab555ee05895610902543aab6c1cd03a20a4aa99d23325ae508a8e1d6690ad13a8e2ac8aea82bf136c0af4c7f859e470a349c4652a66102c3d78693273d225e4ab84b312a502c6058911f112d2d162e7856b1689225eab0959107c60f8464380b1112e03a407a8c7f22fa3a147519631022253243a895572a6e162c2e190cf032a55ecb054ea38b9e56441f0956101ea225c64383e318fe15ac20991d9023602cc5ac9669032931fe2e7856b01d201e49d18b452be606525a2d01318fe3a8c2598b44aac306d4ac854d380a61062a0ad20d20de10bc83f534983a20a52947c42d1d91483621d844720c145e62cd8597157145a61ce96a89a8b35148eb515dab4e57648bc4ea3960a370c5b34c7f898212ec63f8dc31b612d862cc859716c1370e1dc943a9b7f55842a24b17962e36fc58a4413a272104c8b48633061534a67f58ead045a3f0a058c8971a5206542e192af1a52173c07a87e7036a317c2da83e1112e4d246e1965501d2472464385d711b2236c85790b521da069c623837707621edc34e80b117fd34a6b2a8dc30b9e225c2b580f522ba020c23685ad2ca21c6c12d937d00f61f9c88683e1036a))) (q (ReplayFast.packedGroup 6 0x150e3d687ab0a851d6631f92150f2a1c0469145438cb61df2047ce1b11fa023c6f141bb9bd611246f6408f8376023c719843b00c6150a287c617088e4902047c225011e06ec3208063040e0c343d687ab0eb239043c38e430efe143c71947598f5a0bf46e644a1ad36018c719850f1c824884250450f8c2a1e1c72186571c7e3ecc71a44a18c6e1eb417e87590a1e141c70084a11c6d35ee404918b237214743c04d7587c64752532ce67086a39ba0ddc08f049a38e2047c8fd04b63784717808f0b160e3c1c9858f14ca19c43298673068e37940dd853b1c1a0f9470241bb871e1eac0dd83e51b2635ec6ba8e098ec23a0a6c9c7ab06b2364c3b18e8283771eac3f187e503760632702cbf106b230026f2ce33087210d47398e0d1cd929960e6862b1bc238bc04788fd0f5e1eb4b4d860f14ca38ca53dc4411cc529966f2842f1c0a390c1c9838f068e08943d58a7b1c1219ec54d876314c938263c88e2b1c1a388a53dc31114f61d846f84e059bca10bc3d687ab0efa14d422e899c9be3459c8dc4de5844a1eb43d58e1f0c9a379472f877d0efe147429a830d1ca248ec917944c9bcb387c3268225071e0e4c3ae864b06220d1c42a889f0f5629ec0328761084610d472d4de191fa378a6c3d1ad2481361631b87ad122d348e7278e0d1cad347e24183fc922f141c3a84425888e4862047c393071e0d1447e82250b16163c12d8e4b1bc218ec33886510a8a023c6f88e531c52383c73489171cea3834741408f9d120e3c1c983451c5e38cc1ca838f05761eac0478e051c4e0c4c2948d1f1b0e1b6c6c2408f811e215444f84251c0d347e68f87611a4537860e68393071e0d1447e825b0c56392c3d787ad2d36183c12d8de50b16163c2a28393071e0d147058e711bc238246f88e69085e397a704c7ab14da0c4418c8e089bc33784710842f1c3d382e1c9838f068a0894213867b1c163834715858b0b1e15143d58e83062229b653d876114d938363d585e90fc5382e70e8e091c9223847294de587260e3c1a282251c16379470e8e091c9e39248718e469c17162c2c785451c1638147108e231c5214841898a6c9c1739442c5858f0a8a46947078e0d24c6382a8d2c7ab061e29ec53687611be239a472f8e7521c700e48d24e718b16163c2a28393071e0d143d58a65152a2a6c3b68e531c520c3c7074e519ca237b4732842f1cb939467288de708723962728c42b088a37a2725c7ad0f56595a47ec2250482092cb6396d31c963944b6b84271ce24be4738850921c60e4c1c783450f561e0428e8e1b1c5e380447e8e069ca35b4cb63824b2db239c490d8e511ca61e5473f4e518f1e1e1c72856d9adb25b5473256dbadb6397421f8e6cadb7110c2248e5aadab1e343cc8e529c975b4cb63824b2dae5b5429a8e4a9ce339c4219843f1cb139c6731842d1cb5392e71984331ce21e3c72556d5adaa5b5eb6b96d9886e10cc73656d79cca112473156d5884e5b542b485e91cd55b562198e34a51701cc94556d3849e38e2b63d6c704825b32b68c13512115b3e3c7878d1c9d5b3670d918b237638cab63c24b049e223471c8e2f0f2a390431a878f1c861e6471b921b1c62441430b84e507fe142c0208e00ad6b38fcb54c7051c695a6e3d787ad039a0fbc31b860ea1c718fc3208e20899f11f430e90e3099d0bd625c86a92215051e17a8146884b01bc2948424a35719048d55695891a5422acbc3ad0b36565ab38c3a92cbb0f5c1bd82aaacb71b6c8b15643898a03c4b215655875616d48b8564587461aac88556438b6a166ca3c53df86b2542289ec46d227946463119190a2e70bf48b94e99ac8a08b41138e98a0e3590c838843127bd594606d849aac874194840843d27bd58d61138fccac170c34426923aa37319348dc53dfa0da10ac83e5071a0e210a48474f4785ce3d1a755c3ad0b6e4f7c8b44ea99d5210ac75556098b6a175c8b094b2ac0302147694b638b1a160c2884b5dac022d742598b62ac03130425d8dacabeb04dc24d52338b6648caaf1c5a90a2146468c8840096af12fc2628b56ab8701dc10f55c1871a0f92ad7c6a9214550be2d3819ca173168c2ae90b8a53750bc36287af2535553eaa783d8ab2f0e74a5495b511b6239485a88052b23581c3c583d488f72454b0342cf8aaa1cfc2d087a509a616c49d788d911b622f485a84ef0f6a1ec41be847b114d055e16786f502ad55ee1ce86ab26de2a1aab4c7091002237aab0c35f29cd557e40e8886aab745842ec55598dee1724253553386b2539e20a933ca9bf0ee49ac54db8732578aa6bc5b10a9e17529ced38d0e964e72a1cc07b28713dbeb2d8f6ea84f0edcada5001a002111c21d8ffa85f7590c2c282fa86430194190528d8c4e4a3216ac2d52cb903eea1380faa9270ee4a49534799c24d1aa69c5c30951500e2dd9402a217166c8855329875a4ca2a68d5a72bb20c22a5bc6272b2d523ea478a4b18fa2812a47d1d7077252161db89d6a89352d49d351d78b66475c2ea526b8b8649aa9dac3ad07520e9c69153b3a8362f6295fc54f1711369e1d187b49933173c07a87e7037a00725acc5b30b6a3162429c39d2b810a263298dbe843b18a4a6940b18b6616d42d88c98803b55842e781c3276a1b8c37386ef0e261c4410e9561016203d42e7801d08da020c2d6955d2bda507414481650a0e) (q (ReplayFast.packedGroup 6 0x1aa43558a248f1f1e3c8034e498b7a14f2714d00b1f1a09f477d4e1d877a467a447ce4f1c52109c30085f91c9219f47278427111e392c7148e1d1c91393e714842b087a4012725c3ef20e139261f78e4920c6112482f4e49886e10c48344e2987de38a48034e478b7a17aa160c3c7058138a680984291ffd207640e892a945717142c9488f911e28aa713c0432321389627389aa94570fbc5158ec31d9210a47674a2b87de28ac1f79067085e41da252c5b507621292711d6950bb1388639f8a9c9c3f1694a0e4d938b7e54da2f3c76120650c862f383f107e60c8470285e90bbe17942148e6b0b250c866c983ef0641364e1f78d9320e1179e1f883ef07e631f483885e70bc20c842c94c7d87de17a42ef85e51cc24352447c88f07de3aa2223c4472b0927be6d6810b01d227bc63e8a3c9c3b072c09a8f22911f111444741cb8046006c05041c98392072c1c44e0f876a590a702c5e90bbe179473990d49bf311745cf845a9beb04d422e4deb87e2529a6f2c5e920d917762f185dd21a936b61f885cb021212a2560cac10ba9364e2f085e721a92b062d985b10b6a16bc1f889f71592129c25486eb02122b042628960936726cc2a489aa9af7153c4d94d758aaa26aa5cfc67b013d2c6e4a284bb13dd24c63d585c121a9223e1f7844b0872417a3c7d0270a523d82195c32b2581192e30c866c8c7700d4116864b2366494a31bd00126e9184e1d186ab0b361eda1ffd015046a3faa090c429111e5a7a053c68f2c2e1b12047c04307fd016602c8e34810f001458d40598242023c02c85910b16021c05384550c25029e090969b014e195c7a4450fad9e5b5473a40a79e92029c3c781212d36143c32c89311c6d029e5cf8087024218dc04785850b1e029c31d4b9f824218dc1f787af0f5a37945cf4d1f9c66390c2908e36973f3d240908637010e465c71b8121010e5a6c32b878f0a1e2e7c05389319c6638bc70d89311c852e7e3c98e408f1f021c090878f08ae38e23c7c121010e023c02c85910b16184ea2f80a2810f38cc3d7812107de1eb431b8de5010d132e2f48d748943173c3f1408789960484b4d808f0942184c71e8e3928c219446fb80871c7d184e6f58dee894312846f1865f02425a6c32e84cb011e3bcc28787ab00ca2e7c309878f1a3e02240198d929a3f132c04781251b251e3e404960b1af5184e265808f1c4a389ca30927b1be912866f18e1b011e0484779865f173e5a6c32b850f1c861e3c2508e2e8997184c6f1808f02423bc434e8395052e048404780590b22162c26584a899c714f43c04931845e498a309c69d0c260484b4d8deb024218dc1f787ad039a533c38d46138c26020434e81212d36338c68f8deb1261347e3818e390ca238fa671c61301021a7432f87071263118c09086370a1e023c2c885850b1e44e497c8ccb093a3c3c8b98a7b252118ee53d85148c270484b4d8f490cb224c4229863b011e3bcc2878ce30e0e184c5cf866d2d9a23c2671c1211262114c71c4b9f81020e541c78ce31e1d24c609092f9011e3bcc89c95191de123f62af9302899701cc49841219c6638d471888fd011e1ebc2c887ad0b161eac0e68f49024218ac328860f003643dc2658b9f0dfe12a407b81191c7a0e3c3d5847d1556545c4f74b9f8e263912098c131141d132e3d7870f0d890486718808f024211f423f84cb1cf251846fc44cb9e9238c4090847f1a3d048671c88fd0242383c7a48e310a1e023c38280f7173e265c4468891231622e46d680811c3a46ec26587071c4936b671e845f0e0e36b2090ce391e92048468fc5910b1612a45cfc08f01ee37dc70d8b9f011e08c46f180731c0904867a48e31173e387c39087010242143c04787ad1c7a38e46fe861d1a3e03dc4468e1b231608c411791b91bc638bc28e80a72556468a70fcf490e22391270ec08f023a378c0398eea824301ac0908faa9bdb16442c58dec9c1f1ebcb5d4e0b876e166cada4e0582623baa700c06b254d37b607b84a89bd719447a44b9f973e38c26f3c7131e9137868a190f51bc137968da8f489bc318fc3839214973f2e7c71a4d1f807a347a5cfcb9f08fa11fc0478d939bee518471e4b9f91fa023c5cf4d859c3608bc7174d238f5a1eac32d83330efd29ee02a92a494cb39f43c38e808c9708b4325475992d61aa44ab450f884e143c3ac913914ca29ec21a842f1cb529ee6f584291bcd299628784270eb244e46f48a7b1cb11d66213875925f223f604785910b0a23f23acc08f0b2216143ac88fd8932518424b475991fa1d6428792391a4523f63ac862b084e023c2c287ab0726163c34286830ca223f4a30958d14ca1c746c28515060e17a4afe4d858a1e141c691ce331a4637ac2188dec9a4710d421c8e6c94cb1d6404784270d0a23f4a3085910b0a125a47ec08f0b22161447e8ef1093123f61ca86c1052d1d663ac850f14ca37ba3acc50f234237ac21d8e628a1f143c03987058b161644254450f884e023c8aa43218642143c73284291cd9143e21e842b1cc50c8672c8e5b08623972047ce3311fa378c04782431c72023c190969b0cb6143c3ca87990f1e39d46c28e7e8c6b1c1471f450f811e08fc7174321864238c47208065044a1eb431a8425101644043a884e50a1d0c86047823f06421e547234321844a023c11f843b0c7e019419092290eb1) (ReplayFast.packedGroup 6 0x217c1f98a3515224fccaed8a4a87e700b436885b30f860eb41db86ef14710ace1ce83a3144100b6159802d0f560fcc2e68e7887e700b41598e1120010ace01682b309060fcc4dd85c90f5627bc86a854711ae1652241c02d1cb2120a276c3ab150d120e1f9802d09da254c24187ab0da22ae44dd85470f56234c94485f90c160fbc2d58751214628fc2ee8ab289db13b401683f30f9625742f187ec92bb1eac86a4953890624c630385f90d8d234e5128ad514621ab455344ed837a13b40164889940e282c4698a10890700b424181bd09db06d48004483805a39643f684ed07de41b48a187ab0c0e17e430585c92002435406c85ab0ea21b147859099212e120c7108aa689db00b472c89bb0fda0fbc836914307e6151c2fc860b111216ac3a89099126236b40cc895d09da3d2a498c6fd00591d6632f870a8bcf0ea41eb42b3805a0fcc2f28930805b270c01686070bf20acc70f91430d8d0ace159802d07e6151c36883f107de26ec262955d0d3a1776ab485d8856700b430086070dfe0fc41f78941021645bc704402d8c02181c37f83f30bf20fc430586c515ae16fc25482b3021600b42ee85630ac21df44e1895312da1d642f3896092a717e430587511396381425e85e90bca388473745dd92a629b45528965096e402c70685dc94db181c2fc86c514da255c3ac84b50cca4242536c1cb14d9254e54b8a9312a612f47024a6d9e9a12dc2618aa4805b17e4300802d0036182c014867d0cfe158c2b087510efa43dc07385a7033a43540b4839300b20c141b38e4314da1d8c3b28ac8a1ef181c2fc86c50b4e435402c829495af26ec30086070dfe43dc1f985470da20fc488c89ef021612a42d785c30fc606f456b51558772475a56bc9bb1cfe175456b88d90eba42ac3de8a9115b6401c50251198fc6407a805c3ef20da41f4216909295af175446c90af2156402c56b8aab223212e483e500ba3ae4f4c805511995ae2a445558a051592429c25c85292135402e1d689e69ccb16cc2da8a049c9f01641ca829487e7393c1f983f10b9612a40d484131b5a39444dd83ef1af6399422e8b5d2025399672889bb07e6393c1f885cb095206a42098d7b0c02181c87b86ff0f5636b4011801b0142399473c900b0fda423a732c1b51c9f394436886070c0217e41f78e651c9e117422d867f013a094480086ff077a1f8c1f24e659ca2223c88c89e914fa2a5c1d58e6510fe23644dd89e90b6a29f454394bb14462a4c8a1c3f107de16b40728498a233394430085f907de117422d867f013a070a732d0ab215e39444dd83f10b6a069c9e980e91cca12a287bc3f10b96046425450f5a1b6069a4f7c9ef12ca12ec55250e38b564c72805ce51137618042fc83ef08ba116c33f809d2002402c4f7c4b913dd41d61ce94e0a0e30e742b850338f561724ad950278b360e74b2a500b954a12ec6d6896495832b042ec50078b360e748ff50018b92008c1f880292332129a5aecb5d12ca130454b4b5d898a12fc4a94b5796ba12e45ab4f4d87de3d349fd842d1f6710ec7604f4d87de417c22390789573172473c495d92ba2ae26b1c3cb1ac53bee1af87410eba11ea246c48d07a93aa607a95ea9cff166c2cc8aa69cfb44642e94e798b5a435273ac3652d1539c61f895e49ccb17244e84e5787ba0e5a715d5d707c9389606c90de91131eacb3f437f87e20fbc3608e6485db0d7c3a0839d11160bb4496837f111138461f883ef0b5a382606d84989bd7036ca874d638dda0afa691d0c928692b3ea1a90c90f712b162d680db03392aee06c90d695070eb45414aad87de0fcc6b14aa186ca4bca541c3992b8a57c253bc7eb02190c7616383550eca0c72532c39d26f1298ea44934e947f41d427681991e99257654e895d147e2a0c25d955f228d0c1e1658365060d297e165836507760d124f7c4c512ad16562ca8aa113de45ba46bc4bb097216541f88941138645bc9b58dad274237ac07486d1291d13ae1db91d685cf43543d586010c160b9c275877d1d061cfc56d8761158913ae1738e2509d6235a527c245044113ae2b0805907261394016801b07de39842768e0302d20c1427585470f561804305873f159e2b6c527875d0efe0d945478a5b875a56d2527c7ab15b601641c983051c320fcc2a28e830ec6299453b915908b20d9c7158df30452284246bce710e7e2a62173ce2507de398430f80590726235c1738a5b060a293c738851d07de398402c8e19008639ac30083f3011e223444a918b0ff2077c11291b91c56348c9828544949f1eac55d86010c162ab43be8e0891af0fbc1f9851902ca235c52f855f1ce2293a52fc7ab14c61804305877d1c12297a46bc0591c320fbc730861f1cd61eac300802d0046182c1728e571cea109c2af808f0efa2234741918b11ae38440c78331237638aa73ace710e822a62738ce6b07de39842148e7285cf016470c802d00360b6417381691c0538961f78e6107e614447128e769cdf0fc41f98e810b2539a6490938c9ccb16b4072849e9cc7236c72fd0b5271926ce4d985d49cb712ec2eb4e518b4e396c72885bf1b261c4c2f541f9849e07e272dc5bf1cb639640e087e49cbb18042fc867c9cb7169c2f54e598b4e24c2729caab274e28d2728c3ef08b6393e447899c9c974394a414a2d940a03c45254a25944a2a943598a2c944b)))) (q (q (ReplayFast.packedGroup 6 0x3844074810b1cfe00a42ea402380460acc4dd8e7122f200746d6802d1aea03a40858e65158200a646c90af005225ca016c02d2c49008e0118e591356008c00d86070bf2182c4dd8d750fda1d441f88a8b151e384439f86c52b5e2a021f8c02d22f6272c8038972804700b46c989bb07e2008c4e843f19c22583a011cdad137639941f888d9215642bc6d689bb1cca00b425580e9021643b401184b0911f223c4b0899c87e300b41f896691365235e2e087d0839700b473881cb22f518061e387d68963006c4ff94f71515072e00d87ec805343b40d383b51495008e502938513ad006e0de81b511ae0acc4dd860112ae166400d89ef128a072c01180290962046c800949312d912c615989bb0c02255c2cc801b13de25940e5802d07e2474425889490b920ed4b2d896c91af450c0e5460183960acc4dd86010b32450c4d24601836a0acc4dd86012002399446b88d9215e26144b948d78566235c4dd4985805a072c8e880e921da2742300c01b005a181c30085f907e2182c68b84b10b92261244bc3bb112d26164e189d112e659344c2497d86ca452a4b5c5b3270925762628947876e596a4a0cf3306ae40da498c3bd21d50dfe06c8292803b00b4255401b9ce227440e582b3137606f40da837f1ce2399446b88d9215642bc4988269077a236c85a802d0046006c9e18a032646222c4f189dd2cfa2a8404f801c926300b430386010bf2182c68b84aa91af00b41f885d52cd235ea1bfc1cb056626ec1bf8e7e91a716cc72d489786ca4952444c5c30a8921163b096088f97166c6d346cdac2608a411b8fe48d930f8c7c98eb104663fba2cac3e304b90fce8ca83f3044e4ee224dd161275d0fbe078943c83ef222c2a79340839725f40fb802d07de2064016936b07de07dc78e869d095603a41f884a70b924ac40e5966909360acc4dd89c3108a151c2ca8a030b360e8ca328ac08b2b151c4e889cb0b36370a24dc1f70e02126c05b82b3137638444a084c5005a0fc4b3484ab1af603a4a0841cb933a07dc0e5849b005a165409984aa8b2b16540e582b3137618042fc8b5d0cfa3d322cac1f70396126c011927089370fbc498849a839707dc4ae8e790b5e0fc41f7955d0d3a38444ce888f0a8e0acc4dd85950982072c3644595928e16544b546c987de3d3438a88d683ef0acc4dd81f70d92225c73f83f1005a12ac07484a70b8617240858dad0d9a15a444746cd953631944f48a950a9e50ea364c6c9202e181c2fc86cc8d931b244fb88d28d9307dc15989bb0c0217e43648e711cfe1a0c3e5888f0a8e27545188a350b66174446c88db215642d4991888b143e286c1dd83690596291444449d5856626ec36481f70f96223c2a385f90c021a0c73f8e7113aa2aac55385b30ba2236446d90ab216a4c8c6d3888b14d21cd47108a5506d25ae24eac6b313951b2672e81f78c0e17e40fb86c913ce234c80b4889836a27520fbc2b3137639c44f3802d0c0e17e400d83ef0d9a281c22e845f0a8e19ec0fb8f8f11121c74756823307c63faa503c01b037a008c5cf89f6911322242d98a1493cf06f401684ab01d20fc425385cb0b9216bc4f38547056626ec58d8e7f287617541dc88db15b642d472949f7805a181c2fc93f493cf0fbc22e845b056626ec011801b12c22e7c4f74961805a12ac1f78df492bb00b47a4484580460fbcaa1845d0cf649ca3e5ca9314461acc54c45df8b6616562cd83a306431ff43db42e780ca2112159cd93005b0acc4dd81c1056626ec72c83211522169c2ef90d500b20e544e5802d0da20b9c38887cb052a387c4f38a2115024f4c87293a685cf0c8415989bb0b4e177c86a8e510bf2182c1f782e71cc239ac73984290b2a29f2190c2b3137606dc19047cb856606dc4dd432186421f2a2cac5630ea10c861d689cb0bbe0acc4dd85a71ca21b441908e050bd231f4173873512ba2484855859527a615844f4495d873a39443d996070d3a11f42cf8e1f1526158c54e45df856626ec2ef8e5085cf0b9c7374937872a01641494595a7a61f0c2db89f687e73efc1158fee8567165449b87cb0b660acc36883f3036a39fc4ae4595932a24dc3e582b30da216544d2495da5064f4ca4287c2926f24dc6d689730f9616cc15986d107e24f4c1dc8939107e069c07484a90b8635ec73f91d6926f1b443e58937005a0acc4ab86ef12920edc2cc91d7112e008c00d83ef0a8e37e249bc7cb0b660acc01686d107e212ec3778a3d076e1f0c49b89391276219c41f880519ce2c6c2e584a901d22574b2e8a8092bb12ec15987cb005a1bbc51e86d10b660edc3e18939107e339c0da8b1a912f225c25d84c11525254e0b4819c91af41b483e842f1da51f2e0168e7113a1178e2d987bc8b2b166462744838766458a1f9c6ef00590ace159802d07e20fbcaae8711203d0ace1f883ef2aba0acc016870f0d821a7473886d107de38441f98adb12da166c2608a9b08b61bbc2a38a2d291d0fce01683f3127220fc2418a0312d6339c3778a4889070fcc49c883f126642d4016859b0f6e0e8c4ea894719ce1bbc50c43f38b6600b436893d30f860edc37789d682b305649e942b387de0fc4016869d0d8216b424c80b7036a39c41f982b315b628c43778a49151e0eb4aee42b38b360acc3db43f387de0fc4016869d0d8216b424c80b7036a39c449089292156) (q (ReplayFast.packedGroup 6 0x2a741de82691d0a190487095bf29922654553c0df13752a7632090cf077a433413490d7052607b454e8a0b022234f2552c00516b52a761348293077a190486f86311d0a438437a91d100f624c2364c2690c820ef40cb958f072d08d63648a9d046a53f254ece9104723e22320c393072a0164181941703820e4c02c8303032e0e4c02c830302c20e4c02c830302b60e4c02c83050f5a1904a87875095370afc67089d68c830ef40de839300b20c141ca85910b0a17ec3198b5f0e9e18b4320849f036a2a6cb3a802f022202d254dc059072a1eac787825d161e32a46518ca5194e31242d984bb275e58ac46c4a998a96590254bd45b03492a561d5959d1fa52a4e0cf94e29523153426085d8951f166425d965495170034255816b0da208ea540d38d21fe4eba53ec627220929b637e91d094d316c451a4a558eea1dbc3074a4b8b6a3f4a524c39d26de0f5a3fec5b30b2e1ff49c6494584d20ae486f8945052528fe13480cd02224f323efc5c10fbe0f043ea47d18b8a1f4223dc74106be11ea189c6f70de2183a01bc0370452018c8618206861f0c4c1878fca86233d9c1888f56947b4714902404f8866131c8d492a6803702ac027801a811f188c274808e94730e74a9c4a358b2e1752518c5bb144928b620380e1093128961dc90af215643b43e180e90da2531a511c5bd25a528862e484730de212b250fc7831e361df200dc01b2175055e00d81569437006caab4a198036534250ac01b2a75284600d92469417006caec4a0780364572502c01b273d280e00d95a693ff006c8cd49f780365a624f7c01b2d610bde00d82f68deb006c37a49e9803649a24f3c01b299d14e600d853893c7006c95149dd8036562a4ebc01b2aed275600d8fbc8923006c24849d18036554a4e5c01b272526ee00d93469367006ca2549ab803651c24cec01b2721265600d944e923b006ca1248f1803650c2406c01b222d035600d80d481f7006c07d464b8036470230cc01b2369183e00d860e805f006c01744e78866480c70043218fc604320fcc04b03f108ce284914880d3186403440a38b3616ccada85d506ee3c5a034c0a30466197c034805904aa01a411980a309cd06ee2cd85b30641028e119865f00d20164051825d0376192cad686591e91192e119865f00d20164051825d037616442c5838f0726518c12c40a39e9201dc9388059072a39143d587af0376584438882950da2186405185470b0a4af43208ce519f233f467f85a1076e475c2f48cfa8c3326cc119427f8b3e4e720ddc1bb1bda3d220ddc0690466197c02c8395071e1614106825d0376082c27e870483770afc085928104fe0282051c23300d206ec0514259a5d60d2410d41bb8f5a162c3d5858f21a2143a051c233014606ec12c44e79b0a2e7212cc0690466361432f805904b2028e03480590466197c12a8d8509ce01d4051804d2db62e72273c06904660e3c1c983450a1e162c3d5858f19c508ce71c80691c8a1ebc3d6861911e251742738e0d123a01647178e130c96378c71a82331019247600d95211b55203665c84351c65139e72280690b1e1eb4478945d0b0a203431485111c6e390471a864b1c62378c273844b1aad203600d80590f5e1eb440648f1803601643d787ad07262d7c406c80d0c1e195447882530d0923c6338899c901b180c58a464b80b238bc70982e51c81190602c8e131bee09f471e463d935638ca30cc6190e0a01cc09a80a10092527231ac7150d8d18662c8858b008e04dca2f80a089970164709406980b2272c03486191c2501a631a8e45123a265426589bb1396330431e8e1b00c60c3402c80690c8223cc47888f5226a462c40683e30c964bf470b464b80b21eac3c0851d2372385401b90fc8c831904b5a866c80d324744ca89bb139618d4660863d00d201643d5876304ae333a31ece45132a24742658e3f0c6a272c4dd80590c7a247470d463d80c6384c31e8207109a23c4b54864a8c6b378c034c9cb137639144ca891d0996274402c8e1b1c6a384c71f8dfd0c6a186411582a300d246aa4e8c13500e6016470d8e351c26190431a822b0c960284479804d008e440471889971bed272e4ca8e38937726544dd49178f5a18cc48b44cb9c7238d426584491395132e71c80591c26386c11587ad1c6627446f8851d2556132c68f49d19c721eb43d5830d125e390c3c689cb899638da4e1c1b3031106ee0dd844d089e39b248ece451e92132c2c78e370e0a03dc27e8e33048a0cc42098de3123a381a4ddce39136738d42198e329357386c71a8e3d024238c24d2c0591c36384c1148de2932b39143d58f490e2626524cecde70d0926561f187e4930b01248c34973a28e42c4673496d898a45c24b2c01b052e0a54055912e92c30f0493c40d38036032cab340c78036034c063495797360d7c5cb4949a77630224a2c01b0c62512a447c0172411182e1ae83d88c0f0de41ea45f987563e82258c54f2b6912061b183d8856707143118043272d00763b093288037006c15989ba8037006c2a3801d21c635d400d401d8036151c00e8d7502ca2ab200ec5f90c161d4a00dc01b003a26520e5c4c50901007625889d10b9e00740e544b1ab2e272a1f8c5c70385072e0e59000805b165c2b840298b3641c2011c4c50bb1007615989bb1b5a008c819801d0a8e223a00ece65003a) (ReplayFast.packedGroup 6 0xd042fd860d0ea5077e28589910f46077c1a082ff158a0d9c0df81b30e6a0d4400c80210056009c6be885713f228a45668acf153d215e42b83d5110242d42bc89c693a705d454c49b7a1da2b449e94981946221fa1a0c981068126be4f887ec934f155451a493da16a4f6a42bc3ab074e277a1a0c8570682077c1a8893d12f20e6c4b783ab286a220485a81bf136e271c2cd90d92c0e269c4d78a329387157455c49bf8b3617524d7c1d3039a0594184499985463f0a4c0c1b30f470d0449e477da57a2aa21a0c1df0efa260442b83410f4605941a88999134e0e9c86c89c6933329ac4ef83ab21b229d23d1c1b7023a142c0e1898706a20f6443f90ab13162e7c4e6434183be0d4442b877d135e29d4517959911061ffc4c089990682047428581cf003200840e981cd004e543c18480e70e6a1e7c3d187650ec6197c5618ad904ae135c4c380a10302158c0e149af90ae0e741a089810efa077c1a881d3039a26bc50e83d910fe220444190ab216a1ffc18487352c0e1ecc3d1859b0d3a29c432f8005036e1c6c39089df0da21f6c9e98a78935f215c1ce81df06a226041a081d3039a4f7c4408883216a1ffc4bc83090e6a581c3d9879f0f46166c34e8aab0ec6197c4db89cd0fb61c821a0c981068226624d0c45d04a2116a4ccc5fb0c1a074c0e696608683151c42b8981023a142c00c81d3039a009c1a081c3000a16aca87830901ce1cd44cc819500d2171c26b84930a2526662a384032d0a43844e383a509ff166c11e43419302074c0e683090b46151c2fd8019068213fc26b8513082e2386034946c89ff26bc2a88998868326040ef87350b46151c42b877d023a0d4430485fb0032009c1a0897911c20e6c2c3858d0b1e13fc87083a5295e21fc44090b52a1e039c0db85eb2aba1a7436387b30fb62b5c50048e18efa00ac010818f0c0618343c18427023a08940e78019039a009c0c080e7288638a44d080bf1dee3b844708f04930f1eac1e690e08683180c0e88021005618340e985bd09ae288c29e877f0682471a4c0c77d03be142c1b7477d8efa215e28589908efb077c1b3877d10ae07441e281d3238d215e0ef83670efa142c42b81b70fcd215e2fd860d0ea628cc81d477d8efa25e4285811d0bf618343a98857038600640138981032e039c870858f1c8a39042f4929114ad26064c383ab039a271c3a08a612195215e0e881d313b228043a08e41072d1df61a883a5078e0f0c4e994af10fe42bc4b789cd19ce2602150c3cb039e0744a2941df8a1626443be95211ace08940e781cd1332027433d845908ae24f44df82a1039a0d641af89c31892077c7c888571f1931267ff88571ff5077e311804303be210c424884d112648ec95084bd2009270e0e781cd1eee3f047e28fc31f6a131425e8f3d136e26840cb913085433f9c7f48f891f7e0a847f5491b92360f523bed521084e359c32f850b132225e41cd877d18ca26dc2ac89c318921d74627898b06b24f7c48dc91b0f41313e3ae81cf03a60d143bc83a5139a38ec84649c3aa4200640108427014204d44e1818518fa313c4b749c3804200ac4e14c7d82d6073c0e98185068e25bc1d28f27214d3196a908019004206fc0504c4f8a6a1de454589cc9893073c1a58c488efb006401084270142180c015860d135e313c0dc818b12de1df44c5878306b21d940ba8f6a989f26bc2a880190042109c0508135026e180c2fd867d0ad226dc80984b3134212ac8b7870f25793126188898a941316d41d182f48a17142c1e089cd0c1a142c1e083bb0c061dfc6248a09077a313c1b589750ec6073c7e581ff1301313e306850b07820eec301877f18920efc0e78c4f0623319418783111eb90c3e18c830f1f7d31967fb830f1ecd313e01095249893142c1dd898a94a3073c0e68f9d2c6a3fe2504c50b077e25bc504850b07822732504c50b14a2142c1dd8c4913160e944c387a703262822624c5bb0a160e940e789331072069c07483a50f860f845094b9fa64226da528c3bd1301284e368894094130b1cb6289788c6b1d04528450f8ac64a1a285c50b1466142c2fd860d21c21d4c720450b83a60734285836b1411142e509850b21c218d4287463d8ec629d231ad0e10c0617ec30481cf039a384c4d28e45248a18d431e450f86ca2e7a285d0e1173a143c50983650a15284e0e981cd14130c0c0b290308a1f0dac6b3450b8f56284c301860d03a607343bf8a090ec62e7c73d8305060640c4285850e973f282430687ab0c061dfc509876307c63a0a5cec1cf039a38e4709822b1c352ad63e187030bad29c653a86ab14e12986781827d1f31295e52b8a610e8a2ad252bc7410e7e295a5aecf991f9208a475a4b1b839a3e7258acf891d4e08a47df4b0f8d8a317256dc35307b12b5e5188ad895ab1a745244ac980d244f2560c19722ed2ae62d18e468efb180c0e7860d03a60d141a583c70ef92ace2cd94d6955b16ec54a4a33930e1d044e3450d9f020f6224fc50d093d285e3bc929493a70f1c1e283c31466274c50b80f12a9d2aae4df86ab138d0db61a9836c954f1dd43e84a9d878609a415f839705a20b4c4a280cd01be00ba364c6ed0fb11906105914a82af2a741de8641219a438413486c9052a07bc02881568d932a7407286c9153a0a44185862d15560ef432082692b7e1b143478aa69557))) (q (ReplayFast.packedGroup 6 0x6542ea434d9a7a0d324b7caa51ab1089e1138eb904523e7a113c227045a3a524b2c2c72749256644388b110fe42ac1d685b30b362ad46eb494d820e0af248ec76d14b523c63548a4691c716fc957468f8d1e4892348c62d0d22009a00cc019173d006e00c801a86270064189480d803229523bec01915391bd600c8964818f006406340d38032034a31ec019143118d600c8a108c1f006479d460d8032281a304c0191a91180e00c8a028bf700644ff4539803227da285c01913dd124600c86f487bf00644f443198032279a187c0190a710a8600c89e283a700644ee41d18032275a0e7c0190921073600c89ca835700644ce40d580322652047c019123901b600c88f080770064406402f80320352015c01911c5009e00c860e804300bc00cc2a103560894036802b039a073c00c8021061e027c9ad83750c0617ec34194550c1a074c18c8027032e0c2401d8750804f006401081ab044a0c3c04f83df0c0600ac15081cd039e4d6ca2a81d100da0dd414a8a990e26269404785fb0c1a009c0db8a052a1e0f0c3a8897916ba1df44ac43df854206ac112806d039e0064010830f013e0dd44d2808f03a253bc0e14319854201b4015808f0bd228dc3f3430f80560a840d5822503a201b41ba808f037e3c6c3f3408f854201b404742a1839e06ac0e683f30056180c11285fb0cfe1c540e8830f06c60a844c8430f803200840d58225162a027c08e81cf039a0fcc30185fb0d06115c213802b0cfe1c4c38a8f891fe23fac7f98d891fcd0a8614a850a807707340e882950032009ca87803b01cd01b601581ab044a180c285806d18ba51545ce406d80560f7c870403baa4616340c0402b8056379c0d5822514e900ae0d582250c0617ec0e781d1039a00ec015806d06ea0dcc7228a9f2cbe0cbc932868308b20cb42a0408f835608941b9406d94a206aa015c08f004200ac0c581ab044a180c2fd81cf003200840e68fcd153e597c7b4867f248a027c0368a750e024044801811d203e3eac783408f8356294401d81ab044a0744722926680773d140d581cf039a597c5288a9f1f9a3e7411286030bf600840158683248a109c22c90032052404404780710c9a22348c5803b084648d47b4851d24de40f20efc399168906ae0e681d112ea077c1498c5d06fe0a8430481ab0e2a359c1f181c3130e1f9a0d5c97503be07340e8829301ca0dfc1508603039e183418789871c8a3f3487083c503561dfc7b4903d0632407c537894d0976299a187c1cd03a225d40ef837f0542180c0e78021005618340e18aab0e7239140c4877f21c23da481e83dd061e262a150c1c1132218f468b897503be280462e869d0542271c31a90c9139918d6b65918f0b4218d231ec97503be07440e981cd052a1a74708835106ce384c1848735036e385458783d912de21fc44090ab216a463c31e4b0f961e25d270ac2a11a2d384e4ba81df03a24a5a708c97503a2077c86b81972825345e4ba81df0c12345a587c36b1321182630485fb01ca2c3a68bc9752ada077a150c2a10c12180c2fd860d036e06fc68b8f6492cf0edc85f495992ce1cfc4ac4e0981ea522a6f3c1d1039a0a4c2854d7d900a45a256cc0db2b0d2a3674c8fd71f4608a475e4a7f8d66291e2d08a488d9b1b34b098f8704623ee251dc5b51bf127368b489cc946f1eac1e390e0940303943608de693d7168c2b185ea8efb18342fd86090c06345c2d387db0bc21df451b8a4729e6498451d477d8efa2a345008ad91afa2ab23bed3d914fe1df49ec8973257a27aa53fd26114fd381e25d8b449c0b1bacaf44e018b6a2a526fec7410479370e85590af0b76370c0d24df9898a59126fbc5490ae137d699594de9bdb05ac8834de783a2073414c4dd78b3629226e1d377296514fe26b855d0a7d2c560e781cd162936b60f3946a9b57083408b82bc867b1c7c3478720866f0cf419b4d9385a24f5a6c4c47d2d3e1c0c7c24d8789b244f26c2c6b31d4924562cd8741122a222a6bdcd7b087610d48494d7ba106113483e4d758072361a6abc28b067d34f600b8013031d348e1d1935d0f6d0ffe1ff8f8e9a3f01641bf4cff86be123267ec5470a290bde1e182f68f9b0ebc3e6428d80b20a32516c5ad1459274e1d889d2888f10fc2234cfb80b247ea287c5a30a1d33e63878dd699cb012478c46c987961b224bec3bb12f9338e2198e0099c3189c8f741f98c5607e2667c6bb2a01330602c8e1884ef09f413b4cb99dba1dfa654c2252d050c561d78314994f0e2caa842f799c20bda652ce9d2235328e1e5952898fb0ea4aee4a1193ce2842416c39f105927de1e389f698db18946364c6587465352627c625296d312602c9512973f171452a87d4963713042628cca95af135c568c55f08252b3e99e916129bd2b362cd8ba8958709a46c4448d891a175255cc3ab2a812aae0e881d30f560f041cb485390a62202554c3cb072d288e5119434953f073c58d8fcd045640b254cc6030bf619fa53cc5b3268925b61cc896c94eb073c01081cd2cc929c664c800494d70e6c54a4a618ac2150252bc0f10a1928ce9ae85788c7b2b6431e94b28c830d9c32048578b82215a517c7db291528a62e093ea944721fc85790ab136d28761a989f9873a53fc3da49df8b3627661ce835f1a46222a42bc7db292d1e8e2cd8579068343fca6b41df83be) (q (ReplayFast.packedGroup 6 0x1494a5944b58b7e04643aa4007896a270434c800710571f6c2e086eb26d617aa34cc1b7139e272434c85bb12e11a662d089710f4e0fb41f5859d83261a62278c5511361003e3a083a914c9001e00389cf08f213c42ce800f0b821f6c19383e707d21bac46b87d7078e54fc8328509082e014ca17459d89e20c9c2b344f18a8e15744d48895139105564ad889512d1003e25a89c080172ac444a8ad2800f245c2dd8193075a1e9c2a383e707da0fac4a8859d114e26942be887f117624cca5989a909e2151c007800b000e260428e961f0ec6055441581788b3b16742d08ab692a3151c2ae8980896b12d44e4848587ce0fac24244b5864e06fc25a84bd12a112161ce85a1090926061d689b107da0fa42db876121e24d6248cc3e707d612f4242c6a9090a5382193c1b7064d245e0db897092270d6486c48eb882657cc00684dd09be1c4c22d8319081a074a463c7350f6e230e34e8d80864f0c9c4b845db8bb6009a420c1bf127d15f60c983ed07d615f442081a491532a2c3fcc0e9034e4cec41f875d127247c4935477782ca42e2319c39d286913ee40685150c665082193c9c911860f3c46389a9064e16e44d887f90a1d0c9e4e4832711860eac1ce87772b3a230c1d5839d034e03a445485a1134606fc49f8a9509f6260a3bbc9c9139e230c0c9877722d2168443f8a251345231e3d2819307da0fac2cf88c7114e2484a4148c7875616ec2dc89cf1362520c86c892d06b220144c68a17228e260a461c1c1132522a61ce87a503260fb41f588a710fe2484a1a87972c0d102e07490b2864f0c9c1f49081081626c44e481c1132622543fc89a8912b0f9c1f6873f0b3e4674a4147f993260eac4e4839d0b7a0c9c26b87f9139e1eac3ed89c107ae220485a94e128da268a3fcc9c9132652f443f91688eef1e941f683eb0d3335f42be46238b024a1a2fac98122d1123e3b283b102ea14b2205c5b907d2272420585a1134607040df8993127e0e7454a8983091e273c6e7852b81d213ee37e94c6891f267446394de8817064c2dc87a507da0fa41f58879114a2204461892b0a561d743b089cf0fbe264c1efc39d07565642193c1930a8e15842b189b1135216e44e4859f07ce0fb41f587a50e7e4c9c454427b8b8e4d3210cc1972d8205a20f0c5c92c05021e0f3867704b901460e881b0807f0c9c0db848f000a166c04382cb02ca06d427282d900a23c6ca7787e700b201a46608e030612109c01f8735043239dc48b855f1cc25064311946f0baa225446d87f9216a369c0f0421982ca0144a778069078a151cb42840b05fa281c2fd4051836e123c0028087064e27dca8781b502ca16ac165825f00a21cd429c835107be151c10c827b030a13ec7169697180509ee2d581652a1e27dc02880ad078a0bf4a55805325ee09ec28942198b560594a8789f700a20b2c29c835107be1d343a780ad072a06dc04381b5078a037cb3b8a1502be008410c834f0eee1dec3f390111ed2148c6034539aa1e059477c828b0605014605683c505960c24028828b1de217ec4f7851902be17d42c3802104e6044c0d843df864e06dc24780050b360f1416587350e9e1d341ef8913123242d44588da70baa27fc4e895d50a710f7e3a6874f0e6a0c9c0db848f000a166ca8788eb13a2369c49588b10baa27fc34c83de93ff06dc24780050b66021c87c43dfaa220f7c7c149d1810e06d45d948eb8e9a1d3c39a950f015a0e542d583c50596037cb3b8a1502be008410c834f0d331d743cf448f810e06cc0da8ae8810f0c9c0db81b313ee123c04381652a1e2b341ce81b5078a1a6439a874f2b9e08f45d583a90b9a2e544e886c929411a6605b82cb26fe0c241a881d518920a2c1ec825f28b22e4a247c3272a1e06cc0db816506c60f644408887216a22c41e282cb0d322bcc2cd857929ae1cd4578937f0612171ca4c84d700b2312402880ab091e0a2c0734699878a0b2c00285790e6a4dfc1848c4900a202b42fd82fc864f543c1e2832711d6543c0b289f7059633dc1a88a03036e06cc34c832713fe02dc1e283d9110a208c50c8a01025612ec5088c26940303a409194991401286609380e925c5284604182fc940706cc57b48eb81be0bf234cc00516dd0c9e1e281a92a1e281c2fd82cb02ca0144184874f0e9a1a6491e8327004d1a6616581652a1e281c2fd80510612037c0d681b5036e16ac50192f704e61a6413d88ea940f543c0da81b7015a280e78d8f0929dd13ee04184fa9403539c61c49ff836a30324fbd50f02ca0b2c1b38f5b06060164a7780ad13fe17ec0af44fb819e17ea17ec15f061d09ee39a950f036606d40db81650596135c26d84fb13fe33dc1a882fd04f600145008a33000a27dc2a78c38940300144fb854f180d27de00289af205109ee57992dd204627dc7c88b2116a22d4c13d85b10b363c5c2ea49ff85960d9c7ad8669004127de57b859b0af208f449583a91162535c59849ef85964dfc1848367261127a682a8ed9045a3f924f3c26905a20a5486f80510041278e2d5803b0a3127766d78dc491ab23544ab49d7a18e57ea4e6c3af03fe0a924e5c1e32309271e2d088d2934b0fac1f68878933b15bc2b687610a5526561ac835517b926462cd93392641262e1d6839d2b2e166c1ea87910f2e4cac84649878b32234a4bcc0bf04c2572463249758b36) (ReplayFast.packedGroup 6 0x30dc5d184c51bf2175c5dd88df04d220049aa869d0d5253d461049638b6a166c61b84c51bf2175c5dd88db216a222c4b18be48583082c16080e927d9230e0fa8af118722e245e88e0f186d07d60fa9301187507d60fa8c3487df1bbc49841f583ea2bc42d988c307de09a41de8c390b362e24b1588d90bae131461b43ef87de166c4ba8bd12c9a30da4bacc6b12ba3252461c1f515e2230c13483bd158626745c4962b11b225d24cecac3077a09a464b8dc12c5623644c348c383ea2bc44618b8917a2339c85788d9223e25d64e38c2091872bc464b8d3f19ce42bc46c8987223e37023e5c1e321ae065c71541f583ea30d21f7cc971a7e59346ed41f595e20fbc1de8c3917122eec1d187cb215e42acb158317136e0e445fb820b148a0f8c0fa47cb8b660e8c4c48c2b0b362364490898712ea17543e587b7118630820facba317762a841f28be50e82075c81d81f51f39230e2a388c287df2f4457883b707de30e45c4859b19ce03c4a1d883926761e2485a87ca87df342471683ef18c1266e0d589e693273c6c1b281cf03de55e24c6c3ad21524e120c7c14b031d262699790ff134d260e1d49170831f01f40c7457990fe236449083d5137e1e5c2bc48c38e6a230a4c0c64b27991b9616583670dc925ee1ce932307b64f7a4b8c2690786433ca8b8e8512b3393c10b81aa8e9358ac43f44ff800e16ec1dc839907ae21fc85587c30f82190c27f8dd712b21cf43a49292830305740c0496992b245a24b1c36b02ad257e1e38779112912162a3848492ab1bc400c49518cea1c823ecc4d72bf11dc61e387710fb1253e3bc86c892971e243da493f8756436248cc7ed021922562e489d090f342ac1f647a18b5a11b42e192bb145a164c080810509be00822cec5c708da4aec2c98a2d09be074a2bec46d0302136c51681d3238914fe06c819c89e3171c04781b08017023c1874007800e002c4dc449789ae4aec2368181003645da242d40729950fb63e187c10da21d749354383819e0384010437d8b5a11b495d8a2d2cd201e4010831301563e92005c00b139105563558d2280170df40058383139e25c40da81b3132624fc2a781550aaa26a20aac9b1073a1eac2cd946d134624644e0948b01ea36cc4c48155131a0fae3a089f88707166c3d283ed07d6064c2da88a710fe28e42da87a50b36064c1f583ed114e23640cf80070bae0e0c0e1893f098a273c98089c0870706f44c9437d86fa002c24289b1036606d42a4854d070624fc4c989a9133612ec1d685ab1346100c23684970d3a375a242c00b090a13c40c9897089e316cc2cd87a507da0fac43c893312e20ee42be448593620df62d9859b0f4a0fb41f5838306fa24fc0d981bd12e216744c9437d8b660df425d84c51346270488f846d2bb659a495d897b13061b44074826112cd0e0e2d9859b0f4a0fb41f585d711b223944538805032625c40da916913250df62d9859b0f4a0fb41f589710326229c43c88d9126620e44e393d321da574c4d1400b801626744e4859b07da0fac3d385b324ea0df44b48971036a0e0c4c943e98b56135c1f443858ef21512005c385001627221f4c55f0a2905561af89888017001c0058abd02aa2a144a884f082ab001c55e895112be2b1c0038abd12a227d41e68981134a2afc7548a5c8017273c4ce89510f5626742cd800b07d20f340d9853f129e0554a368955090a258c0f08ea912950fa62cd853f13ca0e741f489fd1b6627841ac83a727be27e4a0588830e821a743ff87a113b50fa64f2889513e61eac242946d13d9002e00583e912e1002e4ce89a500160d441ac898d0ef20f1c4f79255131127be0c28970801722543d5859b039627bc4408883110e42d43ff88b12d96176434e84bb13fe1e84005946d15451e864fb86eb01ea1d7438b865f0f4127fe52c946d14a527de37591092a2203d44ed49ef873a0f3c2e293df07aa0e944f7877914e63aa452649ef800e27463ea87d90dd61fb24d2c59b06be4d74445499d800e26e2242c4b90909257e4fa81b312bd26064a889f50046236c47290b5100a184c8a38a27222629024b4c3ed07d6064c2da92749063137c0be815b106125462da895092b70e749ef494b9df6252a1c1c59b0f4a0fb41f59275070615c24a8c19307d60fb43d2859b10f2236c4df494382ca231656281c2870b001c4dc83850b3627221f4c1b513250e1600389b907d20fb41c290c1118a237475d438593921e9400389b90b620fb41f589430f4a001c4dc83ed07d606d42ea92751326236c1be8385216a1e2c3da494392e2064c93a43858b360e741c243418b360d044454917922e44f21c2c3ed07d612341c1838524e9245e26d81d29147128c92b81d2908301349be453f836a06f44a140078382001a278c1b513e9001e003899288a31a7405b90de864f59bc33e4007864e266c0db800712e10f9e2de853e800f001c4d1845107ce1f6c1d5911f12f62a1c278887e87cf11b42d285bf064e0f9c1f49497108201a42c984f920c921062288841023a067c45185bf08da169419383e707d201a42c994d311c6419426e86ef063236543148d7b1d99228e19385bf0ace525a228c451138113c651889ce88a3001c4d18841064e01a433283ab07ce0fa42618917110a228c228855709e251b44d4491787ae0e744e448bb80a643122bec57d0d33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ac87d8c4717da30cc5ec835f07524362535caab2956135c2d58c9d04f6151c2af806917ee3eec2ec847511b6239485a880518c229aca4c811503a600ec9094c619aa64f6c6d44aab830a06a43e98c9d033e2aac87d47d3830605f43e94c499892074a5fbc4c1097636c24a9c58109be254a535d3b529b62fb2028c3c900a1126e2e781c30b8e126c2d680e52a0a447c5fb94ab14d6137c5a88f292cce1bfa62eca6b1893137c2094a6b973a29aa5fbcb9d173f05f45354b9da8da17b40344b6f8e82028a5a8c695199d2d1620795e29663060c0d4808f162b192c773449b89362c3e2cd8599184d126e24d8c9d0b9e070c587817d13612c3e24d84d70b9e070c2e394ab15a615143ae827b0a8e509c5e4449b990e126a560c0df011d2ad65ab901e954713046c7479d84d21e7254ec5b311a62a8c46c90ab0f862ad43e048d3a38a2b4a14cc26d0531126e2e781c30b8e2a7472a849b030a52ac46983b7284e475c3ae86d11b7d2a7eb3d81d2953b16cc2e781c3075a2b043f38a9d030a526454f8b0f11aa0f6443f8887215622c484687c329521d743688547280e59a254fc1850b8e137c5694a9d953a2a7a587c6cf0b6606bc0d481d3161e2c543ae908d127222c44c385d7098a309258ac6cf161e0eb42d9879d158e0e44136869d0d8a2c541a4835128162cc42a38540966312340e583991ad12c561b78c6c961f1e74563839104da1a7435f8b0f0eba42344998939216a22c4b658987184d2c3e5878027063219c438f4b0f89ba1cca569c4130a8a151c3ae8a5a958f037c0f2829a95832b0446a83d910fe221c85588b1211a52a43ae8547023228f2560c2690f3a2b041e481d1147e13c2560c17d29552afe9e6802094ab033452a4abd8aaa30ca55bc5c327f92ad63ae86d12801234e6438d2b1a2a349c4698d249563157c1f64aab985230cc5ff8bed097615541a983991c45126e2e787e706de1b3c24d4a9f97c22a7c5f54aa5873a2d1254ecc87153a2a9460f4a9d954a309c54e8bf2954b0e647034aa3930e300a54fc39d1c0d234e9c690ff11a52a761a9874b13f12a6e1ad8da492b325641954a9995fe26445804a8586c2199c98d4a8185260a6c312931494eb248443cc54710f126c60e981830fa7023c32589b08937126c6b987d31aa5126e2d9849b1ad635b46a38d7109762a0224dc5b30fa64c846a5849b1a991f4e6ce87d294e7173c5264a6fa6422fda535d149221926060ae89810075299e7bc8c3494bb035438e4a598cde1c7a0c7c18f0571295606f80209167455c3f9418189b60602431c39b098a166405f86ad14b252ec2bb848b116620144318a5494b30e6c46d88e510ba201452aca5307022a1a529c0bf0d5a0a12528c72d029a138a526cf790d4f1594814466986ce078c1658f1b1b7219a4b1f826b02b60082331c6630d4e1c324fdc33f0e5e27ea523c5bb14d5126e25d849a948358cc49a4a39949642bc46c85b50b32396a51bc5f725b51cc62c9873109c528ce3ee93e8944f1eac23692950b924f1c2c94a2587963aa250fc59b0bae43fc9d34851847221424ffc3a31311201e2da880714950ace1598c3893eb05248a4491b93ea1c7a357c6ad18f90ace57881f513fe1abc61082b3187606dc2fa8b8885672bc43578c211d0e1eac57886af18420e745e883a9036e2e2454a856d0566566c5dd957b186d1abe0db8b89075626b448d8bd111e230dc5148c3b0d4316ec1d588f10b420e74524823d07ae1abc350887f21564e3c9e9864314331c8c47d491b836e2e241d585a1073a2a544b98a490b5e30ec34e86a90b4e30dc37587db22121c5cae585eb0eba197c1e3854717ee0d6448d48e9aa1e0b2c1cb80b704be23a247dc6df11f622aa50ac7ad229d051e0729505072e051c14c4a11824a37ca159d147110242d423685bf0b4a0e74af685930d3a2744b65856d0b3e2a546474007800e0aca3f9c0070fe517c600385f08fef001c3fb4011800e0042455c0071155233600388cc8feb001c3fa47f1800e1fc2503c39d01e2567a500c39d0b421aa49a18a490da20e943eb49ff980e07040fa49fd89f244f24fbd4c326fa44c24fac625225a09a48e889310d72091c32a954d004e1eb419549f38d523cc2492c6a9097a2494384837b06ee42f24f7c26118c927b63d6849093cb436c87649e1878e276e3ed95ea864f189419349d181ca54142809130939f03e426d82a093931cd43d8499d81e204ac40f8821215e22b49968fd283eb30d44ce81f515e230e460389c9186e27445e895db2c42273a4e8c9c9186e166c1d49147047a21fc85589d1187616ccacb87890f8127462cd83cd1d5237f45f249c992d230ec4e48bd122260bc44e7cbbb29e630824e4c59b0752375cabd869d0d522eecaf68c20938f09a41e487ab0b9a1b243769589072e43ac397833f0f0526e61e2921d137217ec2c88395260d0b3613483c929923a14b1880d5057e2a6c0ad95bf059a163c74949c181ca57da4dcc5fb2cee26c623a9306890f02dc1fa8486935303942f6457d88da2b042be49a5880615a49a449a39d0a287a4cec1b503e925d61d082f483eb07d40e148c7918e1ed2473c00707460ee42cd85d722c6236446d90ab216a52cc6d387b70e46190c30d86a311cd258e0748e0491870e7470041f5986a2bc40fa88c318722e242da859b12c6) (q (ReplayFast.packedGroup 6 0x24546aa462d9546176446c8bc917de2e6c4388a9a823f014464e85cf2a1e070c50883cd05f9002e2e781c3165a002c72a8a0100a2047c6d98584823f2cc40288a010c5a0f3459686cf00162c1c38085470f76173c13a91130dd636cc44a960d06de1dbc3ba86350c2212ac323811f2391191e826904920963f3c34486470dba23e447b8ad30d692cc6500948b00a12cb650080510b9e38240e14b07a23e28062e781c30016395402885cf0fda151c2e2847b0aaa30c460f8a01185d11ee2e787ed291a0f342e287ab0b5a0394a82847b18ba11b48b24585932a161224ec18702fe008220ac6eb22122a9c3b781ab0c6a19dc38c400b8b9e070c02885cf079a12740058415132a22543bc858586be2f6a20ac00b093a01441e685cf039622544c88585223e18b437587750ede18d42e78ad3082a176425d957d13b92b4e3a0873f17c516161e685cf112a1de41b785c50f561fb48bd90530a5e14d477784a3209e164c25d85ad1849002e24e8051079a17142e788310b0a2b4c75487ed00162c1c23dc83108f52c1e1ac8bfd17f628045f94ad380a20f342e788950ede3aa43f6917b062607bc418800b093a16140e58bfb074e0a6c34e940b188516161e685c50e861de4a4c8669030a03dc58a41ed852e0a6c13581ef03da009c0478584828f2a740a3449d80a20f342e7849d0cba22543bc899114b726545f74991a2260f3444a87792c1a0dbc36787bb0a3a26448288fd50fda1f1c2b587010c5a4164213904320ae1a243239115237126468ba836f20b519766ce8d510e7e353224ec051079a173c24e8ea90fda45ec368865d0bb2237c4008c0d18061e7c605400b819a037c005479f8d521c2232ec4c50976365a316c3cd0d721afc40680190e22544224ec83100a20f34072847b81062cc418743f1960e4e3457f411f835223aa028c47b00a2173c08f862d093a3a8c5b283f088f7173c0e1847b0abe014408f862d16ca526432e879f13222d045ba8b4d0e8228724c8cae515ee2644573465daa1e284413d447b80a2047c31685cf16ca11ec24ed499038511ee54f83f195f216cc2ea88e5100a506c5a1898b1695068ea1091ed07d1014602885cf023e070c0d4827b0cba2d42028c54700a203a42e7811f0c5a2d942b584d7093a2b4c23d81a30eba0fc42a2447b88f6296c5a98b6f167511ee5aa8b7508f62d02569cc9d0b56173c0ce815d1659127624e950e955715545834051955601442e7811f15a62d425b5ca1103852d462e787e7153e2142555c0510cbb2aac32e4b038be6194c20d84609557173c5558ad3838606a413d4aab81be03a42e7862d023e2d8454f81a30386150441881d116d52a7e2aa8aee8cbb173c0e185c7035220c429e8581033a05840e9405181d2173c316811f0a8e157c5b0805101be068c32e819703862d842e38a9f15f2151c3ae852f1556296c0e892130f3d068e08f816b1422068c5818b0b2b2e2c3232ec5cf00a2127606f849c80a3047c316855f16c2173c028819d038616042bf81a915f22b4c57440518b9e070c32e94ab0b9e070c2e3865d00a2047c316855f16c2151c555875d0a8a163426e84df12a64524024805516a240bcb3c86750c692d4614d80a72cd1014608f862d0abe2d842a385cf16a206740e185810afe06a4418854500a22dae3ae8aaa96a3056c0b085cf165b074c0e14b1585960d3a555caf914b6509c5964a9d8d861aec01349c1962a0082428c6cf167a4272316c62d25751f4e2cd859716d518b62e7862d03851e7e5aa8b531686264459d45ef8ef61dcc2f7462d8c5a54142e380690d0f03942d6846d059918b62e781c30b5a18b402c859c8c5b173c316865d8352070a316c62d0b9e070c2e3950501ca16b44e086870cba137c5a8854522764ec4794468781ca16b4203910c8cbb05a42af827a8c5b54142e781c30106056c0e9449b90a227a208fc11f2576126c08f80830b9e12760e1883103a50b3624c947d0939047e2e781c3093620c43cf87d3023e065c06f81d3061e0e2ca4c85c70c5a0dcc0f182cc8c5b37fc0f4858589ba1512166d4990b8e0c243438c9e85331dec32e411f8fa61e7c2e781c3093620c42e3811f033a1f9c2c08051045e06bc0e981ed0a8a4dac32b8299059a0e44184910514fa18b439042cd9d0a56c431a422fa2de0672028c19d0b0a0b34028879d219e07b4555829a823f1f4c3cf85cf0386126c41885c702c201445cf856b03a60c3ca4c838d074a4f343018c870fce2a7461484bb1e6a3c2c08f8ed308b20254a5f8373209e56f47f09093045e330a279c73f09e52e7e2e781c3093620c40b081d30b9e070c2e387d32932150429e80f909ba24ba560c0592c911f4e2e781c3142206a42e387d322520672223d3fb088e3ecc82f4aaba47e549a3e9c5cf0936070c0d487d285331bfc05382988fa705843e94a11819a2b023cfc5cf0386126c41885c7193a00fc0b2950f019a023c010805104f6151c2af82fd03a60e2c1d294230eba2c3cada8bf70bb223743ff8a1100fe02940f1830906061cd41a8879e94233dbc32d81e32b720c2224dc5cf0386126c2d680e515562e7c88f87e90ad6167488694731bf611545084b9f8936541407285ad18ba2aac24d950501ca16b42e78b9f03852e765ff835317d92aae24d8a6b81ca2e7224dc49b0b9e070c0cf8aab2956) (ReplayFast.packedGroup 6 0x31a634a84aa8e8b05ac112851d0b9e1f8c4b086d11ace01f412d82530cbe078c10186cf190e176463488df11ba20043ff8d6d0e8a41ec7ef90f31be135b63858be89acf448c47683970516094a551c5531a3a38342e7856b1966025404d8aa31ace35a26b5c5c50ef2151444b89529ad3170c8b784ab238a15141c2877b0d29359e29a817f16764b5423b829718c21b12551caa31aa7170c25591c5245a1512551c5530b9e15ac005822f1965154e95d8aa3001611cc1f08d1d0aa63544108818706961dec6b34553954611cc68e800d0016154c0238075014219ec51e91852606116a2a9cd53190e47248098553100e06d462f4d6795a60d1416986349547002c659847307c234746b38095013635a455183910c9605fc1a483450ee61dec12081ab05352a8e1498297142a4c0c5514d69801a002c6598d67045f02540da9121045d359e0058473190e1f748e49013157a154c1db8d59a2c6355636884aa98e331c45b7853a9aa7117423180530cf2106a6a8ca55032e35360bf8d929983449436e44738b8612ac25491bd08e6353236ec25b0dba094a637c25b04a618ac7d44c698bb2236c85a8c69198231bc4458c909a9b195c8df4d4b8a8213748e54cb99972201ca138b90953b204c209422b9f9a40b41158f9c93d32a74a91449b93d2126c75e82311fad35269638f189a8f01ec039825a815f171c0d88183014213c40578cb29a7b079412a4d3584d24d5c86f4d33ac5a009a693cd2704b534ae2f992269a4f170c95d84612606135c9a68223240934761f1800a98d331a42528d1c9a4b2b3464a4d2387c20e5a68bd317053534560f1957921ad181630282d707c2575267bd1d30a8133565c8880717b1330e0428eac84374f549b2821b27ba586a660c5b51cfa292a65ccbcf178a2f643fe8bd68aa72f3c2a98bca996f4df4886447784da008423b8b548d1f318414b868f0d891a5634a86fe98b32d643de8c59100e32da64fd1d900f21502116d04f2c2a24247f095bd045a2e6264acb95100e2dda635c29318c229ea632cd5f2a5e05a2630c2970c620a4a62eca15153931260348050973f48145b7c58f2d260e5a5b5c5912cd12d560108a5501692d462cd85991a692d1626e9693168757540134b41898a12ec6994b3b82fe192c19b4b3181be54bc6594b2d830e05fc52a4b11836a002a583c4c509763352569c6772d7d2aa622784431d812a9e25c8946954750340d54a7988b601342314a118b8a4fa2500d0dd054116062c094e493c70c64957463983de19d431c49dd99324b1c2ce47d1901a1f424e0c74f168926c62e186eb01ea3aa45538743082a1f441c5876f0c6a07bc3a78fc69323131453c494f8632129a48ac6eb1e5123e639f823c91471de41a547cd8b8a253a3c5c7790a811b76315867c8d0f407c79981231d6d191e33b871a8c5b151c62f8abd0b6a0eac454459d8b8623ac047810f1e5511ee85790ab21da579c9e9440da132413c3c5909a84f711b42538fa5062503464e080d1004107c61cc898282a31eac1348aa880b70eaca6d40518d0e5412005c5cf038601443d585c500b6135c2d5859308ea11cc2068db30dd651b464e800b079a444ca4581512a2213c404782fd2c1a007c0ae875d0ede1dd440680e904f60dbc0ce8cb90a8e49c404381f1162e11ec4f1945d1b9a3a3a23dd1390c523a3a206c5cf00a2016c0e187ab0b8a135c2d5859308ea32741e684f11146526a0f8c5d911b22ba45718ae70f9a2b7a02dc5cf0386016c0288db300162a7c2e783cd1d52047c0f8405b8b9e016c0e142279e7e2ba2060d5d51019016e02887ab0b9e03042b5805b015316b42ce405b80a202a4777811500b62954418822680b701440548eef021e045402d860d044f01442e7862d0ef2047c0058a9f03e32cf44c8405b80a2173c05480c10c5a1de477781152226474c297876f0eba002c2e287ab00b606642c984a32935016e2e7856b153e1fb48bd831303e2103402d845901360dcc14d829307e648fcabc8b1112ae245458e40c181520144777811500162a7c23d80c10826137c52a40c180a215043bc8eef0016104c2c084df189206741138161084e0302173c2970536015432540a98b9e070c02880a90a6a1b72054c8f9084e02a40a2800b153e01442e786470ef2070c113c275079a444c0a8960d02c2012402a805706de047c7e88f9f207e410475c822705cd23e6054800b153e01444c281450b9e070c1e69113030a0544b06803102c2015402b836f023e3f4481f90411d72193411394328dbb173c316c3cd112903061b7811f16ae411a054c0510b9e18b447b87ed015214d4a8140a980a2173c31685810dba48143bc842700162a7c13a87ed29424204428822322a2066c48488311fc60f340a88f0d1e6e46ec01880a90182226236ec5cf0c5a002ca828a9f00a215ac36e88f78dd64daa36ec5cf0fda1ad65ab908e8c8f173c0289555112918b65b5819c8b0b16d4a3c43858b8a0e12101c4c5097630920a8c9b1061d002e2e7800b0385047e2c28a5a8017002c02887ab0b8a135c2d58593193a047c2a38475011e09ea08fc051079a002c08f87ab0b8a135c2d58593193a173c889946d08e611d444a808f09e21d743bc880d04f60c3c07488a306de157c0ae815122f6080c0ce82c50fda021c05b862d0b0a504426084bb13ba))) (q (ReplayFast.packedGroup 6 0x13c2043c07f014a021a057cb59159a175c46d90b5015e4f6c65a880718ad02be65588071899021e043800b00d201fc65980af05323c8c223c3e30b863a6c11a821b238a2cb46ab85448533170c0348051162d02be043800b07c63fac0fc80af1e4640520fcc07f159a2c4464a40878b86021c3aa8b56810f01fc342800b07c640547f58087015f08e4756408780fe34945668cb3016e1a1400583e10b860394a1b85d911b612a44568467015e014c2238ccb199a27cc664407f80fe021c039800b07c234742e78b111abe2cfcb3691d90236170c63090d7052602cc02c824103f20a342bf8a152d920cec0d58319053115fe4848b6f0afd04a62ec8827025114c60f2804705260e44a8e87e2868b131425d8d7f28363722145c07301420794023829b18da0a2c8569422851734f48749422810f0a2c03f800b1a3a173c1a28531010e157c33d8462810f170c04380690bde1a6a298cb110516135c03f85310abe2a72298c07f12120a2c2e78b11001634741a28a710b86447c3ee84d707c214c42a285470eba162a34dd4230ee61dec31a460d89ae06a456888e0868b135c0da85c3068a157c54e83e90a750d162e184d705120d141f48544845f08bca11428b80fe002c68e85cf0516447c173455389ba1dfa173c3e10aa62424794846d01ca16b427e922d0fc6556424c825b11a21502145c2e700fe002c1f08d1d0516021c33d8d470b2a096c02c860d0bde084c6698a15072e06ac16886f48c1b002c173828b0cf616549818d1d04b601fc6a3950a8517173c03f800b07c234741458553836a0cee19d87e32a5e1de46b596bd06950cee03c962923b259b450a8c6105260a3419d850b0fc50a2e2e782e700fe002c1f08d1d1212346c58880c103c6094c03d860c8183154c70685c31abe03048ec807b1a8e094c339867905162d141cb857f908e1512060c9530a8a1f8ca40877504b619e4060455388261504a408b0304b6154c12940c18fc6345c0f18b450a8a211c06042898b8615fc03d80791a8e31bc14486dc8aff33048fb865918dd0b9e034807f1a3a173c2b582e7010e15fc2f785c30826163426e894e8bdf01e40d4917d2cda0cdc38a825a8aff002c17385cf0ad601fc1f08d1d121206d4298c08714e2104c5a28b6f0ce2351c8be42e78b9e15ac03f8d1d05ce0d142b582e70f161f8a1a2c06900f206a4598811b167602cc637966885cf24242a0822fa902096c32986dc80ff08bc03f82e7068a157c04a809b030203421f4c7790fc50d1617388e1045d0b9e03f822f00160f8468e83e90a620d1404a809b0cf635442d5819d00760574173826b08ee1c4435f8a150526009c1208298868b135c1f085130b56327405082111e3e0d14569834b0722105c2f7872b0d7214640cb82968a630fa403f822f0a62025404d8d510d3514c61f4807f045e135c68e85130afe16ac64e80a104220d2c3bc877b0a6231a22bfc4d70825144e59689852a790fa603f822f00160f8468e88ed0fba0fa42a3855f0a263274050807715a6170c64e84170b56135c0d885450eba15fc28c81650b17162c2d98753296658743e04753926624e485a883f116231cc69785d88b172fdc2ec88d911b642bc85590b5191515feadc91ef0ce2272a289c22f0016347403f88ed07d2157c03a918724e20794965829a87d30f8428980950cf62a8c2bf85890b16171c3a98cf715a609540f183e9032e35021f4c19d07d2295439593d68ea7026c04a8eb32242448c9c1819d28420e5c204828b0ea60952551c4d70a2619ec04d80950b3a104c90291f71d662a8c22d91df121d144e26b8c9d014201d403b8b5515a615042bf84170a2614440b291ee9a8300ec13580b498e30134024851291db01fc117800b1a3a173c4764b5580ea4d32476c3e10fc6171447684730abe2d52476c04711d92d568c38d5291db004c0f288ed14d70a6c6a08d168d3716ac4c0819c80ff08bc535869b19662cb46a8821100fd1a6e117800b1a3a1a6c2af8ca10cf631c23a9c4d7044601f429d912516aa15fc2ff91210ea61452650c55f08e5322e6398b7b29662f62639ca4b1916509c65093db18e51a6e0058d1d1a4e1a6c0438417045e173c659808700d229c48b7819709ae0f8428c872b1e460e5c14585948d37004c0f285950d36094a693c00b07c234742e78d530fc61714a9a825b2cde1b7268dc01303ca1832669c39104da0d243b9802698e3349c2ca4b558b8e05f43258c708c1b165412986732249154e33c81e3168908be95d822e8a670d2c1a48243266508be2a9800b07c234742e7856b0a6619ec117860d0e8a02546a88b550ee61dec0d5829b03ce18d25aac34b06920904b31460d830e05fc3a28d510136192c86b821919a62d52117c5530b9e15ac299867b00161f742a38d1d045e06d465c860d032e1d1404a8d448c1b173c2b58cb3012a026c68d860d04d6435a68dc953111132e6643875d139632e425d8c290a6b506ca138d1a845f154c2e7856b0a6619ec0058d1d0a6a1d1404a822f032e351652a93830d9e0b54551c4ab02762b4c18c422f8aa6173c2b5800b0a6619ec11787448a67154c2e7856b154614cc6a88211030e025403f45339aa62a8c2a98d1d0a66002a3a2cd450b2914ce29a85331c1a173c2b5854707c206d43a28459012a448c1cb828b1ef612aa3a2c4270e89) (q (ReplayFast.packedGroup 6 0x48ac2a3892f0eae321c1a2840c82ef2424515856b09ba104a018c24f0016012c39c84fd006205dc328824d0cf20a44223867b0dfd05de231845f11fa095a018c24f0946170c397824d00621c3c33b83191c9e0a6c26e819b0b2500c6397824d0ca2002c127804b0e7213f411284a304ea14742e78b570cfa3e3c30891e5092618943d58197052a24241c893d700625b242b58c8716ae1bd435a40319d12067c0e980312312210c4178f4b1ee204f40bb472f849e002c025873909fa170c2e7825703ce0a44536872106320f74484828d0e5e508a536c5cf245628ae2e1892f1212508a116cb57045a3b4a507ce4f2a2a0f924aac19726691a1e0258686888f09b4ac9429187822552127c04b13361b9c12782910e1e111c507868693971dcc4e54a0f814a283c22c80750019111e2498cb30d06111c22c800c93e70eec50a42d588be118c2af96368523093c4cd86e700962b2c00596910b861c8434381ab051e029450787ad09ba01d42a28ad7001a1d743978c870a8e0e5c1d295b5185212ec80f424f9336012c00582910e1e1a1c128824f26610a464f9899b00960b54148872085ab27cc005804b0e72266c37396b306d61c840d5828f0f5a407c34382d50e5e395a16ac4dd0f5a037c2e182d52d9246f42a2855f230d0b5636791c905aa025452a49f380962b2a4e5cb2d0a89266e02589538406407a4a7c21b22ea58424a2c5410a76482c26b895285cb0b947a348ed999e09a42e188ed0fc61d0c65148ed84d2439c071820f1a660a82470c5c3094628023b7c2150ede0e5a435ca170fc5211e2e287c70a891ef61de91d11c3a251410a8d508efb387410a877c81a338749e480d08eff01e48914129877a1dfc72782692a2a0e5c5b781288eff1b043f141478dde1ef408891d08253170c3bf81172246151439791cb028e24c2025c1290016012c2e7882796221f0651f87e30f7b170c1de82690dde59a48e8893116d6163408b83970ede448c0a3872f0a891dfe2e191d11c3a1bec435925d0a891dbe16982171335051e891968f0a8904a602592950eea1dbc0058a6d022e03a450b93690dfa09a488e87dd0f560ef41f18157072e051c5b79123278a1a4456b84130a8e080c2e1936b214a067440680b70cf204a404087448d23002c0ab8a17252a1eac1de82690b9e0e5c9e28a6d022e447489193690eea1dbc37e85c32be615acb6485ab214a06744068dad0d224bd2194c32916851d4e3d58a2a8a3759bc28d46f58aaa317c4038bce8a3719fc249c6252a350ffe28d8eeb061509662e28742846b118c22e81f98c52464a043c6f5015d01fe25d84c5168236f46e48c890b2e0edca1d404b810e01fc00581f9009608d40398a0f1dd609641ca8292846b002c1ff87dd03f20f8404385c300fe4aec25591c51e461b443888235088e151c2af921d0a8a321c3ae84930bc712ec2f18d3725d232322f1d1d7284e0ee463344938bb2236485585e319a90ffe02581f90016021c03f85cf0ea60ffa12cc07307c20f8c09884931dd61d6422c829307e60e4412c43ff8b9e002c03f808703f2012c1ff84bb098a4aec61243ff87c60ffc3a9c7e30aff15fc3d5807307c63bac249845907e50ffe239845907fe3bac03a872b9ad2354a37ac4bb0ea5012e00581f900fe012c2c5c073013e14d60da952e892701cc1f0875902623bacaf9854128ce0a6a025c1f900160f8404385c300fe4aec25591c50da2012c3ee8f230e222b3411a8547088e48742a28b590eba175446c90ab18b21ef425d8cd8888f4b647aa8f18846b3524006404ba57601fc2398b070a8e176446c90ab0b1601fc04392bb160e11cc0fc84590abe4714255800b07c6170c3e3854525b23c64672868f009636e4367901c83f3002c1f083e3010e01fc2e7844703f2124c3958a710dea12ec11a87130cea19bc31a8f292cd216345b585c30eb22b5caf98545190e30a42a3875d0ee614d23acc1a90d7108d61f1845f1de608d237acd290dea03dc794472b8926128237acd292872117c23188fd07fd124e0fc844700160f841f180870b8601fc3ee857f0dba34a474d855f2cde19fc31286270c562d74af684bb098a371c39f8dbc83f3111c04385c300fe173c0fc86f514e21cac25d87530d823ca472786e30e261b9c22f860f1de61374249829a8ea7335c65d8caf19b24f6c1d085b3076e24844c490ab15623342395c5cf14e202bc0d48ad711d6151c5d48bab17421ff45cb46f5894207e6005807f0fba07e42628ba68dbb170c231845d2cde496a2c8d3032495111e00583e30b8601fc2e792bb095212ac8e28cb30b221b7422387132326194494e87e3189e18ac3e385452b5a34a45ae84c50976371c3a08d5c8dbb021c2e184a908ea002c65992bb07c201fc2e786dd0fc629c4791845f08c6014c2a3855f09e202bc25d8cd719b232ec3fe8cd08dbb021c25586d10b8612a423a800b19664aec1f0807f0fba11cc58385470bb2349446f84f110022e9c029875908bd1ae6a9789092c5201e48db966d23b24d5a2c5cba7172a25ac5d54087810e173c2c587e30d37447c8e440878b9e002c03f8087014a162c3f18a710b860f8c0da80af1a5217be07b807b23ed162e03f80a500fe021c2bf800b0fba1a142c58b1b07c63a6a2c5c07f010e15fc00583e3036a34a4692457f81ee4d9a14cd4992c32) (ReplayFast.packedGroup 6 0x2c127946d1d46173c2b5885081a32d5c80f80c18016173c06080d1024207941dd836903ce01cc0da91d90bda0cea0f3c9a905cd079609080d10182002c2e781e700e65b441068d5f167e476456b90d703c908360f396d10136171c79481d3245a59ea0f3c3e31e5213f412980590419048606880c10016173c09081e72a5e3b7c0348369041b51b417341e786d2079c03985310141079e30682e683cb0864a82412181a2048400585cf07c65b446ca85c70515034695d80c18016173c58880c107760da406881e500f6454cb3691d918c228544d982590fc507960f38073167e476463081e483cf094c0f381e582761f8a068c00b01820da41dd85cf01a2083404d80951aa20794120829307220e5459d83e9069107961b483bb012a354404d8a6b03ce07943bd834725aa0b4455f41e58b860794013826d0d1d08362e787e301a203042e791c508e60e14289856a83cb1dccb46413b8b861d0ca1f831281a3002c06080d10276084c1068679048605dc2e1874306262a0426e89ca8277173c06080d10426002c09d915b0fc60da41dd87790cfa2a043128b2d0a6504ee03480c101a20844109800b06d20eec2ca81e703ca2cec66989f3072e009c168847681a3002c060836904a6096c0f381e501a20da412d867304a6079c2e1916f0956471434a87c7287e142a068c00b077643a41a392d506960b445968187157d0306588800b01a2357c060807b22a659b48ec86f5224a435c2ff82d707c20a32060c0c101a22c4459f807323b2435c68e966d18da002cb368d5f0c0a1b12060cd1d04a6078c0908b1101a203a468e801b0b9e204c56b8b61153e03041d2943b15b903064098ad72a5e0302090cb1101a2347414440d181a2048409d84aa824303441168d1d1622002c1f08705012a45bc239872b08b24484891812104a908b60688b111dc6354a106c7450abe118a0bbc5c3095645bc8e2869481a3002c1f080d10b8612ac8b791c50cb21a54a9a8d5282434bc40ce40d18016347412981e31a4e328468d8427003612ac395922d23ba1b3c59e8eb5201a3f247fa8f430c7640e2025cb7309722d9a00dc00b0036012c1de912d024203441348177041a0dc44ac800b00360fbc068420d877a09a4a648a0f01aa246a0bbca151d0a0dc2090c00b0096006c89683bd01a20fbca528269047e083489d946b14aa58b40d540d18016012c00d912d04d2266c06880e3aa0a039463540d19336002c025801b225a02be1de826901c602bca8280e52276016442582a0815f0dac13480e321ce0ef48e88e1d01a2196411f962d088e009a03fc26913e60ef41cb832b00fe24c46308490810f045c08885c3225a0ef41348a0f05f658c4149863d0542066c91f84df0abe4a6a03fc0df14aa281416883708037021c005801b036a596403f401b8096006c0729652814f3f348089035200604847ce408780fe002c02587390036021c0da881315ae54140728c6506d6570486b40878036447c03f801b08da170c005804b0e72173c03489091a222c446ca822f2a0a0dac632407fa576006e0bb8b11003601fcb2c84aa80ff2c44005804b010e2a84343881301d201fc2e1801b279e407c25d869b15ae59a4af98c870b1a151c2a28c290eba4ceca138c6680ff002c0258b1100364f3c343807f1569021e05381771622002c025801b279e170c125952f2d4608b438f80870bde47dcab280af00f22a341dd8234845b012c00d800b279e01fa057d3d506e20b4a03fc0e90b8659a48fb858d00f2104c56b854700fe407a053c06902ee173c588800b0096006c9e785c3049602bc1dd83e50d72029c55a40afaa5e02949ea8371045a1a6c05782d3951a559474d422d814a08b2127c36b2b821f2a125c01b0955029e38f871d0c4a029ca1142358e3e1c74a1c86250cde029c16981aa82ef012c4cd801b1b1a012c8e4901e814f1dcc3bd83288063154c2a0401b849e002c018858b0062093c025800b0036029c11a824b02ee0eec07b92e70cea393c18c87590ee60b4e169834e82ef118c2af817684970eec07b82e923ca0b541c8839504da1d64a2b86fe846b00c400d800b0096093c05382350b861b444848ad7190e05dc33a831909ba104c2a285470eba06d42f1901e82ef117c39086bf02ed08d6127800b05d208d48f2845f0abe05de29a841a814f0f04af589528037093c251804b0016173c125801b07ca0e3c1dd96c902ed006e127803101ee170c025800b0b9e029c373801b061a0d140d5832e868b0eec3d687730eb2508a197c2750e421a0c308862b065e597c58b432f9f1e3b4c7f0907d0c9a00da00dc24f0062092c2e184a3014e1b9c2e7804b003606ac3d684dd0b2616ac0bb401b86e21b9c2e187210d06483c2fb84930c564cd4497801b2845029e12780310496170c00585cf245628ac19780a71c9d0cbe1ee875928461dec197826d0dfd092e025800b078257ac55a4031849e170c025800b0e7200c403983450d6a1034373867b0e4206ac26e81b51abe062454e86f515ae15142a3824b19711bd68be91d905251036053840c8d6b01cc25185c307821f5414883e5081a18bc4d0852f0ea606d40cd917d18c1103603981b52cd90d16127800b006206d46ca4031849e002c025873909fa128c2e7803107ca096c129838d071e0f043e596c90c5658dc0bb867b08ba)))) (q (q (ReplayFast.packedGroup 6 0x51a00dc00b0142012c00d83bd04d228543de83e50e72044408b8e4500fd006e00580a100960ef413480c10222045c00d9631140a021c034401b80160284025811901d233c41de83e504d2006c1b8879d05422d9457c8af72c5a2a64a8b83b92d1e50ec2a38b9e8183012c0508cf10b86002c2e783bd07ca09a400d91d11c3a1bec0bb824f1d0a44fc982892f28462d9456b80c115f105de00d804b014233c400583bd07ca38741b8823f28d644ec588819b032e2d949898af925ea0302094c2690edd012e005804b01421f742e796210f810306050801b0016474436880c10a8e2a2c55540c1a2aa07b2053c55f243d012e00580a10b9e012c0ab836506d64da43f1404b8142173c005804b0fc64a541f1869102a2350c56b404b80160284134801b0b9e029c0ab836506d62a7c9b4913f02522d8402580c115f1029e00580a10b9e029c41340c1a92607b2053c00b01420ef4134801b0b9e44749c486fd142e2a7c074893111da2cf457a80a709722bb2053c7d30bb2236c85a822b0b0a0ddc1d887b51695028eab884128143002c05380a3162203040508aa1049e135c00d969104362b8c57b859b02ee151c57c8ab715b905de57c81e503de07b2060cb110142002c05380a300365a4457c80c104823a8a060c01b014e002c05180a12d222c4457c822f2012135c2ea88d911b642ac85a81e7036208341dc943b02ee03a41dd87390182284a050c213045a028c26b800b014e170c64c80a10abe2b5c9028b5523ee1c4438986e70dc618e4b36845b004e45bc015877322421452050cd95014a078c1b581a3014201dc7918254842708b4051800b014e3264121855f0425090e1df80a503c60dac0d182fd03060282109c4d7193227742ce8713042508b6051801b014e002c58887dd15f208bc1168241a7fe2b72117d11f16c908b600d80a700163a8c3ee8b1115f240242ea88d911b642ac85a81e70da206c41dc8fa1287605ac07490ab29661d74a00420d966a4f6c59441b195fe4f6c5854177a012175457c88db284e42d43b18b3927b62d2a051c1b102ee002c00d80a3049e2a8454f8b110fa62b8c57c81ed03ca086c0f7d43b06ae475a0f2c3b303c907b6a0d8b00836306c400d8a9f0fa605dc80485d511b242ac0f781ed2cb22be46aa81e683db028c64c80a68363002c1df85c7014607bc053801b07c62b7c0d88715189e393c10691f314fa59cc3a895d5072e1374135854503da4b3c047420d8016029c0f780a307c60efc2e3820d193106c600583e3077e029c64c94750b8e06c4116822e841b54341ff40a380362a7c3e9817715f216cc59e85d5014623643ae90ab1622079c368820c84570fc4585420d8b8647dcb3484ab00f24ad20f7c00b014e0f8c0f7820d0e2a59aa106c1e3299a095403b820d23e65acc1658d510606435c1358602841b078ca6681a304aa01dc50d80cd1a2907be2e7801b014e2a7c3678b3d03de19ec2b5902483df006c00587d3153e2c440bb90090baa23648558af903ce1b441f185c323ee351c25541e7a3ae4f4c1db8afc8147509c0518b34834701246dc962e82ef002c98080a681a308dc7ce40c187ca086c2e192b306621512053c00b0182029c10d83bb03ce0f9400580c1014e086c1dd85c303ce4acc19883250a8a57540da858f129e0cac8a980f8814f08342e181e70182029c26b81a30abe48140bb80d10b562d54a8f4177814e135c06081e70036068c2af920515ae002c1ee833506e224240bb9639048505de56b855f0b861f5c120829108121d3c1258460814f006c10681e700162a7c3e980a707ca0f041df83bb20122b8c57a85d511b23f3485581ff270a2d32053c20d00160f7405380c103ce0a2c2e7856b08b2170c0f7822b1dd601cc03a84ab238a599c0bb41ef8b86079c060800b22ea1f5c148837103de08aa053c00b0b9e03040f3820d051615ac1468f29014e0ba48f286cd14f65412053d01f1e5245d41488371080a1b0c0f780a6851b002c1ee80c103ce08342e1828d0532016414d862b05d212ac93b96690eb24ad214dc1e705324c0c2e7967905150a660f3965f04190a361ee85c322ea1f543eb8371052207bc366849314fa4b9c4aa428b80362a7c8144289809a106a068c49b01a22a32125cce50a2d090e4a08ae281a3194c986404b8096506c06884b9168d084e9b58c7083cf03042e781e70426135c3f1821b0b861d0c32c95ad108d084e0f385cf0182084c3f142358b322a9a109c5c300160f841f1823504823a6c05282130abe2d52120c5c30d0a59bc33f855f0926102431381970a2d08d600d8ade845b5264aef829884273bac939851b07e5079e2e787e30b8603040f3821b0e8603dc32c95ad0e55079e00585c3041a079c00d83e107c60304109822d08b215fc395822f9f620fca116c57f08e5084e74d966f0cfe18ac6278627167a2d72106c01b01822b7a0f3c01b153e173c00583e301821a14052856b1d5e2b7a0f2c3b71655048636d84ea81a32d24a0d8b728183034400580c10e7206d4409812115ae068e034946d1569034600580c1049e03440f283e5071a048426b85c30abe14ec2d592bb0346065c34741e58182002c127812109ae03442e1855f0a7632742d592bb2536068c0cb89810536025412684628243002c060824f00361b3c59e903a81a30304068801b00d2) (q (ReplayFast.packedGroup 6 0xfac13a824f07ba2ccc1f48921125642bc45883a5036a2c221eec24f07d60f9425d859900160f7459a93a7260242d459b8299036a2bf21eec24f07d609d41f284bb0b32002c206930107ba248449590af11620e940da8b0c881b093c1f583e509760edc1f8c3f115ed0e962da83b5034e06942ea80e907490fc62d983a3274e1acc490887903750fbe2a383ec87d70f9425d824f07d50f961f283f107de02fc1208bd687ff1b442458467299509062cc824087df0fc41f2824f00160fbc59a43f187ca093c00d8bac87cb002c12783f107ca0ffa204c1b5171d0f962cc8807036a0f921ffc3f10036166440381b516f10fce2aa8bb887e30fac57b83ef943e16d40da8adc87d7006c57043e996e24e9c59143e5a7b22e3a1eecb75274e2c9a1d2c16b07490efe9808bd8874b151c0064385971e4e9c5bc43578ab22e0a1a7d3a71751025e04b813886932efc9d38c42868b1c3416bc6a90d5a2f02169c5591795093e0de800a845b42ac85785c32806443ca59858d1bd901e62ac85551825012e25c84bb15e9002e116807900160b4c6138c29073a16cc16b400b845a01e45e683a900162e142da8c27073a2c3c2e7895f13be26245f98be1183e0d644fc81650b56135c246873519f9002e03c8bcd161e309c11681b30016093c0258c24867711b44f4432f8abe125a03cc47900f10cae35f8646865315245344325879e235217ec3910a710bee1dd91b685d31eb46c342e780360aca098c07302610a461348e9e84ef0f0c32042438f4a09da04cc29d1951023e21a91a680ff10a46f040798b3201fc25c84b30b8608b4047809900f22f2c5c183a90b6a306c1ce820d13be15e44c48bb517be304c4d884d7183a52f42a3959680f301fc11684b309721664047809900f20a441d685b304862e3c1ce82d7ab2e21e42bc4291988e2e441ce85b5075615e44c490af18660b5c85340798b8636cc37588f7095659a485280e90b1a01e414882ef0a8e46f440686752a5a116a148cb8f16f62dfc5c383a91225090e1d6824281332f545c68c19075216d4148809917f60d64621839d21b22a5c61782d782d62b5a148cb8d188a090e14893ff0c5902663bc91750486151c2aa920509ae30ba047c59900fe12ec259822d05ae012c17385b3013204240479499183625ec5f8409980362bdc570820d15c5023e1d685c3021212ac25488d30da211d404791d70132151c22e805302710b9e0d98af885af01fc25c84bb03662bd216ac59b073a1232169c3a9075a34da14cc5b5126620e446d94b327a6443c87685d50eba1b440b580e9090908b6601807f045a12cc600428ba74e2eca116cd9905160a642e7895f0516170c6cc807f179208b45c083b50dd623dc2559669214a03a42c6943b00f2395214dcc0309762ba2131c3b9053501e62e18ad70abe01e489084fb0a75012e2e7895f04c6012ca45429b8b8642bc85581a7034a03a40b584ab238a1b443e2854485332f245c08c0f076e4ffc72a8291a876475c146c0e91aa90a2e601807f097606cc57442439f4250ec0b580e90e5508b660184b9181508ae35496ca83cf0364a87407f80fe173c12140af8732595203fc07f015e079c2da8b510bae239440288db216a2f345eb839d143e1ed45d687350c660d441ce89df27be0d8c5e28bc729b22e520f3c0af00fe079c8138c2683cf166403f80af0b6a32140f386eb01d212aa0f3c5d711ca20142e787ed22ea079c8a38bfc83cf0d641ec40af815e2e140578b7b00fe02bc0f383a9171e08341158b78841b0ea4106422b971e16642e7895f16fe08ac1ac89b121b22e1a115c99507d62df20f7c8e5100a07b20f3c3a9171e2e34043c6a91bad01fe5e48d99015e01fc00d8c770b6a201c0f38b4e80ff173c4af8d9903de021c0748c03045a08ac37593f7203201fc4cc422d8b6a08ba115cd990b6a175c46d90b5181a302c3548975231a2f7406c8213aa1e1cfc60241ef970202be11681b3003602bc5a88bd70456084c0f78d3729e633aa109cb1f165e084c59b40af8366006c11680af04560a2c8a380c111022f0c614885d13dd0a2e0608af88457173c4af822a815f06cc00d822d161e2bdc5e08c27015e314c4318c471b66310a131c1091ec9093e1d4824baaf6375c3548bb684871f9c80f422d845a2f22120ca1f274e1acc2bb9318845f300c6068a1f176508b60d9801b015e52640748c03181a2ba44bc8bb2845706cc05742138b66287a106c6b31bad07be6298bac83db0ea454341e796a6287c59041e586b24c841ed839b124506c6080860283471d8c5f741778b32208441188ad11be4eda0a3c11f04c5038ea798c468183166c55240af8096407a050c359178d021e2c28c851a31012e02585cf135d012e2e781c306de047c02585cf014203a404387e70b861bacb069511214a203430886750e3631b431895a507e63fbc7f48feb285a3fca025c5cf0386021c2e789f1010e012c38980c1022a043c05785cf0b861f9c1e681e119c257cc9b590a50a5e15ac406803b0c521462025c0c1022a02bc2e185cf00965204a1140c1815e173c77787e6815f2424050c5cf010e3d943f3407fa24a1b9c255404b86de01fc02580a50d25021e2e787ec80ff047c1b78fea809709547d3825a8037002c05083bd00960f9400d8269015e038a00dc00b0142012c00d8a112c42) (ReplayFast.packedGroup 6 0x309c25e8bfd0a4e18c6134881f10fe240ca4a8adb07b22ea45f5835103c6435ca3580b70d3a04bc38680810cbe53320a0c64b0cea05046048641119e300c5f786310d521684348890312421ec43478939107e443c0b586a90e7e32fc6028ad718011a46855868f834652ca320cc03119e2ba4b268bc9078619045d993a71222248412f962a8c832ba4b268bc92d122e6c32084bd0d52240c9aa464195d259346c58bc8828319d43258641184605045f9817922d221fc293d0ab26e505060a08179836e2e120a0c30d15da45a443f90ab215e0e744cf81930b7642cc88794b327a603bc075816b0eba190c3698141183e0f9ca6f8c208283167cae7874722d221fc3d395cf0e46233441a87ef114e149c0a081788d0f06dc56e46758cea06fc60446758c9619040df8c228c97309461e81bf15ea192c337c1b71719192e6218c0b137a25cc35046478ec23aaa320c6a90b420eb4524463b987218e6623964f17f918c6b278c07186e16841ce94ad045518b661e8c3f20ea30222a9ca050aa609ca099c59b2d95031ea878133057a4fe410a82fd018e0cc40af460d86d20b02302c4c516090f160de82b2819b0f1413480cc8bff34240f68d3e8bf73bfc97b90228bdf3cb4a8745e38972260a2bdc3cd031e3bba0b0c1612c8d09062bd82408b1f002c159455399e6154a160c3c1058244b2017c7ab079656fc1348d6326c603fc01794451409154e35895108a270f1c7544487878e1eac165839704d657541b2963f1326286c44b807d229509062d5819d090e1462048c0d906ce078c86b8db904d6180c0488211270104a62d580d90481044e10582c281ab0b2c1b38f5b0bf647a2066c0cd142a1afc0d580d52971033613483c521be393c0668129072e0ae408989e6807732742d589b90352045408781d300764d7a27dc89712fa223c03e91e72c450dde1bb94e087ff085c498437786ee4d6214dd3252c96318a120cc9d033a05740ec803b0c964e6a0ecc1050127024c09c40f58ec2509a005cb0f03b20ffc601829b00362edc1cd8aed09f6002c07a8c25098a595412040f583b20ffc60184fb0b8a002c3e693e917e6309c1d38dfd01ea2f8214dc29b09f7076461481d907fe300c5878c27094b0e741d685b32b2e262c2bc8881215642d44a5908c892f166cabd4483a2ea1f343f643ff87fe0764612800b090630a40de801b15da2edc6138df90b6a09061208b84890707641ff8c250b6606f400d8aed176e37e461343ff83b2002c1ff942b17090ffe0ec800b090a30a42d983ff037a2bb42608c1104c623642d981d927fe269c60f4469927a236a1ffc1b5001612140ec8c2903b206f400d870100160a742d9899f170a309c4738bb683b30764005846907fe50ac02543ff83b2002c120800b03b25a94234819f094a13ec24b83ff188a218c87d43ff83b2002c0da84fb08d25a942528497017e04642cc8c53130e302c5f788db115a1ab41ff8482892f166457c85b30bae239440281b5092e2ba227dc1d900165a94234801b0b322ec45e183b30ec648ca252c00b2856076224bc51315cd11a60d981d887e30e9c47842418dfa568a117c09d027107660ec822f1702090400d8add16f253cc5c7424185360764005822f17222e3c5c0839d0b66125c17a8b8c845f0764005822f090a0fc400d8add16f22e3c5c680bf097209021f8c00b09f608be0ec8b910b6606f400d8add16f2162c5c741d98b1e173c0e1822f0b1e0fc42cc804b0b6a175c46f88011046236c85a88ad10ba006c005834905ae285c0ec8553143e4d5457b89c517fa02fc252817102da0a0c2458489025e32fc23480430fe5154e2da85d711be200446d90b500362f045d89355231a12945c987350e7e05ac1b585531771076616b85990b6a175c46f88011046236c42e85e3143e4d5457b89c517fa2fac05f84a502e205b41cf8283025e32fc05c81d90fe5178e5e08975175d163e14d83f08937536c5d7429b89f6002a117c00b07e20f2c2da84850f9a163c00d822f053612ec57b8ea913be2b92117c5990bae08bc47288050936287c1cd93df17f9126e5e0895b17610fc62e785ef038617bc1f885b50b32126c6078c452976236c85a822b188d126e00585e311b242ac9e986d1093517de1a88c9b176117be1f881bd0096173c1f881bd003616642da85d711b642d4365834905ae1f8c84b45e38b6a166400585d50a8e042c545459d87362a3a1f8c3f128f6163e24b800a87e306f400d85b507e22be46238bc30b1712ec50f43f18036002c2da85990772162c1f885d7045a23621f8c4bb07e1162e1dc859915c22f0425d89872466236446d8763216a2ec44458c9b06ca2eba2bfc36b2259154e26b85ab02ca2b5c9b04545878646da29dc6e914b114e6134837e8a6b0164094453392424e9a298c39b1a25146ea4f8ac106fd144e1d38a8689f71bf424d44eb8216568220dc3c30835128e40093548937042c255449782164b7a242c5c5146511de1b2815688e758aca784447877a106e13493ee881b4c6c44543a58972093c43093a8849f1664458887d276d002e1d28bcd161e093c1d2800b15da103461284c5100e0faa206c3a5049e2bb40059301185210342ac85551822307c9ff83ea881b4ba41f5c1b517090fa6262881d0c250f9649c83ec87bb227c46643a5801616641f284b90976))) (q (ReplayFast.packedGroup 6 0x9dc1658c9b041648f462081cf03d619dc12a416d98122fe477e819b0f0a27e209fc1b318122f4c1d48b8b027e2ef461f85a113b22f9c0b6819b98123bf486c81e7185905b660480d92a1e02446168fb721b104fe6048bd3075229fc61f4113976253a45dd40df8b7642ac1319359056502f61b1832506b215145cc40bba0d242242228ed081430d8c5d5409997920d8c5ca403792ae0d843ad401181422f22003c007002230f46118c3f0d52026401b86cb177a4e9c494885f037a0f8c5798005017e2f9c78082831fe2065c1718f40806f02640088c3f184630f4003803715e600145f395ff124202ec62081b507c22e2cb268bd304d258aa05dc0070022308c61e803715e612f461f86a9000a2f9caff892907821eac4578921215e16840da8b8b017602dc06f819b0916119c2bb8fd30b922f4c2c9826902a21bf40a789ba8177004400381b5171602641f18c23187a00dc57984bd187e1aa40028be72bfe24a44009355174a1d04411892710de248485783a10f4a168405d80bd17a6044c3cf93cb17f21b4412c8c34817b30fc3a083a104d2054489d8c61058a075436282eb0de60d54b3e8bf88177064c25e9355215e26d486f829717a6097c078899d076a21dc65f812d034202f405d813f1165044e1868355058e31b417581d51a2d0266008810d15e600de0de800680230704003c0070022303461f809901de310c0df8af7184e12f41e3803717820b5c1cd80bf09da31f4440888517ae217441188010dfa294c095935504be03a40898ba8806f06fc57b8c2718860eac25e830d04ea05b45eb80f103b60acc2dc93cb152a3a2c286883d06f60e641b1886710020a945f58ba92d5e198c01b81e31f1d076e07883ab078e1eac12c87790da2076c2f3848107b20e645d4835117d60b2c8a592551eb6084459d41db90fe2214857880103421c2c0b5866514c2306a0b6c3c70f5609a486786fd252a285c5f5833f05660e6416181618b72102a04ccc43181a06fc04c4143981a2ff41ac8bd71752086c1b990ee813303bc57b8c27097a2ff41d3809917820b5c1cd80bf150e31f443f8881110a2f5c438885d10461bf494a83cb14a604ac3ae825f070e03a41ac82c303fa478a04ccbfd074e309c57b84bd138a02645eb80f106b20f6441292170a1a21fc4408885016e02f405d91570aea42bc43288010342099c33196af02da1fd43fb88cd0ebe0b2439287370be230c4a878bea8133169c5fe83a702a218c443886fd252a28fc3ae835907b2329c44280e9022e208c09580b7033a180c9e24011800e004404c8c230c5a24b4402914729422f4a04cc007002206fc1ce809915da050c0b08bcd228e0ea443f8881215e42d49978c1f02f203c49e581a1184205ac3bc83e682c302640a183c7184a1eac0b08bb702f20eac276957b1bb222042cf8be110ba23a460f416182f2285c61085b91b9e03a49c44143813230945768179073a2fcc1d383d7110242d443f8871215e067ca748c2102862f3454a856d047a1cd49978dfd183e1ddc5f04143a16a2fcc1d385c1073a1bf494a8359265e307c2ae814302a22edc3558dd90f662f8439a877682871d74653877f269902663d5809915ea05845fd83c70cde53cc5df85a1073a0eac4ec8be9059643345ea8a95047a23e42dc8735028630ba0b0c66f074e16841ce835927be43644fc887f185e1cd43a090af17d253a40a1c777186d02661ce94e1125a20148a380990286076c0b08213836e2dea0edc68729e605c60db8b7882c302640b0911315b90586134839d29c224b4402934307b21b44b3e8f1b0649050e0db83f116fd02661d588f08023001c60481bf1816300c35485a115d212f404c8bb3002206dc5c08143179203c44ce8925016e1b4412c82b3279620e485a95ff0f62084c5ee4143897a1aa43d5826902a215141688bdd2bfe24a4400935517360a443ce82a08133300c57484bd0d5216843dd80bf07464e9c9ec8d851222241485b89290d1a198433386650dc2208c480812b025e203c02f92188023233c5f78c0b15d212f435485a1131e0ec40b08bc901e2267449280b7017a02ec36a86d9285e054c0a190af034205b40b88011108602640ed8bdd14b64db20edc22504ea0b640f181db1f1d02665e48bef17360dcc04c4143817602f405b83b1097a1aa42d0898f103e240c490812d0e1a5384aff87b122ae18541bc8bdd2a1e301439d88cd0fea13540b681a1028620ea0b0cbef07621eac1e58151058a190443886fd252a1d740b08a3f04d21e746d582bb140a07f452d831a82c328fc1348bef097a1aa42d08b9b06e60d6c3338ca7120a4d4c08b83a10e6a2f740b08a048c8312f435485a112062484aff87b117ba09a41e587ab0dfa28fc39f9355180a2e6c64e8dab1409001e0038c41181e30a46228c4711e20eac1a2c1b7172105060df8af8800f192c0a08c27181a30fc0df800701de2bdc25e83ad0b7659345eb864117820b5c05f8a87120e279443f8881110a1b4407490af215621744118801221e52cc141812f068a05ac3ae823710362ea2320caf72c9a2f5c1e1968904d2149e5d487490901001e606800701df06dc5c7400795ee309c25e8bfd075a16ec2938bc105ae02fc276890713ca21fc44086d70da603bc07590af21562174456910f29660a0c244816d0ece001a293d64d17ae) (q (ReplayFast.packedGroup 6 0x5a2419580ef023e18cc511887f1102083c855962b216a18d49c7838b056a581c3ae80f904cd03be3778dab04d2521c86b869d2d9624b44028a3f14aa18cc30183512705028651486ef01c616841d589d917da03bc05090d914ca292461987350d3a168c64e81650e3a273c2f4851481df0e74134967d290e2ffc34e885327bd038e1348c4701c62ff41e196890a4d038e2dd83ab0ec60d6499d938f01d224d449d82bd10e620140fe86070635004609f80070022309c5e681bf15da300c8a3887f110242bc85a9483183e038c614897302f1038e57687db145e270c1488b84802304fc00380df0022233c0df8ae9181a16845e483b501e2038c60785bb19ce4cec41c883f03461d8445e90b512720acc4458bdd01de300425b81131736029466141138596078c1b38303269e054c0b2873507ee3012077c56107d9038e0df87db17920ed45748c0d0b421bac4ed9109078e1d745f780e3082a363438e871f056620ac6008671279615440ba831d0ace12dc0d588390a5a2f740b284d90e9a22b412040e393b60f1c5f787db22122ba45e480f1033e2e6c9ee837303fe0d6c7908fcf102612dc8a88f5928fe4a1c0ba821a802304fc00380df033600440718113042603bc08985a1228e21fc85583ad2b9e1cd46fe88f926b20acc0db81db96fa1ddc5c340ef81de044e089897f0d422f5a089c113073a25cca5a8adf0902520c1b1887f15de31d413182b282272bdc5d480f106c6553a071c01101c60eb407785a12b9e292439a869d036e37f447c8b7d2a622e1a071c3ad0b76038c5eb85a113b225ec5e28bc703c60b2c1b38303060a1cd4b03892102b642bc6e18a4521da08441c680e914aa4f3430140e381c616841ce8973296a222ca4187b70f6a2b94577869d0e6a54c2071c5bb075a2bdc0788ce72676553c41e8a950eba1d8c1a8835f10ce0dec5fe8beb054a0b2c0f181fd04aa0c0c1a582530cf62612008c0110226084c008811301c6076c34385a1075237f447c9147110a208c0db8b7717222df45c385c113d6543c11e8b8282270eac0898bd917ae02645ca8ae30fb617042d089d921b212045e28bcf110a27aca878823179608f605b940e8227044c2d08277047a169c1ce85a1075623e454a85af0b7217ac159855d0ac22e8460980a5096e580211ec39d0b420eac3ed8a95047a16e439a873f0e820acc619877717d909de1d58af90fb6170452488f90d3a2bbc37589db22121c5c4f589c3078e050e329953f0d05044e1d5819f15ee311c5d480f10fb617041b181431fa6044c8a885ea828720f4857886710fe0f441bd89cd05562ff4368860082272bdc2dc82b322ea050c2b084b71835004600882130022038c0ed83a90225076e3ed834481c7311c5178b8e80230eac13b80e317ae00445e385a1073a27e41ea89d90e6a22045e290b526a2275a071c0e3057616841d587db13b22fb447c8a49047a078c619869d0e6a4e8a071caf7188e03c43ed8af707561bac20a80e31b1a0acc05b8c1b0b72076a148d3cb056509de13b85a105220aee1d581138b42292480f869d08fa2b1c089429187561f6c4ec8bed149208f40f183672b8d09de4f08c4684cf1cd439942638aba1f620b8c1cf2961044eadd8721200619dc20b40e393b6442420a838d078e1d7461c90d717fa0db45f540df827e001c08980df176e300c5148c29075a2a1c43f90ab26b230842de8881216a309ca418c1f0aba135ca5e817881bf038c5d981bf15d202fc5148c0f181a0e8c35993a7124224a442f82850702037ca158b8081c728a40718bc317820a744bb86a102e1038e0df8a2901c606fc1d68a8710fe220485a93a7036e037c5c740e381c62be20eaca8317d5044e09f80070336044c0ea8c03179a30a45768179148e2eda0eac1d517922eb457194f317ad075608981d51766303c5748c0d13de216c85781b719ce2e020eac11303aa51245e18ae112e605c210dc561056507560db8bc102262bdc5c7839b155a311a089c11318062edc5e68aed184e07545178b8483ab1e941cd82610fb603c40ea81eb90fe07b20eac3152c7a0f1c5f9411383aa044c5e48bad29e62b8a089c1d50f4a1f6c0898bb315d20e8c13089ef10b6522c4ed8b81078e03c418a8bee822707542d081b72892044c5bc41d5981a2f5c51781d51781076e25b90f483ab169c2e087db0bd607b443f90af171e075415991750ac2306c57b8bfd096e02fc0788359104907569e58af682270ea43ed914711f221fc5dc89db215e270c1e38112833706fc09fc00703360754b108007027e066c0ea8c3f184616842238af3000a2f9c13483bd1716552c2398c4083ab04fc0da8c23187e16845e9813f000e2e2c0ea8af3000a2f9c9808c4119ce4cdc41c41d5837a04fa0cdc13f0336001c09f81d5184606d45de8c3f171606f457983bd0e821ee44909301188258ac12f969683ab2f4c09f8c23187e066c5de87410f7224a442f89ef109d066e5f38005109d04fe6048c23000e04fc579800517ce066c61f85a113b21d04a798b8b143a2ef40668bf8833730240038c23027e2bcc0028be706be0e645e983a907a2220485a8ddf187d05b63ae934a827f04fc0cd8c3f0b4258846048c3f17160eac20d816c833704fc6048bbd073630fc2d093a7124224b440293df17f20f0c0d98b8b13b218cc5f383511f6e) (ReplayFast.packedGroup 6 0x308405b86af17750e2e7bc83b50b6a30ac2cb857107362eea1c0c00b07022b121c3cb890b9e1fb40058ac50b5a391410943818b5a084c56c87ab2ad62daa183c39d0b3654aa04cc09917890b4e34e8ad8859b4554ae9943a813300b404c81bd059a2dec169858f15c62f3425d8acf077d0b4e1668b7b05a6447c5d642d397ae16d41d18989179e0594169859b0b6a175446d90b51b4e1cd41838bc726024eca19fc36b2d150b3619f858f16f62b8c5ea8bcd0b62080ca5d8599159e236446d8bd9215e42d4a748bc717ae0b3435489c9090d0cfe1c0801b05ce5464a82833f0b6204cc0a985d511b622f45eb8179179d0e065bd83238b6a0b365718bd5175a37e45eb41338b36165c69d4099805a0c3c5e4832300162f445bd8bcd0b620b341d585990baa236c85a8bd70f460b5409993a70e6a0d4404c869d14c62eb2191cbc91bd62dec5eb8bcf0b6a0e744c442d385a60cfa187c02d28f50b762d4840309ae551ca0689c10e9a01b42ed42cd8a3a0cfa016c1b5005902fe1d18380805b02fc0168bc88547153c3b08e0a817f02fc01681b517b902fe0d980be822b163408a415b8a0644f205fc1b5017d04562d489a50a31043e2a39545032903d62e782dc817f03d401680bf00360acc70485cf021e2ba46018203267a237c4008c0b0fda30348bd86d10f3d043e2e683cd0f5611b42d695052a3222542c9815b278d02fe70485cf061e0acc2a7810f022a2ba45d98c0b180600fc78d80bf0d5a15942fd41158a9e2ba45d98c0b18062fbc10180bf267a1ab41d78765282223641d285dd01d221c41bc82a31dde05ac191410f8b9e0c3c087803f0599043e3d58083079a0e1c08781150aa50e1e2e683cd1dde3a7493086f10dee09cc4d18894861f17341e687ab0b9e002c418808308da16b418785930a6e22520f2c54f03c903d60d980f4870316cc4c440f5805a03d2171c6d124c103d60da8c0d181e166c17180f505650dee3098ae0865f51b4034832f15ad0c6e18d92ae86db15246194359a8da0c6c5b540f58a9e03d219fc54f17a10c6e373846d05d20c640368305881e5a72169c28705a507be0f7933c83a7129461c80110a9e509a0a3c6d112cd00b60d9802d178a00b4571802d028e38240e982e70b620c141ce898917aa2f3c17a951917990c163dd830483a7051c1e785cf1c121fb48bd86f7079a225417189a3149a3e0ca874147828e0b9c5ec854f075a1d84acb95b516a2165ca8c8d3a828f051c0e98bd8828f33a42cd814683a70eb41cd81d30b362f5a0a3cce9094a33aa016c02d028e0b9c1ac88e5100a451c5f54147805a0f3c67685e7110e22c42e7831b06b20acc4af833f028d0d662d8854f137e2faa19fd16d00150c6e5f58bed03eb166c25241e58ec256d2016c02d07520794173801b0b624b7457b859b094a0b5457c836315be0d643348ae683cb00b459283a915ee166c0e9c5cf07ae0b8c44381f51162535a016c02d03a60ea417385b103ca0c16173801b079e173c18282cd188d0c1601f9519184e2ff425d9532805b074c1d482e30b9e07d42d8802d03cb166c1ce854f0ae100b62e781f50b620f3c0f28f79005a0b3670482c58fda2932016c2c5005a37520f2c3cf0b9e00fca878c47079a382444a87ed0d6254fc8bd8f151d0a0c4a0e9c3a903ca0b9c00d81d3161e129400884b083a70f3c2e787bb0fce16b4a8280832a32056c2b28f7903a626e43c091ce83cb079458784a5184e0b345e041e58b9e0b8c1e787bb0fce293401f81e50b360e748a395971102151c0ca82eba16a231a0f2cbc103ca2ff2171c00b1062020c00581d325750b762b582db80f240a216bc76d24650b3625d8c528593184c86481ec858b0e7429842c387362f0215ec6c120b90aee3688f28856b16cc1d3839d0b36502ca8489f918aa186c43f868921564234391876b11f5090e1cf83b50485051e3f6814682cf0b1c1cf888102ce21b4b4042ab8dda1c7a0b3c7a510fe220443b90b502cd09c681682711d6d0a9e1d087a52d850a0623685a9229a4784886424384c21aac3d2828105b6090c98542418b5a0902152d505052316b410942818f4a4f0416e91f9050109e6947827784ee2aa405d4277887a11242258ec484db3b44a8384371d8d00661c6826d003109ae31a83192bdd099e2e1847a8213042490e426386ca0b2c5af867f2bc2194c4be425587c63e22120c213158908f6208849884371724085827883370d7c0cd42138b86036c23687a105990846082802083ff097c15392d483b70d7c79241a384d64e6a0cdc3631979028636d80a082f3134c279413f89a64dec9974113875a392c9ac40ef8d664e9ca76892881c71b6c0ac40df8e7e134c9d64007800e070409f40bd8ec22eea050c76117a100463b08c38800f04fc00380df0022028460180bd2c422e0205ecc0d1452303c2d080bd03464cec07492de817b09a41e1847312e22f72050c0a1145230a461380bd2c422e1205ec5bb12f62fccb448269078658ac43f863312e20c92050c1bf0dde588451480a117222e3c1d685a1073a038c5bf967d16ee0d8c47c95cf1bfa31d439a80bc81c716841d6897b06b227e42db90d90e6a1d0405ec1db0565028637782691452038c2d080a101de0e74089838f017a12ac15a8a22822758ac15f887f124203a41ef933a81df16ec1ce86ef04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5206ad4dd01a900fe07e82d9005252ac043851d05b200a40da820f0792059401f837302ee0bf4544923d057204bc15f423d8e9e1d34248420f8406021c28e8a728407173c0da87ec83a3012c1018aec834b0e44165857a831f1eac3f14179841e19cc12d41778722063a097ce850c3103f616c8119005100c6018853c815b09bc773408783660b6401482b300160f24418808303a205ec278405f8a92307a014c02901fa0264016805f015a06f40bb836505960eec28e81a502f223641648087025d06965c782a3172105de1dd8365037a0b2c0bb817911b208f20bcd0af148a4f2c57c40ad80524c0402f802901fa026401681bd0159037e1a48c24815b08f41b282cb02f23c6ca87816505fa4b3c05692ed03c6039c0d280de847b16c428e823d049e4cf211ec5d50bb2166c17d41a591b2236c85790b527962bd41bd8af682f30d9416585b10a3a3de416488d911b642bc45e823d076a4f2c0d28af70fa62bbc0b58179112e054c0f4423d95ba2e3c06f8b87170a080c167405f805206f4016809901fa017c11e88d905362acc31c429b95662e3a11ed0af215608f414d8b9085f7310c2628af6849f247c26292dc82ef2e3456e8b91098a153caad8dba80bf017c0de802880bf00a4980802d01fa026417d8307025e2364857823d1a0e017a097cb0f29ad017e18384e5161e16c45c68b7f15ba2e3c5c284c50702153c3b286a905ea093c0bb812f2822236c1bc890b10ea017c65f88ad1536198c6ba8488860f0b2446c90af047a2e3456e8b8f170e2e1426282ce85f700a407e8099005a0bec1e0851d01be08f485788d9059217249de87d505d254fc18942fb8b5a037c11e90af11b20b24a8c816507c6172423682e9094e0c4c3a7840f06165aac78e42c9865216c428e8f790baa166c618423da9d2292c57340df8b622e3456e8b8f098a153c2cd8df90bb22de446d95192a0a22f406f8b86820b16a423681050202034c11e802083a71eac2e484ae810f546473a83650596543c0b2808323b6033c976805905f63e0c97b82730bfa4a1444b897d19f61c6a014c09901fa0b240168029010e0c1c28e85cf06b2311c1c781d2860f14747bc90070a3a30c4623859703a5021e016809901fa021c1648029060e0d662a79006860f0d6401485cf0a9e0c1c1c7c943161d0c1e1d48fa102ea0c1a1acc0290a3a3de48038c3113a60c1e2898bfc805316c42a78b8f075200a2164c099005a2e0404380fd076a30342cd854f1f4207940ba8c0f0a262fba125cbef2c9e303a077c94318f1021e07e8099005a03bc12585cf0bde0b240438c43060e30ba043c3a90a3a0d642a4957f1186375c0438aef0d3a2b6460f4359a00e30c42cb832925d217e44728af702ea20145fe83d901220d8c5d442c9875216c41878b8f170e0e746fb424b98162e046068e0f15d2166c1da851d0b9e17bc602894906523e8409088dd02ea303c3ff8bef01220f1c5cd88950e7e199c3cd40ef81fa026401682c9076a16c428e85cf05b60e3c1ac89432a1e02dc1258bbf184a03bc621424b961e092c5e086af184d0e3e2d885970a9215c480382c286b330c4617849717710b6e2e78c0b17663034b2284c50972166c3098ae9180624ac6f588b112921752164cb8116f22e341648b8e841b2fccb278c2881fb083407e83c484271af439040fd842603f40de820c8483151c00585b5075e2af207ec20d013200b407e800b01320ed42da93010b860d6412087d3077e175446c847b15f1090600585c300360d6498083b50b6a3f4c078883d215e219c46c838f25d228d42cd8d05057647d207ec0fd00160ed41978241077e0b6c2cd8597070e59346ea43bf8a8e002c2da8af9075f1fe495d42db8a8e0ed42da8fd3058a20fc1f28c448483002c07e832f076a0b6c2cb8240871f006c00585b5153e2af41f980f11e52051e130814685b7002c1da943b01d24aea120c5b525763ca407486d1034e42bc41f88d9127217649e98b6d098a374a07ec00b065e002c2d683c101fa0dac1f185c50faa1eac005846d0b2614bc16d92bb2cb21b7207ec00b0b5a17143d5801b0b6a09042cd846d0b26137407e807925d2175446d90b515c2184c6d3873f16d1090600585ad0b8a1eac236859309ba03f403c940525d22bda07ec5c50f5616b423690dd25763ca437b86f1062609ec0cb838301fa01cc3074213841a00b410981bd04810d5e005854718be0b741ab4241805a002c2e1930100360d6405fcb79171e2e1c05f8b90842706f400d8b7900160cbc5c78b8d18be0fa456e420d848202640168213071e2e242da82b318720e7410689891776079c615438f8482301a109c24104263082120c00b042709041c7821301320ebc15983b50b6a173c6f58a67077e50ec2ea80e911ca20140f6911f1c0a17fc2528d0a877f166c2cb8dca875f09041c7821301320acc1da8deb1b364eec2cb943b01d2447c7028ad919ea368c34e85df1b410e962d68ad901b632da120c213005a09021c7c02d0132084c12082b318f637ac1d48c8f0b2e23e464b4241a8f6090456c87ad16d61af418c438b8b2e04821c3c59b0b2e37421c0c5d729761812187c59b0b2e3242071c6ab0746038a162c4c5100d084e0168099061e173c1c080d92a1e0b1406c800b0b5a2b1449b821287030e1c1c08c070b9e30dc1c589432a1e) (q (ReplayFast.packedGroup 6 0x12a05ac49105420afa058c39b23fd024e377966880970ec40ba848f0ade3e8201fd1bd0cb259a2017c04b05b200a4036802f078609a428d402f80da012c16c802904d200fc2e7810f01264cfc017800b161e02c42f78e250d3a035406780cb0c76502c1ce87b7124224ac85790ab1162429c2ea8f4f296602d206ac00b17122e049df80ee8127012c16c802900da4e1c08785cf0fda012c01f8093001602c408a85ef01a9024e08785cf0fda012c16c802900da00fca8c809301e90456005810f00960b64014806d04d230846038c3729762394402848115762e8a087c1bd00d903be5c8891d16fd01b616c8029009600fc2e7806d08ee070a036c03f0b9e070c02582d90052055c1b5936900960b64014815705ce006c3c091cd07c640f2025c04b05b200a4512806c818f0a2c60140bd80164afa036c0ef0a9e043c05e806d001600fc16c80291712163c61d8103018e2482087c0ef0a9e01b4587800b007e2e242c78c3b187206f425280ca81df01b4005803f016202f416c80290b9e03bc58785d511b2236c85590b50216057c0e18103021e031c61493a71785031e85590af078658ac4db82b1018d043ea6f8c468207308461c93a7177503be036800b007e02c458785d511b2236c85790b502160444aba94e901de30ea05ec04b05b200a4512806d001600fc025870105b200a414e8f79017903be00580df0b321754ada88d9239a42ac53740bf971215345c140b586da30ea036c03f0b9e02d44a180b5017e012c16c802901de1bb424294a30fba06542c3806d0e9a043a077c0bf0a9e0f1401f804b017e153c077855905b200a41de80b50b52151c26b82dd282a306c5da83a302062fc416586e506ca3be2081c59b05b200a418b892102ca56da077c357171102d602582d90052289405f803f18be03bc7bc4093816a231406d86030206024a077c115157902fe2e780bf007e250c02582d9005203bc37680bf0b52121419f94a31cea1f740a1858728ee1af40bd865325ae44cc20181650a3105ee3ee82aa81df173c05f803f128603bc05f815f065e18ec2cd95751f420f140ba81e517fd057e16c802905960d940af859b188e56ac77c415f86ca0b2c16c80290b6a175446c88db193642d46238bc32ade369a077c04b017e00fc16c802901de28945c841438dda121419f94a31cea1f742c494770e32548c0a140ef807e2de45c783a30b3616cca0d80ef0baa2dfc46d82cb06ca42d4ab787b4817f012c380803f05b200a414e815f144a02f6a4880bf0162064c2ea81e311b61e9c1dc90b523ae56d43218011017a0e8c0dd87b503921a8c30d8a1882bf012c16c8029144a524401f82d90052173c05f85b50baa236485790ab03c6443c87694b302d603a43ae81a5118a05ec301815f2922506c0d641a5807e02fc2da81e3292206920f1cc47178627fc61941a585b2069401441ad97fa2fd44ff8bb0834b16d42ea88d9215642bc1de962b136e0ac41578eec82bf0f0c10a8b1481df166c2d985d511b642d401f85cf2b2e316c1d1932f01dd04561dc824081ff1bbc79440fd81fe16c45878c43171e2f046068c2707360eac25c917081bf002c1068c208197092c603404b807e032c0058b0f01fe16c4a6b88db11ca42d4402810b00960b6c06f84ed178208ac5db404b81962c3c01f80ff29ae236c85a88d9215e042ca74811105960b6401483c30b620d9452280fd025e30a40de804a81fb032c587803f01fe535c46d90b511b242bc08594e902220d9416588c10b62002c16c80290b9e3c6c160826f05fa098c07e856503d21d742c88603273205aca6090d308c20454609411197e62ec49d38bfc82170e145c240ff80162e246108c371776282461c40d18946237a067c3ab07622fba065c0cf1bd6032c0858a7281970b6401480d1019d02d613780ff08e2032c05a410b819e0b64014821b019e173c0de87ea81fb0b2c27d40d182164aea067c0cf05b200a467882d90052173c01f81c3019e15fc088816501fa03442a782b281a3151c2d484d7050e0c04052868501a250da07ec0cf0b9e00fc0e18aa105b200a4088808302ca0cbc1598781031a057c15081a50ad203f20d2c5a9080612ac8e2823d0a31045e76685291db5033e08885cf007e0b6401481c3077a063c1f187e32a1e033c04185c90dfa44f426d8021137636ac17e411185b200a40888cf10b9e00fc2d6811103860f8c16c8029022e1724236929503a6289cad4814903d1045e04185ad02221eac16c80290b8a1bf40bb9260822300fc2e781c30222128455041118222128406a82b282230b6401492bb0b5a020c2368111022e05dc3018a0b0f5a1ebc02c83091ade5a1c3a841778b8611b4500412f978630a450f8c46823310d483f40d7a142420c2948f7281a340b40688eb6812f035c04b40ad820e0f24b50818302fa13c406980ac822b40849c540fda39a427a06ac51d0f0247342e785651ef2427a043c74f05e62752036c53b00da254452e403f807e0b64a15802880ef01dc04f403f85b200a408c82d90052080c01f80870a3a173c0d980d5041e16aca87816501fa1eac2e6917b291a3bbc0d281510de61be4a9f8ca50f0618243a6811481fb0b6401494ab041e021c28e82d9005200fc06a878118fe0594a8781b3079205dc07e8ca504d244440f182b9052a26ac18440fd835a) (ReplayFast.packedGroup 6 0x33e857860c8097033c17385b105f6068c98081d10bae237c400882311b242bc14d82eb068216c40ca87ab171e012c5fe877d0c1a03a45d4935508a204aa067c19505f6068c98081d100160acc2d885d711b642d408588d9215e53a4088860d028616ac1a0957f019d0bee743819485eb166c179c4690bad050e0ca93010b620a6c17584c506822e3c025933d02862364857860d05df2f0416c825583e62ea442c81d706c20952175c34118850b6e1348c5d21bd0b5623682e92ab20cea0fbc0b7275506560da819483db16c40fb8c42832b06540de801b03da0b26164809883db06540de801b056616c401493010f5607b416982d51c1e13145be81e312ea0e845c38b85221616aca8280e50d3a1724236849e85ab06f400d82cf05650b4e2cd8be915ea0e8416941ed832a06f400d82b32602310c5c78af727960b1485781a3292223640728a9103d90b4e08e8be9171a078c4038a4b25d230bc0e884c11072151c1758c18859f0a6c57242aba7b61d045424195836a4c043d581bd0556065419142ab837a00bc5be8b8f16f22e3456e834107d20aac1e2946d18bd06560de802f032a0b3c5f48e0f15c90b3e2da81bd07420b3c70782f505362bb44c483c528da2bba167caf527b620dc5254195876a16d46218af701e2292c16284c521ea42bc0d19491016e236419785ed032a176214dc34115ed01b60368ae484d719541a541f3a40207cc0ce423d8b6213042a685d28457098498f418b80ea062a109c6770425080e09a80088097012c5c7415f837a057a0f6c5ed1835057e017801d02be2f740f68bed03662fac5be89630b36153c17741ed805e057c0e6cbdd003a0eb401781a595b21a746eb8bea82f7166c00e82d31491057e16781b302be0d040b2c399003a2e3c4b181da82bf0b3c54180ee82870d045fe400f96f62e041af800e81fb2fb4077c341188d03262cc8bd9047a2f5200ec1bd003902c64ba8c0c803b00bc00e8bdd059e0a6a00ec02f05e6002c0648be5003a012c5ed401d803a02c4064802f17d62f8417985b5073a0bd45f486ed00162f940d183ab0a9e50ec16a80e927f20c92064c39903460bcc1d5820f001603ba058c2f30b6a02c407e80c904ed03f60d1802f01322f845f48beb073a178a058c02f05e6002c0588be501df277c61c40b183460bcc1d5802f01de02c45f040ef85e60eac017801d0b6a032404c8beb28922ebc2e486eb0a9e012c16a8bdb064a07343b8832b04d503260d182f3075602c61cc820e803b007460782f3001630ec0178bed073230a42cc83ab041d007617983b905f600bc00580b1005e032400e80af97d225a45f5401d8192068c00e82f30b6a067c1cc8277028603bc07e8969069202bc4904143ac9e18e4094c96917f503be1cc82f30b6a5a246c5887f11b250d4a5d835d174d03260d1801d005e0bcc00580ef17ca2facb27839d17b603240948533175d03be00e829d05e6002c07789ad09fe30e2077c3990346007417985b52c9e03240a180ef022208ac2ea414385e60e640d1800b09d60b6c094887f1242182c1a741298286326c1a881a48193068c00e82f30836389431c869d02be5b2a058cbe115063082057d64f0286069405885f6803b00bc179800b003a30a461d8bd9181e2fb4623944903c602bc5e18c33096604a460e40c783c630ba00ec1a305e605ec017801d18060a6c5ee8c0d03c60e8460280c91766059406340c98b56300c64e81290a7e30040ae84b30192356200ec1a3005e0bcc005801d179a2f846108c27073207b40f191ff176e307c2a6812918210076179817b005e002c101801d17ca30e4a2494b5015e2eec9c684b3185604a460a401d85e605ec10181a3005e07b400e8beb175e0e74b2a952b09662f8c0948bde803b068c179817b040607b4005839923fe0b6c01782f30b6a002c00e81290329080e0d182f3001602645e88bd70732078c5e7830104062eb2180c5ab0a7e32740ae812901922f2c2598d5885fb0e644c642fb98060a6c16ec59903c909de0058c3705ba09da179c1b3005e2df40058b8906822e3a16ec97518710b6e5dd8a8317850b3e1a08c0c85932f441a08bd685832f445e48a8317b1007600585cf1ef215943f386cf213a1d0432e8c471872007461842bf805200b45be424b8d6e092a15cc3a9041d076e2da83ab03b50abea6d90c927b5084687686d10cd503260648210815f166c05740f58eda03d200ec54b00390aae0058b888537002c603428b87864f9a143c59f12c9030e2a180c284f7172c48b41d183a2001a13bc00b184109be2a3827684b701e47b140d18b5203420bdc3ab02f5093e643800683472c3c003402985b200a2064c0c90345092e1ce85788483172413d40c58b3e23e2061c39113f5000e0628003018508f625c88448457050c4904215877250ec292933a834b16cc0d2420f8b62153c67f420d90fe13b2101c165274d07b61cd81ed23fe050c43f41e98d161b7c3f788fe83c7398c19441bba78e44220d6c74b2b9d06961d6848c82f70ee41da8d2c82eb24cc41c88db022a17520b2c6b302bf24840a181ba82af11c424c4143a15e42ac08ac699221d043e99283db15b503d6520932481df236446d90ab216a4c9408840cf98862f045d480cf184d035639f8df481a3136c0e940cf8d5a12e406885d0819703c477a404b8a9e))) (q (ReplayFast.packedGroup 6 0xa4016801d00160acc2d88c2915f2166425d81f121f101160cf800f21f500a60148b7b009600a40228b8f076e06f40bd8b80808b03ac014c04b0052011403c81bd179225a45ea815f17a200742cd8099065e0a6472f8bce80f300a45eb4045812e00a608380e3009600a4022815f00f200a40de81cc80f30e8400e859b037a2b6434e87b7216a52d414c8c06808b16d407e804500f200740de832f0206301a03cc3a10b36007403c90b526a22b6207ec12b037a2f72022c3a1008a00742cd81bd15b21a743db90b5296a0a6407e4045803a11e408e8045018d041e071804b0b360ed400e800f037a2b6456a8c0e81c702fc025810701c6057c00e8c39223e170c5e0847b03d5041e01480e30b6a310c17e812a820730dc17e8be481fb173c6cf8d9b12920e2a071c1bd181902fe0078c468097012c5bd804b017e038c1db80fd0206044408f82b3065e166c0258c5f020d047e08182a301c504465c293d916f1041e15d91d68207012c5c740fd876e0b9c5c7859b03c9038e02580ea817f012c56e40798b6a05d2025c04b017e01e428e82c8817f012c03c802f059e292c41f893929be02b6017800f01f901e6159805f865e002a025c04b00f2017c05680bf179e026423c8701011a0acc5eb938d04ce248205fc079015a0ee402f85b5149620fc49c87c30da202fc0718f290565038e28e8c310b363de497440bf949620fc49c90af11b20ee42da8329146a0fbc15940ad801e2f640078a4b215e236461985b5001e2af451a405f80160acc02f81030131017e005805f056501e605f8079015a2bc41dc87d3153e0b32056c02f015902fe00582b3005202b65778ae503c62bda02fc24f1472017c974404b80962e3405681070192038a056c10701c602b4025811116f61474262896b132224e434e88b10bb253ac05f4111809603aa083c04b015a03ac5bd830f12b903ae0078b9081c7003c0258b9116f608d45c240ad95ba012e01780ad00962f52046c3b90f4e16d40c985970a92134cada943b23ae49d43b480eb03d1012e07180ad011a012c08382b3065e0ee409984c522c61b44ae88584820f038c04684c5159d040e5e781e317ad038e04b80ad811a012c056964d01c60e1c06483b5011a292c41f893926b202b2071c08d015a593402592e901c60cbc48f40f3ad920aca071d2e90a8e292c41f89392c9a42bc46c83b50b6a038c1f68c3681c70ca461740ad815a003c62240ad811a292c85788d900960b14262933d015a032619782b2815b165c0078c32811b2b8c57280790096023457a83b50b6a4e1449c883f034e03a495d8af0811b01e4025847915ee0b4c022c59b03c60e843d383b50b6a064c9c286db01c6251c0908933126a24e4855823b02b212fc29285230a3e42d40e4817302de0854352869f0e0e22943da80f308d620a439e880f102e1fdc44888ab00060fe4327829f04020e2404682e105be011203cc00f15f1012e0258079179a002c159800f0191025e0078bd880f328e403c964d184901e651c800f1851012e571800f15f22bd411a8aec801f00bc025800f00f2173401686c90dda040c00e815f020e2534777912717ca025c0564103801e01e401682f10206047c0078079005a012c0058be115ca53cc4e38bae80f301e400e821b001e026415f811f00f2040c2da83a9003a012c4b1824a8207003c5f5404b805e003c5f481030222047c081800f00960544178810a8097040c02585cf2ac505465d78ae510c62f8208fc04b001e2f72081c1030052003c04c812b023d016e2d6950501ba1eac2e4846d00b645dc028412b803a0ea40d2411f801e012c0148bdc8207003c016807881f337e45d940b18162300a02dd10d003727d40e9400f8036166c007801d158a054c176801d158a012c3d583410522301a007c00f00360d04173401b801e016c5eb9387001e016c5eb8269009630341af839915ee006c173854f0396310c6b180e903b6271c5c7405b801e012c606805b03660ea4a6d888711620e6457b82e715220ae460d81a31352524202dc00f009630341d494db110e22c41cc87ab171e16d454a89a715ee30c400e80dd0b9217b4028400f81f2016c2cd804b0b9e0d043a0810313b228740d98b89001e120c5bf410380b64f6c490834101f200741d087a500962ecc603821b0096173c08181b31701040e0c9895f025503e602d93db125a201407c835f07b103e602d93db06820acc005892100f20e843d282d900961eac2e78bb305e20cbc054895f025639542b5836f023e393203cc04b28f5016e02d81b300b6012c606835f07b2220444390b5116201e45eb82f10016068ca6b810280f3012c606835f17820f6444090b500b60e641d480790016068c107810280f3012c606835f07b2220c3ff83cd0f56173c07c82b3065e02a444a8c3100f205b207cc04b181a0d7c57b83d9110e22c43d594d703de2a44a4884c5183611b46218a2d04f6381202dcbc1171e012c606839903b603a402d887f215e054457b801d01b616d444388b1134e30c43d581650b920a0407c913c82a3012c60685cf0b3a292c6138bd719e238143f64143a8524f7a095cbc904562fba025c1950096044610d801c81870f0416d86f907fd012e0ca804b00364a5437e893101860542025c1b500964c04085c02f17d62ebc5728be914762df2025c1b50095) (q (ReplayFast.packedGroup 6 0x40e0058bf881fb002c62040fb801630f207cc00b187d03be0058c1681d7002c68740e38016340206fc00b1a0503360058ba48193002c66f40c78016336a060c00b098d02fe0058af2817b002c5ad403180621b9caf940bb8b7622a205ac5630a2d02c63ba915e815f1eb43d78026800f002c00340ad8c56514204cc6510515025e0c98242811b002c6778d0f271a340a045c3ab1bb101e61aa828680db09e4137920d01761104837405f8016066c6a783611989012e0058ddc808b002c48c403b8b3e55ea011c3a7004500be3678e80805b16fc2c940298b72064c3d2859f027d00460a9801080470e841e98a650ae6059a00fc3ad26b100160058004803b109c045401189a6152c13f400f88da4932005c045005e002c5f5859b001e12945ee400f805e002c5f580290046003c5f08ac3175e0e8c2cd80450b66007408e898917c606d45be83b903ca0322007c02300520ef4017800b17d601142d9801d0976261c50f88d9175e09a400f962b17b603345be400b808a003c0fa800f0732004402285b3003a04745fe810f06a60acc62a82bb0015003e00e811d005a0acc0148023002200ec07f800e805b0d04016400f803a12ec00780df07d6300a01dc02d0b3601142d982f2805b0044011801d023a00a46068079056603fc005401f808a0ecc011801d023a00a41738ac30eda068c9194011808a00b400f81f5008a0eb42d9801d023a2f04543887f110e42ac458938f0f86261c3688c2708da59a415980450a3a004200fc01d023a007c159800b004603fc014401f868200b4022802f003a04740148c0d1782007c159800b036a16b45c795ab04a9007e011802907861c04022801d053a1d8401d84bb0982309c60d95db08da1bbc5c78a2d011a481c99d82f7186205ac074801f02ba03ea01dc045159e1022016c029005a008e02285b3003a0474014829d0076012c057805f021e0d4c17382770046310c4de82b480bf04a45fe404b808a16cc00e811d009602b404b801d008a16cc02580ad0076047402f8c43177e2fec2c58c25036a2e34b2782b3065e08b47348c2e80bf01142d9801d098a0bd4022803b003a131402f80290b66012c05683bd023a2f045fe839f01320acc0da8b8f065e52440364099808a00ec00e85b3009602b403cc00f00f1017e2d9805f04ed012e01d8045005e007408e82e70096131404c8beb17b6166c1d982d68097007408e82e7007601146058bfb2c9e012a04cc01d023a0b9c02285b30052131402f80e501320e84885869d21bd026600e811d05ce003c60680798c72102202fc5b30346175c46c90ab264a2ff44ba8bf28077011402f8099015e00ec01181f51885008e0178045075a01e444388b110fe42ac85785b3003a04744b68969004652442a3832f056604545488b8f0afa306a057c02f015d00ee2e78099079e007408e81c305ce02c42628c430076031a058c5cf01320f3c00e811d0386011405880c1188502c602283ad0b6600744b6803b2921026602285b3003a047404c80ad012e007402285b3013202b402f85ad023a00a405884c509822efc60c846d036a28b45c695ab174e075c17582b32576132c0bb40b1803a01142d98099015a017c2d6800f0b9e1f8c17a873905dd02b660680f91815026602f8029078609a450a950501ca0a4c630805900aa212c05a405f808a16cc017801d023a068c0e885d711b642d402f81df0131017e0d180450b66007408e81d10bae236c85a88d92156002c159802f00be2fac5f4837717c1017e2e7800f0fc6007408e800b056607440d180450b6607b40588acf0e7206d402f8b8f017a0aaa04ccbeb17d241d45f04097836a042a03cca87093501b618b912a80bf2b3c5bb404b836a2e32022c029001e01145c8805f0096576c622404b8096003c623859b008a2e44017801d023a00a405682e705662f0c0aa96a51739017e0078045172243e40078c29003a047400584bb005e2fb4ab082b28097003c87d8045803a16d4022800f005e2fb462383a1023a03bc1598989065e30ca022c5b5001e00bc5f6801d023a00a40058c290566166425d85d711b242bca748bff188e04bc4ba8c45005b28fc37782690786285487582170a6a06ac14a401d801e00b40de802f003a2fac5f681f517b900760de804500be0074036804b075a0abc1978c38809713940de804b003901b62d9949100da0e641d6835f094a12342aa8c3080db303472a87fd1809017e1a08096808b06f40078c47181e277c0d98b90805b003c0178af900da2bdc16785b307422bc44c4805f15dd00a60148045005a003c03c8bcf036a017c1604079805206d42cb80450052003c5ec802d179206b45eb404b980e0cbc6024045805206d4025811d008a0edc2d98029005a01e404c83a1017e0acc19780e30bce21fc43c959681c716cc602938d14ea1ff205fc09900520d04016409980f200a4025811d008a0edc2d9802d01320acc60683990bce21fc85582bb0f8502660148045005a025e5418c0c80f300a40258045005a047400582b3076e2a0c16e8c028097012c01480790b3601140d984a515d101e65018028809706d40144045805200b405f83a100f2012c02281b30752166c0078af90bce221c52488b10d3a0cbca7582b3047a307203cc029005a02fc1d0800f18664e3449681b5100a179c607404b801e) (ReplayFast.packedGroup 6 0x226488082b1056a187c27286cf1f310b567ce84cb0c9219143268f9b1f2e3ddc3e382b709fa1fac37f83390d2e348a169d1010561023e7ce8f8d04f2059c11284531f1600e40328089011e20247cb918b04423e6c32482ac82ab46a40aa416782ce05d62f48f9c82cf03047ce81750fda0f8c1318f8902ce03320bac235253e3e22060cf8d04f2114c7c587010cf605d478982d324fa226c45c80c108fa3e5438a8f9c85a719143268f9701ee3dda0bac70104f201940918175027e3e5445a870f23163e5c32282ac859f1fb47ce408b81f2047c07d810f0116057206ac59f01a9075e0eb815c810b021406642cd8392043a0ddcd5f122a06ec0e942c981f61aac0ae42c58516041a160c89f055900ae32b802a857f22e40604089884e022215dc4270cd90556213815482a3109c0a8413f884e04fa15cc42707f10ad621383fa8563109c1fe42af884e108a156c42708410aae213841c8547109c20f40c1884e0302043c445010d0a7e2218086810b0214043429d8aae021a14dc4c3010d0a662208086852b10fc04342938896021a145c551010d0a1e21d808684ff10e4043427b886e021a13cc435010d09de219808684df10c4043426d885e021a133c42d010d096e215808684ab10a4043424f889e021a125c44d010d090e2248086847f199404341118866044211bc5c905a9073e1e381ce84570ef416d42218f8e08da10ac5c3045505d601c817483df37ac0f7412982520aca056c6550159081629b8a50834718a40d141f580ae105c20c8501159107a60578608825306cc0df812881cf10f4043402381ce043c0ae812f02061d2c0114097812e03ea0e1c59f025d06e608680be832b06f40e441898f1e148c2908f66829b0814103829d061a16fc91685ea82873d7c3c78525201d04ce2cf8a0d09e904aeaa4836e82431384248406d80da119404341198c5e465a08ac1bd017d0446060804f116e0004a3440f5865e0442077ce9706c60d6c5f740e782060d4c08740d388c602f608c80868163117c31b8086814713e42c0408781de070460080ef037e001c07781b70146021c5758c1b1706281c34e86ab2bda2ed2043c087000e566c60c40a39796001c743808680a301a40288006810f30740038c1b22d221fc0778087036e03ba043ca31170501f61a8934e807f028c8ac84630146456408c803f066201f489280ef016205ac0fe8331010e30745f883511706443c41d88730ec60c7a058c4b5000d00fe05e865b007d028e198807d048a34e405e924324d5021e05e833100fa171405180b1149e021a051c5c500fa5834051814d0311021e8ac846322b202f408c80f5010e034c16c81b70329021e07a833100fa02f408a9159241644840c4814d0f560f2cadf80250b8a02c4110823f01ce070c562863d140a0ac404381e924464b32073c7ab037e50bc01680e6822b171419883c106d654d4058930481eb02f407a85c506620f04a9a87ab07c64f843ea82b11a4103d6198836e817b03d48ac821508c607d419880bd036e063205ec70102560cc4099816b06a207f43b2831f10ea20fc09081b9017a0434439888307c60f6408a4121a9d2048207ad159042a118c0fa833103fa05ac1a880f51b6e35e43b2831f10ea20fc07d8d791b6e53a40db8c8281eb03d48ac821508c607d419881fd02d60d4412186ed14521c7c095813301f21f743b28115063e0e740a1424381ea0cc4b06818c81eb456410a846303ea0cc40fe816b06a230545f880f51839085619882452c7606340d993d083eb45641988427023209141a641ed84ea1aacaca40878e9a021a08cc1ed03ea046410a8ec8847b4bbc7c942378e261f8a11ac10f06c20332118d5ab01f908b608780fb246e0572016c5a508da00b20c2c25704ba0ccca4040a98b5a001a017c007036a086c1978185015247540cd802e830b06d410d818506de04242b5825b1fd906160da821b030a0cbc2b5825b0f161f9c0cd939484571af44f14229836602fa10dc1b30391020e041800683d70ea40f5420f8d86083a10bc2171fb208a47d74217846e08c47be421583ea10cc76a420f880a47f2100cf8f1fba34c475041f583da046422484311d950466226844b0231073e0e7834683e32ddc5d08b9b17522ae486c41ef81060e920f6c26d2a0e113c21c907883d70eac62541e98fda1f5a0f2cab90189078e0df80fa83bf135c26f816883b711e400341d1a06a358481641b9837203ba0e6c3ab2b3a53ea05dc5610175072e1d195728393001405f41ad8be64bfa0d5c5a51e39060e1c98059060503ae39f80ea82fb152c09741098212001c08f80f906be043c0d98deb02be04bc1d580c48213047c05f835f020b001408740d181a2041470240d3879a0424003817d0352060c0d580d3027106ae2e381350eaa001a0d3d193095506961ce93708347115c026841882eb11040ba400b80160c820cdc00b10f50656005896e809f002c027417b8016139a0bbc00b14ed05d600584ce82e7002c27b416f80160ab2086c00b021905b60058d0c82cf002cb1341658016360a0afc00b171505760058bbc82b3002c5e94155801613220a8c00b0ab504fe00584cc8267002c6bb412f801630b2095c00b1b6904a60058c928243002c640411f8016302208ac00b1b2104460058d5a821f002c5f3410b80163592083c00b1869)))) (q (q (ReplayFast.packedGroup 6 0x3f400385bf02c22aba01ecc47006a303c1d580c5186500e60df80fc806b070407e4027853608fc849401d854200b409088e2801300047c880091d2200fc00e800900723a4200ec02700123a440008f91007a3e4c02b8f9b0f123e747cc8035000e01047c5840708063e3492481071142203c00e8225253a3ca2020c3f5008100d60008f9100ae3e6c01380091d2200d427281511192462c9248f8c806b3e340008f9100ae3e6c3c48f991f3a00f47c980091d22492400388a1101e1174203801d044a4a74471401d80023e4402b8f9b0f123e643c88f89004e0024748801d288200d408e8f3905660bfc8ee854080af00f47c9806f0cf6015a037c007007a3e4c020840300de29f47cc406f9f1a001c01e8f93008218a420180710b4a009c03786530cfe00047c887971f12091c1518f7711421934962814d11c501c6882812f1f321cfc07c406f844a015e7c6800708f200f47c98027008218a493b8f8f0e020a8c15f889a80830024000845c807f0a4c7c7403d80123a440008f91049e197c231403980ca3e32004c039007a115c7c980011f2200243cc8f88801300247a88039007a3e3422b8f931f1e00047c8803f000e3ddc23c807100821e4c7ce8f990f1a3e6c19a91de801300e401e8f8d08ae3e4c31f804d00123e3c0008f9100de3eb43c9889d1f32232c0a8878d09ca3e6c9548fdb1f2a11e4024c707009d00f67c680010072116c01e80011f221924322864d1f363e5c7bb824924863e243cb8f99253a3e7201ec0010072116c7c68f8b1f1e3e4403f8ee9007a11fc0248f511f5a22644509101258a0ac403b861d1f2a4b9c40c800680933e2c7c78ee908fe00f401c80011f2201d402b889922020ad42748f39000e01240a2819902ae008203fcf8d00ae22744658f8b001200e40008f9123d613a40a84077800200e422d8225134209247c491af1eed015e00482ab0071002628e82031f1a00e40008f910a42148c7cd8f5100ee0894004834300ae3ddc42a80710c9a0b02004c0011f22148c7a8851d249e002203bc0011f22148c7a8851d00124f447a9403980023e447c6826f1f1d009e28e80011f22009c7c98f9d0f1a1e4c3cc8f9b1f323e249568f771e22001c23c8f8f1f1a01c4020402780023e44145854b0a3a01dc01c84571f1a14842918f9b1ea2194c09780070b5202247c487971f323e7439392310c4e3c4401387c9214901de0008f9100ee3e6c2908f8c80ef00047c88077011e3d4203bc65300023e4414580070a3a132c03b8f990f2e3e2419a87830e5a00b203bc6530a3a1c9c9188627004e17042378a7d256e548a01cc03900023e44145854b0a3a04bc00384030b5201fc329809f1ea202247c481090f2e3e647ce923122661f741a18076813f00047c8808f8a463e32044d2d1066a5ab4288407f80023e44003854b025e0a2c7cd92e50eca1d843c887891ea2040c07e8f891f320cb431394eb046e142c0f08a3680733a440008f910516152c28e8f930f1a1e4c3cc8f9b1f323e249568f7704ae4d6c0318007174200e42018f8a80ef094c7bf4057861a0d0c02b406b8c46392201cc0390c2e1094003880b08f20b4a02bd23b1eed00060ba800080834bbc02740019f1a015c7c58f8f011e02c40208009000201ac0988ee880d700040478f9308fe01ac07b92ef022101ae0478f93132e22348c5863f01823ddc03882ac800301cc0478f930c7e0304112809d013602fc035807711e644044cb8ee90156008415689971dd20894265800100de01c403f91811ea23ddc7ca8479029648441478337072e06bc0c64077844a023c7c9863f0c2e030415d823d055a01bc0388f511eee091415b8f890446497a035c63f0c2e226444f910111ea0aec25e856509ca0ae2020c057011e02c47c58f8f01823e4c28e806b044a027404a809b017e01dc04488992202265c77480ab00820082044c63f0555010626f80c1011e3e4c31f86171132227c88088f505761c0411e84bd021a46040208f39028a211c3f14077817e023c7c9863f0c2e03047898ce324fe226444f8197220223d479c82bb008212f48c0406b8182157c28e8057011e02c47c9863f1f163e3c0448f1300d6338c89b889911423ba4962804700ee3ddc06381c7017e027c9e8800500ea05a411a8f511e723e24020813d06e21fc418680ed0411031e02b808f016214747c58f8f1f260224789806b226e04dc77440779f2601dc08e817b0e0206f41674089818214740478f930c7e04c47748997111a462c15540578182023c7c984551d22015c7c4825d0472033202bc0c108aa3a447c68065011e3e4c31f81670a3a157c157889d114220cc962880f027e04e40448257056e13f40c2830d06620d9c7a892591e72015c0ef888881133a4403280c1011e03dc7bb935b018e48ec186837101921cfc7cc82ff1e7200d4002808882733a447c78f13024602fc0bd81390e0e12547ca413f818211547488f8d00ca023c7c9863f0a3a0abc44d88b90abe3e3c97780fb0e3604fc24a81251dd1059e0608455011e4a6400340c1811e3e4c7c782771f19023e7c6808f1d2211640608f8f04aa3e2c0d1804d0aba4a2c00440c1811e3a4422c8f8d09963e3c12a8f8b03464b84a368568811f3e3c7ce85e91f1a09e40b386730182114c7c5803900ca03ec0478123097a001478982d5055a) (q (ReplayFast.packedGroup 6 0x3e4003815f00aa0394a82911f03720f8c00b807b018608c469a407b865e319202ac0070b5a070400280ef006a020408e800f03e6017a007c5ad036a1ce41b4800f1a9a06741c180e100f64f946a3400f815e015402c81df001d02be1b4859504a6010c32a820b015e51b46324017800e16b40ce8005021e005c0b18055025e0864b31938d04be09a4490815901e2290a077d2bb000d00d600392bb01d207040da80ef2602057c08195cd006903be23685c3257616b40e08005010204740da81b907c203bc794846308ba28b43288221080a02bc4a288e1193d03be197806901f2057c081810f025e003c3d2819307620e84163938d16de507c49040ed82aa0ab2059c0b30156440a06fc0d504d619f206ec29304de039c75f40d58d0a010c87440cf8ac24a1a033c067019e00f408f81b30392067c0878a83005e04a2067c02f0021032e5c78b8702262e02064c0f9037a019c084811f025e24fc0af40c782fa299a060d2e12a5a0a2203fc07f00863ea205ac50325f5006e0db821b0366001c0db801b0f52017e00480a10199006e02f81b7017e001c0da950501ca16b488f89a9221a006c0bb40a183ae043a02fc007036e02fc04280a5036a3ab414d80fb22da017a04fc1890285017e3f3805f0321010e3128629013e028431486250c4e010c05a80bf01822d8cb4e8006818300140cd901a816b030433b8043014218a431286270cf2160c05a849301ba001a05ad01701f605b407c969d0d56037c075829d2115010e05086272036010c31580a11f1e19dc07d80b50c4e19e42b580c706160b9408586a901ea15a2063c6290c4a19dc2828f1d02da065c24940438c5602847c780b50c52189431386790c220894824906b212a010c3108849112615ac27281db00861002043c08720ce3b0413f905e810f031c043826d20ed031e763825b1d9d030631486251e3a001a05ac251014218a433c8ffd1d5a09b480240a38e821032050c0a10cee015a050c6290c4a0284b2880068143001c33c829b017e18a431281aa813f06ac003408f86be50d44ec887f0ada53e2044cebd209e09e48224083865e001a03fc7130d0901de3018d4d0106008203ac5c308ea040425440738d9605b481a407187421e944168261062a2482037d003202209b475b40678b9a001c033958300ad019e3808067002206dc022822880cf06dc0174027800e057c01380e92289009e008802700de2e3c5c0839d16f60ea40039147018a22045c3823710ba53ac2f681f716f1009e0138057047e019c037ce87000d019e56e829b02be00440038b7b00ce1b44471406797021c2c481890d10ca2014b38402782be001c51487db10ae009c7024011837a07040378107000e07240878011025e447c0334011800e541400880f880cf070405f810d031e0724087810700de001ca8289a901f2002c14587410b9211b4033815b204901be0de81c102ba041c003807100de4c0407e80f90ec20e8c0da815f29be24cc49a90b50ffe01cc0ac80750e820b3203ac7b30d3a53ac966828b27c501ce0e0806f260203f408380bf036a032c0af406f8382041c0da815f017e065407c810f063a040c2dc815d00ae1aac116882d001601bc0668921019e0562038c1c1020e05740da815f025e1594038815d00ae04bc2a580f90e7e1aac0e4902527e2408a038d30101fa03e41d180d480df064c1da826127960a9c41c405780ae310c03780fb000e302c0db85f51719015e0378057007901be0e080fa80af01bc02b8b8c80df310c0f18c0b07561eac1ce80fb000e2bd4a9c80c510fe30bc857846d01e64f2c0e6852b17a9015e0db80fa804f001c2d2952f004e01bc945959b03a601c402b88d7138613749be83130c4a02c2037c00708da17043d585a50ac6158403785a50375009e003846d0b821eac2d2959b004e1584037c0570b25009e00394c32b36169478e846d0b82129c37b88d123b201ec03987ab13fa4be412b935b004d015e00381b72a5e01c446b87df00ea52c448484d108da357c07485470b821694159856709c645fc02b8f1d08a601dc03780d70f2a40ea03bc1d11719015e02b8a3680eb17043d5856313fa028c4e8928b19f202c2038c46d1abe54bc2e087ab0e5a14bc271856313fa028c94584a70f9e0c9c0584057803a001c072820f0d7605c42e094970ac2158c0e095050f5616942c99103029211542298233278e235c987838d228a13f402b406f8b7214342478bee80af435c09580ef1d3607c200ec00700ae01bc23680e5145a083c471914513da0072037c0070b7e5314624803d000e158c2b082b3228a03a40378ef5171901be0378b8f170e044c467406f85f2028499d4057800e16fc62440278d0a2e9c0138ade8083460c7b4403f831a05cc7b4403d81fa0d146238035181e00f45e180fd000e0e74a9c8881216a16fcaf6950501ca1a7436191312d9607d42cf89a9186500f66238035181e0eac01e8c45007e00ec619403f806a303c623803d188a1aac07e803f17b2281c0a0403f806a303c623803d188a001c1978c3b0b7203f42df82e908da1aac1cd8275037e2be485984ed01d2220444284ad216a2004368828109221ecc384840f0e6a0a6c0cb80b4807b00f4003832f187616e401a8c0f007e2f6407e839b152a050201fc041007e30ea020c0ff000d00fe01a8c0f0736) (ReplayFast.packedGroup 6 0x9bc76940a7852609fc83e40a1a11e3b5c13c90808133194400b408781420262023c087008e021c03fd28b010100be033802f00fe4aba043c08701ba021c0538ec304aa3b22056c7610079029e043827905324182051cd4b0825028605182430141028e051826f01ce418a051d06904b641e2050c09904f60a7c82f409d8e7e04ca04cc09920ce418413b906e8133026483b82672111026612a829520fd00060598000812f033c000406b80d6000200ec01d000102468d88000805b00b4000408f81760002046cde50001022e4fb8000810b238c0004081a28a000203dc9eb000101e6530800080ef143c000407594620002039d4c7000101c6a4b800080cf53140004063919e000202fc5bd000101762ae800080b7158c00040558ac20002025c5bf000101163ed8000807f06dc00040398fc2000201ac5eb000100ce2f28000805f178400040238b4a000200cc4e10625003e0df8000801700043f2801c801317a40004005a2620002001c1c100030024011811f00ce057c1d5800701f2000c00280fb00021fb481680c5047e08dc09740018046047c033815f0756001400080f9073a0f5c43f800b01f602fc00787e9007258146c581588017001c011806700121b4400080f9023e0e740af83ab017e0f5c43f90ab27a603f4062805b2a3204ba004c00501f6000407c815d0d56008c08f806702be0eac00380bf0212022c0d28deb0385000e00080bf037a00fc0018009048e04247fc40098046002400281090fda3fe2004c00b06ea0b640028003251a00fc07c8655015a19fc9618629000a03ec00080bf2076002481a90030a721aa435580eb1c4d002e0018655260a0014946803f01f203ecae1821f25660174005901120763da481e80ad0cfe4b0c32487230a5200243089035055e071434f83dc802f1a14021867c8017000c32a80050d0218a40374003802e000405f8003026e124c09a800b000a069a005c003000202fc04e82510086001433e865100161f8c025803302b204d44a0400b8086001400080bf0006027433e86510bfa03541288067008a15a41628019005e002c0e7401980ce05cc0c68f60802f000c0028001017e005c01a804304a2027433e80d50bfa19440d680188097001400080bf0fc6003c09a912d1282056200cc00501f6006402287e3206a40dc381901e808b00143e889610fd90066033818d0ad2006201ac003000a1a1422b8035000e0004afa80be802f000c9888005000202fc00b802f0d0a00d422b80450fda40d4b28816c808b297c02f402f800a000405f804304a2027406f4017800600140338001017e00bc3f187ed078e01140218251013a3ea406a8961002d0116002802f0fda000c988826300bd00be01780028067000c0028001017e010c128809d0cfa035404c402f808a00140398001017e04247fc8ad904a200d200cc311013e059200bc34700170b440c54003800a008c00080bf0fda002c001807301b600143f68f0702123fe400b804306ce093402582cf02ba09f481a81ad0d8e19f42379176802f00143f680f9006a0b2481a4003800202fc06c800b000a005c00180910d0a076403a8076802f008c00b8003800202fc01180d904ea042400287ed00160c347e68eb71ff23c1c03183750066089412682cf150211e40018811102a213442481dd040d005e0028001017e1fb40f380c70d4d002e01180050fda002c0118109000a000405f87ed001e00640398ff906de005c1b940198f56000405f80d9092600641bf8297054a00bc1268ff8808b00140b7403f800a1fb201ac005281100be0028d2b2585001600081150009008e0008114800b047c00080bf000a03f406480d1000d00161e780f9073a0eb408483d510fe42bc855800521da0a349e9400f8fce003a00bc0db03de2b1411781d90361003e003800f000202fca82800b05220e5468f400f823e001c00080bf01f23914005832f0f4207bc011400b80ce00fa000c001000b019c0af400181f2001408783a10016001c00080f9023a381498080e9023e0724047810e80172a4c00880fd000e16ec00080ff223e0564794815d01e2051a000c00b008a0044017815f000e11b428e810d031e041408e80f32a0a03e4097800102a601e4081400b81f605740228011005e057c08282d9001603c407c92370e82025c03880cd03da0da4081400b800e0114008815900161bf47944001802204740dc87e30b8a0f8c07d8005000206d412c87790da2003c0ac80f1002e228c0fe82a910d2200c0968127053602dc053819b0d9e3cbc4238c6524d9005e1da80f101f604740dc87e304b21b443bc818f07c600140b581a1107220f485a882310ce04b409381ff23ea12f405b8337002e318409d4017811a0a04071400f823a21ac0dc4001802204740e081c9010600040e0819b0d9e3cbc091901a8003005c0e0800f006a03340e08547023a072402a80070b5a447c0f980a10001015611a80fb019a03e4087812f0b3e199c0514035802e07042af8084801f020c0e08005002e020408e856b006a001c2d6800f032e11b47948fa5145a27b4470400f8b5a0674070800e806b070400280170ad6020408e81b52a5e3194003800f8b5a003ca82846d1e5207ec27e825304ae0f8c33d81b8801f0da40da800f01ca541403d81790455005e07780350776070408e81b5000a))) (q (ReplayFast.packedGroup 6 0x1c426e8af11ea6027a00bc00119f24784043400d95c20004007801d001a2bd401f801707562bbc01d8af6803f007c0108841008e0012010c001010a0264069401fa386561c10e80bd2b0e470c029807e803b006c236801f060a007200fc009003e103c3128086803f006c00ec04b05d20c4c042401b80020024033800d079e1f9200bc00f15b900260078009002e0004053808c802f016c5774013801e159c236802300e2534c26e8e870482365400991d8801300bc01f80170002003c004800d003a2b7401e8075041a2b8200bc03f09ca003c02587ab00aa00246788071002e4f1c0128d5f029e052451092612a0a09cc3e78396802f003c02a800900e20054ac08040802b063410295808023012c02f8055004611b495d8f29007e4374b5380a2801b003c0018ae88003003c00080c9007a00341598647001e0044000800d056603240ea803c8023003c000800d05660324003803d075a007c49d8805150e01bc5e04001801e0044000800d056600e4064803d15d2592c49c883f2796018a008c045000200e45e4400d8106012c0078011001a000400480510092032423180312da2024c377846d002d00460068011002a02ac00080090149005e000800900a2012422d80c101a50056007801700020024028811b0352006a008c0510022137c0bf806a80230044105800d002e0a84000800900a201240088015013601b48a08256802f000400480510092033c008400da5be00fc000800900a201240088463001a022c01a8a3d0dc6024495d8a79005611d4010849d121e472a000c017001e012c00180510152025c159800111de00fc0b5807b0192001c01e80cb05c608ea000c001000d005e04780508003003c0258043017602bc1598011042611e40288049067a1c7c05f80330e021d5405a800108aa005c7b480d700c214a4027400180a2012400880b100020082021c01104260144024871f00860c6205dc05100920044109833d0e3e02fc01980b5210e012c028804921060044109871f017e00cc236831922fe1e1c84240b58096195c23681e8809f013c84d40b380960e4c39840af81ba0142052c0bb000d02860118a26811f0124964408788b6021a045c05508b501c601181d280df0af4008406b80aa104a032c05b0301017639480b480a3003c02e8003007e032401e805115ba2bbc5748af7077243641ce932f06a2089c49094b519362b8a028c0c9007a001c001805d007e01940288b81171e0eb4543914716f22b0c5bd405180ba000c064803d00ca0ee4035883900a242d4037405180960142037c06f181a2eccb5b8c0480df2a1c5e09483177101ae02583b9000e000c8768ce701d22abc5e4806997ae03145e74065800e000c01f887f110242d403a8b81170e520c5c7405d8166001a024c67b0021005e08b80488027004c26e80550116005c004821d015d005e02a808501621944236955d0162085400b40118022011637780c6803723ac03540118036004201ac00f009657cc25591f7030e2422008c003000e0044022804b063600dc0328035001e00dc0348b12806b00dc0328ab917520e7401b9539018a21fc03a8cdc8023003c02580350022001c01b805d00cb2e1c62b8c5103d6031202ec00f009600d40088007006e01740328069806e030c236804b2b36129c1088cc680cb003c00380371572012c01a801100ba2ea40628cb112e6566c66e405d801e2bec58e8b1303ca2c62006c0550019016660686ab1765008604d8095004101361dc808e80871eb4270802c8033008c00c81d2805f00240268059000e00bc003806f001e0294021806900c90136007800700de013402e406f815e01bc05080690c52001c032c085005a026406c8318809311547468f6d00ca3dc42298f73000e11e403881251dca03440248f7480e3001c22a845308f23a347b680651ee618fc0768f7080bf017c02a8070814f0264042408d801e016400480af009a0174003405980b2021a044c88d205500de1128085006e470c97380e0806f00dc0048081044a022409a804d2d4502260428037044a034c38981f8806f0894033801101be11b404280e30ace00dc97380e102324be4100808901a900de03382250022038c2b3808101be008c95e91c30262000c10e92f9117600dc747820106ea0234016852f014e065ca2340e38102019c06f8023044a038c95e91c30262114c13840e380ce021406f822525ce038422a827081c30204011910d026202c206fc225010203dc04240dd80aa01aa049c0931211036e00782b281b3137426c856681ab017c6f1935b1a224be2068c49500b64942067c09501a503368a8809681931bac063c085000d00d68a88034818731440788cac817f019c00340bb80464af4042871100cd02ce025831a811b023413c824b1ccd02366f782771bd1022613c821680bb3b7c040405980ba002402c4037806e4ae400480ae806f003c01b405d801202ec12a82952105016604680b3212500de8b580b080230024008805b001e0294037401180120174008800f00b601641ba8037014a022202cc0070a1213e402c8373030600b202cc0070a1213e428382cb0612016401640af818602bc05f82791db1030e849907d050e3b4a05fc277015d02ee046906504ee41ca059c26720f902be841824b1d99029e1ba8b1506e5028605080a71d9a) (q (ReplayFast.packedGroup 4 0x2e3a004c009075a00f2004c87f21561efc01e40058002067c003800501b6003400940058b72000c000800b0012001c00e80050756004400a80e9004201cc37e8068802b373c16190b2802353ac02d8017010900160038037000600045cd800500ca17b4201805b00210016001801b0002002c5d98c0d074601640038009006200b42688479180a00642a5859f00521cfc4938929117e217c277802307ea001405b801f0509002e0038003001200c401684d108da28b401b80a9033e002c4d495052bda039400681530292017434e800501b60284059816907ea16e400a8c05013a303200ac3ab00d200ac017807d17510026001819f001e036c03b8007001233c403880151ed2020480880250a524f1c81e4009800e00f477a80e90101000600d823f0012001c0009014803f09943fd80890505000600080848027013401e400d801a0cbc009801e80631eac00e400f801e0332000c0010131002e00780010015009e007802680130a6c004402f94ae0022015ca07001100960078d5e804702e4004402181e2002200ec0010fc9006e00080568033303402c8bb303963012008c383012a1172006c04b00e211b43d580a900221de486e84dd06fa01e2004c007001257b4007800c8013003c006800f0d86002400d8067010202143e383130032) (ReplayFast.packedGroup 1 0x3f000a0004003800d004d000600180010012036c00e800e801302b400280031702002436880c680130024002803d22d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40673 : (runProg 6 (evenMask 217) (s40673,get4 s40673 0) p40673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h94 h99 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s40673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,(R (R Z7646 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z943,(R Z4246 u126 126),Z943,Z943⟩,⟨Z1737,(R (R Z5002 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2513 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z141,Z3615,(R (R Z7781 u64 64) u99 99),Z141⟩,⟨(R Z1117 u24 24),Z4520,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1940,Z5272,Z1940,Z1940⟩,⟨Z2677,(R Z6708 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u103 Z330 103),Z3825,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1353,Z4772,Z1353,Z1353⟩,⟨Z2171,Z5476,Z2171,Z2171⟩,⟨Z2840,(R (R Z6977 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z555,(R (R Z4066 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1474 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5688,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z7495,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3393,(R (R Z7667 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z986,Z4328,Z986,Z986⟩,⟨(R Z1788 u39 39),(R (R Z5023 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R Z6416 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3651,(R Z7842 u64 64),(R Z189 u76 76)⟩,⟨Z1161,Z4604,Z1161,Z1161⟩,⟨(R Z1976 u104 104),(R Z5312 u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2742,(R Z6810 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z357,Z3873,Z357,Z357⟩,⟨Z1385,Z4802,Z1385,Z1385⟩,⟨Z2197,Z5527,Z2197,Z2197⟩,⟨(R (R Z2892 u88 88) u104 104),Z7096,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4086 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4945 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z5741 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7516,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z7698 u99 99),(R u1 Z44 1)⟩,⟨Z1018,Z4399,Z1018,Z1018⟩,⟨Z1831,(R (R Z5050 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3716,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1199 u88 88),Z4680,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,(R Z5361 u126 126),Z2048,Z2048⟩,⟨Z2776,(R Z6840 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3976 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1405,Z4837,Z1405,Z1405⟩,⟨(R Z2239 u99 99),Z5577,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u60 Z2959 60),(R (R Z7233 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4107 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),(R Z5805 u126 126),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3234 u64 64),(R (R Z7568 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3533,(R Z7734 u99 99),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z4462 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1868 u99 99),Z5216,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u60 Z2633 60),(R Z6568 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u78 Z291 78),Z3762,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1317,(R (R Z4736 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u109 Z2128 109),Z5411,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2813 u39 39),(R (R Z6920 u24 24) u88 88),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u78 Z502 78),Z4028,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1428 60),Z4869,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2273,Z5638,Z2273,Z2273⟩,⟨(R u60 Z3005 60),(R (R Z7336 u24 24) u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z908,Z4207,Z908,Z908⟩,⟨(R u80 Z1642 80),(R (R Z4982 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2471 80),Z5980,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3310,(R (R Z7611 u64 64) u104 104),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3351,(R (R (R Z7654 u24 24) u88 88) u99 99),(R u1 Z8 1)⟩,⟨Z962,Z4266,Z962,Z962⟩,⟨Z1752,(R (R Z5007 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6252,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z164,Z3619,(R Z7797 u104 104),Z164⟩,⟨(R Z1121 u24 24),Z4536,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1947,Z5281,Z1947,Z1947⟩,⟨(R u49 Z2682 49),Z6766,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3830,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1358 u94 94),Z4780,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2177,(R Z5497 u126 126),Z2177,Z2177⟩,⟨(R (R Z2864 u24 24) u64 64),Z6987,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4071 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z5698,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3055 60),(R (R Z7501 u24 24) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3405,(R (R (R Z7672 u24 24) u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z992,Z4350,Z992,Z992⟩,⟨Z1819,(R (R Z5028 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6444,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3668,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),Z4618,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5326,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2748,(R (R Z6819 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z375 u16 16),Z3877,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1390,Z4813,Z1390,Z1390⟩,⟨Z2209,Z5537,Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4095 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z4950 u12 12) u76 76) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),(R Z5752 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7529,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R Z7707 u104 104),(R u65 Z63 65)⟩,⟨Z1025,(R Z4416 u126 126),Z1025,Z1025⟩,⟨Z1835,Z5193,Z1835,Z1835⟩,⟨(R u49 Z2589 49),(R Z6500 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z276,Z3725,Z276,Z276⟩,⟨(R u29 Z1267 29),Z4692,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2052 u39 39),Z5373,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2783,(R Z6849 u99 99),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),Z3996,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,Z4845,Z1409,Z1409⟩,⟨Z2243,Z5593,Z2243,Z2243⟩,⟨Z2964,(R Z7265 u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4115 u12 12) u76 76) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5813,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3243,(R (R Z7575 u24 24) u88 88),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R Z7742 u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4480,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),Z5228,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2647,(R Z6596 u99 99),Z2647,Z2647⟩⟩,⟨⟨Z300,Z3769,Z300,Z300⟩,⟨Z1328,(R (R Z4740 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2151,(R Z5429 u126 126),Z2151,Z2151⟩,⟨Z2820,(R (R Z6947 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z509 u76 76),(R Z4043 u126 126),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1444,Z4885,Z1444,Z1444⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5648 u126 126),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3016,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3016,Z3016⟩⟩,⟨⟨Z923,Z4216,Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4987 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2480 80),(R Z5996 u99 99),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3314 u126 126),(R (R (R Z7634 u24 24) u88 88) u99 99),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u99 99),(R u1 Z18 1)⟩,⟨Z970,(R Z4308 u126 126),Z970,Z970⟩,⟨Z1756,(R (R Z5012 u12 12) u76 76),Z1756,Z1756⟩,⟨Z2522,(R Z6292 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z173,Z3635,(R Z7803 u104 104),Z173⟩,⟨Z1140,Z4552,Z1140,Z1140⟩,⟨Z1960,(R Z5296 u126 126),Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3854,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1369,Z4786,Z1369,Z1369⟩,⟨Z2183,Z5502,Z2183,Z2183⟩,⟨Z2868,Z7082,Z2868,Z2868⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4078 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z5712,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3062 60),(R (R Z7505 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z35,Z3424,(R (R Z7679 u24 24) u88 88),Z35⟩,⟨Z999,(R Z4364 u126 126),Z999,Z999⟩,⟨Z1823,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2555 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,Z4659,Z1187,Z1187⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5333,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2752,(R (R Z6823 u24 24) u88 88),Z2752,Z2752⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨Z1394,Z4820,Z1394,Z1394⟩,⟨Z2221,Z5554,Z2221,Z2221⟩,⟨(R u113 Z2939 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4099 u12 12) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1565 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z5760,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3179 u64 64),(R (R Z7538 u64 64) u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,Z7715,(R u65 Z67 65)⟩,⟨Z1035,Z4434,Z1035,Z1035⟩,⟨Z1839,Z5197,Z1839,Z1839⟩,⟨(R u113 Z2602 113),Z6524,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3737,Z283,Z283⟩,⟨(R u93 Z1292 93),Z4708,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5383,Z2083,Z2083⟩,⟨Z2787,(R Z6857 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z455 u77 77),Z4011,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1413,Z4853,Z1413,Z1413⟩,⟨(R u60 Z2250 60),(R Z5606 u126 126),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7308 u24 24) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4120 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4973 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2456 u64 64),(R Z5848 u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3258,Z7581,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R Z7753 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4498,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z5242,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2661,(R Z6624 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z308,Z3793,Z308,Z308⟩,⟨Z1336,(R (R Z4745 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2158,(R Z5441 u126 126),Z2158,Z2158⟩,⟨(R u103 Z2827 103),Z6952,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z529,(R (R Z4055 u12 12) u76 76),Z529,Z529⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z4899 u126 126),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2299 45),(R Z5661 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,(R (R Z7376 u64 64) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z928,Z4226,Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4992 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z6024,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R (R Z7638 u24 24) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R (R (R Z7663 u24 24) u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z982,Z4316,Z982,Z982⟩,⟨Z1762,(R (R Z5017 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R Z6400 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z3644,(R (R Z7816 u64 64) u104 104),Z180⟩,⟨(R Z1146 u94 94),(R Z4584 u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1972 u104 104),Z5302,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2726 113),(R Z6805 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3863,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1380,Z4792,Z1380,Z1380⟩,⟨Z2187,Z5521,Z2187,Z2187⟩,⟨(R Z2888 u88 88),Z7088,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4082 u12 12) u76 76),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1501 29),(R (R Z4940 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),(R Z5723 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3072 60),(R (R Z7509 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R (R Z7685 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1009,Z4380,Z1009,Z1009⟩,⟨Z1827,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1827,Z1827⟩,⟨Z2574,(R (R Z6472 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z250,Z3691,Z250,Z250⟩,⟨(R Z1195 u88 88),(R Z4668 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2044,Z5342,Z2044,Z2044⟩,⟨Z2764,Z6832,Z2764,Z2764⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3885,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1401,Z4826,Z1401,Z1401⟩,⟨Z2234,Z5567,Z2234,Z2234⟩,⟨(R u60 Z2950 60),(R (R Z7203 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4103 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1569 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z5782,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3183,(R Z7556 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,Z7727,(R u65 Z71 65)⟩,⟨Z1039,Z4443,Z1039,Z1039⟩,⟨Z1864,Z5207,Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R Z6536 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3758,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1307,(R Z4730 u126 126),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z5389,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2794,(R Z6873 u64 64),Z2794,Z2794⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4022,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u60 Z1420 60),Z4861,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),Z5612,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2997 u126 126),Z7321,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z900,Z4202,Z900,Z900⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4978 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5855 u126 126),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,(R Z7599 u99 99),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R (R Z7770 u99 99) u104 104),(R u65 Z125 65)⟩,⟨Z1102,Z4510,Z1102,Z1102⟩,⟨Z1924,Z5261,Z1924,Z1924⟩,⟨Z2670,Z6656,Z2670,Z2670⟩⟩,⟨⟨(R Z324 u39 39),Z3820,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1343,(R (R Z4750 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2164,Z5464,Z2164,Z2164⟩,⟨Z2831,(R (R Z6971 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4062 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2304 45),Z5668,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3044,Z7490,Z3044,Z3044⟩⟩,⟨⟨Z933,Z4234,Z933,Z933⟩,⟨Z1733,(R (R Z4997 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z6080,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u1 Z4 1)⟩,⟨Z954,(R Z4248 u126 126),Z954,Z954⟩,⟨Z1749,(R (R Z5003 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R Z6232 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z154,Z3616,(R (R Z7786 u64 64) u99 99),Z154⟩,⟨(R Z1118 u24 24),Z4528,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,Z5273,Z1943,Z1943⟩,⟨(R Z2678 u124 124),(R Z6712 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z332,Z3826,Z332,Z332⟩,⟨(R Z1354 u94 94),Z4773,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2172,Z5489,Z2172,Z2172⟩,⟨Z2843,(R (R Z6979 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z556,(R (R Z4067 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1475 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z5693,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z7498,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3395,(R (R Z7668 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z988,Z4332,Z988,Z988⟩,⟨Z1789,(R (R Z5024 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6424,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3656,(R Z7847 u64 64),(R Z191 u76 76)⟩,⟨Z1167,Z4607,Z1167,Z1167⟩,⟨(R u103 Z2019 103),Z5318,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2743,Z6812,Z2743,Z2743⟩⟩,⟨⟨Z360,Z3874,Z360,Z360⟩,⟨Z1386,Z4809,Z1386,Z1386⟩,⟨Z2198,Z5531,Z2198,Z2198⟩,⟨(R u49 Z2895 49),(R (R Z7107 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4087 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4946 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z5742,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7521 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z7702 u99 99),(R u1 Z45 1)⟩,⟨Z1019,Z4402,Z1019,Z1019⟩,⟨Z1832,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1832,Z1832⟩,⟨(R u49 Z2586 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3718,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1200,(R Z4686 u126 126),Z1200,Z1200⟩,⟨Z2049,Z5362,Z2049,Z2049⟩,⟨Z2779,Z6841,Z2779,Z2779⟩⟩,⟨⟨Z429,Z3983,Z429,Z429⟩,⟨Z1406,Z4838,Z1406,Z1406⟩,⟨(R Z2240 u99 99),(R Z5579 u126 126),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u60 Z2961 60),(R (R Z7235 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4108 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5807,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3235 u64 64),(R (R (R Z7570 u24 24) u88 88) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3534,(R Z7735 u99 99),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),Z4468,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5223,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u60 Z2639 60),(R (R Z6572 u99 99) u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨Z1321,(R (R Z4737 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2133,(R Z5417 u126 126),Z2133,Z2133⟩,⟨(R u103 Z2816 103),Z6927,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u78 Z503 78),Z4035,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u60 Z1431 60),Z4872,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2279,Z5643,Z2279,Z2279⟩,⟨(R u60 Z3006 60),(R (R Z7338 u24 24) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z920,Z4208,Z920,Z920⟩,⟨(R u80 Z1651 80),(R (R Z4984 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2473,(R (R Z5984 u24 24) u88 88),Z2473,Z2473⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7617 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R (R (R Z7655 u24 24) u88 88) u99 99),(R u1 Z11 1)⟩,⟨Z967,Z4280,Z967,Z967⟩,⟨Z1753,(R (R Z5008 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u113 Z2518 113),(R Z6260 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3620,(R Z7800 u104 104),(R Z165 u12 12)⟩,⟨Z1127,Z4540,Z1127,Z1127⟩,⟨Z1948,(R Z5283 u126 126),Z1948,Z1948⟩,⟨(R u49 Z2693 49),(R Z6770 u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3831,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1359 u94 94),(R Z4782 u126 126),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2178,Z5498,Z2178,Z2178⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7015 u64 64) u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4074 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z5700 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3056 60),(R (R Z7502 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R (R Z7673 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z993,Z4352,Z993,Z993⟩,⟨Z1820,(R (R Z5036 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2552 113),(R Z6448 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),Z4620,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5327,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2749,(R (R (R Z6820 u24 24) u88 88) u99 99),Z2749,Z2749⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3878,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1391,Z4814,Z1391,Z1391⟩,⟨Z2210,(R Z5540 u126 126),Z2210,Z2210⟩,⟨(R u113 Z2928 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4096 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),(R (R Z4951 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5756,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7530 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R Z7708 u104 104),(R u65 Z64 65)⟩,⟨Z1029,Z4420,Z1029,Z1029⟩,⟨Z1836,Z5194,Z1836,Z1836⟩,⟨(R u49 Z2590 49),(R Z6504 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,Z3729,Z277,Z277⟩,⟨(R u93 Z1281 93),Z4696,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2053 u39 39),Z5378,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2784 u126 126),(R Z6850 u99 99),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3999,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z4847 u126 126),Z1410,Z1410⟩,⟨(R u60 Z2245 60),Z5599,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2965,(R (R Z7271 u64 64) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4116 u12 12) u76 76) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5841 u126 126),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3245,(R (R Z7576 u24 24) u88 88),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R Z7743 u104 104),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4486,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1894 u39 39),Z5229,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u60 Z2648 60),(R (R Z6600 u64 64) u99 99),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z302,Z3773,Z302,Z302⟩,⟨Z1329,(R (R Z4741 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2153,Z5430,Z2153,Z2153⟩,⟨(R u103 Z2821 103),Z6948,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z512,(R Z4044 u126 126),Z512,Z512⟩,⟨Z1450,(R Z4887 u126 126),Z1450,Z1450⟩,⟨(R (R Z2294 u76 76) u124 124),Z5654,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3017,Z7351,Z3017,Z3017⟩⟩,⟨⟨Z924,Z4218,Z924,Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4989 u12 12) u76 76) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u104 104),(R Z6000 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3315 u124 124),(R (R (R Z7635 u24 24) u88 88) u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R (R (R Z7660 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z971,Z4310,Z971,Z971⟩,⟨Z1759,(R (R Z5014 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z174,Z3639,(R (R Z7807 u64 64) u104 104),Z174⟩,⟨(R (R Z1142 u88 88) u94 94),Z4556,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1968,Z5298,Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z6795,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,Z3859,Z343,Z343⟩,⟨Z1370,Z4788,Z1370,Z1370⟩,⟨Z2184,(R Z5508 u126 126),Z2184,Z2184⟩,⟨Z2871,(R (R Z7083 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4079 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R (R Z4937 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5716,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u60 Z3066 60),(R (R Z7506 u24 24) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3427,(R (R Z7680 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1003,Z4366,Z1003,Z1003⟩,⟨Z1824,(R (R Z5041 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2556 113),(R (R (R Z6460 u24 24) u88 88) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3679,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,Z4660,Z1190,Z1190⟩,⟨Z2041,Z5335,Z2041,Z2041⟩,⟨Z2754,(R (R Z6825 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u80 Z381 80),Z3882,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1395,Z4822,Z1395,Z1395⟩,⟨Z2222,Z5555,Z2222,Z2222⟩,⟨Z2942,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4100 u12 12) u76 76),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u29 Z1566 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z5769,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3180 u64 64),Z7546,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R Z7717 u64 64),(R u65 Z68 65)⟩,⟨(R Z1036 u88 88),Z4435,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1858,Z5201,Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6528,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3739,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u93 Z1293 93),(R Z4715 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5385,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2789,(R (R Z6862 u64 64) u104 104),Z2789,Z2789⟩⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,⟨Z1414,(R Z4857 u126 126),Z1414,Z1414⟩,⟨Z2253,Z5607,Z2253,Z2253⟩,⟨(R (R Z2994 u124 124) u126 126),Z7310,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4194,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4974 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z5849,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3259,Z7582,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z7758 u64 64),(R u65 Z115 65)⟩,⟨Z1091,Z4499,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5246,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2664,(R (R Z6628 u64 64) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z314,Z3794,Z314,Z314⟩,⟨Z1337,(R (R Z4746 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2159,Z5449,Z2159,Z2159⟩,⟨Z2828,Z6953,Z2828,Z2828⟩⟩,⟨⟨Z530,(R (R Z4056 u12 12) u76 76),Z530,Z530⟩,⟨(R (R Z1464 u76 76) u124 124),Z4900,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2301 45),Z5662,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3041,(R Z7387 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z930,Z4227,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4993 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6028 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R (R Z7639 u24 24) u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z983,Z4320,Z983,Z983⟩,⟨Z1763,(R (R (R Z5019 u12 12) u76 76) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2527 49),(R (R Z6404 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z183,Z3645,(R (R Z7817 u64 64) u104 104),Z183⟩,⟨(R (R Z1147 u88 88) u94 94),Z4588,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z1973 u104 104),Z5303,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2731,(R (R Z6806 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z347,Z3864,Z347,Z347⟩,⟨Z1382,Z4794,Z1382,Z1382⟩,⟨Z2188,Z5523,Z2188,Z2188⟩,⟨(R (R Z2889 u88 88) u104 104),Z7092,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4083 u12 12) u76 76),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1502 29),(R (R Z4941 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z5732,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7510 u24 24) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z40 1)⟩,⟨(R Z1014 u24 24),Z4386,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1828,(R (R Z5046 u12 12) u76 76),Z1828,Z1828⟩,⟨Z2575,(R (R Z6473 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z251,Z3707,Z251,Z251⟩,⟨(R Z1196 u88 88),Z4672,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2045,Z5343,Z2045,Z2045⟩,⟨Z2770,Z6833,Z2770,Z2770⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨Z1402,Z4827,Z1402,Z1402⟩,⟨(R Z2236 u99 99),(R Z5570 u126 126),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2952,Z7213,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4104 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1580 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z5797,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,Z7564,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3527,(R Z7731 u64 64),Z87⟩,⟨(R Z1040 u88 88),Z4444,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5211,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2616 113),(R Z6540 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3759,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1309,(R Z4732 u126 126),Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z5398,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2796,(R Z6883 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z491 78),Z4023,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1422 60),Z4863,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2264 u12 12),Z5620,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7323 u99 99),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z904,Z4203,Z904,Z904⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4979 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5858 u126 126),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3298,(R Z7605 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R (R Z7773 u99 99) u104 104),(R u65 Z126 65)⟩,⟨Z1113,Z4512,Z1113,Z1113⟩,⟨Z1930,Z5262,Z1930,Z1930⟩,⟨Z2673,Z6668,Z2673,Z2673⟩⟩,⟨⟨(R Z325 u39 39),Z3821,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1347,Z4768,Z1347,Z1347⟩,⟨Z2165,Z5468,Z2165,Z2165⟩,⟨(R u103 Z2832 103),(R (R (R Z6973 u24 24) u88 88) u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z550,(R (R Z4063 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1470 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z5671,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,Z7491,Z3045,Z3045⟩⟩,⟨⟨Z934,Z4236,Z934,Z934⟩,⟨Z1734,(R (R Z4998 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2510 113),(R Z6100 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3329,(R (R (R Z7643 u24 24) u88 88) u99 99),Z3329,Z3329⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R (R (R (R Z7652 u24 24) u88 88) u99 99) u104 104),(R u1 Z5 1)⟩,⟨Z959,Z4252,Z959,Z959⟩,⟨Z1750,(R (R Z5005 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6244,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z160,Z3617,(R (R Z7795 u64 64) u99 99),Z160⟩,⟨(R Z1119 u24 24),Z4531,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1945,(R Z5275 u126 126),Z1945,Z1945⟩,⟨(R Z2679 u124 124),(R (R Z6719 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z3827,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1355 u94 94),Z4775,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2175,(R Z5492 u126 126),Z2175,Z2175⟩,⟨Z2846,(R (R Z6980 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z557,(R (R Z4068 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1476 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),Z5694,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z7499,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3397,(R (R Z7670 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z989,Z4336,Z989,Z989⟩,⟨(R Z1791 u39 39),(R (R Z5025 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),Z6432,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3661,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1169 u24 24),Z4608,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2023 103),Z5320,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2745,(R Z6817 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z366,Z3875,Z366,Z366⟩,⟨Z1388,(R Z4811 u126 126),Z1388,Z1388⟩,⟨Z2199,Z5533,Z2199,Z2199⟩,⟨Z2916,(R (R Z7108 u24 24) u88 88),Z2916,Z2916⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4088 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,(R (R Z4947 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2357 109),Z5743,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7522 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z61,Z3489,(R (R Z7704 u64 64) u99 99),Z61⟩,⟨Z1023,Z4404,Z1023,Z1023⟩,⟨Z1833,(R (R Z5053 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3719,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1254,(R Z4688 u126 126),Z1254,Z1254⟩,⟨Z2050,Z5368,Z2050,Z2050⟩,⟨(R Z2781 u126 126),Z6842,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3984,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z4839,Z1407,Z1407⟩,⟨(R Z2241 u99 99),Z5580,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z2962 60),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4113 u12 12) u76 76) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),(R Z5809 u126 126),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,(R (R Z7571 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R (R Z7740 u64 64) u99 99),(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),Z4476,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1870 u104 104),Z5225,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u60 Z2645 60),(R Z6576 u99 99),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u78 Z293 78),Z3764,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1322,(R (R Z4738 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2136,Z5421,Z2136,Z2136⟩,⟨Z2817,(R Z6931 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u78 Z504 78),Z4036,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1440,(R Z4874 u126 126),Z1440,Z1440⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5645 u126 126),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3009 60),(R (R Z7340 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z921,Z4211,Z921,Z921⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z4985 u12 12) u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u80 Z2474 80),Z5988,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7622 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R (R (R Z7657 u24 24) u88 88) u99 99),(R u1 Z12 1)⟩,⟨Z968,Z4294,Z968,Z968⟩,⟨Z1754,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z6268,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3632,(R Z7801 u104 104),(R Z166 u12 12)⟩,⟨Z1128,(R Z4546 u126 126),Z1128,Z1128⟩,⟨Z1950,Z5284,Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R Z6778 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z340,Z3832,Z340,Z340⟩,⟨Z1360,Z4783,Z1360,Z1360⟩,⟨Z2180,Z5499,Z2180,Z2180⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7021 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4075 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z5701,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3060 60),(R (R (R Z7503 u24 24) u88 88) u99 99),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z32 65)⟩,⟨Z997,Z4356,Z997,Z997⟩,⟨Z1821,(R (R Z5037 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R (R Z6449 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1173 u24 24),Z4652,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5329,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2750,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3879,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1392,Z4815,Z1392,Z1392⟩,⟨Z2212,Z5541,Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4097 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1557 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5757,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7532 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R Z7709 u104 104),(R u65 Z65 65)⟩,⟨Z1030,Z4423,Z1030,Z1030⟩,⟨Z1837,Z5195,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6505,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3733,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1286 93),(R Z4702 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2055 u39 39),(R Z5380 u126 126),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2785 u126 126),(R (R Z6855 u64 64) u99 99),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z4848,Z1411,Z1411⟩,⟨Z2247,Z5601,Z2247,Z2247⟩,⟨Z2982,(R Z7286 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4118 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z5843,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3254,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R (R Z7747 u64 64) u104 104),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4492,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5230,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2651,(R Z6604 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z303,Z3774,Z303,Z303⟩,⟨Z1330,(R (R Z4742 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2156,Z5432,Z2156,Z2156⟩,⟨Z2822,Z6949,Z2822,Z2822⟩⟩,⟨⟨Z524,Z4048,Z524,Z524⟩,⟨(R Z1460 u76 76),Z4888,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2297 45),Z5656,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,(R (R Z7369 u64 64) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z926,Z4219,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4990 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z6004,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7636 u24 24) u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R (R (R Z7661 u24 24) u88 88) u104 104),(R u65 Z20 65)⟩,⟨Z979,Z4312,Z979,Z979⟩,⟨Z1760,(R (R Z5015 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R Z6368 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z177,Z3641,(R Z7809 u104 104),Z177⟩,⟨(R (R Z1143 u88 88) u94 94),Z4568,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1969,Z5299,Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z6799,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3860,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1374,Z4789,Z1374,Z1374⟩,⟨Z2185,Z5510,Z2185,Z2185⟩,⟨Z2877,Z7084,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4080 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z4938 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z5720,Z2329,Z2329⟩,⟨(R u60 Z3067 60),(R (R Z7507 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3428,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z1004,Z4368,Z1004,Z1004⟩,⟨Z1825,(R (R Z5042 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2557 113),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3689,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1191,(R Z4666 u126 126),Z1191,Z1191⟩,⟨Z2042,(R Z5338 u126 126),Z2042,Z2042⟩,⟨Z2756,(R (R Z6826 u24 24) u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u80 Z384 80),Z3883,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1396,(R Z4824 u126 126),Z1396,Z1396⟩,⟨Z2225,(R Z5557 u126 126),Z2225,Z2225⟩,⟨Z2946,(R (R Z7151 u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4101 u12 12) u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1567 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z5774,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3181 u64 64),Z7550,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R Z7722 u64 64),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),Z4436,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1859,Z5203,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R Z6529 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z3741,Z285,Z285⟩,⟨(R u93 Z1299 93),(R Z4716 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2090 45),Z5386,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2791,Z6863,Z2791,Z2791⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4015,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u60 Z1417 60),Z4858,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2254 60),Z5608,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7311 u99 99),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z883,Z4196,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4975 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5852 u126 126),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3260,Z7585,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R Z7762 u64 64),(R u65 Z116 65)⟩,⟨Z1095,(R Z4506 u126 126),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5253,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2666,Z6648,Z2666,Z2666⟩⟩,⟨⟨(R Z322 u39 39),Z3799,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1341,(R (R Z4747 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2161,Z5458,Z2161,Z2161⟩,⟨(R u103 Z2829 103),Z6957,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z531,(R (R Z4058 u12 12) u76 76),Z531,Z531⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z4903 u126 126),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2302 45),Z5666,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,(R Z7391 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z931,Z4231,Z931,Z931⟩,⟨Z1712,(R (R Z4995 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z6052,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R (R Z7640 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R (R (R Z7665 u24 24) u88 88) u104 104),(R u65 Z24 65)⟩,⟨Z984,Z4322,Z984,Z984⟩,⟨(R Z1786 u39 39),(R (R Z5020 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),Z6408,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z186,Z3647,(R Z7831 u64 64),Z186⟩,⟨Z1148,Z4596,Z1148,Z1148⟩,⟨(R Z1974 u104 104),(R Z5305 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2734,Z6807,Z2734,Z2734⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨Z1383,(R Z4797 u126 126),Z1383,Z1383⟩,⟨Z2189,Z5525,Z2189,Z2189⟩,⟨(R (R Z2890 u88 88) u104 104),Z7093,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R Z4084 u12 12) u76 76),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u29 Z1504 29),(R (R Z4942 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z5736 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z42 1)⟩,⟨(R Z1015 u24 24),Z4388,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1829,(R (R Z5047 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u49 Z2576 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z260,Z3708,Z260,Z260⟩,⟨(R Z1197 u88 88),Z4675,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2046,Z5347,Z2046,Z2046⟩,⟨Z2772,(R Z6838 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3974 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,Z4831,Z1403,Z1403⟩,⟨(R Z2237 u99 99),Z5572,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2953,(R (R Z7215 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4105 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u93 Z1581 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z5798,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3232 u64 64),(R Z7566 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R Z7732 u64 64),Z88⟩,⟨(R Z1041 u88 88),Z4447,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5212,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2626 u99 99),Z6544,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z289,Z3760,Z289,Z289⟩,⟨Z1311,(R (R Z4734 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z5402,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2808 u39 39),(R (R Z6889 u24 24) u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u78 Z492 78),Z4024,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1424,Z4864,Z1424,Z1424⟩,⟨Z2269,Z5621,Z2269,Z2269⟩,⟨Z2999,(R (R Z7332 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z906,Z4204,Z906,Z906⟩,⟨(R u80 Z1638 80),(R (R Z4980 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2467,(R Z5864 u126 126),Z2467,Z2467⟩,⟨Z3299,(R Z7606 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R (R Z7775 u64 64) u99 99) u104 104),(R u65 Z128 65)⟩,⟨Z1114,Z4516,Z1114,Z1114⟩,⟨Z1936,(R Z5266 u126 126),Z1936,Z1936⟩,⟨(R Z2675 u124 124),(R Z6672 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z326 u39 39),Z3823,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1348,Z4770,Z1348,Z1348⟩,⟨Z2166,(R Z5471 u126 126),Z2166,Z2166⟩,⟨(R u103 Z2833 103),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z551,(R (R Z4064 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1471 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2312 45),Z5675,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),(R Z7492 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z936,Z4239,Z936,Z936⟩,⟨Z1735,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3331,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,(R (R (R Z7653 u24 24) u88 88) u99 99),(R u1 Z7 1)⟩,⟨Z960,Z4256,Z960,Z960⟩,⟨Z1751,(R (R Z5006 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3618,(R (R Z7796 u64 64) u99 99),(R Z163 u12 12)⟩,⟨Z1120,Z4534,Z1120,Z1120⟩,⟨Z1946,Z5278,Z1946,Z1946⟩,⟨(R Z2680 u124 124),(R (R Z6736 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z334,Z3829,Z334,Z334⟩,⟨(R Z1356 u94 94),Z4777,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2176,Z5494,Z2176,Z2176⟩,⟨Z2852,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z558,(R (R Z4070 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1477 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5697,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3054 60),(R Z7500 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,(R (R Z7671 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z991,Z4347,Z991,Z991⟩,⟨Z1818,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6436,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3665,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1170 u24 24),(R Z4616 u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5322,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2746,(R (R Z6818 u24 24) u88 88),Z2746,Z2746⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3876,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1389,Z4812,Z1389,Z1389⟩,⟨Z2205,Z5535,Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R (R (R Z7109 u24 24) u88 88) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4094 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z4948 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5745 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7524,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z7705 u104 104),(R u65 Z62 65)⟩,⟨Z1024,(R Z4414 u126 126),Z1024,Z1024⟩,⟨Z1834,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3722,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u29 Z1255 29),Z4691,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2051 u39 39),Z5372,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2782 u126 126),(R (R Z6848 u99 99) u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3992,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z4840,Z1408,Z1408⟩,⟨Z2242,Z5587,Z2242,Z2242⟩,⟨Z2963,(R Z7240 u104 104),Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),(R Z5812 u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3242,(R (R Z7572 u24 24) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,(R Z7741 u104 104),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),Z4478,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,Z5226,Z1871,Z1871⟩,⟨(R u60 Z2646 60),(R Z6580 u99 99),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z296,Z3767,Z296,Z296⟩,⟨Z1327,(R (R Z4739 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2150,Z5426,Z2150,Z2150⟩,⟨(R u103 Z2819 103),Z6946,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z505,(R Z4042 u126 126),Z505,Z505⟩,⟨Z1441,Z4875,Z1441,Z1441⟩,⟨(R (R Z2292 u76 76) u124 124),Z5646,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3012,(R (R Z7341 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z922,Z4212,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4986 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2477 80),Z5992,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7633 u24 24) u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R (R (R Z7658 u24 24) u88 88) u99 99),(R u1 Z16 1)⟩,⟨Z969,Z4296,Z969,Z969⟩,⟨Z1755,(R (R Z5011 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6288,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3633,(R (R Z7802 u64 64) u104 104),(R Z167 u12 12)⟩,⟨Z1131,(R Z4548 u126 126),Z1131,Z1131⟩,⟨Z1957,Z5292,Z1957,Z1957⟩,⟨(R u113 Z2708 113),Z6793,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3835,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1368,Z4784,Z1368,Z1368⟩,⟨Z2182,(R Z5501 u126 126),Z2182,Z2182⟩,⟨Z2867,(R (R Z7056 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4077 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z5708,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3061 60),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R (R Z7678 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z998,(R Z4362 u126 126),Z998,Z998⟩,⟨Z1822,(R (R Z5038 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R (R Z6452 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,Z4656,Z1186,Z1186⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5331,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2751,(R (R Z6822 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3880,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1393,Z4817,Z1393,Z1393⟩,⟨Z2218,Z5542,Z2218,Z2218⟩,⟨(R u113 Z2934 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4098 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R Z5759 u126 126),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7533 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R (R Z7711 u64 64) u104 104),(R u65 Z66 65)⟩,⟨Z1031,Z4432,Z1031,Z1031⟩,⟨Z1838,Z5196,Z1838,Z1838⟩,⟨Z2600,Z6508,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z282 78),Z3735,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1287 93),(R Z4704 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2056,Z5381,Z2056,Z2056⟩,⟨(R Z2786 u126 126),(R Z6856 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4007,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z4850,Z1412,Z1412⟩,⟨(R u60 Z2248 60),Z5603,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2992,Z7307,Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4119 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z4972 u12 12) u76 76),Z1606,Z1606⟩,⟨Z2435,(R Z5845 u126 126),Z2435,Z2435⟩,⟨Z3255,(R Z7580 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7748,(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z4494,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z5240,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,(R Z6608 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z305,Z3787,Z305,Z305⟩,⟨Z1335,(R (R Z4744 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2157,Z5438,Z2157,Z2157⟩,⟨(R u103 Z2823 103),(R Z6950 u99 99),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z525,(R (R Z4054 u12 12) u76 76),Z525,Z525⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4896 u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2298 45),Z5658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3037,(R Z7370 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z927,Z4220,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2498 49),Z6008,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3317,(R (R Z7637 u24 24) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R (R (R Z7662 u24 24) u88 88) u104 104),(R u65 Z21 65)⟩,⟨Z980,Z4314,Z980,Z980⟩,⟨Z1761,(R (R Z5016 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6396,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z179,Z3642,(R (R Z7811 u64 64) u104 104),Z179⟩,⟨(R (R Z1145 u88 88) u94 94),Z4576,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1971 u104 104),(R Z5301 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2720 113),Z6800,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3861,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1376,Z4790,Z1376,Z1376⟩,⟨Z2186,Z5516,Z2186,Z2186⟩,⟨(R Z2887 u104 104),(R Z7086 u99 99),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4081 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R Z4939 u12 12) u76 76),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u45 Z2330 45),Z5721,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3068 60),(R (R Z7508 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z1005,Z4378,Z1005,Z1005⟩,⟨Z1826,(R (R Z5043 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z1193,(R Z4667 u126 126),Z1193,Z1193⟩,⟨Z2043,Z5339,Z2043,Z2043⟩,⟨Z2763,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u80 Z390 80),Z3884,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1400,Z4825,Z1400,Z1400⟩,⟨Z2231,Z5558,Z2231,Z2231⟩,⟨(R u60 Z2949 60),(R Z7157 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4102 u12 12) u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1568 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z5775,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3182 u64 64),Z7555,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z7724,(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),Z4442,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1860,(R Z5206 u126 126),Z1860,Z1860⟩,⟨(R u113 Z2612 113),(R Z6532 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,⟨Z1304,Z4720,Z1304,Z1304⟩,⟨(R u109 Z2110 109),(R Z5388 u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2792,(R Z6868 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4016,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1418,Z4859,Z1418,Z1418⟩,⟨(R u60 Z2256 60),Z5610,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z2996 u124 124),(R (R Z7320 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z894,Z4200,Z894,Z894⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z4977 u12 12) u76 76) u126 126),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5853,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3261,(R Z7587 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R (R Z7769 u99 99) u104 104),(R u65 Z117 65)⟩,⟨Z1101,(R Z4508 u126 126),Z1101,Z1101⟩,⟨(R u109 Z1917 109),Z5259,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2667,(R Z6652 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z323 u39 39),Z3811,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1342,(R (R (R Z4749 u12 12) u76 76) u126 126),Z1342,Z1342⟩,⟨Z2162,Z5459,Z2162,Z2162⟩,⟨(R u103 Z2830 103),(R (R Z6959 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4061 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z4921 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z5667,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,(R (R Z7489 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z932,Z4232,Z932,Z932⟩,⟨Z1723,(R (R Z4996 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,(R (R Z7641 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z985,Z4324,Z985,Z985⟩,⟨(R Z1787 u39 39),(R (R Z5022 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),Z6412,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3649,(R Z7832 u64 64),(R Z188 u76 76)⟩,⟨Z1160,Z4602,Z1160,Z1160⟩,⟨Z1975,Z5306,Z1975,Z1975⟩,⟨Z2736,(R Z6809 u99 99),Z2736,Z2736⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨Z1384,Z4799,Z1384,Z1384⟩,⟨Z2193,Z5526,Z2193,Z2193⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7095 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z724,(R (R Z4085 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1505 29),(R (R Z4943 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z5739,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7515,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,Z7690,(R u1 Z43 1)⟩,⟨Z1017,Z4396,Z1017,Z1017⟩,⟨Z1830,(R (R (R Z5049 u12 12) u76 76) u126 126),Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z3710,Z263,Z263⟩,⟨(R Z1198 u88 88),Z4679,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2047,Z5358,Z2047,Z2047⟩,⟨Z2773,(R Z6839 u99 99),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3975 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,(R Z4836 u126 126),Z1404,Z1404⟩,⟨Z2238,(R Z5575 u126 126),Z2238,Z2238⟩,⟨(R u60 Z2958 60),(R (R Z7227 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4106 u12 12) u76 76),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u93 Z1582 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5800 u126 126),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3233 u64 64),(R (R Z7567 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R (R Z7733 u99 99) u104 104),(R u1 Z89 1)⟩,⟨Z1042,Z4448,Z1042,Z1042⟩,⟨(R (R Z1867 u99 99) u104 104),Z5215,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z290 78),Z3761,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1316,(R (R Z4735 u12 12) u76 76),Z1316,Z1316⟩,⟨(R u109 Z2122 109),(R Z5410 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u39 39),Z6918,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z495,Z4027,Z495,Z495⟩,⟨(R u60 Z1426 60),Z4867,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2270,Z5633,Z2270,Z2270⟩,⟨(R u60 Z3003 60),(R (R (R Z7334 u24 24) u88 88) u99 99),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z907,Z4206,Z907,Z907⟩,⟨Z1639,(R (R Z4981 u12 12) u76 76),Z1639,Z1639⟩,⟨(R u80 Z2468 80),(R Z5868 u126 126),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3300,(R Z7609 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3614,(R Z7776 u99 99),(R Z139 u99 99)⟩,⟨(R Z1116 u24 24),Z4518,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,Z5268,Z1937,Z1937⟩,⟨(R Z2676 u124 124),Z6704,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z329,Z3824,Z329,Z329⟩,⟨Z1349,Z4771,Z1349,Z1349⟩,⟨Z2170,Z5472,Z2170,Z2170⟩,⟨Z2835,(R (R Z6975 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨Z554,(R (R Z4065 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1473 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5676,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z7494,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z941,Z4240,Z941,Z941⟩,⟨Z1736,(R (R Z5001 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2512 113),(R (R Z6185 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,(R (R Z7645 u24 24) u88 88),Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40673 ok40673)
