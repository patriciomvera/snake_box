import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38709 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408183) (lf 8781713103371979554824) (lf 286725)) (node (lf 1368227) (lf 138549404860470) (lf 8560181070686570725444) (lf 1368227)) (node (lf 46734412128261) (lf 1144008871808253996) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1130537656418992142) (lf 1925349) (lf 1925349))) (node (node (lf 1140924421) (lf 3539291) (lf 738668412804562958) (lf 1140924421)) (node (lf 97318390292645) (lf 1135024766928781398) (lf 97318390292645) (lf 97318390292645)) (node (lf 630859) (lf 864790089602433076) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 16510050422) (lf 16040960235) (lf 16040960235))) (node (node (lf 783705509597364358) (lf 954842291477438480) (lf 747680010105831446) (lf 783705509597364358)) (node (lf 105564995961004) (lf 138548129792016) (lf 105564995961004) (lf 105564995961004)) (node (lf 64327403610181) (lf 9298113881832055013440) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 1130534361507938372) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230218758660702340) (lf 1144003926154002462) (lf 129757942218856) (lf 7822230218758660702340)) (node (lf 2056383) (lf 774706002426953758) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1130512367248523272) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 639585919782993928) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3506497) (lf 675616915825278988) (lf 1335435)) (node (lf 1368103) (lf 1144019869408149568) (lf 1062958370959065158) (lf 1368103)) (node (lf 6912925767) (lf 9371900847131911159852) (lf 6912925767) (lf 6912925767)) (node (lf 7047258181) (lf 137998642118676) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609030) (lf 3228009) (lf 7674521155976508391444) (lf 900803498022609030)) (node (lf 1433647) (lf 17046683715) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 9371900851529957670964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598572) (lf 90170356400164) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10035389090457605734408) (lf 878300893584719896) (lf 130852890460196) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 7822194189957278826520) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 117661166649416) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783959) (lf 1130537660177088582) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532423) (lf 963877534184423468) (lf 9002758795676143108132) (lf 118208171532423)) (node (lf 8389107757) (lf 86866519310366) (lf 8389107757) (lf 8389107757)) (node (lf 794717) (lf 137997837139976) (lf 794717) (lf 794717)) (node (lf 3326217) (lf 114358336749576) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 747674512547692556) (lf 10000343173)) (node (lf 7046750217) (lf 117658683621452) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 11677384750) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 891797948437413910) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167489029) (lf 3277175) (lf 747678907909849108) (lf 5167489029)) (node (lf 97318524510375) (lf 6420241635954756255760) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448841) (lf 963880277192015926) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663150) (lf 1098969578946330662) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 936845489248239752) (lf 10939990040) (lf 11811881008) (lf 936845489248239752)) (node (lf 134702322458773) (lf 1008889885857595416) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 9371909876321398472788) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 134150821412952) (lf 2056435) (lf 2056435))) (node (node (lf 84122774184073) (lf 11677491246) (lf 792724802472640550) (lf 84122774184073)) (node (lf 8523341879) (lf 963857187447865374) (lf 8523341879) (lf 8523341879)) (node (lf 778327) (lf 85221547114508) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 747672310840082440) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 675618015336906766) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 1008922875703066708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 8265096203806836424750) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 16845766704) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3473791) (lf 1071938082557329428) (lf 25840603766799)) (node (lf 1450033) (lf 9371756716550672252944) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 16912449590) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 1130534360165761072) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1677893637) (lf 900806791725080606) (lf 127556637229126) (lf 1677893637)) (node (lf 499755) (lf 1134990677303197720) (lf 499755) (lf 499755)) (node (lf 53332287234073) (lf 1130480481410842632) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457138711704186097745982) (lf 1130537662727225452) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1288081172555022350) (lf 13087703092) (lf 882802292578353200) (lf 1288081172555022350)) (node (lf 1441222253865320496) (lf 7084333445201925619756) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 12987084341976450695256) (lf 747682759824424974) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3391789) (lf 8560172030501967134728) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 78074720927756) (lf 548883)) (node (lf 3557138469) (lf 105558217089088) (lf 891820486949388356) (lf 3557138469)) (node (lf 97926681115941660810297348) (lf 105564659515436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 698140415546802196) (lf 1925351) (lf 1925351))) (node (node (lf 4899151881) (lf 3440993) (lf 747675612059320334) (lf 4899151881)) (node (lf 97318390243469) (lf 1144031966183538774) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 105565196386356) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943787) (lf 2056320) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 9664225296) (lf 9076590800270807924758) (lf 1187857)) (node (lf 1466419) (lf 6420178589958019465240) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 9298122889031309770816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975260727) (lf 1130538759554515012) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650343447) (lf 878297596391964716) (lf 130857722298476) (lf 30238650343447)) (node (lf 1400987) (lf 7822203200455068467230) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 1044920334828765192) (lf 2056415) (lf 2056415)) (node (lf 3318163) (lf 6493920521460625080328) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 96766418878476) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 109964249628744) (lf 9076870049835984470086) (lf 30239724199943)) (node (lf 127008023044231) (lf 123156845821996) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 1130537656821645332) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3244397) (lf 114359142055956) (lf 5033271307)) (node (lf 34637904994343) (lf 1144052856904466556) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436399631) (lf 123157382692916) (lf 5436399631) (lf 5436399631)) (node (lf 138554371768492) (lf 1130511269750145062) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 97316511015049) (lf 864780748853870616) (lf 96768163708966) (lf 97316511015049)) (node (lf 11363716796102272647188) (lf 7084333434206809341976) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65426915254343) (lf 139651399532616) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365782) (lf 108860242092102) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963853893275631750) (lf 13087637548) (lf 8560081973902582349860) (lf 963853893275631750)) (node (lf 16980123837) (lf 1144001175226859550) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 666609718919331852) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 130851011411976) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 792710508821479436) (lf 11074117765)) (node (lf 7046832137) (lf 1335372) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 7896071250339426730030) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1130531059885998102) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3219847) (lf 792714904183635988) (lf 95117487743109)) (node (lf 131403519221927) (lf 9371720687753653223440) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 117653516156982) (lf 5436416017) (lf 5436416017)) (node (lf 7852679251) (lf 882802294390292528) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570224147) (lf 1134990677303123992) (lf 135251742343216) (lf 5570224147)) (node (lf 11437260579116744491030) (lf 7822284261949826400280) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108003719927611542) (lf 139652204838996) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658288700) (lf 16845373528) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84122707067016) (lf 107214463746100) (lf 936839990548758566) (lf 84122707067016)) (node (lf 12953575599) (lf 9371900839435329765406) (lf 12953575599) (lf 12953575599)) (node (lf 778271) (lf 1062934733606715404) (lf 778271) (lf 778271)) (node (lf 3522845) (lf 747672313524437000) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 96766553096206) (lf 10134560903)) (node (lf 59926403964965) (lf 14228676692) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 9298122879135705120814) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 13288824902) (lf 16577781959) (lf 16577781959))) (node (node (lf 2080497671) (lf 10939293750) (lf 91269531746326) (lf 2080497671)) (node (lf 4362477615) (lf 864770298393133072) (lf 4362477615) (lf 4362477615)) (node (lf 102158438002440724053245970) (lf 7896107289032050409536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 96767426166832) (lf 16980549875) (lf 16980549875))) (node (node (lf 3556941829) (lf 963857187447529502) (lf 13288603718) (lf 3556941829)) (node (lf 1007679) (lf 9298113859841822457880) (lf 1007679) (lf 1007679)) (node (lf 778333) (lf 1130484879457419272) (lf 778333) (lf 778333)) (node (lf 1148555360443547838) (lf 134150821511284) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 105014031999119) (lf 105564055535670) (lf 891809491833110576) (lf 105014031999119)) (node (lf 106115624304816) (lf 810742494550982700) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095056) (lf 882790748645785614) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440943) (lf 891787498916200456) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 5534689831825006821388) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 963875879145463872) (lf 1062957271447437380) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 109962706092076) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 747682760227078164) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3162467) (lf 891790797451083790) (lf 110511187370119)) (node (lf 130304812884133) (lf 15033983072) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 109963242962996) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429645) (lf 891802896575283236) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44531361898505) (lf 1144003925214478352) (lf 8707908120375079010326) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 711652309108768792) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 9371954901322555981888) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 1130517868967493702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 864785697394393132) (lf 135255903092846) (lf 47832447049751)) (node (lf 4362575925) (lf 9371729702649489375262) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 1071941932593037320) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 6493929528659879837704) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 9395961868) (lf 2483101701)) (node (lf 1035923583015338118) (lf 13422362691) (lf 8781713142954398154832) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 9372080991117006307372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 10067337238) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 134150351650836) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 7379382255796850196496) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449665551) (lf 139650057355316) (lf 7449665551) (lf 7449665551)) (node (lf 8523735143) (lf 91269867700262) (lf 8523735143) (lf 8523735143))) (node (node (lf 114908697043081) (lf 83567984533528) (lf 127554489745446) (lf 114908697043081)) (node (lf 12148170901) (lf 9297942723055982067736) (lf 12148170901) (lf 12148170901)) (node (lf 47834326425623) (lf 1144030862041055308) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007273) (lf 1130531063778312272) (lf 2007273) (lf 2007273))) (node (node (lf 13745439023113) (lf 810743601377476654) (lf 1044925280483475492) (lf 13745439023113)) (node (lf 1135012671898681516) (lf 105563719991326) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980386013) (lf 1130494775330652172) (lf 16980386013) (lf 16980386013)) (node (lf 3358995) (lf 6125057697579801018376) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 8781587004781436207116) (lf 13221798021)) (node (lf 3154485291) (lf 138546787221571) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 900815588086579246) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 1098963531296833558) (lf 7986864231) (lf 7986864231))) (node (node (lf 94567664820362) (lf 3441021) (lf 7305793440084505690132) (lf 94567664820362)) (node (lf 105015105872015) (lf 95667175669776) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750363153) (lf 14227767350) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 936845489918836784) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 774708756708950046) (lf 13154058308) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 9298023787849274884120) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106603593) (lf 139652339056726) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548161054703804) (lf 1130534363923857512) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 156134677839884) (lf 107214463926324) (lf 8707908129171172032550) (lf 156134677839884)) (node (lf 17114325167) (lf 123155906297886) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 1130537656284774412) (lf 15101321375) (lf 15101321375)) (node (lf 3473695) (lf 792708307113869320) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 129751902421006) (lf 11208351879)) (node (lf 59926672416781) (lf 1144030864524427348) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 139649654702126) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 16846028880) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 711647910458277904) (lf 129752439291926) (lf 96216999387275)) (node (lf 3288702993) (lf 109960827043856) (lf 3288702993) (lf 3288702993)) (node (lf 16309215443) (lf 963875879145537600) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 1130517868833275972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235091) (lf 1008893184392323102) (lf 134154378182736) (lf 117108257235091)) (node (lf 1564861) (lf 9298122867041077215256) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 738675560167014408) (lf 778315) (lf 778315)) (node (lf 70927023841345) (lf 5239505895649074839560) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581552459918) (lf 116559171977270) (lf 96765613899824) (lf 999903581552459918)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 15101313232) (lf 936833944174329870) (lf 15101313232) (lf 15101313232)) (node (lf 3277107) (lf 936823495189987336) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 7674512144379207122956) (lf 1204359)) (node (lf 810742502000967812) (lf 12885450816) (lf 9076843027138708570180) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 11543347244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 891797948303196180) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 3309923) (lf 1062927585975828494) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 16912769148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 12080218164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 1062939682415673380) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44533509398537) (lf 774708756306296856) (lf 114360215797796) (lf 44533509398537)) (node (lf 1482805) (lf 9371657641756916432920) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 13422395464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213249465437307715638) (lf 1130531063107223622) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 87421443301511) (lf 954857689941966892) (lf 16509829238) (lf 87421443301511)) (node (lf 4094074925) (lf 98966650126366) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1107970729612066824) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 91268592222216) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 135249326424076) (lf 2483200005)) (node (lf 2617548809) (lf 1144024264971190339) (lf 1108013059601662040) (lf 2617548809)) (node (lf 48933166964805) (lf 864786790262161454) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 792718756635082774) (lf 16443613413) (lf 16443613413))) (node (node (lf 42332338626565) (lf 3309941) (lf 6493992585651732906004) (lf 42332338626565)) (node (lf 91277957943850287122169894) (lf 83572547584016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879407054862) (lf 963875879145439286) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140203773452463) (lf 1062940781927301158) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 936828446616682632) (lf 963859940656201752) (lf 11141120038) (lf 936828446616682632)) (node (lf 16443220149) (lf 98966247473176) (lf 16443220149) (lf 16443220149)) (node (lf 103366625961301253300994070) (lf 15033172044) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1007731) (lf 138004279394392) (lf 1007731) (lf 1007731))) (node (node (lf 1261021641035644936) (lf 954858789453594670) (lf 1071946879858491428) (lf 1261021641035644936)) (node (lf 4362592287) (lf 7896107270340352737310) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 1130511268005314572) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 8707601867903835865096) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 1071933685718958092) (lf 2617319431)) (node (lf 11611234443) (lf 139651063988300) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 963865983540887598) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 11141341222) (lf 6912794663) (lf 6912794663))) (node (node (lf 25839664226315) (lf 3359103) (lf 891794095985967124) (lf 25839664226315)) (node (lf 8781442908838841073806) (lf 7084360451406527102992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027391120) (lf 1135024762163740726) (lf 14027391120) (lf 14027391120)) (node (lf 68727329415253) (lf 1130531061630828592) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220629) (lf 89620801306654) (lf 134153572876356) (lf 1220629)) (node (lf 1581209) (lf 109961363914776) (lf 1581209) (lf 1581209)) (node (lf 48934106505241) (lf 139654889193596) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089087) (lf 127551939764328) (lf 2089087) (lf 2089087))) (node (node (lf 1279072875734794252) (lf 1008905283517022260) (lf 1098969577134391334) (lf 1279072875734794252)) (node (lf 1441187619047702576) (lf 139648580960286) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 1130485979371716622) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 792708309798223880) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 9530507278) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 14362001475) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560226109437932765320) (lf 954862082686631988) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 16846225512) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911371) (lf 89619861782544) (lf 10067378198) (lf 96217938911371)) (node (lf 106114751783085) (lf 116557896908816) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972369429) (lf 1144019866924712000) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443547861) (lf 1130531062973005892) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283269) (lf 10603749406) (lf 15972810840) (lf 117110136283269)) (node (lf 2056381) (lf 139648178307096) (lf 2056381) (lf 2056381)) (node (lf 12765696389844770111562) (lf 1130500272620437512) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1729453183866765376) (lf 78074452492296) (lf 1729453183866765376) (lf 1729453183866765376))) (node (node (lf 319523) (lf 123158389325878) (lf 1098975074692530224) (lf 319523)) (node (lf 1728707) (lf 864785690750533676) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 1130533258372415502) (lf 843843) (lf 843843)) (node (lf 3473717) (lf 1062924286098604040) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 1071931486695702536) (lf 548869)) (node (lf 1400995) (lf 138546787147830) (lf 8707755023276515573828) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 864785691555921964) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 1107970730014720014) (lf 1990885) (lf 1990885))) (node (node (lf 1677860873) (lf 3318163) (lf 6494001589552452780046) (lf 1677860873)) (node (lf 130304007577771) (lf 1144031961552699427) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772246155) (lf 7822284277342989189172) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 16846340214) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206245908618) (lf 963859940119330832) (lf 7305703369191469744150) (lf 783713206245908618)) (node (lf 97318457409680) (lf 139647641436176) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 9371900858127027437632) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664330421) (lf 1098986071620747332) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 1144001175226966046) (lf 130857453863016) (lf 954862087049461892)) (node (lf 1466539) (lf 94568603549726) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 936833943771676680) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 81372987424776) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3522881) (lf 9076473701182937939980) (lf 1597579)) (node (lf 3691372583) (lf 1144019866924638272) (lf 108860241805382) (lf 3691372583)) (node (lf 5839052807) (lf 117659287601196) (lf 5839052807) (lf 5839052807)) (node (lf 7047258149) (lf 1044920335634071572) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803498022609028) (lf 3260777) (lf 90169885884436) (lf 900803498022609028)) (node (lf 26941189349415) (lf 17047249022) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436432455) (lf 8265105214304626065460) (lf 5436432455) (lf 5436432455)) (node (lf 130307833233580) (lf 792724804284579878) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79724190736521) (lf 89620398653464) (lf 134151425392676) (lf 79724190736521)) (node (lf 11363464594523139899412) (lf 94568200896536) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426915254355) (lf 9371909869724328706120) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781975) (lf 1107994370387132486) (lf 16577781975) (lf 16577781975))) (node (node (lf 711652314142883974) (lf 1008900885470511148) (lf 747687706687225892) (lf 711652314142883974)) (node (lf 1024061) (lf 963857187447685150) (lf 1024061) (lf 1024061)) (node (lf 6241820749) (lf 698136016963354636) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 9127526408) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 7305703363693911605260) (lf 11074084997)) (node (lf 3288637449) (lf 117653516156995) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453641) (lf 1144009971319881774) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 85222218203158) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167751181) (lf 3309943) (lf 8560036929110215540756) (lf 5167751181)) (node (lf 97318524510351) (lf 7084324422609508073488) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223437) (lf 13422362678) (lf 6510223437) (lf 6510223437)) (node (lf 139654017630382) (lf 1130537658029604902) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1204243) (lf 10201096216) (lf 127555160834096) (lf 1204243)) (node (lf 9002857884217955877012) (lf 10200989720) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 123159530176596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 138005084799064) (lf 2056427) (lf 2056427))) (node (node (lf 10268893333) (lf 13087653934) (lf 882796792335859750) (lf 10268893333)) (node (lf 4228243487) (lf 10603823134) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 137998105247756) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 8560036922513145774088) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3490133) (lf 9076473702282449567758) (lf 4764917767)) (node (lf 1417261) (lf 14227767331) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 116559910174766) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 13154607172) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080514063) (lf 3506559) (lf 9003056024455457079316) (lf 2080514063)) (node (lf 3288719405) (lf 864770297587744784) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 17046683702) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101522781667380) (lf 1098975076504469552) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 3556974613) (lf 86866519416862) (lf 130855172161606) (lf 3556974613)) (node (lf 1007677) (lf 1143997876692156440) (lf 1007677) (lf 1007677)) (node (lf 12691760790363645214744) (lf 698136016694919176) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 115457101795695841518534718) (lf 1130537662861443182) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1288081174635470870) (lf 1135006073083625524) (lf 891809489148756016) (lf 1288081174635470870)) (node (lf 1441222253865304112) (lf 783720898263105580) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 12987084341976450695248) (lf 1130494775464869902) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457325) (lf 8707745983091911983112) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 7674485122781442850828) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 954868679756505152) (lf 8560226106682844512324) (lf 6778429477)) (node (lf 97926681115943859833552900) (lf 9298023798844391161900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1130485979774369812) (lf 1990887) (lf 1990887))) (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 792711605648752654) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 15033172003) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 9371810779537410097204) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 747687708499165220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 13087408144) (lf 792716006379618326) (lf 9346855575561)) (node (lf 3691421747) (lf 6641539518842936737816) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 9371909865326282195008) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 65428660084791) (lf 107760730464324) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 47830836387863) (lf 810742501865848876) (lf 135255768875116) (lf 47830836387863)) (node (lf 2056363) (lf 7895990176750040891422) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1130531058946473992) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 7674512142180183867400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3227973) (lf 107761535320076) (lf 1089541)) (node (lf 56628540203047) (lf 954873083104755784) (lf 1044949469739286608) (lf 56628540203047)) (node (lf 1035945575462789314) (lf 9298167914032467279916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 1107970730417373204) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3309933) (lf 9932832788) (lf 2885804043)) (node (lf 26941189316623) (lf 6346364587667236257808) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747471) (lf 9298167918430513791028) (lf 7449747471) (lf 7449747471)) (node (lf 1957999) (lf 891803996086911014) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 878307490654584856) (lf 107763280150566) (lf 114908697059465)) (node (lf 93091568025196665124454420) (lf 783709903146827800) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 963886874261880908) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896681) (lf 138001997889606) (lf 16577896681) (lf 16577896681))) (node (node (lf 963857191877664902) (lf 1135001675037114412) (lf 9002803831672416895012) (lf 963857191877664902)) (node (lf 12685058221) (lf 7379562407478526738462) (lf 12685058221) (lf 12685058221)) (node (lf 761933) (lf 10403020812) (lf 761933) (lf 761933)) (node (lf 3375377) (lf 134149546344456) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 891789697939456012) (lf 13221601413)) (node (lf 1333091880531165192) (lf 622659) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 48933703852101) (lf 105564793733166) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 1130533258909286422) (lf 7986815079) (lf 7986815079))) (node (node (lf 774698310208405636) (lf 3375485) (lf 8781442893991406600212) (lf 774698310208405636)) (node (lf 105015240155279) (lf 7084333429808762830864) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510223377) (lf 622646) (lf 6510223377) (lf 6510223377)) (node (lf 7986896979) (lf 1130511270421233712) (lf 7986896979) (lf 7986896979))) (node (node (lf 10109185075051545919507) (lf 1143997876691820568) (lf 11812208688) (lf 10109185075051545919507)) (node (lf 11437512784544503578662) (lf 7896071238244798824472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553853078) (lf 123159664394326) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672121417788) (lf 1062977065811017832) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302683) (lf 900818892459933748) (lf 1044926379995103270) (lf 1302683)) (node (lf 12953575583) (lf 8265105202209998159902) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 1130533258238197772) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 7231916385199915925512) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 114358739402766) (lf 11208302727)) (node (lf 59926403964941) (lf 1135023665269669972) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 9371909855430677545006) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 13288562758) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154370575) (lf 734170311808974864) (lf 96767089967126) (lf 3154370575)) (node (lf 3288719377) (lf 105562780467216) (lf 3288719377) (lf 3288719377)) (node (lf 14430150867) (lf 109964048269376) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 891820488761327684) (lf 16443662549) (lf 16443662549))) (node (node (lf 5704687637) (lf 963859941058854942) (lf 13959364688) (lf 5704687637)) (node (lf 417835) (lf 9371900836136794882072) (lf 417835) (lf 417835)) (node (lf 761939) (lf 698140414741495816) (lf 761939) (lf 761939)) (node (lf 1148555359906676926) (lf 138005084897396) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 855771350710796430) (lf 109955995164726) (lf 936845485422542896) (lf 855771350710796430)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 1130511268139532302) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 8560181037701221892104) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 81373255860236) (lf 1335429)) (node (lf 99517413499013) (lf 1008911880586788928) (lf 1107993268392230980) (lf 99517413499013)) (node (lf 1026937276696404162) (lf 954857684640301100) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925315) (lf 1130494775867523092) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3195235) (lf 9076689875064563744782) (lf 84122371432581)) (node (lf 130303739076749) (lf 1135030262339436640) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 9298059832039456702516) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429613) (lf 1130512369127571492) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 26939175837705) (lf 1143993478645571600) (lf 91270471270436) (lf 26939175837705)) (node (lf 12148170899) (lf 7822131139562495524888) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 138551351017536) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 65427854778423) (lf 108862053744710) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 84023517546404981246148614) (lf 900814488306475052) (lf 15972958318) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 810734799445983262) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1130534357481406472) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 7674521149379438624776) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 127552744914956) (lf 4630585349)) (node (lf 126455045701766) (lf 13423370312) (lf 1062963869859545168) (lf 126455045701766)) (node (lf 1035945575395639430) (lf 7896017207143898185774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 738675561106538518) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3178869) (lf 135249863294996) (lf 1155085)) (node (lf 61026049810471) (lf 684626313297985552) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879407054918) (lf 9372080995515052818484) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 69826438291503) (lf 137999850078246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114910844559501) (lf 954852741401444376) (lf 129753513033766) (lf 114910844559501)) (node (lf 134702322573477) (lf 9371729699350954491928) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 14362001484) (lf 65426781003799) (lf 65426781003799)) (node (lf 16510779624) (lf 1062963871671484496) (lf 16510779624) (lf 16510779624))) (node (node (lf 48929945346069) (lf 95668450803758) (lf 8707908128071660404772) (lf 48929945346069)) (node (lf 1564735) (lf 9371810767442782191646) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 792718755963994124) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 6493992579054663139336) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3539279) (lf 9002947933666353479692) (lf 1105927)) (node (lf 3020251147) (lf 138551552344140) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 109962840309806) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 1107970730551590934) (lf 7449927719) (lf 7449927719))) (node (node (lf 94567463469188) (lf 3473789) (lf 882786896731209748) (lf 94567463469188)) (node (lf 131403384938639) (lf 9297942718657935556624) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396644407632368042000) (lf 1144030862041055286) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577880243) (lf 96767425839152) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 127556503011396) (lf 12013723795)) (node (lf 12953493657) (lf 9371810764144247308312) (lf 12953493657) (lf 12953493657)) (node (lf 48934106603545) (lf 9372081014206750490710) (lf 48934106603545) (lf 48934106603545)) (node (lf 1139548161054572732) (lf 1130537662458789992) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 156136825323532) (lf 954862087988478004) (lf 1044926381605847078) (lf 156136825323532)) (node (lf 17114325151) (lf 9298167906335885885470) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 1107970729880502284) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 8560081958509419560968) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 130851414065166) (lf 13355835527)) (node (lf 59926403915789) (lf 1144030862041055299) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 9372080992216517935150) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258185) (lf 1269848) (lf 7047258185) (lf 7047258185))) (node (node (lf 87420906365063) (lf 774698305241579536) (lf 130851950936086) (lf 87420906365063)) (node (lf 35737416605713) (lf 954842291477512208) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 1008911876090331200) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 107762542116932) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190661) (lf 1008913529518686238) (lf 135253889826896) (lf 99516071190661)) (node (lf 1548467) (lf 9371909843336049639448) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 747682759421771784) (lf 1007711) (lf 1007711)) (node (lf 70927023611969) (lf 76974940848136) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140077751713934) (lf 116561319460918) (lf 9003056039848619868208) (lf 8191210140077751713934)) (node (lf 1614019) (lf 98967589650476) (lf 1614019) (lf 1614019)) (node (lf 15101296848) (lf 85221681332238) (lf 15101296848) (lf 15101296848)) (node (lf 3375413) (lf 8560226073697495678984) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 82472767504396) (lf 1335431)) (node (lf 1026919682631049378) (lf 13087801408) (lf 936857580050448454) (lf 1026919682631049378)) (node (lf 1026937276495052932) (lf 1144008871808434220) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 1130512368053829652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 684626317392527492) (lf 3342691) (lf 82473304375316) (lf 684626317392527492)) (node (lf 8707709976289488486540) (lf 16912449603) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1144013269854945332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 1071946881670430756) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035389073414974177288) (lf 783709901133471768) (lf 11006574628) (lf 10035389073414974177288)) (node (lf 29140480991253) (lf 6641602569237720039448) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 7896161336625625464904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 1130533262130511942) (lf 17114783987) (lf 17114783987))) (node (node (lf 118208171548823) (lf 954857684640227372) (lf 6494001601647080685604) (lf 118208171548823)) (node (lf 499765) (lf 9371756724247253647390) (lf 499765) (lf 499765)) (node (lf 6510321749) (lf 1130538755527983112) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 96766150443016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 9396289548) (lf 4630683653)) (node (lf 7046750245) (lf 116559171977292) (lf 8781713156148537688168) (lf 7046750245)) (node (lf 57729259987013) (lf 95662612332590) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1130500273559961622) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020038157) (lf 3342709) (lf 9076536755975767752724) (lf 3020038157)) (node (lf 91277957880799342247591950) (lf 7084261372214724771856) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12322920488879407022094) (lf 1008911876090232886) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139654017663206) (lf 1130533259983028262) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7674638247921714299016) (lf 963853888912908312) (lf 107763951239216) (lf 7674638247921714299016)) (node (lf 12148056213) (lf 864774695634255896) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215151126) (lf 16912449612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007723) (lf 138004547862616) (lf 1007723) (lf 1007723))) (node (node (lf 1261056275853262868) (lf 1008913530592428078) (lf 1098968477622763556) (lf 1261056275853262868)) (node (lf 8523358271) (lf 8265042151815214858270) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 891797947766325260) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 9002749773083725561864) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 82472901722126) (lf 4764803079)) (node (lf 15772000427) (lf 963886874261880867) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 11677564974) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 16845684774) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140973579) (lf 3383707) (lf 8560181044298291658772) (lf 1140973579)) (node (lf 8781505959783715651726) (lf 810727102864588816) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15034097808) (lf 1144031961552699446) (lf 15034097808) (lf 15034097808)) (node (lf 68727329415221) (lf 1062946279485440048) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1677893651) (lf 86865915330590) (lf 135253084520516) (lf 1677893651)) (node (lf 12886376600) (lf 9371846792941266337816) (lf 12886376600) (lf 12886376600)) (node (lf 53332287332425) (lf 85221278965768) (lf 53332287332425) (lf 53332287332425)) (node (lf 70927023792239) (lf 138004279591016) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1302559) (lf 1008913530995081268) (lf 882802289893998640) (lf 1302559)) (node (lf 11806492703664705601584) (lf 9372080983420424912926) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 70925010280529) (lf 10403037198) (lf 70925010280529) (lf 70925010280529)) (node (lf 3244331) (lf 7305793433487435923464) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 6125057700878335901710) (lf 7305658333200028598407)) (node (lf 90673421238059478307651596) (lf 14362894422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 1008905279020384308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108541542600) (lf 15838961772) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96217938911367) (lf 864770297789153296) (lf 6493992586751244533782) (lf 96217938911367)) (node (lf 97318524526737) (lf 9371900831738748370960) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135158341) (lf 7896161332227578953792) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 1062957274601717828) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 13087522846) (lf 16375513176) (lf 810731505810817156)) (node (lf 1564851) (lf 9372080980121890029592) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 882790748243132424) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 6051171642093026263048) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 1335350) (lf 1107982273947287600) (lf 352291)) (node (lf 1613893) (lf 954857684640120876) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1071941932995690510) (lf 942187) (lf 942187)) (node (lf 3506485) (lf 74775381344264) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548871) (lf 3473719) (lf 5460875833932270125068) (lf 548871)) (node (lf 1466531) (lf 139648916504630) (lf 8781541999571487998020) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 7822284272944942678060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 1130538755930636302) (lf 1876163) (lf 1876163))) (node (node (lf 40133852274697) (lf 3375457) (lf 8707610878401625505806) (lf 40133852274697)) (node (lf 130303739125925) (lf 1144031964036055126) (lf 130303739125925) (lf 130303739125925)) (node (lf 128656485138570) (lf 7896071253637961613364) (lf 128656485138570) (lf 128656485138570)) (node (lf 15906726059) (lf 1269888) (lf 15906726059) (lf 15906726059))) (node (node (lf 783713206245908614) (lf 963849490866397200) (lf 792716003695263766) (lf 783713206245908614)) (node (lf 105564995960976) (lf 9372080975723843518480) (lf 105564995960976) (lf 105564995960976)) (node (lf 64327403610133) (lf 8265105220901695832128) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298262528114529304756) (lf 1130537660042870852) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087250813060) (lf 1144021518340046878) (lf 135255500439656) (lf 954862087250813060)) (node (lf 1466523) (lf 783713200205316126) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 85221278679048) (lf 1827027) (lf 1827027)) (node (lf 3285391) (lf 6051198663690790535176) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3547567) (lf 90169349013516) (lf 1335443)) (node (lf 3691307015) (lf 109956263641123) (lf 8707908146763358076998) (lf 3691307015)) (node (lf 98531217821732469624815622) (lf 9298122878036193493036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1130531059751780372) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3309929) (lf 96766955749396) (lf 1138699)) (node (lf 26941189349391) (lf 1144052854756982908) (lf 26941189349391) (lf 26941189349391)) (node (lf 7449747531) (lf 117659824472116) (lf 7449747531) (lf 7449747531)) (node (lf 138554371817644) (lf 1130500274633703462) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 97316511015053) (lf 83567380447256) (lf 135250937036836) (lf 97316511015053)) (node (lf 11363716799950764785700) (lf 9371720692151699734552) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106587159) (lf 123158724870216) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310421719) (lf 1130538759688732742) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7895918115861830975622) (lf 11544059948) (lf 7231916400593078714404) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 1008893184392478750) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 1130481581190922252) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 127552476479496) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 792710506137124876) (lf 13221568645)) (node (lf 7046832165) (lf 117660831105100) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745223) (lf 864786791067549742) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 137998776336406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 9002758786880050085908) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 774698305845559312) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436448785) (lf 1144024264971190326) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712696983726) (lf 1107976778201088038) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 13087473688) (lf 129754184122416) (lf 1543675923)) (node (lf 65424633258007) (lf 1143997876691976216) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917328870719638) (lf 9371954912317672259668) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 138005219033176) (lf 2072701) (lf 2072701))) (node (node (lf 10268893321) (lf 1144009973803499566) (lf 891803991590617126) (lf 10268893321)) (node (lf 8523341871) (lf 7896161313535881281566) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 1044920335097200652) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 8707610875103090622472) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 90169483231246) (lf 4765048839)) (node (lf 26941055131685) (lf 14228414548) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 9371900848231422787630) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 13154345028) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 3539327) (lf 9076843000750429503508) (lf 3154255887)) (node (lf 35737416622125) (lf 9664118800) (lf 35737416622125) (lf 35737416622125)) (node (lf 7718215763) (lf 1144052852273938486) (lf 7718215763) (lf 7718215763)) (node (lf 13724904574675183108148) (lf 1130537658700693552) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5704458261) (lf 954852741804097566) (lf 134153707094086) (lf 5704458261)) (node (lf 516147) (lf 7896161310237346398232) (lf 516147) (lf 516147)) (node (lf 12691792317210438467608) (lf 1130481580922486792) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1148555360443678942) (lf 1108016360619688046) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1288081174635470862) (lf 1135006070465912884) (lf 8560181059691454447664) (lf 1288081174635470862)) (node (lf 12953575601) (lf 95669054717996) (lf 12953575601) (lf 12953575601)) (node (lf 12987084341976450662480) (lf 792718756098211854) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3522861) (lf 8781532959386884407304) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 639588118806249484) (lf 1106053)) (node (lf 29140078338053) (lf 954870336271843392) (lf 936856483223175236) (lf 29140078338053)) (node (lf 125908377215173) (lf 9371810775139363586092) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 10403086356) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3514795) (lf 8560081961807954444302) (lf 84122371432583)) (node (lf 130304007577741) (lf 15033720928) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 900818886621462580) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 792723704772952100) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854093) (lf 1134996725959720976) (lf 936831191771381782) (lf 26939175854093)) (node (lf 3691405331) (lf 7084261376612771282968) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632852) (lf 123158187999296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975162455) (lf 138001863671876) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832447000599) (lf 878300894926897196) (lf 15838740588) (lf 47832447000599)) (node (lf 9224227824150015983770) (lf 8264925058224903012382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1062934733338279944) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 8559955857719852957704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3260741) (lf 108861046964236) (lf 872488965)) (node (lf 95668720124038) (lf 954873077803057219) (lf 1071971067906162768) (lf 95668720124038)) (node (lf 963880284776317062) (lf 138550008840236) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 1130538756333289492) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3342701) (lf 129752305074196) (lf 9597722763)) (node (lf 61026184060967) (lf 6420151563962208682000) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449698375) (lf 9371954894725486215220) (lf 7449698375) (lf 7449698375)) (node (lf 8523735147) (lf 1130512369261789222) (lf 8523735147) (lf 8523735147))) (node (node (lf 114910844559503) (lf 900809545872900120) (lf 114360350015526) (lf 114910844559503)) (node (lf 11363716799950764670996) (lf 7822203197156533583896) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426915254295) (lf 1008922871206674508) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023669) (lf 138002668650576) (lf 2023669) (lf 2023669))) (node (node (lf 963857191810515078) (lf 1135014320024813612) (lf 792723702961012772) (lf 963857191810515078)) (node (lf 16980091061) (lf 7896071241543333707806) (lf 16980091061) (lf 16980091061)) (node (lf 1024093) (lf 738675560435449868) (lf 1024093) (lf 1024093)) (node (lf 3408145) (lf 135249057988616) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 9076689873965052117004) (lf 11074183301)) (node (lf 1333122667527847972) (lf 1597516) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729796874309) (lf 9298023799943902789678) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1071941933532561430) (lf 7047274567) (lf 7047274567))) (node (node (lf 79174300680324) (lf 3391869) (lf 9002803822876323872788) (lf 79174300680324)) (node (lf 131403519221903) (lf 783705505100316688) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 139646433067062) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896947) (lf 891809493645049904) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 1144003925751349272) (lf 108864805060676) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 8265006119719660945432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 9371954913417183887446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 1130533264412213352) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269907) (lf 900818886352986164) (lf 1071947978161979430) (lf 1269907)) (node (lf 17114341567) (lf 117658348077086) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 1071941932861472780) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 7305703361494888349704) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 9530179598) (lf 13355786375)) (node (lf 26941055082509) (lf 1135023662652096579) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 123156980039726) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 16845946950) (lf 15503777959) (lf 15503777959))) (node (node (lf 81604190059559036492267526) (lf 684626312694005776) (lf 108861718052886) (lf 81604190059559036492267526)) (node (lf 35737416622097) (lf 9371810759746200797200) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309199059) (lf 9371846814931498893376) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 1130512371275055172) (lf 16443662517) (lf 16443662517))) (node (node (lf 83418980840614172431630340) (lf 963857187447791646) (lf 129756331606096) (lf 83418980840614172431630340)) (node (lf 1007667) (lf 8265105198911463276568) (lf 1007667) (lf 1007667)) (node (lf 761931) (lf 10402988040) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 135250333139062) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999886538786652302) (lf 10939367478) (lf 1044931877553242160) (lf 999886538786652302)) (node (lf 581699) (lf 810742496027377708) (lf 581699) (lf 581699)) (node (lf 15101313244) (lf 891797947900542990) (lf 15101313244) (lf 15101313244)) (node (lf 3506479) (lf 8707754990291166740488) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 6051198665889813790732) (lf 1597573)) (node (lf 125906229502117) (lf 12885426211) (lf 107760730177604) (lf 125906229502117)) (node (lf 954873085387358340) (lf 963864884029259820) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925283) (lf 792718756500865044) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499205) (lf 3228003) (lf 8707800029585975410702) (lf 110510650499205)) (node (lf 6936768500368374268044) (lf 1144037461594194016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 954862082686812212) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 90170356072484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 711652308504789016) (lf 96768029491236) (lf 44531361882121)) (node (lf 16308936883) (lf 8264852997332330070040) (lf 16308936883) (lf 16308936883)) (node (lf 990909030104334484) (lf 139650862661696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386390102) (lf 138001997561926) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 87421443301523) (lf 94568939356204) (lf 135256305746036) (lf 87421443301523)) (node (lf 532541) (lf 7896017198347805163550) (lf 532541) (lf 532541)) (node (lf 1663131) (lf 1098963530357309448) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 9076473698983914684424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 129751768203276) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1135017068199903304) (lf 1071971069114302544) (lf 1035923583015338118)) (node (lf 1646665) (lf 8264952088618760306734) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 747682760361295894) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020005387) (lf 3195253) (lf 9933160468) (lf 3020005387)) (node (lf 61026049810447) (lf 7822104113566684741648) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322848423588385046542) (lf 105558217064502) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 8523735087) (lf 1044926383417786406) (lf 8523735087) (lf 8523735087))) (node (node (lf 114910844559497) (lf 954846689523949592) (lf 130853024677926) (lf 114910844559497)) (node (lf 12685058213) (lf 7379508360984463310872) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 1135024762163740748) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 1071971070926241872) (lf 1024123) (lf 1024123))) (node (node (lf 48929945346057) (lf 900815593925050414) (lf 1044925282094219300) (lf 48929945346057)) (node (lf 4362592311) (lf 900806791993557022) (lf 4362592311) (lf 4362592311)) (node (lf 138553499295956) (lf 1130500272888872972) (lf 138553499295956) (lf 138553499295956)) (node (lf 3277077) (lf 738665111585325064) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 936825696897597452) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 139648916504652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 9371846805035894243374) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 85222218530838) (lf 7986798663) (lf 7986798663))) (node (node (lf 94567664820356) (lf 3506557) (lf 8560172037099036901396) (lf 94567664820356)) (node (lf 7010555477762724118670) (lf 9371729694952907980816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085524113) (lf 1008923970718318646) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 138000521166896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 783715955963707422) (lf 129755526299716) (lf 14161207443)) (node (lf 1581237) (lf 7822320290746845429784) (lf 1581237) (lf 1581237)) (node (lf 53332287348809) (lf 138553498501216) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548160517701820) (lf 1108013062084804712) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 156136825651220) (lf 963869282075697204) (lf 8781713119864653971494) (lf 156136825651220)) (node (lf 1581121) (lf 9371954882630858309662) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 698139315632504846) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 9002803816279254106120) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 134149948997646) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 1008923977362178134) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747652) (lf 864790088797044788) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760200) (lf 2056280) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387271) (lf 783705504496336912) (lf 134150485868566) (lf 96216999387271)) (node (lf 4362477585) (lf 9664299024) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 12885524544) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 138001863344196) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108257235077) (lf 10603487262) (lf 13959692368) (lf 117108257235077)) (node (lf 1548459) (lf 123155503644696) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1130494775062216712) (lf 680011) (lf 680011)) (node (lf 70926889394241) (lf 5460875831733246869512) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1335331) (lf 117658683621430) (lf 9076843016143592292400) (lf 1335331)) (node (lf 1630403) (lf 9297969755648862617644) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 1044920335231418382) (lf 942181) (lf 942181)) (node (lf 3391797) (lf 936823497874341896) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 6493929530858903093260) (lf 1597575)) (node (lf 1026915284114751620) (lf 1135012670153392192) (lf 8560226107782356140102) (lf 1026915284114751620)) (node (lf 1630279) (lf 7896161321232462676012) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 936833944576983060) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 3178857) (lf 6124994653782087483412) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 16913031292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 7896161325630509187124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1098968479434702884) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605750796) (lf 783715955561054232) (lf 127554355527716) (lf 10035389090457605750796)) (node (lf 64324987412517) (lf 774702702415675416) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653250196) (lf 116561655005256) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 1071965573368102982) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879239) (lf 963864884028997667) (lf 747687704002871332) (lf 118207768879239)) (node (lf 8389107765) (lf 864777994169139230) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 85221279006728) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 107761266884616) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 6494001588452941152268) (lf 4630814725)) (node (lf 3288653833) (lf 116553870311491) (lf 1071986462277091436) (lf 3288653833)) (node (lf 40136939708425) (lf 954858784151748654) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 882790749182656534) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167521805) (lf 3211639) (lf 738671711339446292) (lf 5167521805)) (node (lf 91277957943850287122169870) (lf 711647911062257680) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879004368910) (lf 12885426230) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1144045712696983726) (lf 1071947981182058534) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 936845489248256140) (lf 963877532842246168) (lf 108863462883376) (lf 936845489248256140)) (node (lf 16443154597) (lf 83567984427032) (lf 16443154597) (lf 16443154597)) (node (lf 103367511432038939215052822) (lf 17046683724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072827) (lf 130852286480472) (lf 2072827) (lf 2072827))) (node (node (lf 1261056275853262856) (lf 11677319203) (lf 8560081975002093977638) (lf 1261056275853262856)) (node (lf 4228309039) (lf 109961766567966) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 1130512367516958732) (lf 8523620447) (lf 8523620447)) (node (lf 3424537) (lf 738665114269679624) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3375445) (lf 6493929531958414721038) (lf 1543626759)) (node (lf 11745452171) (lf 963886874261880899) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 1135002771931103278) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 11812429872) (lf 16577798375) (lf 16577798375))) (node (node (lf 25839664226311) (lf 3408255) (lf 936830092259754004) (lf 25839664226311)) (node (lf 8781505959783715618958) (lf 7822230214356251344912) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159329702032) (lf 15033172022) (lf 123159329702032) (lf 123159329702032)) (node (lf 68727329300533) (lf 1130533260654116912) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3556941843) (lf 107212987351070) (lf 13154385988) (lf 3556941843)) (node (lf 516157) (lf 954846689524023320) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 108862054031430) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457138711704186634747998) (lf 1071986464089030764) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 34636696838159) (lf 12080930868) (lf 8560172052492199690288) (lf 34636696838159)) (node (lf 1441222253865320508) (lf 6641611587432091074604) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 106390194929471084095537232) (lf 16845488142) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326251) (lf 7674728314962298044424) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3473755) (lf 6493992582353198022670) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 1135024764781297750) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044949476249747592) (lf 12080037940) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 15973179502) (lf 1925227) (lf 1925227))) (node (node (lf 6420178585566483398790) (lf 900799095143686160) (lf 6494001593950499291158) (lf 6420178585566483398790)) (node (lf 106114751783057) (lf 117657408552976) (lf 106114751783057) (lf 106114751783057)) (node (lf 46734814781461) (lf 8265096213702441074752) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 1130533261996294212) (lf 16443416757) (lf 16443416757))) (node (node (lf 954846693886673028) (lf 1134996726899245086) (lf 16509747288) (lf 954846693886673028)) (node (lf 1564843) (lf 6641602572536254922782) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1130511267736879112) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 6124958618387998687240) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 548918) (lf 7674737355146901635140) (lf 417827)) (node (lf 46734412161093) (lf 963864884029079596) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1130534357884059662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522869) (lf 8707908112678497615880) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155659) (lf 3506487) (lf 5534662810227242549260) (lf 155659)) (node (lf 1351717) (lf 139646432993334) (lf 9076689904751377694788) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 7896071249239915102252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 85221681659918) (lf 1876131) (lf 1876131))) (node (node (lf 4899086345) (lf 3408225) (lf 9002758783581515202574) (lf 4899086345)) (node (lf 103915728511141) (lf 1144031961552699459) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 8265006135112823734324) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 1048699) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206178758790) (lf 10939924496) (lf 8560081966206000955414) (lf 783713206178758790)) (node (lf 105564995944592) (lf 6346391613663047041048) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327135043605) (lf 117660629778496) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1107993270875504708) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 783720904101576748) (lf 15570305128) (lf 1237015)) (node (lf 2056371) (lf 7084333437505344225310) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 137997836812296) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 6124985639985762959368) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3178821) (lf 91268860657676) (lf 1597587)) (node (lf 6912663591) (lf 109956263641155) (lf 9076843028238220197958) (lf 6912663591)) (node (lf 127008023060679) (lf 9371909854331165917228) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 1098963531162615828) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3195245) (lf 107762072190996) (lf 1006739467)) (node (lf 61026184060971) (lf 1144052852273938499) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449747527) (lf 9371909858729212428340) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413930598572) (lf 882796796832153638) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697059469) (lf 107212584697880) (lf 11006902308) (lf 114908697059469)) (node (lf 11363716799950764785684) (lf 783709901670432792) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 52232775721031) (lf 138551887888456) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310323415) (lf 108862054072390) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963857191877664914) (lf 11543273516) (lf 792723700276658212) (lf 963857191877664914)) (node (lf 12953559213) (lf 10603642910) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 698139315498287116) (lf 761941) (lf 761941)) (node (lf 3293453) (lf 129751499767816) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 8560081960708442816524) (lf 10000375941)) (node (lf 7046733833) (lf 622627) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964745) (lf 7822284274044454305838) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1044920335768289302) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3187075) (lf 9076545763175022510100) (lf 95117487743115)) (node (lf 97318524477583) (lf 94567664025616) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223433) (lf 116553870311478) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 91269868027942) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 1134996726496591896) (lf 130853695766576) (lf 5570207763)) (node (lf 65424633159703) (lf 864774696439644184) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 138552693194836) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558125) (lf 8590942296) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268876937) (lf 98966985687092) (lf 8707800042780114944038) (lf 10268876937)) (node (lf 8523341855) (lf 116558836432926) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 1130531059214909452) (lf 1040479) (lf 1040479)) (node (lf 3490077) (lf 9002758780282980319240) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 91268994875406) (lf 9597689991)) (node (lf 59926672416811) (lf 14227767363) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035271) (lf 117659421818926) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 16845930564) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080497675) (lf 3211649) (lf 90170020102166) (lf 2080497675)) (node (lf 26941189365777) (lf 1143993478645465104) (lf 26941189365777) (lf 26941189365777)) (node (lf 5704933395) (lf 900825483691229248) (lf 5704933395) (lf 5704933395)) (node (lf 13724936101521842143284) (lf 1107982275759226928) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46732801155093) (lf 954849988058832926) (lf 135253218738246) (lf 46732801155093)) (node (lf 516139) (lf 116558433779736) (lf 516139) (lf 516139)) (node (lf 12691792317210304249880) (lf 698139315229851656) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1148555360443678910) (lf 1130538762775740532) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551960982613777367054) (lf 1144013272338382900) (lf 9076689893756261417008) (lf 10551960982613777367054)) (node (lf 12953559217) (lf 9297942734051098345516) (lf 12953559217) (lf 12953559217)) (node (lf 12987084341976316444752) (lf 1130500273023090702) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3359023) (lf 7674737322161552801800) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 639588121490604044) (lf 1138821)) (node (lf 55528894341157) (lf 963875884313002048) (lf 1044942872669519940) (lf 55528894341157)) (node (lf 117111478853765) (lf 900814488574951468) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 738675560972320788) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499207) (lf 3539297) (lf 8781532962685419290638) (lf 110510650499207)) (node (lf 103915460010125) (lf 15033172035) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 7822320306140008218676) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 882795697320525860) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 26939175854089) (lf 1134986279256612880) (lf 1071939182068957206) (lf 26939175854089)) (node (lf 7717969971) (lf 7379409281792660979736) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726246480931749908) (lf 9298167925027583557696) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975162423) (lf 936857584546742342) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 30238650327059) (lf 94568939175980) (lf 134156391448686) (lf 30238650327059)) (node (lf 1548349) (lf 95668115193886) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1130533257969762312) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 82472499068936) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 114358605185036) (lf 1409359877)) (node (lf 126455515504802) (lf 963880277192015939) (lf 1107999865461997648) (lf 126455515504802)) (node (lf 1035937878814244998) (lf 139649520484396) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 10403102742) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3285391) (lf 130851816718356) (lf 11476787339)) (node (lf 61026184060943) (lf 6641512492847125954576) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449698319) (lf 138550545711156) (lf 7449698319) (lf 7449698319)) (node (lf 69826438324271) (lf 936839992360697894) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 97316510998665) (lf 900803493190197272) (lf 11140792358) (lf 97316510998665)) (node (lf 12148170917) (lf 95667712540696) (lf 12148170917) (lf 12148170917)) (node (lf 65426781003847) (lf 14227767372) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023657) (lf 1044949473161969744) (lf 2023657) (lf 2023657))) (node (node (lf 1253401) (lf 1144008874291871788) (lf 8781532974780047196196) (lf 1253401)) (node (lf 16980091053) (lf 8265006123018195828766) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 747682759690207244) (lf 15101305045) (lf 15101305045)) (node (lf 3457297) (lf 9127854088) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 8707800028486463782924) (lf 13221666949)) (node (lf 1400875) (lf 138549404860492) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 9371810776238875213870) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1130534358420930582) (lf 7047274535) (lf 7047274535))) (node (node (lf 774698310208405636) (lf 3416479) (lf 792714906867990548) (lf 774698310208405636)) (node (lf 131403384971407) (lf 7822203192758487072784) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 963886874261880886) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 1130512369932877872) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 1143997876692082712) (lf 114362363281476) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 105563317338136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 138552827412566) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703836) (lf 1071984265065775208) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269899) (lf 98966985867316) (lf 91268055760934) (lf 1269899)) (node (lf 12819226783) (lf 9371909846634584522782) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 1098963530625744908) (lf 17114603743) (lf 17114603743)) (node (lf 3440927) (lf 7674638242969750470664) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 127552879132686) (lf 10134610055)) (node (lf 59926672416805) (lf 1135023667417153620) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 138550143057966) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 13959913552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 734173610343907344) (lf 10067050518) (lf 87420906365067)) (node (lf 4362477613) (lf 900799095412162576) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 954868679756578880) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 936856485035114564) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190675) (lf 963877533244899358) (lf 130855843250256) (lf 99516071190675)) (node (lf 11585104751533025017898) (lf 117657945423896) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 778323) (lf 16845438984) (lf 778323) (lf 778323)) (node (lf 70927023841377) (lf 138005219115126) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999903581552459926) (lf 5100822582) (lf 1107982273275953200) (lf 999903581552459926)) (node (lf 614467) (lf 7896017206044386557996) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 1130512367651176462) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326257) (lf 9076689871766028861448) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 6493920523659648335884) (lf 1138823)) (node (lf 125905692565637) (lf 12886237248) (lf 8707908145663846449220) (lf 125905692565637)) (node (lf 1026930679425286276) (lf 1008900880974053420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990851) (lf 882790749048438804) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3260771) (lf 1107963581578280974) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 16912449571) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 963869282075770932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 1044925283906158628) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44533509398541) (lf 878288798956634136) (lf 108862657576996) (lf 44533509398541)) (node (lf 1089970077883973778) (lf 86871619387416) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1098999269653364884) (lf 9372081002112122585152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798700558169410289718) (lf 1044943975603830854) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118207768879251) (lf 107213927055404) (lf 16375611508) (lf 118207768879251)) (node (lf 8389140541) (lf 8264952079822667284510) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 1130537656016338952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 90169080578056) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 130851279847436) (lf 4630618117)) (node (lf 3288653861) (lf 1144024267454660680) (lf 1062977062656868440) (lf 3288653861)) (node (lf 44535120453701) (lf 98967723868206) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1130494776001740822) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489035) (lf 3277173) (lf 6125057704176870785044) (lf 5167489035)) (node (lf 61026049777679) (lf 7895891089861657165840) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920481182422974478) (lf 954868679756480566) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 140203773485231) (lf 1130531060959739942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 792713258540826760) (lf 954870333587488792) (lf 135251071254566) (lf 792713258540826760)) (node (lf 12685058197) (lf 810731500911099928) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038939215151174) (lf 1144031961552699468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 127553751547992) (lf 1040507) (lf 1040507))) (node (node (lf 48929945329673) (lf 95668450983982) (lf 8781713118765142343716) (lf 48929945329673)) (node (lf 4362592303) (lf 7822320294045380313118) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 882790748511567884) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 8560027915313891016712) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1543577607) (lf 3162451) (lf 1107962482066653196) (lf 1543577607)) (node (lf 11745468587) (lf 139646433067075) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 954858784151928878) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 11007123492) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3539325) (lf 8781532965983954173972) (lf 1171471)) (node (lf 8781505959783715651750) (lf 810727101388193808) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097864) (lf 14362001462) (lf 15034097864) (lf 15034097864)) (node (lf 2007157) (lf 1044931880975925296) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 810737553727979550) (lf 130855037943876) (lf 7748434236364146507923)) (node (lf 1482905) (lf 7896107267041817853976) (lf 1482905) (lf 1482905)) (node (lf 53332287348761) (lf 139653010145376) (lf 53332287348761) (lf 53332287348761)) (node (lf 9335178535360133824700) (lf 1130538761970434152) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156136825651212) (lf 963877534721294388) (lf 1071947979370119206) (lf 156136825651212)) (node (lf 70922862567473) (lf 138549069316126) (lf 70922862567473) (lf 70922862567473)) (node (lf 17114587295) (lf 698140415144149006) (lf 17114587295) (lf 17114587295)) (node (lf 3326245) (lf 9076590792574226530312) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 135249460641806) (lf 13355901063)) (node (lf 90673421238059478307651620) (lf 14362632278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936859236700815496) (lf 98961147215924) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257865) (lf 15570526312) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938927759) (lf 810737552788455440) (lf 135249997512726) (lf 96217938927759)) (node (lf 11215908654132681342992) (lf 1143993478645645328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972369477) (lf 1135012667535753280) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549813) (lf 1044942876092203076) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136316053) (lf 10940039198) (lf 15570108504) (lf 117110136316053)) (node (lf 1548443) (lf 138548666662936) (lf 1548443) (lf 1548443)) (node (lf 1007699) (lf 792718755695558664) (lf 1007699) (lf 1007699)) (node (lf 1729453183866994784) (lf 5534662808028219293704) (lf 1729453183866994784) (lf 1729453183866994784))) (node (node (lf 303139) (lf 117660831105078) (lf 1044931879163985968) (lf 303139)) (node (lf 1663171) (lf 9371756731943835041836) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 1130531059349127182) (lf 827459) (lf 827459)) (node (lf 3424565) (lf 1044909887320686600) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 7305586270103599759372) (lf 1204363)) (node (lf 1026919682161262724) (lf 1135012667535679552) (lf 1044943972181147718) (lf 1026919682161262724)) (node (lf 5839069255) (lf 116559775957036) (lf 5839069255) (lf 5839069255)) (node (lf 7852597349) (lf 85222083985428) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803497552822404) (lf 3211625) (lf 6493929535256949604372) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 17046986878) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 116560312827956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 138554371817700) (lf 1107975678689460260) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10035389090457605750792) (lf 810737553325326360) (lf 129753378816036) (lf 10035389090457605750792)) (node (lf 64324987412501) (lf 774702703892070424) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 9298113886230101524552) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 1130534361642156102) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171532435) (lf 963864889196724268) (lf 8707610890496253411364) (lf 118208171532435)) (node (lf 499757) (lf 900806791724974110) (lf 499757) (lf 499757)) (node (lf 8389402717) (lf 74775381630984) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 108860778528776) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 7674593209172499939340) (lf 9463472261)) (node (lf 7046832167) (lf 116561319460940) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852103) (lf 963865983540707374) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 1130511268676403222) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3252619) (lf 7231871355800711905300) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 86871082516496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1144019866924613686) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 1130534359494672422) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 936845489248256136) (lf 10200834072) (lf 114361021104176) (lf 936845489248256136)) (node (lf 16443154581) (lf 954846689523843096) (lf 16443154581) (lf 16443154581)) (node (lf 103367511432038389123694614) (lf 117661971955796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 138004682096728) (lf 2089211) (lf 2089211))) (node (node (lf 1261056275853246472) (lf 11678277678) (lf 9002803832771928522790) (lf 1261056275853246472)) (node (lf 4228309023) (lf 954849988058906654) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 936833944040112140) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 6494001586253917896712) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 7305586271203111387150) (lf 2617368583)) (node (lf 15772016811) (lf 963886881576763476) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 7896161322331974303790) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 11812167728) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973575) (lf 3441023) (lf 1044916484390453268) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 98965710602256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329702032) (lf 1144037459110920246) (lf 123159329702032) (lf 123159329702032)) (node (lf 68727329169461) (lf 1071953478740197424) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704425491) (lf 864780749256523806) (lf 13288276038) (lf 5704425491)) (node (lf 499763) (lf 10201169944) (lf 499763) (lf 499763)) (node (lf 48933972287513) (lf 698134917183275016) (lf 48933972287513) (lf 48933972287513)) (node (lf 115457138711704186634616894) (lf 1130534364192292972) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1288063580368977934) (lf 12080144436) (lf 8781532981377116962864) (lf 1288063580368977934)) (node (lf 11806492703664705601584) (lf 783720896786710572) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 12986944728738600517712) (lf 738675560569667598) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 882780299661443080) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1140924423) (lf 3490139) (lf 8781388847497343172622) (lf 1140924423)) (node (lf 90673421238059478307602444) (lf 1135024762163740739) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249731208) (lf 1144013269854765108) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 16846274670) (lf 7449976939) (lf 7449976939))) (node (node (lf 711647915559436422) (lf 79169938022416) (lf 8707610882799672016918) (lf 711647915559436422)) (node (lf 106114751766673) (lf 123154966773776) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135158293) (lf 116561118134336) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 1071964473856475204) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087250813074) (lf 1134993975838007326) (lf 1048664) (lf 954862087250813074)) (node (lf 1564827) (lf 7084324430306089467934) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 891797947497889800) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 6493893499862860808200) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 1597494) (lf 891820484265033796) (lf 1351843)) (node (lf 55531042086981) (lf 11543167020) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1098963530759962638) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 1044909888931430408) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p38709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a2f7c5cf0bdd202e46d880b06dd1ee63dc88af0f394e360a281b32717140c01d816ca71306dc2828562a6e318c49b853878c221afa9c2c3f50cbe11ac2174bf584022fd228ec1c1013d146628c857d0a394e0e3c486e4a6c74d8c98c441987e610629c0c6010d7d21ce1f9804b082d0cc619b8331071920a64148503119221cc2b3537f8cfe1a629bec2c725a54dee306860f00510a0e1618283015e09829bcc71b0c354dde02d93669187118c33d48939192224c2fe47198caa0fb49ab853510721c6444188c28f131e244175375a646022a9b9c0ad024a04029b8c6810d454dbe34086bea6db1f043e65323a64620a29b5c03326314da633092d4a6cf0fb432a852908494d961e985d703dd4d8e94c8834a6c320e49aed35d0ce94d7e14680cea6bb220c452531987d618ac28084088a970fd423293188a9315242c2854aa56701e4959535b89d6151a9acc50308111b061f986c0a6af195429a84248f3f220c3cf5355802200340d15353801a0692215c3f508554d46039842ea52f16bc8cbc5cd0bd52fd603c9296917b066c2ea85468e2b17f438a8893119222f20d5c39707220e4c5fa41a7835600640d350b5a32e449c19090b4a69f3e0c7d583211f2d4d360ff804904314d2e0a6817a8d5316bc2f546a58d52180435253498e6a16a405f92f90d2a09ec9a3c8d30fc722c43f15345898a2d7a3f2c8250fc94d0e12882bc83e30ddc1b885d103e14d062628d38a67f02b4067533da4ee0e34369831682ab072c0aa8596846b19ac11a44a1879212822f9c3f30b5e106a2f8c5f30af617c299dc8e5102b0dbc4128814a6730d3499bc8df1007231440153358ba217aa999c0ad019913b627686d4a66320d445ac8c911694cbe05680fea65b080c12c8028a657006c30d532987da019421248b7915e22da993c37707120a52992c2010cce186a991c8c90f3520ce41988c70f314c8600c931f803e03fa98ec25705a94c6e28488d110c323144305319808a106298bc3b707b54c561ca83dc880f0fac2035313918e20ca988d311262644c411b911ca627091411f9112a62344548a1823b22514c3e0b290a6a61b0fac310844d080d4c2e3818752a61305340be530783de0f4c1e78104a60b12042ce849881ab175c1e9876a81a3034400780d4a607133c08e52f5a5ea1782980c3bf0312078a97fc3c301d6079297ec3cd0e7e1c6c3b44875876e21d297dc6ff0dde186a97cc3a10d2a1d2a97bc5e325eb0f7c445888d104107be0e581ee8eab1cfc1e685cf0ed2198c1d485b10eaa1a040c252f38b9e4bba250c25705f20b6a24dc49b0ada1282978c73d0b661bd43ab52ef8e7e0f343b552ed8a764bae3c787cea5d3160c2bd81f08d9f34346ab87711aa9061639e87530eaa1b3c31c861a82ff05fc0088184814707fc0218641067a087a050c0a3001a0282973c06901411e0602784148eff002c3c0877e886701dc21952e58e7e1c6c3b485850da94b8e2f1876125c3236444252df91121ef646287bc88670fd42a0866908654b761e8876ca5b718d420952d98c6e19ea96bd2c30f394b561008232a5a70804330823090eb0e5c1ef47858f0a21d42b1476d8e7e1db2968c3f303fe014401452cf88c61f5a966c63b08351e263c488b89bf737f46fd8596a597190c0288416a593220c41752c78a3e158a962c4670faf197c96047b78a062d523c6c78d0fad0b163c687b68163073c05842c1858a0b041c652c3915e21d2216c3f508594b061fa842ea557080495552b387ea4aca95fc76f18594aae11986610cda11ea3e5d2ab0f954af635582daa57712d495cc7910fa1495644285e290a3495442852b78d021aea95ac73f046a199c335876ca56719b421752b18cd608ca957c20104694ab60a681a2a557236c44252a982e205d401452a78cd24a961fa8432a5470fd43368432a54308043368234a53f20ac3d2c8bf0f494a761d483e89097236c42548a9905a1ed645787b48ffb22fc45447958f2a1ff294dc73d0ea94a664648828a52f19b41195295915222fc4155293910a219e46d8866a5074a0c43352918f82221a3c8c79110a11f8646787e08f2f1e5c42584baa51f2334443486f911a21ba3c7c78f10d5201e437888d100d213e40188c5109d4a3641488c910e54a2e3fb88c50f851d9e39f8766a513072c0e780fea50f1fdc46288d0a50b198c35d528391b61fca940c25705ad49fe30586110d7549f62ff86010d7549ee3c988d4a4f302cc346927486bf0d7c1a65277840608141c6527584ae0a6a361c7350d8549ce1da9256a4e349641ee526f8f221ebc08e526d90361f0646787c0a4d703ec0f8415582aa07ba934c81b0feb233c3fa526787ee0fe42cb526589c614ea931c32f24b949860ac86d70a2d497e1fa866500ee10ba92ec25707560e3292dc5ad03a94966466881aa4af0c2c1a646c38b5a1d22360c63f0831041636086090d85040e0818017020922461ed88238f2a208a3bec77d112217f292ac8b111c11fae45887ea8fcf236c3f35253839607c2928c4eb0a2d233646788cca49f2064926c8db0f95492e47187d3911a1f4a46cc8db11b149261ef924791b2236c40c47938f261f1a922c0bb03ae490e08e87c1119e1eb21f1c5bb0bc50f861f1835d07c149062d0839503a9179e2df83b903c517962f385690bc948fe34583890b2d) (ReplayFast.packedGroup 6 0x51a63c884b4a8cf18dc10d5465843608642ff800d255d518e03b842ca60702fc07082e703ca4c0ca30c7af0fa1517e2818567258600ec4169402a8bb18dca2dc043043922c623588b0918718d4461415182a200a20a7c14f062d4e460379391035951662ea81eea8af0af43f587daa8ab173c3b4545380e64ee2a28c65b25b1513e19d817e9983141c66048c580e22312a26c80b0fbe09ea9c3c60b270d512e0178453280550d63219434a85b0134a1654498baa494aa23c6d1062d511603a92d4a88701343208341043d51062618b74a87f21a429b543d80961052a1dc64300a2106aa1cc68904c150de19e821ea86b014420c5373858e4dcaa19c63508da21ca360c04f0d8150c624e942f908a215aa0dc635283550b631b942b8676087aa14c079259d509e03b87d6a843197ca10542588da19eaa11c7310a3150862339350a83f197c33d541da83a4b542ff821f05830cbc160822ca83b0a1c19a8218a837118c20b541985020e32165c2cb07ca0c12a0bc353060d5056419808aa827143442cc86110b15046320821ea81f15ec2a3540d8bfe4b02a05c3ab24e9065e0cb8156a81301a40e2809ea80f01ac9b454058c6e08722f5c5850bd5500e2818408a8031bf428c53ff8c86087a9fec37d05354fee321821ca7f30a2410e53f7836620de212852b0f0b1e1441b53a5828a029c01a93a4a7eb01a40e2809aa74b0fb49d28424a7e7010c10c53f180760fac0a288c127194e160369384a7df0114238809ca7db0b3408053eb803e06a2462c2d3118910960318424a7d31b1c98c871710f620b29f3c5e1101e221a288c51108354f96304869ea7c70f2c1f453e18dfa144a9efc65b26dd4a7e31380a7006e09c4062929f080d4f762c28514a7b7123c9865117a22e4192985d3670a524c2a9ecc5b10e9d4f5e30e9360a7ab187433a5117a22e4194036911909564a943329120a7a70cfc28953d190261efa414c82910494f3e33292a4a79b16bc28a53bf87a64d662eb9252a47f00dc91f4cc18c5610225cfcb9f177206246604b9f831a062c5cf5357808a18d420b5349879e07aa985c83725861592982c06b118d4be62e881eca22f445c88c46c18a221b0295ac06d085922c603688b0a4d7175c0f94e939d223a4c2cb52458c6219ea91fc4912619445e2549116a0ff18ec20b48db8ba2494a467c4a9094e41fa464c5850a2d231e16488c58cce4aba460c7b5001522fe33684309163197c21848af80ce4b0244dc39f24891c66031871891330e849a4489784024ad244ac743247d223603393be91170fb49ab48838e6a4be2440c73d26151d563aa92f290ff130c982474d8e6a1d32108c1f70421100e1f58402880b0fac202440b87d6102a43ec3cf24d51d8e39b87628ebf1cdc3af475d8e6e1d723a4c7350e911d2e39a874a8ec31cdc3b0482588a24d62404c82510111f5641287d48f9320943e44811911a2042431c88d1115211e4468862902f22344234783902e1e0a3c5c8170f151fbe40b87ee8f43205c3d047f191061fc23c3c8830f0d20e644188388f4f220c3d34845916221123ecc8b10fb11ebe45887ae8fef23143fb480f919e203a3d8c8cf0f61210646788409027236c409414b91b6052a3ffc8db0ffd0c46457831090f722bc4604255917e095242ac8bf10a91e8e46487a2901b231c406477b918e1dea2fec89b0bf921e644c85fc90ef225c2fe485b912a17f22bcc8810af1216643d857890af21f42bc481390ee15e2408c87f0af1203e43c857889d3216c274480d90ae13a23f8c85909d10dbe409836e8fbb203c1b747db90220dba3d8c80d06dd0c463f8831084ab1f6c12a47838fba09520a5c7b10295002e3c1800a8ef71dec00547878f0e002a3c5c78b00154dde2239376a6a30fd49a844ed8e8213b297fc5c925fd1e061f98780a5d30f2c97452cd87e64b3296dc3f325b54f2e33092d882af07340ab46d58e821b52130c20304c11d9639f87648ed31cfc3b4476b8e7e1daa117c201045d12161fb8484843f07fc10f421b83fe086a10ec1ff043908b6100822c882b0fcc20a441b87e6106a345c7430d151d4e39e87528ea31cf43a8474f8e7a1d3a218c3f508610c5e1028316843307fc10c41ed839607b20f9c1cb03e507ae0e581ea8eaf1cf43ab46c387461b0a20bc3f3082d104e1f98412a79301d4958539b8cd24e6a9e3c07526d10a0e1018282a6fb01c49be40d58e7e0352950c07925414b2e1f992caa78b13d42b353c389d6150a973c12925cd0a7e0ca8028846301ac10082c704610a6614c8375053d4f0698c928d0acd4efe094809aa77b19a4960535980764d629ddc06d2773199496053b78d021a7a9dac63b10e51f1e3e3836f111a204a9d9c06b046708043338232a763221c2ef53af80d64ac29aec57d0a8520be9ae882ea75b06a400f8100a757187c33a53a98ba64b72971c5bd25c54e9e04d800f02014e963bf8834a7470804335822ea5630804958485f919e217a9acc3eb0c424d629d0d26d07b110961f68424a73f01e4951468582a2165a204c3eb08110a0e3428282846b01d41008234884b14ac212486b8af221ac462887aa73b01cc952538f838e4e3a9cdc3f500ee150421853998cbe10be1fa806d085d4e5e32d867a914f232445353958c56141c372539384e2189c24a937ea723007c083538f8082)) (q (ReplayFast.packedGroup 6 0x5a417f83a724520f2408283cb06fa13d446887f909aa12fc19480b30262049c0648415097613eca3580eb2536314c14983fd235e477c1218fe489f7120484784b907fa2134693884125361a3424e43298b960a5414d868d09f60ca424084ba86531cdc25c884d065212ee94184ba89f7035ca35813701461d4a194c2070fea2104407849707fa13f427d8d270ea60cf4648830b065123463fc8169074e0bfc91484d5097e16642d785b114c6126c1f48d471a76349c6ac8bd710860df42e3848107fa51ac25c884d1082125c86b84988ff305a41d382ff2452135425f92050b3216bc531849b07d204141be87f906aa43846588ce31a920c2c46850e1874e172c8708ccb18fa33446208481073a1b7c0b586b501d612e442687c10fea076419680b3040e0a52870c3a706b205fc9748c91193e30dc59c86b502ca4382974c30b25d143862af90e0a5d32344631947316cd23461ce86df02d60c9c3fd87f70f2623440ec874d21af02cc346829a8ff304145ec8ba7171e1ad41aa8bc309020e8c5de8bc707fa2e6418586df02d60c9c3fc884506b24ba40bf90d6a95b1ad43b0520586aa05a41d382ff2452135425f849b221e0fa41d992051a7a34a467194ab98e22f6424080eb29124a0c6a854898b92064420f92bb03cd48161d383e9076648a4a559283097652245d38bbd171e2f3420f84810b8e1ad438892050965522625d83590b962cbc5a18b6f09021ad40758191291212e2a55c3a707d20ecc2d6928329562e641ce81630b8e52b2a55c5cb29561f343e787c10f1e52bc1ce94b182c60752a57c5cb192231f46528189083e1c442ac853ca95b07543df924d10ce52ac5d38bbd179a107c3888559031a14f2a55d30103c6062c66b54a9a50e0c9aa53c76110a212e2a52c4eb0a25526e1be8296a5d30fec974868d092d4ba61fd92cb093202cc14c5229879a0fa2902c8510ec512ee69e8ccb1a32316c6998bc3077e171c35a841f0e2203ac3b188510975443e1e583e9025a236a531c3cb25d204b41f4416986aa05a2421c6b518dd1d5637b875284a72044471416989aa05a42d883a90ea64a6c31c86a30c26185430486810eaa094c24d88431986338c62086b50dea334420983fd250610ac66b841f2409210e26a81690b620ea43a9929b0c721a8c30986150eaa094c34684bf14c634a424086f50dae35242d183fd2506125c6a888430aa2138c430850894c705a42d885ed0ba20ea43a9929b0c721a8c30986150eaa1844304949b25061ca426a842b0936094c340868d097e0d645318711221d298e6118d21194a298c69f510fa94a069c9148d1d28da2d645cf8553221d52966318be5186e314c531c0c314c5526e0b483a90b62524637a8752a6774cec3b152298d6a107c914546d8d6a314a24dc2fd04d30f241f442538dae332c64c8c191a7a0c2c12987f30ffe526c2f6416989aa51b40b482691996326469d8d3d06160e6439a83c10936094c3f987fb0fee1ffc3c988d129361de469785a50e9a5244405826b03b1527e2e3841f0e2215442718536a9370f042e885cd178634cc38881910699126e36b86df1a5e16bc3bc85850b9a144c28b804f082e180c2ff86350e521cca134c16928da120424d8caf1ab2171c67083c10e6e0e6426a84bf0b56030ca4d8d470b5e527c24e849907f609a43df81d902b2528e28a85850bd95286388875e84d316bc67083c10e6e0e6418588131016138413485150a26056436b81d925160caaa4fc5af0732338418584d5107e2124926881310161f24270825103b231bc0ac816305fa2ddc28b85150c7e21cc20b8093026e072406b80f7030e079c5eb449b890205a4a3684bf0e6a16a434a83a1293e32c42e380c3093a20fc424884510261f2446984e103b21d3427f86d7193e16bc24d549f87421a542d4848109aa12fca4d949f0e9a234c42280c30939527e24086d707421a542d480c3093a21243e481d902c60d645b385af0ef2161424d431d863a202aa4ec5af0ef21614289548f8616202a941c5cd0bd9126e289851707f60564a47849a94c70ff4a4b9485093505a61e685cf0ed21c1c3ac946d07aa13542ec84bf0e421de49418481293a351c6688a6714c605a464f549d8902168ca4d8c91195e32941fe87350d2a1704271942f092d526e2d1839929361a5436f874d11aa1e4ca4b549b8b46349c1fe80c3292e5266a428498a92f0e642d180c3292b05ac0ec52839996346464c8d3b1a660c2c20f85c11a5e154436f84e304a64a0c29b549381ee236aa48c16b0fcb34bc3bcc5af0bd9094e1cf8209064905a610486950b520e6418580c3093a20fc4218849108a1ffc3fb87e511a60c8c13e888302d205741b382530ef20d2c47382250efd523ea4281d8a91b03dc16d548ba4fa4e5aa44d2b903cd51b626a8c19097e2ffc5f9830b090252245c183cb0ba2494c0f780f701ae061c5f283bd04460d24402879128da4bcc3b486ab097217043908c22a8db30bca3685c7097152265f98c2d073a16a4608835917fe2fcc59180890312058c0ea87bb8f7606e2a43c49d290b21143e254838086027aa40c86f11c551fe334842e902f205c46a547d8c82086aa3dc8d3108a12723ddc7c10f7551e628b94778a2651d6027907ea8e7058c35a90aea8e3013410c546f81862e0aa36cbe50d6a30baa35c0eb18dd) (q (ReplayFast.packedGroup 6 0x9c46ad837707120a6c4a9837f04220b6c73e802b039e072c6bd86272726125445588ad17021e9c96487ef081603fc054c5a701ae0a8408480c505ee02a41dc83950b9207943e687c1101e13f40ea4be386ee0e2414d895306fe084416d8045008637245f1812b2a5630625f1c1cf03960e241bf821101fe0b6a3c6c78d00a201146b8478d9af6010c74742119b1a395c1088d8d2a4e090c12292af0cc23622108c2111b5518a60e781cb1df508464a9837707120a6c6c68e7d1b9201141088e8f092a2f8c1568e991d1508460228245046e084424a8ef725a63a9a108c2370c52010433f802b17c61a6417588ad158a1e340498e9904222c7c0b18e109d73041c6fd4d8d9cfa073c0e692d112a6010c1bb8389053636346af823d1b5e4abc33082491b8936360e781cb04e2363424a8be31d32041ca9b4e9997c6162c1bf92af0cd61db435a8c1a9b1b35ec11e8ea7255e19844c4c2491ded254e1bb8389053654cc6c6837707120a6c0e6837f039e3b6c6e4895305ae0804a9849539b9207340e7898912a63d741568eb9040200a430692ae92a726240e781cb020e07340e79537040200a41f989529b933a64a928dc89d3309b41388e98aa6f54dc15782ab1d7954de2ca858b0b0616446f082ad1bf554d60e781cb020d3b6e1bb838905363b6ca9b8db29b1b0ddc1c4829b1b1a3b6c6d995352a6f3a3413981cd039e54b424984951da23b241f980290402181c751841708de35de11c8d76aa6b0ddc1c4829b2a6707340e795349b1b36341bb8389053607340e7953304de09c46d69535843a07fc3028028aa670ddc1c4829b039a073c4d29531935200a2a97c3b907b954b60e681cf132a265c014552baa56124c2478db6aa5736fc24a8eee92a7072c4cb895301d637a424a8da2aa533d2c2389527aa4e08dc1218d72aa4f3a2c11e8d709e973d2c122823f1d153d2e74b82371d693cce09592889b1b07340e78dc91b1a00a40ff8e9904da0ddc1c4829b134936361bb83890536363475c8f33046e3a62799c60504393bee09580fc9b1b07340e7820100521814a938dc91b1a087474c4d8d87e63bec302866704da265c2488f33048a3d2c121867b08e63632a93d52704de26a2a93c6052a4e09c44d45527843a36b24c4c1cd039e26244c38028aa4b09bc6d6552383160782440c5b3075a22023c2c5290f0a4d9aa90c33d0435547e06181d6aa3b130c2ce80c303ae5214a8746398c7618e4289551b8eea167c938874a903b200c40e55198e86545e3438596aa2b1684a58540182f25002a89c19f034200a2a88c5bd0e6e1684407550f8b3a5322378c6f10e02186a090c2f101060482a86c47f08ee197c952550b8b424a1aa84c5d5033607b2a83c4b510db1e4443655058baa066c0f755038b424a1c94885e0aa03132c2dd94ff8b424a1ca7ed2910bc553de0f2827f8f96178213cc27f06c209e2943c39f0176075a5d9c5bd0b7e2eca905d20b1fe610f490e51b389c6154c286519f87260b94a7b4fb99f7246cc120919e865b4a1c19644878aea121c28554fb8dae1432a7cc3d105bb1c842e9876885b30b741be82d89107167486b8882a9ef094413d54878902521aa7ac4e3102553ce27b8812a9e3208c2bc54ef8b9e53b61e8876aa9d716c42f754e9a48e1d7aa73c5b12535539612882e71131538e36f8326a9c313cc0ab546d875216c4a368752a9bf0ea494d41e78b960f1c38881e6a9bb01c411654db878e172c3b054d98fee0c92a6bc63d04394af6132832283cf06443b1924b03cd1f7e06b92bc84ef202c3ef8276a9ab01d411654d38c7a086aa68c7b110020d22a67c7d30fd90c6e18d81d8a99b16bc94154cb8b52220aa57c6df295d5326240849ca98f1e1c43c54c587761d7aa61c39d0dbe1d22a60d4810a7552fe2408812a97b03240638028a97718ec20c43db87b649643a554b9875e16c43a954b78902125aa5ac1770a2d52ce2e785eca95f0e74a548748a9570d34a4fc8030f9d524e333822ea90701c416d547391b21d828dec239237921963e48864a8db0f342e7872d0ed109a61d382f904d151ae2758544a677088c1a552e982d217c2902c5b12505477e24084b8a35f01c4014510f89b217c2870c7eb1009435e46a88630bb904f609e8141052a019ca41508f80ee4ab27f2d2b90971298e9a382768fb70c2c11187db0fd60ae2468c7370e220c2c99d48438752126a3fcc3cf292513ee334842a865303ac2e487370d6a12e442688530f22203c3ea88e103ce14cc3b14169897e05a41d382ff245223441948ccb19c6120439b85c70b56126c88783e918822e9c1d980eb0d6a12e442688530f22203c3ea88e103ce1d8c299928319ad0ca60b483a711a20ca442187f905fe135427d48438b56169c697432982d20e9c46882ff09aa12fc194849b221e0fa41d988431a5e34746318bc7090203aca4492831a7d210e0b483a709aa0bfc3fc88d109f712fc24d910f07d20ecca488d3b1a4e31bc5eb8481250603aca448d4e865305a41d382ff07d223440b483a705fe48a426a84bf07660f241e583291a7a52ac69444bb8b8e1204a53432987960f240b483a711a21fe426a84bf09760ca45eb8bc3177a4a6c24083fd0d1a125c41f8867293e4a0c5e644bb874e51b4421929b0d1a1ad462d848107fa125c41f8867293e4a0c63343298b96) (ReplayFast.packedGroup 6 0x4b4473185830b22124472c823f1cee50b428a8e731c1a140c51f415f87120dfc0e781cb255622ac5128f0f264a3cd40af82d7020e12c46f8415f9cba4aac6e488ab02be1984992838906fe4abc77d82da944b289477f4eb99d7236ea77fceff1cba372495588ab02be02a41c481cd06ee073c6af8d7f092235ec968829526e23cba77fc0a91cba372495588ab02be289477f8d711e66196c0ff8a4d2a8d3bfe5128efe9e673cbc6bf4eff915635fc77f8f2f894e364277fc3770712081c14a8e5d0152372495588ab02be18c434095310d413ae62538dcc944b39741218e5d25563724455815f015216541c483770b16160c2c88a25052a3a4c25393711d35289672e92ab1b9222ac0af8eb9039e0734968823d144a3aaa75cd2ab1cba3724455815f01523bfc2c5837f094e12a475c86810cb64a7a75cc5950712162c1bf85830b22073c0e582d71d713bfe0e781cd25a22892646c4a71dfd289623b93ca880b4f1c726415f839a073c0e58dc51b123cbc78b802d1e66110c1f6805b2a9632341368e9703fe4b4423c8ef7144a28a405a8029009a388c0af879b011606bc0d8953482bf4a643bf815f080932366e28d891e5e3c5c799954b00b6110c01681cd039e090c74b81ff25a211e477b8c0f145200a402682131c4632340b1816b01164c8c202554b839a073c2488ef725a22252374c6e90da95526100954691572fd445555458e5e151a455d5451ae64aac6c18d5f1156197c05483f51cba0e240e6837f0b0616440e7952703fe4b44a168d7b1ace14546c284910a06551c16b8d91055a315aaa3c631070a1644340861b0e621cbc36a554591564aac72e81cd0b0616440e78f33047a549c6d78eaf25a250b475385151c223ac4248850302822bcaaa0c6e90ea554e67578ea71d1612441368c0e9157372472e88ab1b114aae6e492ab1ced54d69aa8e46a5574c9472e80a907120ddc3189539052a4aacaa295411afe36441c4837f0962358ca9a92d505ad55166c881cf039a4b441c4837f0cc2197c32e84fd1ae60b5c02682ad1ace36646bf8d7b0b16160c2c88d850a861454281852918bd4aae72e92ab264a551c330865f2a89551e72e92ab07124c941bf82db015218c4aa092af2a8b08f4aa1cebd1d5612c46f0554188ce19eaa9fc2d72a694aae1bb83892a720a5499281cf039a4b441c4837f0396041c16b92ab27951e162818784aa7b0b94563553b99824dac70f553981521a94a98c3770b0654ae3988752aa4b00c40168daca7a7005430d53259b924c9473b537b8cb61aea992c65b01521a042c5837f253f1cbc7774f5d8a8614a453d4edb9db610f42298f129db73bac2238ef29d93117422a8ef29b9339741248dc91db639726e4cdc9039a073c9688ec91af611446c24dc99b9239ca799c119022636fa77dc14125113bbe3b486ba9b9339740e681cf1b923b246bd92d11db709146b84ec984923972760c04f2695372672e82491b913a660e6804d02f937263108d5f006e091411f8d711ae6372441293191ace510c6ca4dc9a5623664325882e9abb1a049924d5b84763a32609c1cd0b0616440e78ec917c6385428a8503036624dc499802897c707342c1859102fa4f4c0bd49898a8e4a924a9c6090d4522b610982948fdf14043c247b99da60fd476683f31d92162c2c185910e621cbc77185131dce150c280852914bd13f60e681cf26f50bde7668ed1095237920c9c7b9032502a60548e5c85a7045c2488ac4815339ec4a9837707120a6c2c1859101520b4c17b827109fa011402085150fde0254456878d13123bbca9581171589262623982451ded22b6138849518262b144c4810d022e37547998e1c8fdf16442c180450082145417b8271115a125460989891c3e1fbc9dc8e189313140c73948ad808a398a3f7c439181d13f61698d6c881739a421d8e7685ef357c0228043008237246d682451b8a0bdca958da71b6e160c2c88dc10a2a140c60942f79b4e36dc2c1859108e64b146dd8dc10a2a10e42818d1c85a736ac054895306ee0e2414d82f7081613f43f782491bea54d416988ab847a3ad23f7c2490fde3bdc028889584863a5a3f7c113087a084227ec4fd04923c5a3d3c49508aa101a27ec2710cca4b042308989092a3062205c2f70816124c1248f2e8817044c138807d06ee0e2414d814115890bde17b807d2a4e09c44a9837707120a6c0e685830b22073c968804d0c6e548428d823d1d4e384476084950a0e304a17bc0a90cb64b52108c495253d02a64a98013002a0ddc1c4829b0b2a162c1bf8583070a164444a821105ae0bdc121824909fa02a474d840b1e9d13f61c285911b5a3714205c6370cc24ac46ad40a98b0616544a9858b0b2222541c4837f04220b5c17b8243049213f416d802b002600541bb829b02262f8c73b80a9092a54aca108eea815319841388ac501522fd477540a984e2072c5c08627272622ac45687a725921fbc2058407015210d49608d5c97c72f8c77b86272726125421e8d8d91564b242034be384e219841c28591278e4ac45f186371ab7186ca9086d497c7162c20e85910a9a3a3c7198e9f092a14d460a44fd802600541c2859100a213f474b42f787120dfc10882d70b06162c2ca8591112a254c0098015070a2f8c17b83fb0f1a09146c484fd8cc218d4958861b0e621b5217bcbe31abe)))) (q (q (ReplayFast.packedGroup 6 0x7145f18a2504024ac46d7854726d213f445f840b1c5e39a47398e0d1cc63a04031878489fb025c27e92d4944b023c0e2858b0b222b3c512954511612d963968546959f2f8c5679289024604a40544acf97c6023c0e283890b160dfc5128c130132025c27e8acf16ca1cbc1ac8769060a1aec16f4b65959e13f42c585910a8a0e241bf82d50d7e1cbc5b24c139826024c27e9244982718c41c4837f013a00fc054939705be0d641824be3811e0714033806b00da2f8c512cced144a18a472b4be38b1616442a2838906fe36fc39782df16cb2ab4aa18b651bda3c8c78e8f13056e0d1c2968c3e96cb0dfc2c5876d1cfa12c46f98e030a560d1c61f86b519b52ab66eb8e4109623932047c08f039a072c7178069034518a60218ea685a718c4a0f408f811e01040228e0d1cc6160c2c885151ce6140c0d98b66827b162c2c881870a8a160c28a8e6916ca39ca047c3770b06023c09e82d301362b3c314869f0d460beca9584fd255e2ab2314c1cd039e18a2567c1cd039e184c30a802885a701b4035808f1b660b4c556ce57144b396411d8e7685a736fc512413d811e36cc55682d300ce01ac036813d159e061c2c585910a8a2f8c7088237222d2b3e6df806d00ce2b3a169caad011e36cc0c3858b0b22027c04d82d30246356c09e846b0a8a2f8c7089117046e304c7694d5b89fa0e240e6858b06fe073c10092b1255e00a416d86131ddd2ab60478db31ab6027c6d782011559356e0c3858b0b22019c035806d027a36fc397854d222e2b3c11b8eaf1cde3782567ced11cde379209ecf4b02792ab62389529027b3b5c6ad8ea2811f36cc31e80a3043e3a9c10e833b052602a4035808f027a33b2455c51728750bde33186be827b160c2c884710a2e52ea047c2930152019c036837f071201ac16a88af0676028c2c185910a360bdc6dd8dbf027a54dc0478acf155a37c44554dbb815201ac67642f78152019c03682f6827b0e241bb813d014136ce6d98131026a02a4047806b1c1e18f410f833b1b75383e1bb8583264e33b4318867b0e6218243a986a09b7736cc0988135015201b4035812b02be160c2c8863d0146087c28d80a900a6061c2c585910a8a38440fc8e7306322d946f68eeb1c3236ec05393f096cb38345b28e629b67057c0c3858b0b061644050809b086a11cc234805300ce01ac2a28be30a2a3844707863d1d4e08741498db31dee388c78b8b651e6d36ce0fc864f047e37946d98ed31d9a4e9470a4e0f8b22160c28a858b030e15147078eb11d222d9474a823b1e6d3a4678b823b1d213ac6747823b1ded383e711823b1c1d3a9e14594d69c2316442c185150b16061c2a28eb11d563a9c7088b658a56140c0d98b64a5a3107423d52ab8c8250da461c65f11854a7e1c48377039e03340688049052d3cd6098803f01393cce16681029dff0b1c77f4989a78e19842c5859100f22622797c5cb03c93c3e00681069dff073c0e58071020d3bee2d683a30e953b1e774823d1d8d3af676f823d1d793ae692783dc9be339bc6f84e9990360f62737c4ab09523c7270ece9b048e3d3a6f8c5950b16160c2c88df11bf6129c6f64dc9847a378475e84ab1d5d33b672e8e77047e3962662ccc51d46092475a4cc5847a090476b4c5598aa33b41748ea3044633126dfc01b003a196caa348c1918205b26d6c48b102532363339548919f1c842a148af815239746d5810d0226376c0338d6c8c531814303802882bf18ec022846f082d02a60af86290152397412280431cad18a60548e5d047e13f496a8e588817102c73140a99cee0b4c0af8e5d01520e241bb837f0c6211cc33d865b0cc213f416b80430c520a54a9b838906fe0b5c5f2837706fe0bbc1f48c4a915713d40b28e991c390b4e45582331cde057c4558201039a073c169804300520fd451242d39cba057c45588af119e08046d780a907120ddc14a8dbf191a19b46d68dc905a602549604dc99dee09147474c8d9d72323424882d3012a303c21b844d1e2d32366468eea9b7f07340e78dc90051233e1318efb119e36fa77dc0432a65233e77d8bf5119d262695889889b5b36b41228dc49df7107475c826d094e3a6a6dfcdbf04da44626d1c661248922be1c4837f115619840af92af05b622bc512ce6f1cd2129c73e48af88d622ba455ceff115526d62329452919f16542c585830b2236ec1368e9291570e244558e5d01520dfc16a88cf2a6e4f7c7a548cf936a0dfc1c482d506ee22ac14a88cf130e030c4db48cf9cba233c455815f1b5e368c21a8f4b0b2a162c2c185910fae28926d7c1cd039e0fcc02280289b4739744da8389119e0ddc455829502be16542c585830b223d2c6d1846b144b28947554da39e9616542c585830b221f5ca9c8a25846e3a4a4dac8ab1cba36bc11b8dac919f39bc77f8a2506fe0e2477f82d51df60ddc45582951cde057c72e88cf136a368c2488f2f1e1e09b4607809505a53cbe797952c936b0dfc1c482d5119e07340e7804509fa00a430a89b50d7e54da797c26d1e1f12a46ef49b5aa5226d2467c1cd039e10dc6d1804509fa00a430a86bf2a6e261c13688ce9dff22ac72e8eff1e9602a41bb838911560a549b84eff87120dfca9f4efb86ee0e2445582950152372630286130d45368e2548de8944b12a46d148ab9cde057c72e8dab039e07340ff80430052) (q (ReplayFast.packedGroup 6 0x4de238ac3d324d51b861da83d886a30b941ec434f86a20d941a7467d8b924aec0f046578b82138ca83853882db1414190816c8b2b1884417936a8b2311a479a4511809e1442202c47127310706034814d038206a21c2cf7d046e3dea169d07d210608e47bf42938cca1aea146c06f020d07de00e932a839f06dc3db40a982d60594557408f88c241fa018c6650d7d00ae73d802b00622894662808f00a602a403c818f80622894047863d00a602a4006821f067a331403881cf049237d478b863d06ee160c258818f1e9d073e0188a25198a023c02980a900e218f4006821f067a0ddc2c18ecd1bca12c476f818f8d021d4c34f408f811e3b5c1238e8c811f092444a40318e5e07dc01880530152023c6b681cf1dce08f47628dbf0cc2063a0fbc08f0062014c6b680a900ea01dc0378dbf1d7a07dc2588ecd047a3aaa0fbcde5047a37820eec357034d073e047803100a635b405481cf1c7208f471a8dbf00f201c455641cf839e0dfc2c5865b0eda00c431880530152003410f808f1ada198419e942d0cb63af41c4837f05ae197c2c185910cee0d5428b94bb1d8e3b6c3ad8c54839f00c402980a9001a18c410f808f1ada162c1bf85830b22151ca168dbf067a1da428b924528760d5c0c78ebd1d8e1d6c0e780731c2208f41a38ecd0a6a336a0e7cd6d015201ec2338dc91cb9063e1c4837f00e20b6c117405380920a4a018c08f006219840298d71278e023c6b5858b0b221cc439785471b2a36640478d850a5a36742c58583248a073c0c78d82839f10d4233846d1afe35ec031888b007a4d8a029c08f006219842ca858b0b06164402993c71c66015c398872f0a8e3a5474e8e9f036a14b49228435039e119c2368e930fde3a3a0e7ce951d42162c2c19119031f17a42ed8d4a80a7090c0c7805307120dfc9d194832561014e1bf858b031e1dac7748edf278e38e40fb8661040218c41c285911dce262439886510eb63b342a68ee30daa0fb429a86c70c5a014a0c7c66104021ee4aa340538e2a2a2433e861a8063549c7518d771d1900ae73d802b031e00c40298e5704723962029c3770b060a2c02987530d49014e318828b04361bdc35240318e5e2624018828d1e3a023c6d180531e7a165477f85830b1616446fd8435031e073ca9281dd036a1012146c8c7003a32320eec0551b9a3d94085941526cd073e753800d26d100c63978bf5278e16442c5854306fe1aac3b68031039e3c4c7918e411e4e14b43ad8cda839f3bfc6d184350e6200c42588e031c0e375c6ff875b0d8e1c62029c1cf051a377c09984770096034a018c6611dfe2fd411782c90062014c3978e0309623c8a029c72f1ec900c677f85950b162fd4330822f05924b540068ea700ea014c6d18435031e18c41bf85830b221c1c3b681dd1bf63cf474d8e4d1e3a06d49bb803110761e84045810902162f8c6e641dd8cc24b5403a8053003a2fd40ee875b0e12395432887071e4e0fb444588350cc208041c285910e621b547508f690c3607dc316867d112507762c585910a8a0b4c0ee8f130a5a3542169cdd7096239020eec5351aa1063e047818f1dfe19846b18bf525aa35fc6df8ace831f023c0c78d6b1ae636142c585910e5e151c6cc83470a5a335a0c7c18f0e5e070c2c5859103964ab40d380770a85063e0478d8506ee160c1c285911ace063c0ee8d710e620d0c6ca85170a0a0c8464f41dd80a23a9a0c7c08f1af61cc40c7808f1b0a359c281803b07d635cc0fc86311b2a18ac98c8827105a22dc3978d990cae1b1c9ca86e10efa0c843a2867d182635c20c7c08f1b0a10d421c82d31afd00ae73d808f039a072c3c282070c7a3a9c145804d001a00ac10d8319031e07743c68d891b0a359c31084512806140c41687b525864e346b581a3035a06bc96341dd9cee090472c418f9cf61e1431e828b04360c64a908ea700a2013428c802b001a012410382e1011e162c1bf85911b763bfc95888c70eda151c3d988a9031e37d46f98dd51bfe37a476481dd26d522a67238e3d1c12390c7298e510c42512c28186c72705063e02a818f1e6e3bcc6e08e1f1e823b2408581b126ea54ea0c7c18f0a5a3d547838e2b0c42512c0eec8a92719063e0e5818f03f607f44ce896915060e7c0ee873704ed063e0c78e2b14b6374a0c7c0550a32072c6768e231c4e385c6d38ec90c964dac28093e907d6029c4188bc5031e1e2a676ca5b1b8a373c6db8ec926d61b1c3c44a5b836a015408580a727e23bdc7818ec927124b5c04547b38b1616442a3802b0f1a36146b38d5f1ad6358c6cc83eb271a140c0a280a700ba14b43d98a5b0ef51e1604787851ad928960478d6c8f0b023c5128db30f0a01e478b80711b5d1e160478a251b7633b46d98e9700623cdc0da80570b1616449588f550a8e1e146c88799011610d422388bf1e2d3646989937725463c5a3c2c08f144a36cc08487851b22042c6e28ddf851a03426ddc1cd0b1616440e5807527922fd42a181ac9b67091c72b4be3839e4d7a512cbe3144a36223c4c789272936be6ad8e1d096236466fa82471bbd356e33382c926dd33b672382471c65304e14586a097c72f8c75a82391d2d2f8e12082471d152b3e2588d90944b35cc11d8d708f0b073c0e582c701f913f60e0809a852718f4149821c881711d404e408f8b16164404781af038e) (ReplayFast.packedGroup 6 0x3854686519ba33646a48de8fd2a33752c412082472335529e2e394a691431ff445054e78b4e0e54a64c16503a9530e033806b05a952ee26d913e86670e0c1998296a96b1cf445480d50bae198c9334fd99fb2470411c91ac850b0eac1978284a9633ecc11d8fbea95b05948d954a1883650ec0258294a91305946a154838cce1af2380c3ab0e021a743a85461802e08b2a1bc0bd03a550961d1878ca83f0e8c92d46ed89e21c7437686d49c47388c35d4f958e2206347ca541989c62ab27bfc3c70b963dfca6d541586aa3432711c7430d02388aa01d4451d1a07aa9fdc43b1fcd4fe69269362850b0a141c653f1831a43da9f6c1ef00de494a9f4c8cb11b231529e5d12920d20adc8a353b5807e026a7e4c38305293ef67de8fc8a75b17141e38c5503223dfa3ddc3a30f76496a9d4c7ff0f7d4e9e03393a6a74b01a40d4539590060d3a9c6d49327461d9a9c4c2db27660b529c1c06b25a94e0600b80cc9d3f0f4474f5379a6aa4fd29bac3cf24b949962a99264a6e706241a6536b872e0eec3b883df1032236493753638b964c029afc5a909261d2a9abc00d04593ffe9d192a1045a01d42a44fbd9f7a08ec7ff532b876a0f7274bc1591d2d3b362eb83d31d994c9e1cb8748a64b0eb43aa53238e0e3312981c3951d3b02f474e878c9cfb396473e41d1a74207421b0c36107b13a7674e87c4a5bb1ae496e4e9f8d721adc74f52ed9dbe1e32972d36d0f19499e93381849c2b0e5470a52e398522f8c6a14d2d8b6634b296bc0bd24854b1e1be829c9a5b0e54696878d17c6305a951c3950f194a5635587071c314a262be8544a4df171ca56526b80961452931ce0711c946be5fa8548a33f20649268e32a0fb0ee47194f7fa496078a7bec7c105e63dee40d83de9ed308147504f65877649c23efd4db0fbe3cba7aad27b0f6d3d3e346940a9e971d0c12d838c9ce7172c739429f83320a7a7a0c06701393cf66f68c289e6f3b7c92d4f2787a6035c9ac4f23a4de1f4278ec5ad0e953c5e1e181e49e2723343a54f07839a0c4c92e4f038b5a0e8c78181d49d6b03ec75a4f03a4f61b0a77fd19f1def1f8c3e24ef381ae1c52777c21326653bae36387889dd3494c0568e529dcf4a5434c4ee38b924c0276fd26d07bd383e2d486951c1d3b6e3ea8ed789c62252769c3b707722e32768c1a903dd3b3644b807126b121d643a8ec990323b1e92692fe9d8b17fc9c04b6d81661eda58acb6d03222c5275ec4db08f93ad607c80289d6305bc014415583de05540d44b41968233540c58ba48dab0c5436a47898f123302757ca91151a186a755c3150dda4b92751c72127513a8618980289d3f0eac92e9277062a186a74ec8451c193a6e3e08dec9d2f1b5c1a14e9585ae3a3416d4e93a0ce419411d906e9d230ee41da8ba49d1f0124a024e8d80e24b52745d26d07c1224617988909cfb4194837824704763de471e90669cef0c541c64e7381c20792737c19103bd34b63c68d2c9127224c1a14e69871a49dc12d861a9cc7040c7314e238756388a731d0691cb303940718b8c9cab3ae49804e5383de494c03781009ca3493c1ec4e4d87560cbca0c4e478bae0f4c45481ef24a61c8403793ac9c8704547d74e4189b645d271ec06b045938e612b83ab0056498c14a4e159c2a337271ac307229538ce07185c903c938ae1798c289c4f22a417b80d49c470a5c70fc32f0719387645986e49c33175c1e9876c9c2f1ae430d4e15876a0f6440d87c10f1a34e2708c32f0539383e05f8e0d898a5322704c3b524e1381e41183dc9c071b0c6ffc1591bf71b5c28c4899860a452a448c3972996226446b8367112137d602493f89be706442e281e29be305dc28c4ded8b5a4a1a6f4cd7f043a010c23f489387060a7236cc6d91125379614c829d04ae0c126f0c2bd0fce20626efc7e304f5375e05f81209bab0efca444dd387864c0a6e7c73725c505b601c816c8b2b11742ca41cf88a6073a243c56d090d37361cb951a9b930e7ca8e482988a220a26e2c63f082537061e58a2492d316e44b44dbf8c924f526ddc2ed2a7936de261950e9b671714a914211821a08426d7c39b2961369e31a94249b3b04b49f64d9982a606a23f8c3f10fe120361f8880c89d30fc4274431183fa0c423c1c1fb0f0509560fd82549b2b0e7c6b64cc58b96331262ac3c118a91fbe1d687ee8f6f0e8c3db4d9180e24dca2c8c06d0b2136262d294c29b0b114c9b54cc180763302445c5b12965018e031888a9b070f2c46d487d839621f2288c63f0a2135fe02893fa9af70ea4a734d7788e24d5a45fc079117d35c61e3924d11b235c26b9c3cb2a0935c62e58cc503c61c1c0c385469adb16aca8f4d6b8b564e84a8f4d678ba217b26b1c5ab07ba49b4a8f4d5fa5964ed414a4ced8b96232c46b924d11b2208c0f294db055e21d2662c3c70ebd32362d281650746075262ac5c32941304e1c982f307b12f8e2d392868f1b16ac3c64acf8ee616f42f04aaf8b7216842f04aada5da078a08fc1e528c2047a460c0a7006a2302541c5c50316078a52dc5570bc90d7e1af83d8944b0bfc1f4499d8bc22626970875e92d3153c93248a98bae0f4c3b448958902168c2bc483b8dfa52d23f7c6f70ea11ee616b82db015a46ba3dbc5ad03ad1ece29490608f1b02f40eb47858b921da43b283b30d563f940f247198e3e))) (q (ReplayFast.packedGroup 6 0x33cca3e9567041249a405d9024a4d304240684d2d861649a2615c1530da50afe08494d31c560c1c67982bf1856548465590290412550a15fcc2929a638ac6968cf3057e08246544d2d8fc2035445494d31a5a33cc1e985d703961cfc9df81ef059e06541d8933c8da71b4c18b47e9861609441de82bd0fd2200c1a65543a69a4452a9bc30b2a0f0efc93454d386b234b667995371aaa2dd46548c291a5a53641d1956d01761f141b59506a92b171c07295e2a66f0f043889543266e4cea9f1c39b0b4e52529a0c5b30a2549669248c549c6b496498b47e19aae33cc65493410fc238d41ea82f507760e4436783af2922350c971d5b307b13cf61e095429c6b38d46864e73a57256ba71ac7e1074e0e6c69c878d0f7e493471a93e317a20f1c5e887e11ce609a46364e3587361f8469c878d0f8a1ebc05e82e105f2532463647e199e632a4a6995370fc204241ea8e349a5b3cf46aa47e1a9a60e441dd83d52a6e1b3c614820907b2206c3e087e118524b8c05d8d2d0dea564413c54d3a9a6559aa6cc2091851534ea6c95b6a8fb51f4a698750ab6f33cc61480bb041240ec9a69126aa4f549c0f1551b89b64462a6cd53719e632a46868c2907360824adb8d551e7a3374a8d87c306161d1ca6c55b7985202ec6798ca907360ea4a488d4325c605ac3e287c30fc61fdc13c82750d1a0dacadb556b861655aaaf8c3a9292157be1c88326abdb013414a55eb8dae57aaaf0c3970e9552a6a5495e0abd71c1c39955e99fa23f4c2228fccabcf0a8c1a451b382ce46ca9b9c7cf10064dca66fc3bf078e337aaf2c25107321ec29b9c30b26e5578e35a95aeabc30e743a6554d9aaa55346144e8b9d1636ba9a0c10909b64d048ba52e5a5ca38caaa0c3af2a812f4e1c88e91233e2f4aaefc30b03220d22a55ce9119e632a45e88d4b19ba38cc1858191295555e61d7838ca4b755e492d55dd852a1a04aedc63d0d3d57662e095aeaad70e6cab59576abaf008400d80fca96b0f4c39f81cb24ee52d494d55d5a88e574e00f801902015746390935aab9f4db46d754b58d3652d2ae6c0b30529572e3468298a91f0ef4a4755c98f8a1ebca64528ba51636baae3c39b02c6527c6d755c5808e05eaae1c39b2aee4a2ca71558bab162062aa8c3c72aa157063b88bd29f2b0eec7ca46f98a2a145c37c8416ab7f56c43b055bd8c1e185435d55bb803e004406655b9803e03323efd24d11b21f7aadbc75106571b5c19555438b86550a976c39525d9563692d86c302b25632192c30b064956d6abb927b1b1156ce9369576ab630e8c9314a93a96236ba509ca13152552462d99490ab5f120426284b8ab5b56b46ab556b82d655aaad6c6b518d956ae0c69338ab530e9c1f455a7876a0eec66f4c178212305aad2c26b10151f76a6c87dcab47136c81755a181c62eba6d9c0e31b65567e2e28d4cab3b035416693beab3716ac70655998d1a537a0a5c15d0295565e32f861aab2b1bd43a755938d560352ac8c68d0e9d563e39687508f8f0c2c3e38d6cab1b1b5c928558ba49a2f44a9c8cdc837706ec3e15589876a304aac3c1a902a650e61c682cf859e50e2ac2c7bf0f86202c3fb92bc84cb0994405533987821c4499c8c54ab070f1c71955818c6e087a276c6eb09d90afe6f687c50fc61efc92680bb074609d41b38e3317a10aee15f8367057555fe31b8298a4e755ec93954e382d6538aabec6f90dd6385aabdc81d07b155e619086c2aaef0e6c2d3816b03a955d62d6816b295d55ce40d932aa4f30e8c2d687c1119a49e23efc3c70fbd37ce1df8df2a4f31edc93c874aaae313ac45e556d873a55b46f6551b8176546c6f6556f80a24ffaab6c163293f1f0c3fb8322a4d306442e2834d293e078a192c3d924d20c92ab5d28b064d55a600880190135559e6798ca8aacb1be430d556385360a5c0249410aac3008400980cc8dcf0fe41f985128dc74db46ca45f58dce17d43714e178d6e385aaafc00d02f9557600b800d019d556ea9f87beaab3172c1e381e28e070eb438185b30ead3cbe1e38f2eaaaf107c8af55558f9221c28cfd19f07b1554e9368c12aaa30f749279362aa9f365c3a38d8eaa9b1a5469c4e2b9c563432aa5c18d03122f2aaa4c6ab01ae0b627cad2630ec12a560418f949427284c3b88a94aa8f080c10082d68edb174c3b65347a93e0d2213ed34704f9551631e86a0aa871c443b1553f91b254fc35594daaa7f1cdc1df924d11b23cbc1a280d71016093c16d553daa6a54ee03a82d4aa730efc71943458782172c662834503c539de3a08e76aa6f0bc4614553585b608cc16a55339f4a3e6411d8f96aa6300340804c1781a240a405d80bd182d54b6007809aa87302bca1c4ef3830e3bca186c30d101554ae1c983deaa531f3c0ddc7bd0375398e0848e62a83317142a9941886df1f4c1b755278f9e1ef40dc4ef7808205f213dcef704f5531e1dd877107bd08a61158229298d549603781a28aeb17540f9453b8b82212c43384b90aea14eaa91d2590d85548605d8c2aaa3f1cac83b551d8b1e160428a551b8f8a1f8c13c550f8f7e0f149268e72aa0f1f8c13a54c9898a46a2a58d26d07b92ab627185c5155946a6072811c99e733cc170835523514e062d394c899e70d5c1aa8cf31c2b0bd46864cf39c2a04245a68cf3010602f47cd9029237b4ed401f9380a353) (q (ReplayFast.packedGroup 6 0x1a4020851c8bf71b942fd8698ac4f06d429585629d1f0a24747486b90d614fa9c9c4730cf54ca632c93289b1b125401b8d8d272558961e981eeac471fe435f56219dbe4902a74c3bb0b8653a443d55658b7a5594a62561f8ee632c2a6cd4d9195158762d78512ac37056428c4af1983e1a5469744d18b9a51aa266c4d115e2133457a44d189a2133c68c561996be030c59149898b7a2622b0bc06b255d4f0628093c0aabf0064aaf56158b5e5292b09c1d32c234a442ef560f87521d42b06c189077e09fab05c5af24a138461d583831c2158262d685dd251e1b0ab03d41f2c0b4db40f156039b5e4db454155ab861656aa703ce07111d58061e785d7277e07bc0ca8eb4abff1bdcab355fd87a21d9aafdc65f085557e60758fe4abef0e6c0ea52d380e24b4aa1bc5ab286d550e1ca954293770ebc4dd4e6f877e39ba937c3c524dd551e2d78d669b830e9c6e05515873654521c4c38900561a341bb829a8fb70ef43ed47b9aa8e1ee2468c3c111a10ca61e383289ad70e7c6b555f5878230e20cbc395032d33b61db8ceca8e716f4a3985e08dcf4f4c44241518dfa1b9ca0093e102a21462af9c3bb076e0ed462155e987421d22af1c39f03ad572e3e09520aa870e7caa14f13872e3c4aadbc017001a034aad9cd9517f1065ea5881d682df05bc0cb55a98b7a16fc2dc8bcea4f749eca6555a187722a0aaccc3b926293c5e0708f1699ab46742f141138cda186a086ccd5021a3de40899008ab2b4f242a146458df61912449c8930829191610a8644ab2316f497b558b872a4bdaac2c5ff086155b61cf81d4aacf0eb43ab5565a1d6238a4c4c9890bc5413e34a904ea8e751cc44254f783fe53da777c3ab052e3bbc14d554b8776373a057c0af0719550e1d18c0aaa633e6c8a1952d848244a26b1c39f1ac554960599521872a075aa7bc203052d531e2ce859b19dd34062ce859b18ad21ee1cb94c68e2f21ec38b419789e6065a5a5c59f0b3634025a4cb4b1692155c67d4b4b8aba153c5a5489380a2224a199c3ab0665516e1cf82ef1ad51bc61d686f10ead26762de899c846b08d42a14b7f9b2a2dfa189c63d28b5065e1898196a9a70ee41ef43419afe14541a08512a73738641e9939b03dd39a61d58e689adb0e846b654ab8f823652915d21b245611247f851cb8c76104a758c0411d62027a086c10f021a3dca8d8c06d008602728cec7cb03c509fe2df827f03c53f060218f409c3f0cd470f4fb5a3623ed411d82471f813ed67da8241233946c68d88ff70472472a449c3ab0096013c449541187060dd41a1527383361512565d27315954fae2cf859d19ed4f4e92693009d4349dc750838ca6e70abc1559134a1d7218c2f14acba1d62f841788acaa4e70bd493953598b7e0ee499ec5e30f9607921a5c3b506954cee1de933aa63f16fc1dc94f6a19344147e881b1219149ce17482ef158149a62dc8536a27b005c9f550eb85d60b8c56150e1aaee41d69b68df2a0e30064006818285630f0c15846eb8dd65592834cd9524da54aa78ec5b32b293af61dd83b917a93a461b887689d1b05acac29576944b0f341d38a249cc70b8c7314e7d83962ebc0f94e6384a20ae272cc5832b3200aa715c16b293e55da70ac3a30f8223343db8f1d0166572a158d24d0ffe202c0ef82b106912d0618595e4962b2c545a04ddb877e4dca368d5d70da2186a692c06f03492ebe615838c803f007ca924b15aa962c524fcc3d305ba06a24b9d5d30da51f861da9272857f088c15d90e1069d04f65d78e15027a27e43f082bf07a2398a15fcbaf1c2a04f408489f9057e1f8416e897322921d9c73182570d723374692912905aa0d1c8758d2d80de4c7c0d64d259c2a51145fa90eb227a14d46a54d0f80ce54b407f49738fc20b74383897299ab40a47cd810b20d132aea08821f0c7a1d4260bc72f262127e608487e1175e03544548663182e33cc1e982dd0bae385409e93bf0e5e0d6c9888bd3195603ec95289f91d7a3492655c2f70c02087c643c00f2a612f4e0e281ee975f04f415f87e114eb0f34ad449f9810e57a207ed5692749007e00f801901f91b460fb802301f904f617082bf0fc21cfc084813d060a095c1e8959d14ea1da43b3857b0b160b3435b86b9175e0a1c145838d253627e40ff86d117a52ebe3f08109027a0c14ace8a7507a21d9c1648cf306b60b841668cdd175e419c83b9065068e08e482d81c51ef12f4e955864127a527e64fc8bafab420e54748958b07b127e683c907120ea1d1c4fc4a758fc2042409e830507a20b7467987072b3a3374a558c871a0a54dc5d749f999e632ac5e98d0e92e752ac686413d857e1f8408483cd05f20b747158359271a069c4fc8281027a3964081905b20ce41dc1a38cdc827b07fc1e682dd06b2069c1d38cf302121c1c38d871f0e5e25cc09e861b043e004472c8103062e376c7a5413d874e0f349c68cf30e7e042410b8643027a040c72c906720de09047bc413daad2026c18b817b00da0e3409e8e2e93f338ac3f083cd05ba0d640d382bf05f24e3408489f91cb2040c82d906720ee0d1c836852d19a927e615f82f91c561cbc08481031cf9276e18b838c93771a74379875092e725cc4ed89bb13f229d41e18d2c9c571f8415f82f902120d647234c1787a63a349ac42bf857e04241838e2b182d0afe61482bf0752) (ReplayFast.packedGroup 6 0x16443268621028600b431e9545107636446cb8eb11ad1364612485951dc900b62c9858f0b02144c0a88591083a11ec3268143005a36446cb82491dc936460fb873d0a02347c3a385951b4107de6c782491db900b62c9864d0b2200b47b085951b1d00b62c9858f0b02144c0a88591083a11ec0168d9103ee365a6c8c1432cb100b62c9858f0b02144c0a8841d08f6050c6cd802d2cb2365a016c1431c163d8c6df889f253200b42588dd11b223802705c64d0b29164605181510b2239e230fc83b0676391431e844b28e1164630f864d0b26050c2c893610849164673a8f0d0b1e160428980430b26050c3a1873f1e22164471b823f1c9638ec09a8e451c16209494c889f1b7e4a14727459180860e2c1c0873f27ea04ac09a82d5020a3cb42c88de29e5b08fc7304f119c7e3aa49fa823f026a3b2a786d3af1ceb05443994e4b9c76551472545938b26054420e8f391e8a19343968f430b1e16042898ef51e7218840a18f491cea3884758c82f198139d60a1873d10760ceca38863d1e761d1c693847b08963916021833b038e38b6ab481809bfb004400681a89bbb050c33a4655913e36fa256c4ad1025164e0a88f390b26195479f4d9b8e861cfc16494828cab19540a187430e7e1aec3338d9b113a377475486210ce9377632a8143047e19d4310861d2ca1366e0a1931300c63acc11f82411b0e010c7228ed5026a4fd22c9c41d02a2164a41dc04d2855164e38381430e7e3d243ad8d2908f6028c3994387826a02820fbc2411d8505463a187410e7e07fc31b883b0b2613541c386770c361aec0a88f3b1e7e07dc7a28f4914bf1d6c55141f78e7a1cac7a48f430e8e2a720a8c1ff0e821d0c31b861b004607dc2c080152b02054439f873d14be366c54e8aa314d23abc280876f1e19366e0ff87410e8618dc30d873d0e7e366c3958f6b153a2a8c3b78eae9b373d9c78494431c5a140c5344a5f883a16242c787071eb9164e41d85930c6e1d0c3a081ff0cee186c00a95811216020c1ab8944907713641c5883b025a18dc9cb838125b2198416b8a5f0b2535be35a8d2894bf3984969823d1cb520ee31b93971cfe12c46ee45938c6e0e1c2c9804308e65174ac0844b06ae0282225c38b06f2112a2c9c7311b2e35f431b87430e82160439e858f03fe164c6cd865d0c3636842898d872a9e140453745939b2e35f431b841d02861d0c3a085890b02163c0ff87070a26361c2a185010a52346c52f84378cee186a1c3c7430e7a1a7a0a1c387028639b46b784471ce90e1e0a18043070e5604ab784372c923c62225c131026a0a6a21bc143070e55bc0219581086e10ec73c4437ac923be21c3c143070e10d42254387828610d41c5837906ae028409881351cda0e1c21d8e671afe057c14d438782860e1c033806b00d20d5c21a80a1026204d4736838b003a0de421b8e4928ba0a6c0af8e3f0872391221bce6d0e861d040ff84371d6e378c31b861b0cb616462588ebe886f39b41c0838b05aa1d0c3a085890b1e07fc21b8df71bce18dc30d865d0cb61534702964d1bf910de73687430e8207fc73c86370c36196c2588e7e870f050c21a838707e6181430696490cf63ce478c84391df10e1e21a8043013a0e2c2c98387086e3cd409580b0870f010c21a809f013a0e1c2c781ff0052164421b8f352cc23ac40e28156886f10d4021809f028616042c784372ade20eca1a4591828610d409a844ba59610de2c8844b1e2a10dc796444b889610e478845919dda3bc421f8ef4828710d40a18f312362591c2c881352596593a2c8c43502863cc4021806d013e46c41fa838b0b2607fcb2f8591025602c4014966102de4ad2b30c38b06f2086410f863d0535597eb23964f086a050c798804300da027c2c0858f0c8655bc2a581770146145ab23d33f1cf1050eb2f933f0286591c77c565f828610d422e92cb1de9594677e95451d953cc60a196471af9050e0a184551e6210d4228844d1b0e07fc08991b11e5a04d476a823f1d653cc60a1845108aa10d4a06806d1b0d38961fa838b0b260de40ff91b10b22027c09a80b1053600a40b7821882874cfc21a96511b1601b4a06933f2ca2362c21a806d008646c41fa81ff0226087c75b805f1e62112c79c405f83f20c6404f81af07d60e2c2c9812b026237dc6e380b100be00a475881431c4a23042818f38a67f07fc31b933eacbb19b403c86d988fe4b02089c7430e820fd40894697914e1b6434b565b8a2659662808d1cacaf342c35a8c48ac8f10d496555978e861cfcb23533f8e861d041fa95968f4f01241448125267d00b6016861d0f4d595624a8406aa8b1d0c39e9544aca71d0c149c73f052555161459544aca3114c79c54e98ee253a2b26c3470a6a5932b27d64f1dea1134796564f88a2115c778564d855a30fab25c7230a855926b24843b088a3bd2b24cf1508a23bb2b23c6650d8959163128501091e100ab21c64d0c9e3ab230fc6210c3e3c12b20c3a90ea558fe89e8e52ac7b1dcca62563b96021a5457a56398c6e0a2c10d563786764d32889d533048e0904889563587720e4418583d905622062b19c16503764e0274fc73f1d3d58c61d39278a6b3038c26593588eab0eb42d88754ac5f0f343b4562d8ba20f2c0f7562b831258a6a9493008d330eac92e8f4b0d7d147628c84eb0a3a144c2bd946a8a3b))))) (q (q (q (ReplayFast.packedGroup 6 0x45c029863d2a8a044c6da41179b9638042558df8806f00041fa805f02861d0c1c58741070216042c781ff1e9a3be46c580530c7a55146e381130c363b642488eb70cca045c7a882d7055a3144566842701323ce462c8b2b0aa635d42898c56800300040a88e791cce2fd402f848f07ea050c3a187410b02163c0ff80370806199430d86410b2207dc76145918c9e08fc7728ed509fb17d4b2244039d7e08fc77040379cfe017c247861d07ea1d0c3a081ff0cca186c320803706833b0c2c0858f03ef144c1a08eb2806f193c0ff87410e860fd4332861b0c82017c0a18037105e4c3201bc143007600dc4178143080613d40fb85011ba238a40978e4483ef366c710415180020fd402f81430e861d040ff8d8b1b2635f4332861b0c82365c0a893d5113e4a64b228d8682a3362c327861e8003017c0a180011b1635f432481511af207dc6b085f5247d07de02f87a7095635920a8c05f000235f424786ab07160e04170859118b62fd416b400180be050c02181510c3a00040fb848f1b1a165470084fd1b8619043238dd08b2b0b84355838b07020b6c9508c5b055e378a0fbc2e10d560e2c1c081f71c020b6c950844b847e3aa20fbc2e10d1a0e2c1bc829b1b72124c1388c1880030544324861d00da010c02f867f028616542ff86410896000477a8f051b7e227c45192c303ee026c0d784ab1bd608c43d38ea91b7207e424992a50a3e158c2b28697099623fa0fbc129095637aa000c1430b2a19040a8864903ee050c02f80010c8e163c2c08513253220946cd8e288c8f1954b22400180be123c324861d02863d0c00084030beb4a640fb4001891e0fac324861d0cfe050c6df889f25321a5c00093da889716042c78ecb1dca123c2258ed48b2b0544021805f0d560e0439f81ff0226087427e82891d964a042478d3d0d6a316a27ec043043a098c30e805f028613f46dc84931b7e22849bf44fd8086087413186490c3a017c0a1848f26fe229c0fbc89f27a90546021805f0cfe050c77c8627091e07dc76c84fd043a37d413181511b8d13f63208f5300be3be424785810b1e112c79c41f79df216042c78f3903ee19047a9844b8a260d062808d2e83ef050c02f84bf1a320b84355838103fe044c6f48eb725020ab462d405f83ee39c402f802d02861d0c3a085810e7a163c0ff83411dda3c641f586270c6e50b46ba8e1b0a363c846608507104e112c30d8a6f0e8e3caa225c6470cb619743308f1f1e4a3ab433f86c703f21df21a0d33f1cf207de016834103ee3bb4b298f0083ef0d04738844b03ed01a603484fc83ef07dc2ca96531b25165623493bb1cfd07de02f861d005a050c6c081f72532227c33a864b2c864ebc792444b8ce200b40a1807d089635d479085810b1e3c5423d965a88970d046ba96531ec62fd475f864f0b2a3cfa1a0ce71089610dc1a0864900be18740a185f5113e4a647308d7517ea36846be8d97113a33046b08d911ad136866ba929900be18740a182411d523b0c44e8cc11b62384c6c8c2892c6d35d63a0873d1b2117d602f861d1bb90d0602f861d005a050c2c0858f1aea3bb47678f151b7e227c94c88b5113a20946de8e1b0512510c9a683411e420c6428085f508061a5460f4655a53219526bac40b1cc1112e738805f0d1a10dc6ba804300da11a48d8812b08963894ac2821c9aeb10dc124823f0c3f2fd46ba459185420ab49508d74886f00b473641f7805a3bb40a185810b1e028c7908cc11c36144c30f405f805a017c2c98f1a80bf07fc1fa933f03ee3be47a6863d2a8a044c76c8eb7047a362c021806d08d246c402f821e83ef07dcaa2840b1b1e09045fa8eba881711a409a91b083ef07fc20581130c7a4acc23481f68817398411f8e5a80c720bc44e402d80c600b473841519dce2272031c7430e7e10dc9bd8da11b4a123c24880631e9a014c6e340638b2210dc6d08da50922102c031805302a1018e21b85911b42369424880628b2336846d2848f092255146e587a70b213696016841d02863692031c40b095219340a18df91bc6379c33382491aca4ebca228e051bb24f5c031440b805a10744628db5009238dc7528249081635d271bc049005a1074120823f1af2102e0338123081536d66da823f1b61378e6fb8de7047e378a705c0431c03048c9994437894e36840a187430e8207fc2c98f5f091e38047a88637149a10dc68c4e019b42129c01685931ebe123c20e81430ce2369623a8d189b431d0c39e8e0b1df218dc700802d1de236846d2868d1c163be431b802d1de21d0c3a081ff0cb6186c71b8db90926293271bce0b1df218dc0ff87410e86196c30d8015043e08744628ea9071637d4765823d1afa048c7774da5805a36947784e0b805a3bc42c48381094e12a47808deb118a3aa4120823f1afa3b2c021888d02522f4c7994e018d3e3bf26d2c4a91bd536862538f009b370cec0e3817e913b00dcb2a45938e861cf4aed4591895237e20a8c4a91b4900b63a0873d1b2205440168ef90b22362c2c9841d08f6050c2c0873d0b1e144c7a985011b0a347c413882d26264b0c9bb96271eae39249e48eb7047a3b64aa28f5b0e8e3d32016c64d0b22164c0a1802d1afa09041248ea91d96366caa28f011dfa36fc44e931326ee109478493c91c7d00b63a0873d005a36463209443067a5474382402d8b26) (ReplayFast.packedGroup 6 0x163e25f858f1ad1396eb0895769c9f11247ee4e4b8eea112a6f3c027002a0fcc1fc85b30dea379a724c9f92c49391620f84b29c7f155c6fb95a09c77130c2f14e37872a38a62ae85df25224e02712c16b1b79146e2bd851a9c431aac25949d187a60b724c6c9d11b2a263270ecdf725fd386e2d0889a9c2708e488c4e0b8b3e16745294e0581ca56ba701c1672c5538062ef92912a2937e68dd91f9046e47626fbc7cb0bbd37c6104830b2b8d37be10490a29bd74bfc24080eb09863f926f4c6fd1be136961fa83f91b490fde9df83f701a9379e440817b0a35378e061901290cb55dc432850c9bbb0ff48534dd98dbe42c26e8c3172871372e36f91229b8f088c8994dc3a6da55da6dfc189213536f60a890aa9b730f4ca824db5887a3e926d8d1ab234208f47dd4da58baa49ca6d0d26d03a9366e906849520a9365e1cb932a8bcb4a442f24d939f5e08e489c4d91ab5e212c3df4a3394660d6450d4d7d8d2a37226b4c4cb121528ce03f86130c1a181430b844b0eea3aba30fc61f0bc126a626785e292a716f4b1e452782ca584a1fbc0f70d7d033e97085dc810313dc2ef407f8be20204485807f019e16c439e83f707f235a2067ca4d003a008c07f897b01c601fc6be86130c1a222c83c86bb154636448398a1b0eb6547c032408189aa360203fc07f153a52cc52685af14d20e8c39a895314660fd400a83f3004617c426a890b019a02f43c6902d205640c43e484f7112a149c2ca8a7a80ff2a742258aa3153a184c30686bb0c0a1dc450d869f1afa254c51985f109aa242c5268473002a008c03f86b5138609a46c389a9019e02fc81a407f9afa17644a983f507e63ea48bc915722c60204041807f27824c2c8c7872b2321363e2e685429afb363c6be8d931436242c5268a9d0b52120439a839708961dc455185cf0b2a1de453d8a690b82138c9e8878c9b27363c6be8a1b121636445264d69839635a26c8c88b1546171c39b83bb0b6217b42e685d1116a29ec4bd8a691db638ca6c7c3f507e6360426a84749b1725ec07089c29b0f293434a89a89afb35f42f84d8192a628ca6bec95314660d641fa801d002a0fcc23d84d5013535e6071905a886f10dc8f14d758b9a151262bc3cb289129be1e4931c92a7315c5378d7507ea254c22891609aeb0fcc21c844522a535a62e885969acb0f3ca824d618a6a408266ac4b120d9315e1fa915f086a1834302867b07e62cae8bb843b22a129be21a860d0c0a19ea52cca1b0ee62a8a522c9ff12df06240c6896e947f1cbc454495387ea0fcc8a648b58dea22d2467caa30ede2a7245ac3f307f24d022cac5d30b2922ae21c8f9c914f45448af843d1f4522862df83bf19a922762dd8812905f0f3c929447f894e4642225c47f07ea45a4225843922fd20360b290aa8f4f11549fd4741a4f6365236cc65528491a5e3648593901a3872247c4d50be111fe247844b22fe11fc534448f8b26123a323c3cf03dd123e24786468b2b0fd41fc88ce8b1f026423b448f8b1e112c24788870f8223343db84951df5123e24785ad07c5163e24785ad0b1e178c2db86968b1f112c1f988870b2a163c51f469787ea0fe42f185b90b7a29144678a588cab02f4a4c448f891e28ca329c7c310c2142a325c3a507d119061dd83dc891f17d43208647004e00542c9817d07e629345348945091e4c3a320c4bf07e60fd423b80990e8a184c302801500461a7c0668a4d091e1902323c6130c1a181430b8eae8c830fcc320849322a919061f9902a8c3f29ec2a78a688bf71f04466935f0f6d17d62618a4c8b1f1f044668e03283d123e248848f0b1d16563e088cd283e141c361459387e60fe42d785930a2a1b5c0ac8f028b270fcc1fc961c8b231f2444a458f9eaa3bea23fc5010a063c0a225c3f322b910de8f785352209102691f844d105d101e09893b4880717fc4a9438b913e229c45a85fa870301ac9c74341a2823e8c087906c8527189c44e41f783ee43b4296916683ef14ac29490f682a3050c85385012161050e282850322b1045e2549076822700f420440658b625902000c0012ade0cf40008643107616042c788aa80bf0e8c9388efa806f0194363936726621b92016c4652595000602f84bf000201f421b933f2cba000421b933f005a00dc12082491d4900de76c823d1d6d00b60168437267e000403e805f028607fc01b8ef91d6e00cc313848f03f2101c4138d751ea605447a881170ca6044a0a8c3f50e861d0439f866524fa186a08bcdf709563d42089cef90c4e0fac25f807302263d4433f877d0d8e3d5c33486d882270b34acb4037800200dc1208ea8806f017c0168001091e09046ba8340805b000403e8437267e017c25f847f086e4cfc000802d2a8a3d3412092b31d7500b60168437267e00040ff8ed91dba090431e81131d4900b621b933f000209242c98f4c8003017c016838b06f207fc0008637267e3bb46c0945d02a2164c78d829b091e045c78f8e0b006d045e3a18741022d0546000802d267e3604a2e82631dda18dc02f814303fe55146fa8f1b1b7a189c247889d10561ff43a1874126fe3c7c08bc65b149a186a000c02d000239b201bc4ab1bdd00060008037022e164c6c74117822e164c3a182931ebd045e0ff81171dfa18f4aa2811308963b2a08bc1430c92017c3108675113e4a6491f804303fe)) (q (ReplayFast.packedGroup 6 0x131433e4e4b8b9a4f0a464c8c90ef1385e2df919d0bbd37de33382c9045d369631f8756802b0054b004d9b802a39a2378c0150de1364e00a8f689adf005475046eb802a1baa14fc015053d35a600a8e169abb0054abe4d05802a3ad25eec0151d3d1ee600a87b88e33005438c4b7d802a35725a6c0152a252d2600a92a895530054a5e4aa3802a4cb254ec01525f5061600a81848c37005430d4029802a00a2548c5d30e421d92540c12b1e8129be021821e915729bc4558f9e94df114c223914c94d32f740758b7c94b3011420a4a4590464caa519d47f0a8928a66578bf30d2a326250dc05b088e4c2a04ec13501392836af2881a93ff319c35a8d50930b35bc62943e389960f8a0e9c16503a51db61e6876c92f701446bf940b27fd09e61048278916b0bbc60c458f9692163a30fc0150c7a35722fac01126a516562638d188b1f33f46828553169901fe610855d1649008ea9880231f4a08f48984023849208fc7cc401580fe2a4400a8a3300450fd6937924b25fd0fce17a83e0804701fc54885f515461dcc0118985002a0fd41f98595110a187c2d0858f0bc5187e2ca88850bea2a8c03f8a910ee6008c4c285a11452178a2cac07f152217d472585a107ea2a8c46c89530e0e49342ca85e7030e15243b98023130a25ec45a89a90c3d25ee03f8a910bea2a8c3b983f5150214b429a92228ecf14cc409459592f6008e73685f51c962a7445a8595004601fc5488a5900fe2a4400a8da50ece168430f85f5111e208c3068aa293ef095c36844ad8b861cdc271859b0bba221446c88670eba12b429b401d817a568a00ac023002a01fc548801d14b1005600a8e6c93872064a97498d872e0f72495c885004f236493740158046009c00a898d02fa270c4958a0d13c305942ae90aa93872634733801d1546168456789a9911e208c306498d916a29124b7c0f7079e251612b82fb05b5242e0b2956c8da30f3ca464641904654ba30bc5d5105d184e2e787648c1b0e5432045f58046286a2a6c4a722e5128606b89e0804717d4306807f152225ec2df86130942364c0118aa32be20d64534894513fe15746fb93628047008c512854c8943184c03f8a9109420074551461380fe168454844a18c1a25ec1e3807f152216fc2fa802312de178c442924d11b2079406b84a124de270a306c54d1b82008a302c5d725dd153603f8a911216184c30686050c2e35a44c686d109b61534835498d80460be44d4490b80fe2a4400e89f706b201fc548898d1b262514af885a1121629a43e0855d14a7221c526c5bb0bbd27de03f8d6915212636551807f152216f41e5802312de1834526859d0bc6221446c926f13860be44c649e1a6e64f2a4d6c189114126a6011896f0c1a0f244c6c2571d29233e2de89a888971dbca654023804612fc03f8a91119e57c42d08d93089626b45548d9514a5233e03f8a91003a233a49bc39f2701233e1ac807f1522399c03f8a910b76184c30286a30b420d6401184bf0bbe221c3e088cf126e1fbc2ef8887119a27dc77d8a6e926f24dc4c648cf919e1fbc4f08937aa2a55dc49b4d93803a233a6c0c3c7150533567de8239048e474a544cd93224d297e6cc838c934333548af4997a06e448413991888ecf16f42dc8a8888ef1f7c92a43f9879a1d9a011cd8107e60fd423a86130c0a1a8c2fa802313ee45b2011c07f152217d400e83f307ea11dca2e91190c261814351896f07f257c4a6f87ef2c1e008c2bd872b14d2150c4d0854f245a297c9174023802a0fcc011923301a6366c4cb90549b1b189c6c64e799fea08e48e445f580fe17d4548499784e6265a73ac243046e09147e14e7180020a52736c07f1521121e2718165090e204a705ce731c65275e3b9954a9343275c10489a09453130c5144de7844643a2514c4c71451362e72895a09b0f46b48da823f23452aa63e0888707c529ee05e85278aba149a537ce0b14a62aa44d685bd2c223652417c0f7105d29162258a9c93ef361c54e490b928a29a4526890b02ca50da4f9d4fd1b2927261cf827103ad26162de85bf130925be309860d0b2a1aea4aec2f914dd165603f801d152115366c5890a834b03dc9df401d8b2a06941e985d71466009c00e8ed0834b00745198027034615340d2897b0b7625144ff89e114f6155c49ec1632c55249e2d08e00922f5684130d24f2a5d069651981a5128a286c00e8a33004e068c2a68a45122e098453d88810aae29a4490c3952c65245e00e8a33004e068c87c454d87ea0fe42e987210a9909863ba8a9c834b379c1e6826105fa192c6f383cd1466009c00e82dd034a00540bd826105fa183496a8e6d2c5e15ec738895d122e24f4493893721c224824aec96f13ee25744f989c90aae062c1cd96329ce30fcc1fc851492df25bc2d089e102c60c2cae3909f046e4272736c0150c0a087c306801d25aa305a130c3551bce0f34013801d0e7e184c30686bf0ece1dac2c592af0c0a005430b8317043e09841f38c1684c3184c01183e9071a0bfc13049db84c2276a733c9450aba29a26f3c023003a03fc6b48de712f628cc01389451436242c1e680e305ba069453d8557031641826f3ca3312f616fc4a2890b1cce379c2d083951c5229a2733ca9d0b3e39863ba9358946716545198a7b153a16e42d088b514d2153c2fa85df110e1f04abb835713c1) (q (ReplayFast.packedGroup 6 0x181c10082370d4244ca477c1ff0c2a181c350911e91d71a848a248ab87960ea493b46a78c2a183c30386191d5d060612182371f8d0436086848f11de3a4c7af86070026009430c81ff02f61a9c3828181123e251c48c8dcb12651a9e2478607002616bc3bc8585082e14520c0c025002605ec30386190e0a06043038013003610d4044809f083222aa086c0251d26004c0bd88ef1ebe18543038619021a174479a87790bda17cc353892d11d6247c499816b139523ae81089d302c6272a086c96511ee0f9c012801b1d26068c47780130042032c04d890311d603fc0864903840207fc2e692830afa305c2a348f792ca3a4c10082030036009410281ff11ee15f42bd85810b060e341e581a31206151c1f2c3e5182d240e4b2820311ee160c1028581071a0f2c1e495d711de004c01080cb1d26006c47583e50136043247bc8ef0026008406580251d2605ec30a86071ebe1a844b2860f0406006c30c820503fe4a0ca5985ed03521ca42c4858b0ba20e3407f92a52b7a0f2447b90af132e3d5247bc9ff03ee2682477c965074e3d7c51586150c0e080c0ff95610d3e0a72475ce931ebe23dc475890311dd28ae4b283a71ebe185430382ff20b525964b28a16939742b485886df1e9a1a544cc4965a0c23a4c7af86070026009430c817b13961c147b189dd02c6006c01290b10dbe3eec72481a313e236fc4b249cb8b5e52cc749906112822a7c76789dc925b3d7c4f18e93128e181c00986190e0a106c53581671b7922ae0ff8f9d1f064d3c7d5850713a5060600980250302181c30c8705125a28d44e58a2b02ce3762453c8ab114d40860b28dbc9ec73a4c7b189329ed318543078f689c93006c01285d11c913a4e7af902120f20d64889911d038a429c2e796250212080400d81ff004203fc74980e312ed4476889820103fe4272889c35920f23d7c30a860f0e5e429c2e78f698ed23da43b250a7942e3d9c54c509da22654cc8988239223941e62f8860f0c0e08040ff9127227208ec11c918727263eba830cf5f1531416e34f94f6a05b0bcc4d25021a0420d6450b50219ebe2a648108907205a25dcaa389dd13f629941859574a05b18543078f6707ee25da810d021072e54bc7b389dd0b9e27ec3bc830b2b862992810c9dd10361f04abb90211ece2994815c5af2965408640d87c1119a0e5c0ff925b224d2d962d784eb16ca49427face152ae53f7648380e1137d3f0e38895069207243448185ad2c060efc47c4fbb94d63b3c5384f998e22495a7bec3b9077626027b5c30b2b853da61e886be9ecf1dc454f4f639ebe247c4a386df2ad6248a7b0c5c503163afa7afcf5f0b624a0c53b4f5f8b624a0c6b394b30c1e18643948025003606b49528f5d83ee457c8be853521dd3d6e37a92509d331ec474c4a9387362a4a7abc5d32ba13d564c5816312313d4e7a8911f04da45127a8c27304e244527a6c9cf0dbe28ea6e5c2091b95384e709912c9e931c9c7684f458cbe4e727a1d63b158d3cfe2658ab896fb1764a208b5e85b70b6c5be82d49e7754d400bc017001a033252fc1bb283d0a0e1e585d127da58b46c181cb0e7a0ea46bd929d0506297a75cceb903c53c6600b800d1e313ce62d580bd032d3cd63bc87049e671cd42d2880e9de30edc17290689d9732f43ba8ecb19b93b561e788da9b2336443c64ecb997a2e9c7658cd70b8a173c3bc888b1de2334467087d51996138c39a88949d97173c3908ed1296617c44458ecb0afa33843e085430a8e332ca1280771daa4ee2798cec70f7d3cb61dd83b719c6069462046418c82223a13fc18b0aae09fa795c3cf01ee07aa792c71f0d7257f2790c481098a1ebc42287910236126425a807d07f64b42130c39704c13c7e17293169e3733843b88ce29e33174414f80f303d93c5627194be9e23155c2f04f0d830a1da2784c5b91ccd3c16279819f0a8d1c9639387250c353c062ab8aae8ebb220466844a38e6e128c253880f11ba1d7277ec5a1159d09ee05d827b2a150f6e1cb83da9df30e5405d8f7d2bc53ab63b98eac9deb03ac620461f84ae0b5493a861f05293b2e426888b19c21cd42e785ed0be216bc6688ccb1df232f497983cd02d22b947658ba7284a1f2477a85c51dad3b2e35593bf1d96035ca8295d919ad3be666585f1097e21343e68ef1174e0f4c9df80d501ae1aac24084b90b823bd616e8cd69de33bd47788cd69deb173c2f68ccb0b5e33444458ce10e6a1714ad084e3168622543e4957706ae31f2778c2dd07a24bfc6204eed883e14e2773c5cf2c5d3b961ca8da10c193b863e088cd2b193b0628b8ec10a253b762e8887c9db71ad46e74ed985da4daa013c02710313b5626a8ae49da3174c3b24ecf87760e442d6877115253b2e5a188db01ae168c05e81d30f8a1ebc262808302353b0e2d885ec811f16c42e685e91e3a1bd4b0594a528d6013c0474ebf87723aeea9481e29d6f1f04466941f24c21d2275ac4e10a2d3ace2e785b10ed206143b54eb1abf24bfa756c3bb133921962d3816b10c93aa60c594188123025c04880289d4b1d4c2bd85830ed249dc38c4ea18c9a188421d86749d3f0ebcaa089bb25361a6c30d41858cc64a6c34081848c5f196c92241138c5e140c0894e7f80e610b2736c6810cca186a734d17320ee04447d64e678b361782460d41f11821eda33ec0e30902) (ReplayFast.packedGroup 6 0x285a4b2c0bb131d25667ee8976929b0eec4a6495587361e324a6c7732b21251e1dd83b71389248e96b92a283eb004c01080cd040607fc170892303ea0ebc14a4923840607fc1d48295030122ae0e5873d1155247e2678a4892230c740708f22921b0cdc50b48f9872a16ac0ea489b840244e22f9c16314bd0ce63ba8a98866f24444a0889b0e0e24442f98a99066e1dc44a88a9e866f0f544b28013004a247c0be83370dae0ce4781892312a2243244dc8f9122217cc1ea8a9912ca251c3b8895111361bf419f8731129925462e68f68929b08040ff8a71129a059487290c7047642ea4a3c3d512ca0e540098025123e05f419b86d7067223a47b68f6f076649da19bc3d512ca08140ff834306e20b741ea833712c9247e1ea89650b5a17341ca801b0b5e13ac37e92511dc2151c0ac92ad10363b944e8932b14091f1e36b87c691f324442f983d512ca1c843968a9911373d9c19bc941153e0eec49188d7066e582c53247d3817602f44ca45f391f2173c2f9889b0ed21c1c48887790fa625044bb8a771d52299244dc3d512ca0d5c1b883d512ca173c0098025040a07fc44d872d06861de40be489b8b9e3da22f9c8f907a618641ea89650e7e181c30782050396366c06a8a990b5a185400980212c461a8406581f5120e03543038013003600849df80d7296617c42f984bf1b3a226c89d9145205212544ca486589c6219247cc8f912230f541ab896491f3183c30c872907aa2594012801b035223e41d58911140229f455289470e224fc2488c3d512ca247c491894d12222a12491c3bb12a124462e88a05031a24343dd8a5f010602242a98911146e0e94538490d840a07fc486491f840a07fc7be8951150a28144a68981031a1714b03890d82b205941a186fd14e123e6012801b03520e5448f88f912aa3df44be8923129a26bc486898092471dc41ee881911b23154491891712b125f64a389ab12fa24361778d8a91f3004c00d809b131623e45008947152a243247cc3bb072a16b43b883dd1032236462a898f1df223e24c5caa5140a26bc4888957876a554c6f649558ba20f544b287f903de57cc1b8895512a226bca2d8a5492ab26aca2d8a4e92a30e5410281ff0b5a1dc44748e971dc9247e4fa899f076a516c520491d8b3e0f8a132c26507bd242e7a9890b206924662cf826492173d44812826f205123ae2df930091d3548c1ee437983960de246bc3952962539a40acf2f2a92536a09dc5bf0b420f740cb8819104202cc926886303ca178c06b84bf02751f4e1dc83b512b11f1e0ac960a8e2f16f43b046c58ee62a7a328c7750ee62a92225c55d1ccd0de639f83d324ed0996410886307c507d650b902d120d06061aa89fb04ca07d40c083c9079a0ecc54f89bf021a26944ee830b073a1cd430a860f0c0e1864128881511ae3abc2cf876f2bd109960c083cb12ee09940c083cd153d09960fa8181079209944c38359079226cc4d8891d03120de43e6955886f30f244d9830b07321fd4193c163064d099613287c10e6e06041d983790ca20d64225465193562d044f1444b821a1f04af8844b13b255dc530444b8f821cdc0c083b311d6112c5a089d28897166c4c5890b123d0de650089c72be255dc4f8434785c61f6a132c1810766172c3e681e507920f3430a860f04021b1425041e78d6a03ac0f341f584ca2a643e3818107920f341d9873512a216fc0fa89e7135e28144e2839d04a20c2c3d887cd06b24c044a6431d8b7e3c5a0fac9510f8e06043b781f506b20f244d983cb003600940d1891d054f062487c41f58f8e1dbc4a885bf0b3e06041e583b303ea006c012831d0ebe536c36386510d5e277436e835903460a9c49188e910ee09fc38b42a7873a080418582a723820d1c88542a78e6a08040ff82ad054e468c88088150312235c48c826f0e950c764a887c711c61f4c1bc831d138d0de646e88cd0e6a0de44c7844b13d90de647187d311ba06041d9830b2bca0de24a8c7c70e6a06041e483cd07960ecc4a88957130225644aa85bd0ede0c2c35a87612bca23724cbc8dd24dd1f1e08686a684cb1b5c009802103020dc43a980d30b320094af8818307920f341e583b311d609944f38a05138a2954538839906160944a4b80c302d61efc6d4880a84cb0094009818304ca255c4e389cf0186578c3df924d063b0d649b1891e84cb0e6439b8265137227c451d82510f8d09961cc873703fe09944d989ed04a2525c061816b0f7e0c7480a426587321cdc0ff830b131626dcabb816b01861efc80a8265202d262e18583990e6e0944405892d8f7e55da475c181079a0f2c4d7898b12a2263c4cc95770f7e49341bcd36306b224620c0c18106f20fa21d2c4d50d510606101820503020ea472c838c830323ac0c089a513420e941ac899703fe24b44a0816313b926864d288eb040608141c681ff1cae09bc72e4997802600940e3817a926708040ff8df8830323ac1f483a5126608040ff81810e624272499c99706b23d54499874713c6058c4a3493383fe24ca4cbc6d7002600940ff835902f6265c4d5898b0e8e42d24cbc20103fe265c3a389e3041242e485b823d1f09265e85e826f219d24ce8a5826f224d24b6852826f2145240e11f8fb6830336c40c091bf04723f5247bd0c5219a08fc87148ef840207fc6c348eb8c2a181c47788eb0c2a)))) (q (q (ReplayFast.packedGroup 6 0x90487b913700ea26ca016d17d005a449410e9167005e4614326809d0c464d8401791850c9a01140529149084a43dca0493f508de04a408b9172843b00b4892802f230a119411d81e9a56644da04ec045014a45240179185086a111422b916722e601b404e402da2fa02948a4802f230a00b4222845722ce102c8b9402da2fa07a4016916683d302948a486292316190c6fa903903d2011410f8319043a098c01791850c3a42cc32680a3232a14141c593aa83d3124c53040a5805e4614052907711862a048b38a3b08de45cc11f8a6f226d02be08081e9015d28ee51d92cb22492a064618a3b005a4492461c8c31f5929ae1209136947700bc1229184814b230c7d68a3b00d62fd405292d494c345cc23792ca947700bc8c2823f226d230e0178249230902968b386670f4500be0529149005e459c2028fad285229c2017c0a5229200bc8b9846d1aee4b2c7d68243224900be0178116814b00bc83b8635014a3eb42028471272e28ea419d077080a459c31a84711065029601780a5020f41dc31a810708da4e5c4618a3ba32212c48b34107a0ee45cc2548a60814b00bc83b80a521ee01dc8b381070c6a11b4419d3970f4712c48c840a5a16645f40db802f00fa061c0e480a5224a11fc3cec239226d11fe83b866100f2369c163d167020f12a48b940a5801a01f48be90771d1e40e4085941b00f615240fb8661156e369c09c402fa1660294006806f00ce01cc03890f71f5a459c89b81b1005e29ac892823d22925014ac0917d1476111c1658833265102968be8e831d0211fc89292cf22ce4da489b805121660b1c7d6802f036e111c54091491d4e3a3ca029581231640e4131828705020b2c3cd87990f3a1e8c98992c3265207dc5429173022a129c2499191018a0b34052810703d235ba542c12d08da1374a1a85d927890b2e02c8e810116042416589b8950311fc89282c71f5a4da4538c23d226d0b1e02884711e8210148b384710c6a0b1c9cb919088ff29ac89b937d229211fc8b9846d04863eb40228a8088ff29ac23f913694df129c462c8c5232111fe9be914904863eb420288c508fe459a535c2372292293c11c8fac94c34b3c8b34a558e624652527c06702524fba520c45122f911d6229917c858f129c2589173025641da118d17d0ce210d48ad823122ce11d409a8835226e4c148c884b120ee0b1c71e48358c9a08ec89280430c52028c9fa918b232a43dc2808425106e20d40d9929921660a4c19d903905124fca118c43508d245cc11891370c9e08ec89286290146462c27e919484634c143369191046212ac83b4a3b80de01cc0fb4a378b5212042bc4a358c6618c43a74a2b839a2aa41c44a058ee61dbc5a84a01877616f4adf49f1872a206440d924d0f82179c0d981d4864b0e4419249818996260248bc391122d1656261859483a7169c0e947a783964dd2226c44d0f4d27b62df8dd293cf16cc7ad4069808201a24f1c5d51e09277631b8a6e93b311a49dd49d3873e3a324e7c3a32b1908a60fc822882ab4fb40aa49cb8e7a499a192c3b50649271e1cd925a91a3170c4684893a396224a3f0c3910fc127161d194e2850b000414249b9800239324dbc77119d926ce000941c9363175c9cd49af8002387a4d5c3af2969268e2e987250ed126861d483cd1e1a4bba4cfc3cd05b914562778514932b381c2f0497d9d8e2212477c9a505c225f447786150c0e0b841d3905a9323080c102873f079a0e324bec9a505c2285c477897c93171cf4abc497d85c207fc4be498787a20e324bec39515323fd44fd4965872a3fd2157cf2f055e536a4acc22313f5253630a860720b5128625093cb20e60ab4833494187ca285a48fc5ab032d23be136820103fe44e4893823722951af610088ef0d7a470411d91f68d7b08dc12291d287cb0ea4136873d040608141f28e8507190f960fa88430c2a183c1e686bd137e2a7c4fd822304da080435a91d684db07d430a860f040207fc1368a17108626fc48f83cd153e1af44fd8223226a1d6c1f29136923f09b450b83a90e7a26ba136c6150c1e181c30c826d11573d7c757426d87aa09b436243f7aaee539c4ee8357128109b60fa83f712ee080400d8021115627ec13689bf020e03ac111906684db0f44751826c915707d41fb86150c1e1afc1e882dd04db29dc2d0839512ee1cf4101801b004a08140ff81ad13f637cc0c887cd1c5e439c3e0838d03ae0ebc4d2826d0fa50fde30a860f07ed1f4e1dc8e511be507d60fa890686f30c2caf741f59156080c39e83790fa60f3c10281cb071a0ebc084838f130e07d42d0891f12fa25340eb87c1110e0f8a4a6c5a112ca132c4a3c3b50b764bda48fc10900260084101873d06f21f4c1e7820503960e341d780cb11563d7c0fa898b2b3a268481447d38fa625dc1dc839525ca29223e9c8ab142d0de608483792bae55844ac89aa86f3261c08488ab1ebe07d448f894706f24efc1d780d71c361f4a4a3c987021222ac0fa894d128e285a4a6c6c5123e285c2d08395129a267a4c3cf5f0d4d1f4e3e989a3130e26544c884cf05da490c95148ab91561cf41d483c9135f396493b48ab915625dc45589bf0212575c0709561135740244d0c0bd1491244605e8910933f4bb452a4999872a58824c7c4cb2351262e362813c93030b9c0728e1a92fb54044c846c58d8a) (q (ReplayFast.packedGroup 6 0x1d92017c2131b2500b60a2805d0ef5001e0039185005a456c5208033231600ec0178fac807700f489b8007230a3a047418249048e45240299124805f00bc0039185005a00ec89282450462452201dc033231600f489b806b00764644740863d00860c4c10f92d50cda459c14284b11c7a0b4483b403d800e4614120823b047e3eb48928629229100ee00391850076452401e9137048208ec7d68629224900f601d9149000e46147408e8300a64c1410e91248077001c8c28249047e3eb49d991368067001c8c2802d22b600cc8a48249047e09147d69137224a00ec81c82111b1a231483b403b81464654035802f000e4614016915b27664644324803b22ce11a401e403b800e4614324802d22b6129c8b9840722fa06bc0e28501106e43da019c02f005a001c8c28033226e090401d4033805e00b4003918500664494123803b84623eb2019c02d22b6001c8c286211d0200cc46391910c9226cc0248063207100ce038807920ee02748b3402f805a456c00391850c423a04741802f1f5a09241208247229244dc892803b006645cc029918b0cea227c94c82932072012414481332aba26ca029c63d05163a9c10d800d066a0b02019c05522ce001c8c28249229200ec016915b006618842048ea12072227c029929927b6462a02ac00707164612029c007230a091c02991248077001c0529184805f45f40179137000e461402a9125070242cc1229149260a464401d91670c9a00b48ad8825104e4c4c21284b121ee41dc0e292e680ab00ec0179137005a010c8be80a328120e040fb851902a2152468d403b83d200be0039185005a456c327802f224a08fc8a480a30c5246548c5803b22ce102c01ed17309fa45f201dc02d22b600bc8928007230a08fc8a48629231600ec81c8293104e4c4c021940921ee193c212917c807700bc8928007230a08fc8a4802d22b600ec0979167106a45f201dc007230a46c4097823f229100be003823b2309001e01e913700aa3eb40039125046e452401d90b30082071c446907700ae4e3c1c3802e80af00f489b8007224a08dc8a480551f5a00ec8598041038e223483b847308d60b1a01dc03d226e001c89282372292015c02a8fad005a456c8be8113104e4c4c01d847308d645cc8b384a9265241dc28f81f70252071407e403b80ae00b48ad917d0a06056439885191a39001e8be8107005a456c28180070cb6464401e913700aa3eb49c291670cb2015c9fb90f700aa3eb49c2916700865024239854c800f01547d6938522ce277418c945d04c6010c02b803d226e00b48ad92d908e645cca1680a32166465401d8cc1104e20ac41693130f4a21543da9329095207dc83b93f50246042481c8491018a001c9c5855709a5015e02a8fad005a456c21a917d08724e648b34055805a456c23a803d226e0164016915b006645f402a80af216606dc11c9125047a45243988e8f232a146481c862b1982517c8cc88310bb61e848b9808b00ae042cac09077001e00346ce40af807a02bc89b4055822e01548a44117807a29c2083d42d2165015601e913700aa02bea1682392249016eaf2880124ad015652a803d226e45f4016915b00aa462c31390b3289608e48928e8f207220c43d0849510561ff48c886d70a32015ca33826326fd015e7479039007a44dc02c802d22b600cc8be81b70116042c83b81090a060b2c18380bb06a62c8202ad17d007a44dc02c802d22b600cc11c823d224a4524a1680532c720a2c8599039067a140c0db91950a32330441887a1011602ec08494171641007e03780af003d00f602a9125020e501c7d6803d21664f1c08b873121ee20b48be9195028a1ed40b6405580aa501c7d680572292043c83b807126d1015e02a94071f5a4df47479077021640e202ac107280e3eb4016915b007a42cc01d805720ee015408c88310f4211d4045405780ae041ca038fad005a456c01e90b3007650848b3843d00b6022c3cd92990233501c08b8fac80af501c8b9805722e63eb408c8e6926fa452202bd4071f5a4f1c87b8057005a456c2278107007a42cc01d808b0f364a646608a54820f501c7d6803d216606c49e390f6807b198401e93831f5900f623f803d020e158c233840522f9158e8be81070a3e22fc202d3c703ed041e08384051f5a11cc1c04405805a456c9e390f7022e20b4961873122fa465422981b50a02158a08bc02d22b61cc48be8d852329041e8b981071f5a0e04235916714de045a083d42d224a00f68b9802d22b6113c01e93c721ee4664398917d0bb646540da93c0805b00b40838fad080a461423887a3080a46140838fad0c3a452452788328c3b00b42029185046e11fa202c6c1080a459c30e91250f3a20e44528623086a193433a479d8c3a44940838fad0d8211bc8b9917d086a10148b3864d005a109425490f720ee01a40948245229110160838fad080a11943609184820f00b441d9185020e11fea169124820f1e7441d9185048645249be847f020d20ee41d861d8c3a00b241dc24722491b0601686c10ce21cca3d1c381226d1876321883a814b19340529166813b37dc3d1402f80da0b1a016c02f230a00b47d6809d22ce0e2e5fa8a6a843b091c7d640a58c9e192489b919100f2231a04ec02f230a1934859917d005a3eb422e80a522923a04123912500a24aac8ca850527ee) (ReplayFast.packedGroup 6 0x17c420384bf0ac615b450c8d7b0d1a162c4b184fd1305162e2d88d6689fb1cdc2e384fc8adb286452583eb07da0fbc4bc8d8301ae16ac05e8499107e212442587c9096a171ca128aa68ac7158c50c92f30d5612fc20383ed07de15b44b18a511b061cd406b85ad096e21343e083130b82290c6b994cd1262323451e456da5e61aac1e684bf080e0fac1f683ef0b5602f424c883f109612dc25980d70b82360c16e896c8ac751b450c454d87d60fbc95185ab0ca911ae1f683ef0b924aec0f2440788d6101c4458aa088d717c4235850589aa2422235c1090b960fb41f7846b01c612d442987d51e5d140ea17849889fb0fc41f785ab017a50c2203c5f109aa12fc54d85c9080d134e1f883ed0e2214fa258c3f107de15e43ea81e289531f04a7344a78f9e1e3c1f2447f872e54ba23ac2ed25d911ae52584c51211113e04c81c8884b204c4e1440b877210261ca92e4880f16b439a83f107de215c3c883ed07de12d40718908880b51a442b43f78b8a0f9443887d506260da454143e587e20fb40c5853887171b5c0324387897e17c20dfc083037d0e1607280e3171d0e062dd88191042212c43184b90ada177a1b3c0af03e50ce61dd873704a20e4c74c42afa49a2364157432989020ca219bc5a90ede233a19acdaf2752495a189c3ef07e2203a16fc3971c124c9a135c5b10ead099e1b3826b04ce0b4676f81d685970f142658eda858f32342ae85e4858b167446742c1ab96221a14fc3552be205fa097c12f052709740584289861652ba142c3d105f64a02139c0f705b109b6136816302d62d52136cb3502ca323a132c3211dd5048e09193b48027004c515424980262682108c013134508160098f188123004c0484203802639b2100c0130e490616009818483ff004c74f41f580263aca00ac0130029060600986f082db004c375411980260a7a089c0131ad104360098d5c815f004c68240a58026272a04dc0130e3100e60098b4c806f004c5a4402980262aa2012c01315390086009861a803700a4009c021040207fc0528013003602bc04d8fd8802702940098025003602bc01b8038815f0bbc477401b84da006a052c9410035026e0e3803880a70e1411e824320f5006e010801b03020e9c4a6401b942e006c17788ef014a02ba00dc01b0136014c08980af0e422542029c09b0026009402990a7006f00dc0bd405381360d5c089810d00a5006e00d8119021a0d5c0b6893912d629f44fa8a0f072e17241df83d9249e4c020b6c01b023204340ee809b06ae05640528021040207fc4af89e9125217241df819121f643f411c95268233026c05781128037026c00d811326ca429a089c021040207fc7ec8037038e0d6a00dc0250036026c0e189f906b607d401bc33f06320084100801b03fe46b48e086bd1fb21cbc499862d271e11c423591fb23e210d48f091e90a0200da04dc11303fe0804010919b0026006c08c810d06ae026c247809e823302bc01c411380721cc43978112822f06cc0db8f90822708140ff80af214e04342e78e91068500e601082010026006c0ff90cf235a1af47ec80390e621cbc49991fb23e20c84282862d0d8e1b9445d88b9058a4b24089809f281206bc885814502d9044e21a847126324782083c7211c31018e03191d104723ff2031c24704763f1202cc16b1bdd008608b802100c60bf44df86150c1e1afc02c810702261ad41fc8a9e822f008403182ff0c0e185408b86a1134a0bf44df860f0d7e01640ff8135025204bc08c8203042212ac91e82732371084684c82732101080e010812f0252016480786150c1e008403182fd0d7e26fc17f89a50c0e045c3508135025204bc08c80590956416208cc20103fe446408c82732016414415b903e823348c48e382b72129045e1f280638c2a183c303861900c622ac50b805905c216ec1ca85a1022e26fc1db8248822f16ec0318a1700b2008417086150c1e080410182fb0422045c16f86bb02320ee49df8976823304645244117872a0ecc1e883cf07be2a7c40c881b1042493446c87c110c6045ca624063942e185430786070c32018c19b8eae80c7285c02c806315320e5c17085bb0b3e092697b84c31491084602c8021040207fc0948a88814b3d7c19b4059842207d41368059014907d60fa8f5f214d0846136821084630e443e9421d86fe162c3b5421180421854307821105fa1afc977858b07ce2642108c90d015d07d630a860f0c0e18643628eae814b029435340af8c2a183c3038619015e3aba0f4c0c31dfe365208cd0691349045e7af86150c1e181c30c89771d5e2a7c2f383f724823bf42968a6502b2279c53b411383fe0804062c72f0189041e10081ff23ae46e411c900281970e84a65869514c5031666a8fbd234609048da40af8672285a029c0531425029654c876f153d02762cf90d71b1101c62659174804307d454c83a303ea0084546890d00420164546402180e2285c0fa8a99120e0b8410181ff013a008417c89bf014a02cc14e868d0056264454f876f12b2226a052c7b70f8a1ebc4c7402183ea2a6448380130042032c4d280bb1b56264454f876f2075027603883e7142d01c60fa8a990b3e241c170877504ca018e1da89fa80b30d5408640579d920f7a02ac3cf1315014e3288a210ede287201ed14b1f5e08f489c403b97ea5652019d4932746))) (q (ReplayFast.packedGroup 6 0xf96042957702d61f0c430864886db0db4a4883af134e516c525436d810a1dd454d42838bce1e943da8aa1035e02142d083f107da0f9453f85570b72186c4548707140649a4141818d10e20db4404834c87cb02141f883ed110229e44ef855707ca54544bc87bf08be22a23dac5e714cd1e9655082dd06e22a6ca488a668f471c8c38e80208bcf02142ae85e68f43100c9b7421d872a06442e28eb8814b1cfc3b5821d06e202942cb868325351e7634e87568f37066c7ab4475876e11d2392c5ad0e6a0fc41f683ef10d51c662ea803903e51bc60c88df325d614fa375c7072c5d1af6375855d0d791bae49a855714b91b663b98a188d831b042ae855714e6267c52e46c1929e24d44cf86bd8a9e24ea353c7cd1be510962df84248cb30d643294657920a153c48046539422153c50544ab89561d82324c3eb07e2166c285462787e20fbc2df93e68c3b29fc4cf8a1e8c2b532c1728e348c1f0f2c94e456d898a12622b1c4c30bbd152e07980ef003514261f883ed0cb1140e1e780af03d513f6179823089a70fac1f883ef0b36186225ec6ab01ae12f2264c5b3049112de03695850a95129e3b983dc88bf219c3839268880f0fc41f6926925263c22042c085151d0fde0c393648717088c1a740858d7a021427a8503080e0e2c51783f706b2189a1fbc38b08be02142d383eb07e213f41fb445f8d7a0214281816502d624ec1a989d487ef0fdc1c585030d7a132454392f30d560e1c42683ed07de12dc2e480d7277e25b21fbc38b0a061af42648a8728da29fc97986ab070e02141f883ed07de3ccc42684b28717132422f84a707ee17141c58191140d0e2e04285a70d7a0fac1f883ed0a72158c434873510be2a9c1c5850887ef171404285a70d7a0fac1f883ed28da3b9c3838537050621a439a885f07ee2524285835302d62792253c6bd010a101c2a88553125e0d4c4e690e113d5117e35e8085080e117c4b084a70aa60d64497445f810a13241c386bd0aa2117c253c3870d7a02141f683ef1b06129cb16445f93064bcc22f8ee689931af404287370992170c2d3856d09a6154430a8283030e1c44b16895a89a7170c39b831310d21af420389612c5a061c26989ea8adb13242e18737010a169c18987cd080e15b46f989ea8adb0f1c26485c30e6e02142d383130f9a2a0c35e85510c2a06441ac89248993140c53c445f8d561c1c22f44a7830e035c32b4085894e183c0428a232056282a253c08514ce40ac2538359129d129e2038a390a062a1c2ac87792be216dc2e88aa713061cd42d6818b0ac5117e1f883ed07de1704259886d0a6d0a0e1f883ed0c39021635e83590d7a1cdc2818407010a297451689350c4e170c22f89672c5a0a0c0c3856d0ac5117e2e183c7094e2a0a042c503080e57c43bc85d1010a25b44b0891512fe15642d68615031a256a042c5f1097e117c97480850b5a243a22fc3c7021202142d68648810b1cdc281840707d60fc41f683ef0ca625b44b0891511e2170c0428559101e20f4264845e8ca71cdc28183f107de172c1e3880f0f9a560c4828a8311d9185639b85c30ac511ae95c84b2880b0fc41f683ef08d6038c2e48369080912ae2558f2e8a07183c50c83870a06194c4cf86c10b9a0fc41f786a725d223c448985cb078e1cdc40987bf0c2a365413488f28ca717346b98ec3299a17c43538943080e0fac1f8816911fa243c4808c8d02ca157c3294503933e1b042e68ec30d4e1b6439b85c707d60fc41f780bd0a051b6655383eb07de1b62360c6c1133e295a360c5cd1d8617b45288735299a28f42cc83f107de4ba447f85c7062615e43e687c92b06323436046c58366507a360c9631ae624c235ec60f14311a9e2cc85ec8ac70fc41f685628d434efca2989b08cdb23343e0941f0f8e1b0a32cc1911be64bac29c46559e262372328c52d198918ae37a8ec08c1f183c52545e58b5a1792311c42b085a17fc00684168c1f188c2d794b30c1d188e2038a310b56183c1f583f107de299c44585f1153612fc39a865114f215442e0862b10ae204c422885d0c45194630789fd076a274416e897907a214144e0464d882e5852313c6270abe156452e4627926a154449d46158a0a23d2307caa10be2189c25f87370c1e18541f883ef12f2172ca488f1d075e1a344d385ab018650c2307c627154225e454d87370b961dc4307464988d625fa313c5d10ef2185653386270ba23b0c30a462b87d60fb490a9223082a104c006940c8c2b18ac30a85a315422a6c3b8862907d60fc46c486df2635185630a862b8c4e18ac533462d917a151439193508c57101c5508a310abe250c39b85510b460fb41f78a792a12035c2e384c1096a0c4c42646279542189c53385a30e6e101c1f883ef146225e42af85cb1286204c3df95770c530d5c4ef462795421cdc20383eb07e20fbc53389790b46172c40987bf10ba142436b95771b2a277c4d3889322a111ae071846a8c47125c3a385088c3b0c4ca1f461b929229fc1f2897e8c33216428546159286179c533460f87e20fbc2d494f108fd181e99289d487cb17141f292eb2b4115361ca93a11b5d1416075846a880f101c2f884bf0a0a153452545e787d60fc42d381650ca6539a2f2c77107760e5c77287c711d1101e20385050be115b62d685a714d9158e18988690a7113f642f850a880f) (q (ReplayFast.packedGroup 6 0x133c69944d38f8212eea8a8ca485972bf4258859f18ce0b2c6a844b7923a12c63b78d50823f2bf409e8afd1a9e167c5e68e61023e341a255c3b5174511ae3b787751a15047e6a5811f04d22dbc6a7859f18460d5466b8df1194911966a8876f18461d04699411f979a2dbc63385bf15fa34cc267811e88c7062470b411f81c20f0c04182eb023d117e3b78d4e884b23649914407879e3b540f78195015d10161e6929c87f3205c6db43f187924a721f7c6b5098612ea1f6c7cd0f9e1ec440195e687d716f4261848125fe03ac35a8fe487cb376c980437782a60d121a9c3bb072649bc1729248868b01d40d443138e022f74141c66326de1fba108c4c30d6a275a0f0cd95252238ea0c9c3c70e6e493446c8345101506162d687bf1196272477d40a58b3a38ea042d24d11b212aa004c3c7123d001633483e4800700140048a6703c2179c4a180031b72029438380090506021453c8a670a9e101a052c8a9000500260c28a9b014a00241418a191b2e27f20c2c00305060fac1f68f1d0b66035445489d113561a0438f86a30c760f9490441118f7e221446587b726be178a052c0850b420fc41f78819014a06140c981111291064e40d87c10a0a064a0c2c81b0f8202140f0924102b2064c4108863050616847808daf030a08444f38a9a842329fc2d9860683c3002450c4193814a000c410886313a2002414180850d7a2abc52e8a110bce24ea052c82110c6206c3e0881910ce000c0048283010a16841f583f107da0fbc05280d51152274438381930b722abc29f88130bc6118c3298657030e3ca47859521022a1c544da8d9e8327000c4e88a5d2aee0d5c4ea4185903202142d083f107de0442052c81b0f82206400180850b420fc41f7879b0a0a0294088c735113902964108863050602142d08a7f0b720442001c00312f100261ac8009014a1cd414180850b4216ec18988871c76292a004c0850b76002414180850b420fc41f78f4727cd0026af88008814b0f541fc8085154e252405285570c39029604285bb07f22a9c1ea8283010a16841f883ed0bc2221443380a5030e14e430e40a587f22a9c001936512fd000e04285a10506117c052873500062a6a052c0850b4216fc1f783f10af21f5400180a5072a0e6c1d18a1f13ca280c98083531291029604285a10b7e0fbc1f882830626221c40888d50006029477d81119c762942052c0850b4216fc1f783f10af21f240eb82830626221c2f18493014a282408883bf13dd044604285a10b7e0fbc1f885790f92075425881b306b224c2052c28307de0fc404285a10849000e235800309d616cc00285d3022218e40c987530dde06147688f49014906160c282030a85064e2e9837106ee1daca8c82108223174c27585b30e7a1d3c94d86ff06e20ddc10895170ed500161fc8aa08007021414185a108be0a0c1f6916905060fac8ae80850b7e0a0c2d084d30626221c2f184bf07de0fc42bc87d508d6076c25b8465000a000c1ae83950736079450c80d71f5e04440048405027e210c1a982ff14d100261fc86c10109000e04285bf0b42134c1f783f10af2208c2fb80850b4216fc1f783f109a615e43e481d70166075425b8465086a0a0c18988870bc612fc3ea846b0a3e000c04285bf050616842698313110e178c2358e430809000e0848002800b12dc2328435010a16fc14185a109a60c4c44385e3097e0fbc1f885790f92208c3ea846b0a3e0e7c94395e303aa02cc2fb8405000704e404285bf05060024002800301ae07940f08faf077e06cc0c9808a880b10144cf88fa8bef0a0ca9744b7810a16842df83ef07e2134c2bc87c90a1212dc6ca8085144e156c51e4509875e104c8e5863f0ea112de042899b0ab6264a202c3f9080a244a235c2831d0e11aa231c08505061af41f58f0b07da3ca425b8d9f021206bc002800308b2022c3cf88a507da0a0c79483eb1e1617e42fb86751eb2197c231842a896f026425b446b8c3602142df82830b420fc41f78579104654bc042846b0a12196435e461b88d6021428486bd072a1962284c0850b7e0fe414185a107e20fbcaf884d30af2208c3e485052b32288a282c6f50b6602142d094911e3a0dc41c781d502b2146428b863b0b0a1da43b586810135134e1418e8688d702142d0828308bf189c1418f46880b02142d084cb08090fe652580850b7a0a0c2d083f107de54444438e3a86db206c30640258b6600943a74283810a0db43b7828315350db61b68aa085070db414187c9154202142d083f107de1cdc2de857885070a0caf88a6706da2a84abb8283010a16841f583f107de1cdc2de8813107e277c3f7868d1496125c2ed84d306b205944a1428386da0a0c04286d914450fde0ac95f687cb4a9421980730e290db64fe8283010a16841f883ed07de28644cf8a790b720db438383e512f20fdc392853f153621a4af883590f82203c533894306c64e021f2c0850b720fc41f686f086db02141418a19133e29e42dc89fd07da0fbc45483f912f21aac2848df30bb611aa141c283076a27f2141c0850ee62a8404287750ee60a0c4a1862906da02143ba87730f4a0b741e889c113a225e41f285db0a090db6042877515360db4042877307e20fb453c8a67154216e42a783e513be1fbc4fe8a4b0a1225e445480d50e0e1a04934809b10d226ec3e08d95134d) (ReplayFast.packedGroup 6 0x55dc645491d82d63b9248cd435053118b60cd85d50c59015612b8054922b352435a8c6292272554afb816b19dd24460e28548921f103c23d490d921a243c21d8db4921f458422a8f9e921b45348a984491f392426022804f03911e761d786f30f39241e58b89058aba2f1a47fc8ff20d924060548ab502c62b7247fc10b206123f62618af491f7096c14d48f58e7e095c4c348f381d64c7a478c3b91d7123be2ec84df099a45aa476c5bf2679233e1c2906a918f0bb459748c583123afa461c4cf19e92306059887e894f0eec4478823094d22fe2618af2917715f4a0748b98e5a0d0a449cdc511250cfe19f8732889b482c2268e4f23f922de1dd83c52be922ae33b867900410d9e1e78366914b4acca299280913f0e4499548778b3621da44ec59b0b3a34ba038c5d909b601c244dcd97187522362ec84cf1c8102be2ea83cf24a607bc0cf80ae90f3166c2ce8bbe90ef1674698476da9264e8c3b64497908a1204a79849690e32f64436c76f17ad21ae2618af690d32c0c3b78b0090b7267c58143ef878a0fba40bcb790ede2dda32bc04d053915e600a811d06b215e4af88afd0bb20de42d0865716de354469f85bd0a4d15e657e85d906f2136c2bc811d15fa09a440b810320d515e608e83cd002a0ea439e81cb10aa175c45480d525fa20c414186890af121661ac811c90af0104716450596de157469f440ba5be06fa1bcc5051a9507460b181d0823b341c00a840b0b622bf469984c5017a4a8c2d587c50f5e2114706868d25360ebc1bc811d01c6359c5e6435f875e524215ec3b703120d7c0ef87d1249a1c1c3f58819057a1d9241ac37705a920c64dd809a85a30e5416847c781a21af481d440b9a962bf4205820f1a0e132c2d08d510b7a178c44387c1254634ca107c8351a0d0836106820f104d102e00a8afd0f8e132c683840b06f2308c70d80d701c64efc5e6440b90aa102a3e3c8311a0e319c3e38d3290ab26ec06a883d1151214e4dd81ff2a82044c38f95fc907b1c6c089483b8166065a205cbcd081634ca41cc083037920de34e869b004120d63b98d509067223c1c88a4486f320cc611401586f20d6400a8afd05ea341a19bd42525220cda419c2f31a0d20c663382ed1a0d20ae9ca88de8ffb0e6c0eb4645899e244200ac0151a9d104600b932e802b0de41ac83790ffa20ac00a8d07005a191457e401595fa005468384ab072e2f349728d32802b0f44a2a94ef0d6e026c3978015000a443c208809708f520b61fe849890572bf46338d33017a5724a1247fd8ffa20ac09e8afc9057341c41583b519ad20ae4158afc88d70eec23545f9876e17e2415c775072e24641ef48278db21bfa412c59f0bc64a3ca65481781c603945c54287a6da542a140c281050e0e32408d50f284920261ac8d068ffb0d641bcc3791a9d1f4e2e794ed0d56038c2e48e0a857b1aac15e435f877206240ef87cf249a200c40c835e8f8f4a8c05e95c886f30de45b74649817a186a1bcc3790c922bf46998c231c1e335c42488232b111ed62e38f948f3f0eec1da8cda8de3189432cc6e5116e1bc21bcc6590c92047c1bc879f005a19241bc811f0cb21e7c1cb8d51179a554466b47a587760ee45e7479f95fa173ca768d33179a1aac07185c9090213141dc8fe51c6512ae1dc84aa86f3047c32c864906f200b43cf8afc8c8b35441dd92ed1a650de61e785d115fa1e94a2a94ed1a661c6c08985ad254602f424084c519ae1cbc3e287c3108a1fdc70684990d1a1d1c1fd864506f232923d2cafd1a66335c1da8f388f3f34cc6a8879b817a0eec48f478ba4de35423c3ce110d3100b63b88d508007000c016477f80062302114c0030451002e001800a8efb000c3c5477b80061dea392c00310b51bfe00188788bfb000c2fe46f1800621da377c0030ef91b6600187868d83000c3bf437982c60de232cc64915fa0e5c6998c672546194e1db82ed274119265b78d070cb2047c3298d3315fa50943df924d0c922f346a8936319ad19261d192f30d5619245e646538792047c57e85d11b0658b41aa877904d2194c35ec0bd0176305232cc6591a662bf4a1287bf249a2f342e48f17260230fa32ccafd023e17441e58d832c5a0d543bc86530caf02f4699465382fe194c35280d1206a404c0b18a288ca70e9c1f48dfd111a4ccc0418f728c9317240718d908c73058c0b28c9c8c534bfc6244627877e062430ec1652c0d186e92187b68c0f16b46d7411f823e352a2fcc3b5187d14fe1dd84a688d70edc6354361876e221444787e710460af61b082bc82430bb41db82511bc2304a08fcb6f0242353c25b8afd023e11ac39f85d707a64d949f6853f0bf217dc25d9291123917e6a808c228bef3c1c0d4453f8242047c57e8d4f0a7e11aa25bc7751a0d11ae2358d07096e223c4118d9719ad179e08289ff232514fe9b283d30bae58fa232cdfd1add0b2e185933a824304846a5414fa92a21449374121823e353c165846516de2bf42eb873f0b3e0f2c0e5962f25fa1cbc09083a704ae0be41aa838d0612053c18b9569194a020c0b195c71f1209147c641218996308c6f680bb0f8a1ebc090446585962bf46a7846505f20e9c2589279110e12da165c11f059614fc5b745799e9639f4ae983168a7f175cb17870718ce335c1aa84bb194a1efc18587ff26750b2e1658d4e8a0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272a3d4c0610f5231145c385bf165216742f18885249a4c0461c47a980c233d42dd859d0bc6221492692ff17611b062ce83c311d9041e5608acd020e2b52356c82529961a542b8947a8ca74fac67b8d17181616f44f945938b7a051a293c59d0b362d720a3c59d0a4d018603089c113a221da030c0611382164c0a38c5d12f216ec2f1888f1046226a0a3c0611382164c2dd85a1076e178c4478823131a34ea083c5bd104901862c989c100c2147c08381470b3a16ec71d888f1046221c46687c1110a120428f924129ce36bc0ad86530c1a31ca0a3c59d12362ccc59885bb09021cdc4eb95651c761ab43588885110e204c3e088cd0d964904af09327028e1a4427f894e8d2f223c41193148ca71cd4af0932710261a4434b406180c2041c2ce85bb1c76221c44787c1104636545f38d9717bd041e1ca83b70b3a16ec7038e3a81db0b9459140618ca604242ce81db0b76120471d8885110e223c42587c11046041c35584b3115601844e58b2f248254840b0815b016e03b43d489bd0d81272e17483e09383164c4e889c10ee631c42c989c10ee6274469e8593138227443b989cb13aa16ec2ce8c2f138637244eec68d1e3927561db8b25139b0b946b549cb8ee616ec4e4c59d06be2de44e1ce371a9127064e889c118b616842dd85e3110a23649378d3c938327442c9859d0b7638ec44387c113822cbc92094e702b2279c63149c18b3a16ec71d88870f8208445bc924129ce05644f38d48937f0e5499545938b26312a4afc3c51db5253e3f886fe8b27253c5a78cf527d6147c4af855d13a2344c43b8735090216ec71d8885110e1f044668efb0d86507c6d788130d221b240ad859292bf4fac28f89bf12be13d49f5848110ee16ec70085df110e23343e0888511b249bc68b8735283e582477d93e702b61b24312859292bf4fac2dd895e937f16ec2ef8885109612042ea8721020e1aac259841d2786257e4af85de929f33d44a78c4a93670e7c4ac45278186149a4a7cb4f0b3a16ec4a78c091b92030c34685271e3a33fa4a7c3af169e52444ad89d1136a16ec2ce85df1c02221464486ed264a253c2be89b2936b1ad468a49b3909612042dd85d509661074b2549b182ca320a30ac3931e3d139e1cb86148453139c11440cf819e49ba159c2b30691269e2618ae88df71bb437d8020929b36ec1798be489bf537426f40a9838a427200fc65306b202a400f8653133e57c4434894c934b174c01940a9803e194c4cf80a910d22692054c653003e176426d88fd15f20d54054829f2151269600f894c88c7157423144dfa8c2137a4b6c4270cee23ea11ad2a1046923ee391866e91df4b2c6af8296915f384c7d048ab8b76477a085d08d1fa6042c8234719805622bc346929e8d7f26bc14a469f8b42149a318c6312afd15061c18157154513769b784dc89bf4d5c38c44dd91f61afa266c29b12fe1a7a0cfd355002e067a00fc65304d2007a132cb4316ce55ac59c41158e3a04520cfd5b903450456391872d022905ee34d88aa803f007c4674115906e1d42050cb6716ee56d459c401f8ca635cc1e585d503960e9c2ec835518ae07bc0cf80a1086a045439e95f113760a7c4b68007190e007c26d84cb1956106ca238264822b194c2ea83cb03de315c1aa8d73133e13342ea81ef033e17647748c8702f6136c265811522d63e8485481b7102d133664393f484cb453c854911904ca45c208acfaf207604548ba41cf8a821cca050c6531ae6267c2ec80a1039e13742658fa122ea020c40b41cf8bb257c414f850909be1334477914f2152073c7d049a38bfe4f924d0d445235d266e6de917b0a0f141c8a849939656457a481c083120526462cf859d16c1240e8cd8e7512063ec24c7d1f11ff608f48e74987a1ba3fc40d8910c930715f445d908f0a8525fe14d863d0529233e2ec84cb119d25e62cf859d18b925de2cf859d1a7525b63d186d31e9525ae79895768ab716842ad8e5a864f0c2c193440b82ce157420585de92c72d14ab58b6a92b31684714465380e2194c575877315ea2c0c2e989d129f21c8455f8ad111fa1e1624080eb0f0924a65758775160121de4b187730eea3562329c8771186194c03885d906be258c4e894f91227136c4ac487780e21dd43b9865306be24a46ac46538ca621dc1ab94c7099633fc67a8b4f0b7629ea43bc4cb0bb2136c3298877298e132c67f8cf5191234542dd84810e6e244c05e80818f7e1f143e08813108a221c040887e90ef2744a7c89588ca701c43ba8773125221dc69e8d590ca61fbc34693028ca701c43b989291a7a32c41c8865317b2259e1dc92e48ca701c43b989290b7634f46a488770996194c05e85271aca2de2494c5d909b6132c4e894f91251258e68a876f1a25194e6588d4918e20e44329957692c313ac9f048ed81d623b24afc8870f8233fc6898c8d169d10a62be857b0e46592c399842708521f5a4adccff0aba2d3a4acc10320d6254607180e5170d01c6038894c929f20dc3f7494d8bb2136c47e9174929313ac2a1807726b5233e08184db119d250e207940092631bb42758703126220dc213964a92830eec1da8ba8927734c40b28b629273176472049358b76120426184b48d171aac34549338f824a8c64c493189d616cc1d786f513ce51dc978492f8a8e150c0ce93b89253040c46749259a06) (ReplayFast.packedGroup 6 0x2c0a4f7c3031a7a08b400f8303007221a45088c2f04a209ec34a8d58931b1edc6ca8c30845b27ec11683031a7925e60c48eba845b01844cf8a37060601844bc84c316f20d54af88a09075226341e585d51b8227bc9f68c57253a08b4094947d115d26365178b9a92f3018451b8303098625e4af88a08927b16fc49e855d19a62634650493d8b7e32c449e8ce294331a3450c4a3982ca3aea51bc30300c224ac1818061133e28dc5ec83cb0baa37049f686a5045a35646178ce30d2a371a51bc06100720c0c4cf88170b7e338c98087cd14631f041aa8daf196128be2dd89269457130cb084a218986249a4f0c5bf1bd50c0e18180390ede1d640308b5f1a7657c469783550d6a04140b2817f215d137e1aa8c988607018401c8a2b145e007c2de830313c20f2c06895f10c96137c5188ab9168658645104a3193da133c5638ae51be22b7a4f6c9ed0aba051c4938bf293db334464f8df1183d2786515801f00c200e451789e115722c5c4f68b2288172f1c2058b9893c357c414f8a3113c22f1a518c9e115f227b460f4a2f803e1dbc5bb875910d2133c3b78c2d145b375ca5587ac9457018451583a9145a0f2c6e089ef07d2315c1aa84df025251f426188ae945b1d6408295f11ffe0fac4838ba70d6a088c8e64a2b878a00e43b7873700c20fac4368dc118ae0d546708c2d01ae32bc35a825105c60e64185945694430bac111903c868f09441a34a1f878a1cdc5a04a198dae583a50bcdaf17d91ab65779501181d00e6356803900c224ae4cf8d3c8d5b00e462d82c78d6a1d6408291928073130c49582c7142e00e405f8c6f007b16743564039858e00e400f892b00c2267c01e4a17858e00e400f8be4858f00e44958061142e0b1c4cf885b29ca356242dc99f0d83007c61742c7942e216a083cb0129962b1a01ec10715a500e6495803d007231bc59782c718c500e650f80610d8200f45c783cb0baa07bc62b80ef0072103ca008b2f1442257e2dd8235a522029201ec6c100c200f44cf8a2b18ae04b48ba40958d6a2f6201ec061133e1b042ce8a2b020a286401e895f141100f650f80610d82267c51583cb0baa07bc62b80ef007202542758235007928661e584df143128ae2ce895f17b1289e5eb94cb1705288e442884b11551b06360859d0b7e178c442924d165e16fc9808c409443545461b4a038b3a076c5018b2e943f176414d4a1d9646532c5bb4a19a28244bc15691788537135c8ba42179b2a2ffa010c029106e0a6c14c825b1546085c0104a0b9b2a3002504cb790aba35224fecd95158d21ae267886a93eb36545c1492b898627ec030892b13fa57c44fa859d0b7a178c44288d9249a257c505855d1411282e5c49363187927d62ce85bb0bc622149268a0a925701844fd83a913ea007c4954a178b3a257a495c0d10b3a176426d9055142616f42f1892b017a2b42509cb03017e30ba508c2e7185d27d61e589f49417282c63849fd93fa2214507c5bb0149282e97f8bd89413280c97f926f17b1281e621960d1721280e5c7960d188127f646c924d165e4bfc9378b1893f7267c03049f593de45d24f9c4cf157127c679388aa93df0fa40968c5693d758cc69749a78996269a08ac3af022908761df821c93d31cd451b49e58b4227c2169c5cd16c9014e02982d2929b04244a648ab898622aa193c39b064d23f626588fc9283153c784429f86b20a7a38cc3c113c91b3e43b86ce8af30ee44a04123803e15e2033c06702451afe08487188713095c1e482f907120e9c35f44a38b8e128a4f3c3a31dc123a61ca88e8895b153c25649e5831a3e62464c5af119109ee1cf827a9383171471f47a98b42177a254c3b707722e3a15ec3b51e5901863d484a900c20af41ebc7751a750af603087a909520f5c15e45db803e2b121ebcc5b1a76098497f42bd93821ea45e140618952279403087a913821dcc2ed8b7d1786316c69e80eb0ba60b7466583710312524415e8d2f07ae58ca4f2c7a9138201842dd8b7d1786316c97f83f5249a34f444282dd08960dc4a488d2e93bf132c43549c18f5212a44e889c113ab1dcc69e49c18b76274469e8c5b0d6a0e547ca49bd8b4224161ca899491db130c2638ce685670f0c9b1818906161f343e78f7f0f62200c159487982c6581a2fdc3a30bf6221a3d4c4c300c112a60308463898633d2030c7a908c621e43ba8c6f0f5221e43b9846318e221e4231806105ba0dc41d994911a022cbc5c78c630aba12a243ccc4b08c71ea4030846310f221dc43c877517ae1c842e987851a7521e63b9887917b22de469e88ed06be3c74617868d03d123b62ce85bf138521e643c890511d92636ae7930092f316fc70e490585ba0dc4a4887210ba60edc44e84a90aba1e1469744a98b7e385c2ef8189110e12a466848ed8e42174c3c28b5e90f32c5c16e83712922241416e8371292221e416e837129222f1c2548a5288c71ea4231887700c2174c3908bb10f0a33d2231ccf512f2118c1f58d1488c725e41e1806111da0b741b89491298e263465a846319dd263639085d30f0925e60308bb091db2c345a388ed07d62d4a476c5d3161a1c843c247a98f5223b44a7c5bf0b42178c48dc88f10465662200c7b71df6030405b868f0d22209a1ffc40107fe209a108c59d042123b60308bc300c22e3c3d485bb0b3a178c44dc88f1046)) (q (ReplayFast.packedGroup 6 0x7432987bf2a2a137a329d24d2602332a088d501183502066d78937192901fe58f94ff1565007600e81110baa00e441788fc803b0074088807f0102274431dcb790ee62d3a040c01d00fe00e408885d5105e007c1e786e9133e57c42ce8b792c32102c5b385bb09021cdc040407f8bb2007403f863b003e00e426d94f91422034481780bf120109ee4e886ce828f0bec4a28029075e49fc30f407f807204442ea882f003e176426d899f0d0657c406881470ca6167403f85bd04f5051e5638b030b7a051c57c46838072044400e899f0baa20bc434801f145a28f200ec01d0c761a0ca808ab88d07007c5914653817e40ba00ec01d0072044475186ab277e035c2dd8a2301490fce2dd80a5110e1f04a8a8c7c803b130c00e863b0b3a0fcc360839316060bcc4a38ce287e700742ce85bd0bc6223c41183f30a7f0e4c29f43f3803a16742de85e3111e208c31d83f30ca500f62708812803b18ec47e803d0c76007c06885d9003909ee05e869f183d00f601e863b15d618ec00f859d2be21a0c5098a0904f62bea341c01f0b3a16f42f188870f8227f2329c01f158d00f631d801f0d06194c05f803d29fe16f46ac46538c76007c34188250ca60cdc606482590b6007c19b8c2c8d072b1c34185bd142600f45824683904a2c0203fca13184201fc13d463b8222175441780388b2f1cf42ea81cb09d616cc37a85971d82144caff863b0d061a8a419c7c1141520562dd829f90660292088c29f02222c5a374c2dd102d0a7e4ad811116f21ba400f829f022217643b9881713e62c8c5a783a906aa2ce4a3e82092a351ba60888b79053e044401c8773102e210c5a7429f82220a7c5bc440b9b2a2c8a14fc1110816223c411829f102913c627886e8902b18345a747df96ee57845a7429f82220a7c4f9811112720a7e5bc840b110a00e41e482fd0fbe095c44388cd0f822054af8864b1b2a0a7a40ac3c905fa1f7c12b8a1c881716fc2ce8b7d0bc509e61788278853f2c6c5908b1d0736556cabb4111807253e414f881512b20a7c40a81110b3a21c4af88355157e133c5ec85bd08150a7e01c94f9102a044400f85d9053e133c4f68a11017e290606895a2942330bc3b98c0893db0a7c088801f142257c41aa84cf0b7e16744f64a11853e133c40a8111003e28f46eb85bf0f5628443d64a3da57e30ba14fc81502220a7c4f2caeb13931dcc581490181862b0c3b98ac8853f044400f8815158e21a4af880d106aa0a7c4808de292f32e0c34a8bd6902b20544add4f900712056088881512b6133c55f495b902a2f64088801f0b3a16f42f188870f8227d240ac11111fa16742df85e30222007c50c40f591b24934aac8815030e46ba078c0f101ea006a49ec3fd296d1a5e4bf82da8223044401c869729f224f44accbb10ee62f6249ec03929f216fc4ad893d0ee630bc4ac8d94927b16fc6048d95127a1efa4add4f90bb21b3c2df895b0ee6130c4e4495ba9f21764367835f0b7e25e42ce895b0ac51a5e507803929f227942bc869693cb27940888bb093cb04442df80a5111e208cacc89798b7e221449ed24d260232f249dc5bd0149241e3ef837124f121b61ca89e52a5d044601c82fd079204444cf893b0c9624f443695f117b216f44838a21173121b64368bda927b0f2417e864b133e167451e95f1127a16fc1e38a41193e31f42ae816512f129062df95150f7e49349808a4119a128f61e485bf0c9632bca8a8a3d0f7d29062ae8a209277267c088803905fa24ec5ec82fd127616f417e83c917ae57c43258a410b3a241c2f04a418b3a28ee44387c11b5e2e6249dc99f12760f242ce8d592be2192c49e493b8b7e0f242ce8a3b2be2192c520893b0fbd29062df859d0f7e22146d7844b193d28ee2df8a3b147b49349808ce0947716743df8daf06aa32ba49dc257014a221ca55893a9473130c9d84a3781ae22aa50cc885110e284692687c12602085a4fdc189077e28e2373c5bf124e177c3738c7c93df2214443924d0f824c04505411180720bf41e4899f02221dbc5ec864b196216fca8a89598f7e49349808ce2822300e417e874102222e0c17e8111133e25642de8bd892b30e9c17e895882230e8c3a0899f079216fc4f78c2f022254fc5ff41118746167408849ef8b7e0e9c4acd27912b1277e4428887249a1f0498089779b5e31fa4acc887014924ee4428887249a1f049808daf17d121ae4438a0e8f53103428c438981660e222b8c3bd0446398a286c0d707dd0fe61e582ff25390186a65869501860fe201cc061133e00e2116d2910f5100e61168c5b045a018401c8c712be216745978c630aba14341818ad08a1b2cbc2de95f10b3a14345c78dc106aa15be26189ec8a1b2cbcaf88c630aba16f4af88c63165e0d5461b8e03188100e6116803918e21dbc637422d845a166c2ce80610a1a57c4697450d92ee08b6030899f04590c0e26780bd04f7059434f81d30ae215bc3e287c3108a218424e8a190a1908b6181822d003e21ac60d8b6315ee27bc03095f113be34c42ae825105ce4a1c13d87c30f821a34430888729be583c2ef85b30dae15bc698893b0a1921ae1818b7900c20c0c4f7822d10d627ec00f8a112be228dc1288d95073e09ec5048d490f862564346816510c215bca7d960e946f57c400f886b164a30845098a2f8b761a7a4fdc303045a) (q (ReplayFast.packedGroup 6 0x49e417d8ae487e716e42ce85570bc2223c4118d9707e51a7e2ce85b90aae178444788231b2e272c62040c58e7e005434983d30d3e095c17d80f70e2a0b5403a85f701891a7e2dd80a5111e208c34f4693904a2f3201cc039021222322b0c35d0f1900e601c8267003a158434987f10aae16743f885b90bc2221442593bf0902130c06b959309711006211842108011fc660387c792be3652362c5b90b3a3c5467f46938ac200e42ce801d1a0e16e42ab85e1110a221c92687c116fe37ccad9456186aa1582302caf11a8d158600e80c50aae45fa269c5d707a64fb49b293bf03961cfc1d495870c090316269886a807300e41aa82670e7e167400e80c5023a2b8c2ab960d15760f4c2eb936527da44f42fb8e52818b099c2ce801d0ac2341c2dc85570bc222243de8cbd031a4d9434982fb1d9a06f403e83d3039626e406288a88d270f4c39f869304ae03dc362470387561cfc37b87ef13761a6c75246939d9a167468385b90aae178444487bd0d2606f403e898e8d27063465e4561803a069c3498561031a43e22b0cb9d031643e201cc01d00721582349c59d09861a4a2b0c59d0ac216e42ab85e1110e1f04381403984d2007413387c7007216742ab85b90bc2221c3e0951515bd00e600e82670f8e00e46e0859d0aae16e451d85e0807316742ab803914051f1e5128afc8ac316744af85608f5316fc4be80a48e075454644436389c64e040e9816506c515866d78c848a7f0bb463842c5879e165a133c26707aa00741628109099e04742b08a5a858b0b14133801d0a7e35442ce85b90aae178444387c1058a1a5e6ca8c2e8a7f167429f8d510b72155c2f088870f820eac1ca81d7270202cc3d4890507660ed4af9857915ce334c12b80f705f6072c3818e770d2d1ea61ca85e1110e0eac4ca83b52be62b9c67282fb24f114fe29f85b90aae178444387c1120a0ed44bb453f8f3e14fa386c3ab04ae39c43d3453f9526329a162c2670a7e0b142b0c8870f824a8a29fc2670ac214fc2ce8557159e221c3e08ead0e22085a29fc56104ce007429f882110c624ea29fc53f0d8326fc5fe456184ce00742ce86c10aae3ab43888ae50b3a155c7568711077651cc35585610e1a2e9c4b78c408e1b16742ab889b159d1b062de827f137e335a34fc9cb18cd09fe41088630149099e1338d15003a09fc133811d15d61b04162426784fe099c34f46ed831a20e234fc01d16061bb450984cf1aa216e478094ff0d3e221c61087c12be22632376cb03099e167409185b90aae177c1aa88870f82255465843638a160d8c6d646e98e22530219bc85f0f82155c2ce84e302ca074ca88848b0a15099e13f86e904ce133c19b8f0084cf1ba413386ed0b7a155c2ce85dd110a236462a88870f8202f40e995f119a11beeaf88c9e8ddb16742de85570bba0cde44288d918aa2b92133c6e9066e133c1338b00866f1ba42de85570b3a177444288d918aa2b9419b8ce08dd3007457e81230f8d1a4e5d689ad197119663498c688713221c3e08daf13be2e6a13fc38904fe196468a46c5aa7617da32cc5570b7216742f08a31110d09fe1c4827f0cb2155c2dc859d0bc21b0644288d90d5b315465e46598aae16e42ce85e1110a236462a859d0bc2221c3e082170cb2112c6204389803a354400e8d07003a0e22225c2fd0796095c2cb43898b7a029444387c106aa12ea13fc01d0896354468a95a917b216742ab85e1110e1f0413f803913de277c1ae8a070712075a349d5f118bd1a0eaf885048bcf353c3a08c22889700742ce844b1a0e15845d8444b88960074ad484c30aae16742ee888511b231542b08ba68897007422588430bcd112e00e95a90b3a1a0c22580a48d072f34b068cd68cb316742fdc4c3019d176e26187110959165e07b953d1e5515d611a8d948ac30f1c13f44a58e1a1962225c8870f8236bc22588870f82221492693012ab21b1466c444b86aa2e52133c5fb1e0100e61e1827e803b00e400e8b5e83430eec0c283971eca064c1338efa830b20640c2952a82230eec1da8ccc815f0ee472a4039803a129401c80af0ee653e469e40af803a068400f84a50bb200e44128575079e175492980af02223a8c47e84db059a44fc57a82f3183104460888af6815f068401c801d094a20942ba80af1352007c2d083bb152616f477e85e30896158435685971df22b6c4a188be8b2f0f8c2ed4575803e2af4a808b80894b1a0c2ec81a1003e034400e8ae9180602ec4d395a28343007401c81a129f2275437441a18072216c1e780f70aea1754374801d0b4212940d094f9199a0ed446b8a931a62326c4988596834306841ca85a11a76306469e82bd0d263a8c35b86b90dda1bec0cb88d71b9a044c69782710b76266497b81590f5216520d0c3cf01ee15d40d0825705f654d2349cc99057a2a4a252c6e9072a216c01c83cf01ee15d400e85bd0d8212942cb89a9089634ba252c5bd0b420e544d485e308960eec28f8a471a7630646658d971032206c7728f951b9a23640ad867f0d26254c35884a50e121bfc3f8951090b71ba400e8bc3104b0e542d085bf077221b44ca46e9803a1a0c67a46c1928a1aac7ca4683803a2d7c00e80390d06267c3608d3d0c2e007c2de876f183234ecaf88d2f11fa26ca360c0390d06007430b801f1832540457a4683803a24ac00e8bc30b7a) (ReplayFast.packedGroup 6 0x6ec64c4267803a00e469985a11932155c21181bb837636ba11ec2a708be0d4411e83ad03a600e421085b9091206349929491115216643838267110a223c433882324ca26fc67744898842117c1a8823d075a00e465a83951e02221c3e093812922331a210c45f06a208f41d68039003a332467883b511ae108211ec23d0b42117c01c8267111e208c2448491137e33da248c267111e208c01c8d9719e9122601c8cca88bf0d541a842a7803a069c01c82a721f2108e0c6818b17410a9e66482a717811086a488d2a86d3058c0b28c9486bb1084211882686a3168400e80391a66099c44387c10b4236bc64c41d3807234f401c835106ba00e400e8d331996155c2de83c10e22074c2b5899c86c700e467a435d8ee633d21a8c01d007234cc2d08ccb031a0f04388833509bd0bde01c8bc2847b00e400e8d3283a731540c686e8837b097400d40818102285a01cc01d0072074c1a8877505ee0f4c1ae8363037a2204381823d0aae16e42ce8a2a847b539c6ca8c1e837b155c2dc88a90e0e1dd42ce8ce1031a158c1ca83b5110a222444787ff0f7a208c1a781bd047a0f621b1c8a90e0e16741b184c3072a155c2dc89270dce31f41af818d2c66327a1b1ccaf19c20ed42f3435d807200740e9835105ee22a438380d50d560f4c3ba83d5023a353c66b82bd06ba1c0ca2d8c2286bb167425d8ca50f7e0cd44258187146e1c5217bc1d3007200743ba835d06c61dd41ae859d05ee2f5a1b1c4c30b3a2704349435d9a9e2f342df86971102141469f8cd702ca23121a8c3d5041e16e41ea85d90d9e1dcc2ce83511962220426189c286a3155c2dc8a20866f493c181c393076e0d4217bc4c31381074e0e983030b3a00746838c090b72155c1b1428390aa0f4c06a88a926ca0a0c17b8c2b1e95074e1b483af06060d7400e8d070b72155c0e983d30e063224231892683a7155c2dc859d1a2a524439b8cff09c6059419b88870bbe117c0e98491091218621b4c3030072167400e84b70b72155c1b48c0906c736543e0888706c50da601c835d0606176436788a90e0e0354355801d096e155c2dc859d06d224a49df9365099e177c06b8187096314ec442436980720d7418185d90d9e007425b85571a2632f40c685f319120d141b48c4a890f1efc433896886d317643678cbd096e155c0c688a90e0e16e42ce8363110a1ffc1c54303803a0da4181835d09a60e2412dc0d51152198c2eb83a90e7a0f2c0e58703106221549b7825b1e96583caea8e7c871337042694303803a0da418195f106aa0e242dc859d0add0e266a88c231a7e130c2c94303803a00e41b4835d1b82048c1c495f106aa16e424384cf0b3a0c0c49386fa890f16e42ce8b0315be2be439b9515124e117e3df84870f850da61b4835d003a117c25884c30aae16e42ce85df110a212c2f080d48963353c6be8c2288bf0d746e088fd0bb200741ae8dc1023e155c2dc859d0bbe221c44487c10f7a117c376892706aa2b7a22fcae5284a33821b4c0390986007422f85570b720da41aa86e686d300e400e845f0aae16e41ae859d1b8221a426785df110e22243e087bd284a1bb4670436388c6177a1aec36309620d745d8801d1a0e118c0c585570b7e16742ef89271c2e2214644836911021b121aec01d0eba1a0c00e835d0986155c2df859d1432177a341c01d06ba16fc2ce8c230d0620965158d9486bb0d743aecbcd09861a4e2ab85b90b3a177c4938885110e2e643e0885f11021a4a1aec86b0b3a130c0c585570b7e177c70b888706ba0efc3e088252c661d72435ca25024512c61b184b11762007401c8363096212dc0c585570b3a118c70b885b877e32f225bc4b71a1120e651589f48dcf16742ef88870f82249c6ca8bf289630074258855706aa1b9c5eb8b990d3e2e9a373c5570b3a130c37348259b5e31f2373c3550dcd12c61e68bcd104a12c46a78d6d184512c63df924d096120965e6801505fe192c34bc4b126da12ea258c5bf2602335a1b1c01d007212c41c484c306c506ee0b181ba8713155c2ae820f2be234fa1b1d5a90b3a1a5c1c489592be220945e485df110a221c3e0885f06c520962ce8bc7066e4ec21c4c59d0316385c1e383bf197e0d541c44697ab52177c442924d19ae23ac5e644b18072007422f95a910e2062c2ab859d0962130c2ef8e17110e0f1c3e08696896321c40c585570bb21b3c2ce84c31c2e0f0c1e384b105f231c2258ce170766192c1c4ce17078e0e2222fc45f0962354a403c4c31c391fc640392648f8f1c44754448790c2121a360c6df23651a7e0c685f28bcf063419a43898712177a2f0c6ab13e10fce1768b0084cf16e478840c585de2e0a01cc267018a00e400e83950b3a0fcc7808887111e1f044118d951b5e539c9958be911022fea1f9c7c70d8209fe2dd827e84cf031401c801d0bce3c0444387c1072a223c411932b042d031600e8267007203141f9859d0aae16e42f08885110e217c3e0951506be4934ad0869307a61c0ca738c9e8d270d8c5e345f987a620d438a43f38b3a0fcc34983d310aa1c0c2fc8a9318650fce1d782a10d260354454866326de563a1a2c3d30e7e095c78382fb01ee1c541a282d4818b00e4133859d003a03142dc85570bc2223c41183f3072a4cac67043f38b3a16e42ab85e1111e208c44387c11b2e1a7c1f983ab2546)))) (q (q (ReplayFast.packedGroup 6 0xe542d583af07761d6412b82fb028e2f441af89bb1a86528466e81431a961a0c1af8d43075e05acab581150dae1d4c6de81c31175050e0c887111be62ab487087cd19521f0437b814303a909361268c6c84a71cdc27182531e79093617483bb06be350c0058682828b0eec0a2424b87764962105c5ab05a1064e1638c6c828b516c61440f5872a0eec6b18c2905f633749d6932b1a962064045c42501e9002e1ca92e280070ba41ca85cb07761cdc1ef82af1032206c40f837911f2493446c87d9016e0304aac81e529b633140a2805d00061acc35782b5056e1b6400587990f62064c36686ff0622082c126824b0ce6022a15fc2bf1a1906061d78257052e49d41e8873f1e0e08543dc86b90d6e2f742c18180897b213c1a642bf801214bc2f38d571aaa1cd42d482bf04ae0bec0d294f917a2352c24085c919ba37cc3e6880f097a1a0a15fcc6d05d21af45e893bf26ca22a406a80d7030e337438386ab057d1af630d8c6c8bcf355c29786bd034a179a35ecc2918da0b94297954d0d4a0c048a24697811a006a297c52f075e355c34b81a507a22f4466e94f929221c0c6a58d4321c232a234bcd57075e002463694910506350c5e892ff0f9a1f04abb8682828f3cac1e780f7032a06640a345f387a217ca349c5491176080c94d4283875e072c141452f9852355c29781a517a20ee42e494f91a9633740c886e303c514be6148c6d05ca33741f48bd1277e4d9445480d501ae061c383871f0d564dbc3f487ef195112f66f987cf10061f443c8819107a217241dc830b2a6e0d24383852f044257f425e82d48d070d5c654461b872a186697f924d10320d8a2f3d54d1aae179c1e88c2917a235546ca87410f7e493416e8d4b1be63b2a2f9c8530af653b43b486b71061179e61481e918d917969b887328bc322ec0ff41fda0ea36520fdc1fb03fa202a2c8c59127c5164e42684b88adf13fc0ec456ba7d2532a2b1c5c129e915762d18481098220b2076c0ed169d07d61d681f48a77170424084c11c891416a4b84e30b21137e35a830b266d13261cd92e489770f042e384b31e7a1d8c20e811d0e0e150a01ec5cb0e6e00f46b844b185ea0f6224cc7cd0a46203a248c47f1032241c40d4363876e0d8a244c3a31d6d0abe1dd87bf0f820abc7bd415382a610aa22fc86f0fd9108e388953688430edc1858a0d06050ce6172830b06710fd693194c487d33cc46ca4313906a262a132c0d51152072c189400996ea002413295f116ce1d5459c85b125062d0c5b7858b07af438458b438ba5fe2c5a132c00904ca2d7c5a78b2307162d0c1da840b1ad61efc17982e5249a2ae459787f929f22c5c6f98b6e87172c8c5a78b5f16f2102c3df87c110360e2c1818b2e871749341dd838b18262ae21c5c3bb0e6e1fe458b9559030e35ac5a18755167237cc1858b6f13a6023c5b343798b565482132c009075e16c43a986d70eaa5244132429da8760a72199c3332ac5054e73f866525660b62004cb7516be00240a986a516ee2c8c34a837916461a540b4916d091e13045ac437981a240d41a8c0bd01862aaa0a9cb5f16ee4ba455c83a7017a054c58b83cb1b06035c1f482e1068f0e1c30d4153a5d22ae45bb94250f7e493413492ff165d00260048b7516ee2d3c1a38b1716be054c55c92a30f8a21143d787c9017a27445b780d506a2231ca648b2e86a32d7c05e85a9268a12042e089e90932138427183fb16ce16bc086851282a722a438d871f13a22dbc06a83d30396173c39f962303de4fb43bc860113f22d9c0a985c109c627a43e4840b2aee366c59c434796be0d443528b230d2a2c8c1a394f903d22cba1a3c1db16860d1c5b7435196860ed45af839706a22ae43e988c7076a467a1a8cb4316be16a41cb8351165e4bfc1da924d10320d8e17483d886a32d0c2e783d104ae0beca7c94ef0d6e1da45b7809b0e0e37cca9b87cd16721f041d582152b9a075a1a3c1a7032243c2133c1450efd02863908612801300245bc8b4f0ee22dda004cb5f16f200245a7879b157100260048b4f16ee2dd45a183bb01422dbcad88c5481432ddc3fc8b2f169e16a439b85c7090249bc46e87c1119a19b440788f9264e13fc5b3400996be2c5c0508b79169e2ae405e800881432c5c0508b1716f22d0c9d68b6e814302845bb8b790b522d3c1cb874100120fd47b28b2301662cbc3ef82fb1e9d02865bc8b7716ea2d3c2f280a0810308f40e98039003a020469985570b4209241a383d311521c1c1a88395199606340dd826686a316842ab8cb5031a06ec64088810e0633bc60189692aaa24da1a3c039047a0204124801d0b4234cc2ab842303760d8c1ca8267993222044f5424987ae33d208fc2e92af60e2a040c11f03a6099c2eb82490b3213241a3803906a2096c1aa85570b7202043e0888711fa177a1a8c01d0072074c08f834704ce175c26485d902462bf41bc8d2b0d7a28ba1a3c11f03a600e400e83892be216841a385b90aae0d54211835106d206ecb148b92868f2f0469585bf0aba2f0466489fb1a550a9e25885de823f0d5401c85d9003a0a9c08f85570b7223f44938c98854f0d5413381d326ca061c1e685d724a6370406a82cf0d5622a441781cb0b421cfc01c801d18560e341c783470aae0a9a1a8c1bb18ed0d1e69a8c1518b2325c6648735068d099e1aa8266854f) (q (ReplayFast.packedGroup 6 0x1fbc99286f70b421a6c2be857b16fa077404d86d50eca1aac10181f70bbe221492687cb05d20d840758b168f972c346f98b3a8717082c3d0884303d202045a78b170f960e2a41acb79275a2d0a1c5cb670a9e20d20f4c7a1041607a404080ed0f322d3c1db839507be2064926838a8f331e645a7486ba49a217e6f98b4283d30eb442185b90f42082c37b80810ea21a340f483c310be078c3e688698f82102a42fc191168507a65888b0d03d22c1a42ac2e726851a5e04986969087210c1ab885381022dba428c24915221aac4f0484f97621dd45eb484386ae007241ac5a111e520c65d882e517051e863d08c3684cf12bc409405d80ba099c0ea40858b7e0212256c557095a36ca3e5c3ab29211ba611e8b2e895b1f2c37444a398aa1c4446f878f0945082e10584ad0fb114362869508841712b4105882d86b23222413ccb10ede32ba40fc41f243514de00293cf1c3112b61ab820b06aa02045a7440b88162d7a251c5a109c6153c25684a30a6d202e0c3834c8fe3153ca8147ed8902544429084b28fbf315459d445f83a6205a108c54f16cd082e1058c370fda082c3ef821126ca061c9df80d71b720edc3ba80d51152329465786ab0cc61c1c141936f17e63c74172934308be327a3f6c5a104160edc64c85bb0fd3130c174958a8423082c108412982b204a40e447df84161f660408b388fa71dd4657420b84161e861ab8081165d1e6e6388c551881082e105879b04ca1e6c1d686f70ea21e8406a479b86ae1e6c04087b98eea00741db8b6f16be16e417481728f3702045bb47998eea2dda105c35707aa082c3bfc1d30c75082e105876d847a2de2105c3950ed905ce1ca85a104160f6c24992f682df05bc0b9816f0336024c0e4476d8d6a16f47ca47638a9e58423aec71118aa52044b4471b85d2092a22fc45f12d10846658821119311bfe2a785de8ddb1dd463746e98996293236cc3e315cd0a960c483ed03be0aac15294d086370ee46c542cf83961cfc1e980d511524efc167936484fb16b439a8399018609f4a6588cb11aa202c3c9831a80b70c2c1de805a8a9b16b42a646d18b5a1cd40c2805f2b4a065a13ec695018609f4a65458f8772002a196cd890dbe05ac196436586ca571a1f3c747210d03d60c893471cdd032e18582231be606449a340638196018c17f8c2880c732a403182e101ea34342c783e71a71163e02a8d5487cf16a474540cb80c61b6465482fd00aa0b841048d551a72032c1288c6c80c7018c02a86cf05fe0bf4352954d020a56b41f394d9236d0f9ea3393f328ca48ec800824123a908ee008800d0359018e11d806307ce163a35ec12d277d0f9e9b283d303961cfc1f393bf11520354167c2cf175d163e03185d7105e0c0211dc2ff0db1086609493be80c7015436c82ff2a9a1a94a6c806328ce447a031c0550db20bfc17e94d907ce5534352806327e604a409a91170eda0d644cf81a7162a445c87f823b2221018e1e68e7b0e7e4e340318fb9043608643018601001e00444ed43f9a156426c0da8f8286cf3fcc91584451fcd0cce027841686074e1c76287048567003c787405586060ebc39e82b30b1e072c1fc825705f61b4407b83cf00aa39dc30f82d51e0e0324014866700ea20dc1b383330af6559a1fcc58f06060fe4181858f05661af41f88881264a166413294891a1a569c1ca8da107b1045e8648117213e06d47c446e7824a4efa2c7c58f06aa0aca2c7c30305661b9c12b82fb0dd222041d7870129421af437b93250fde1a6c5e885990af606bc66f86ed197633f4688818902ca172c75d858f02a21e8c4c146ed99ba0e54376815903aa1efc9fc8d568ddb06241ca8d4302a258ca374c5f306051b9e15986bd06060d7c3738bd107e2337c66e8d0d072a0f6440c881b249a1f049b194e71a891b9e37b87ef0d364c942bd89bb01361d949ef873287e334341748c6c85670c0c36c82ff07e20c0c36c82ff0d7a37040d795f102fe32a466e95f102c610140828d5705662e346308dc326c50ace1cd8bd107820c2c39b81890b960acc9b183e507da1d6c86546e39bfa4d2a14ed1cb05391b6635e81af06b51b362d58a928d8b1574a4283788d7b00241ac80f482df54240b7854a8d731ad4188424d8732094412646b3ab6e034c01b926a8d07170c38c8711031a1fc22b8c3990fea4af43d843038ae20c0ca0a4571860634341ac83031a1a57c46a18c2919520e643418d5716ea059ca6c8cdd06160c8c3f987e7108631b435a85708d070c0c6868359060634344cf8d4b2be2350c614839f16ea1a0c2a98bd1031658ca357c4bf02711a0e4cf84d28ce713ac7604303860634e232ac0d728ad18b61808e5e8bcf172cacf4573a99e4d0a297c33710310c0e1ea80f518520c0c15e945a860730a46ca87c110361efc9268bd107722a0c6a583031aae4d8c66e4303a9f20c0c63644258aa658ca19bd24d1dc50c562b993d286233cf4428853a85b718b4a8442d18af620ba163c37b07060c5416d42bfa92e05aca4f42b789021ad412942b58902158a126c6b511a1064e01b81c8828b0ba40054143866e4bfa07acd391a1a0afc3ac81430d9e002407a81451aaa2f442d48d65028e352c66e954d0caa31520a3c2fb04ae0b1207ac2bf0eb2050c36780f5028b0afc3ac81430d9e064a0a1cd0d057e00240a2824d028a) (ReplayFast.packedGroup 6 0xd4e132811d15b21fc45f5412984ca04a43e088870b360d4c6b983e315d90d4e13281290f82221c4a08858846b04442cd8235123a0eec2cd82650c3e3be45f942358b36099409487c11036221c11a889f0db108d61328ae12a022fda094d57715c22f8c5fb4111825204441ea863c822304440948db91a7e04a40888cff034a082c9b28db903ee061c63183b70b72334460f82e5084226f43f085291cd504a60888359034a082cabb87c1103636e44438941046a341a088c111089a0d6410583530252340c1f08c46825354141d9819b2a12082c09484a7aa0a0dec0cd95090b423b940ac94e10a1a0722094cc651842334c1728421133204a472f435384160d4c6818c470a0630121a9c3531a82333c60e833918bd0d4e6a4846b17f60d4c61e446b98aa491c44f444d822209946b2812f01ee16ec2d0846b05fa113409f8137097e02cc2f192910ff911ae2dd846b1a56307467d879f1ac511ae23584a71a0511ae2d0846b077618542f184bf107604e230ac885110e23643e08c552a422fec0618cc688d730846698d31076a358a226cc791942327464a83c10e22130c4c4411182220d6410595770f82206c1cd846b089a54141d983dc8a1b024c2a5446b841655dc3e088871282206c1cd844d08d60f7211ac89f187e18545fe411186b235942dd80f7025e166c132850d02221ab42ba82352aed15d6132857517dd1ab64a086ad110e0eec1da88328223166c08886ad1a6e247464b46ad872a166c2a7894125ea221c17087c12a4a04da31ec35919fd18ee12883bd04f912e62a784c309021774442884b10ce12e494a8968894f09946418c050c76129c623463b9e56061c65b860386164ce2286c63b1a2a1cdc2de86ad04ca18f430186bb180e14345f046bb916e16f4a4b87bf0f9223643af87170e0e16f439b9657112a138445e4603996a300c3018c448d5b099431e8d6519e2301c0619497098612043df87c50f82204c422888710fe13dc2ee463d84163594642463b9a2a18f4132863b0e6e153c2dc86ad08c6033a356cc450a0a2f8231ec2650c761cdc2dc8f2b030e1d7465a850517f118ee2dc84a318e9187e1328ade8c07287c4cb45f98b722b842518ad68a371bac4b443e187c2265a281ccfb094f093465b4479a70e3742232c54f013911362dd820b18961194a8283b31a2a1ad4226876088cb345462583ad089b23746048a1f19790f866028a1f196d0eb6356878a87433154683438b905631521b0c3a10e8a0d845e188d30d2a51bc6ef438383221d7202ec7c1249a1cd40f281fb00b90dde42d81e286c3289c5e14351980a153c603429b978e153c5e640858b7e168425385e3077202120f0c1e119e906f62ca829a825f3cac0cc8195105e161c07b83cf0126046409781bc868b16142bd851684cb0c641ab807f81360994040835106ee099418c809b05a20bec04083ab00fe26445be85bb0bc62214443924d003a0d141b0437784ca0c6404d808100fe17cc12f8835162d0d8693c8b7085a30b4404082650632026c1a8c2690c761e641e88702868b217c58b42d1810201fc13281231e7e16e42d08b170bc621ac44242c5967a365458e426580fe099404083550f32097c5af8b17143a232c46a924d0f2637cc10b42c3902e2d7c591874116ed09961d686f70ea21a340408b5f1b922c8a07dd3211a4901fe03f80fb010222041aa879881f701fc18c809b01f600741aa80f7079e1dfc38a80d511523aac089808104ca37f45be81f70e5e1e6410c86bd05921fbc966863d089a11e45ab83511f69099600e83cf01021e6431d83ad0fde1c5406a88a91d56044c1b0863d1bfa4c2445c40fb8632026c03f808106aa18ecace85d906aa0c6404d826501023cfc00e80fb00fe1e6431d84db0e7a0e0a132c07f0632026c1e7808106aa4efc92982650af64c92132ca0516a61dd45bd417981021e6203fc5d90632026c03f8265047a05e417d870082f300741e781cb04ae05e407b834513ee0b543338e2282f300740e583ab04ae1bf41e78603135e0a5499981791bfa012c0f785850a35099603f88810589097e11e801d16dd01fe18c809b047a097c03f8b7d05f616ec2d0838a80ff08f479f801d0b76097c1708319013601fc1d58355024609944c885e3110a223c46c882305a21cfc161426586aa097c11e85bb05c209945b3854f1cce221444788d910460b461f085f880ff176426d823d1e7e16ec11e807e84bf0c6404d86d504be0f3c0e58257075639dc07b89f70c3e032400e834505aa199c35d87431e963c1c1bb8502858b16ec232425f8632026c36a82c50632026c36a81a50daa1d942dd83190136119407b83cf04be17fc93e827325aa5114006955f03e650442bd94d72bfd097e12f86a305a257fa3b2c5bb0dee1192301c2570c051c0679f8e408dab08f479f89388887110c90f4603879e54f40f545f98fbe2d4a1a8c54f0aaa2d5203fc0d100fe0d4481741bd837a54d22fbc39f0b42075229bc8fd1c811196040899116fa0e2e2f18869110d0b0e2eb83cf0396494c43e936501f20b0c23243838632026c1e79365227e17dc068902f06a222d45a34361870617e2101c2fb04ae0eac45641f780ee14da0f4c6030bfe1ca20eecce10ede338a04dc3550f42026c0408b4f0f722dda04dc1e9108616e428f87a1041602041c5863b0e02))) (q (ReplayFast.packedGroup 6 0x19441448cbc8043045427889e300410eb62798cf51a2a118c2d085bb18960eb42ee85d50d5a1ad446e88e10f22146c68343ad910a23641d641298252311a286c8dd11c21e4428d44f3813201842c3839b2be6381c34e41cd80c23a240e684f2875b0eb468a44f38bb2135c2ca86ae839b0b6ca8481cd09e61432357c10522de26144ff855522d5175645b8c4f077a32fa0e6c2db2a0a54242ea823508ee15f42c684f306e20df407981cd005257b2356c5bb0e2e1d7cb2b926f0e2230e234ec5bb032716842f184bf1076050209fc13f028203bc07980c90232064a342c4c317851a061cd8e0689d3118c6e784af8d6a312a23bc19b03910a3608c828c80bb017440d4051a77e4d9435080f301de065408c81c500522434028829881d316f42d0847681cf12bc07480e710261df429986cb09d11966390892f15210fbe6818c4707de33ba328cd17189a0fbc67b43e387220ba498b41818b7e0e441f1402b8e7e0bec1e882031e0e0604078868d0d3a0b1c015925c810b155404244798cee11e21c5c711071503d61df80f4865b0e6c1964641873638aa14ed43d053918f61dc83d88c770ee4a2d42898b4a0a22269c35909a518b62e48eb08c3f1dc450042818b4e52b2000c001050118562d286c08bf73cfc00445f996fa002213fc3b904fd080e06482028a4f149c00445e78b7e179a278c71d09e117de4c880088bb71e8461a409b8632026a03fc31900fd074e0d781d2847b06bc11e4081835e02021f6c3bd07d904ee1ca813a8b3715ec4c14587828e082a2bac5bf2c0a55da030c35900c1124e10482f1060e469a23cc723084e244423d43e38c82178a1b7cb4b0e921b7c67f427f878e0f0c62742178f4255dc62341e186160dbc6f94085898e207a030c0610b7e02142d081e1181101860308bb1010b11e41f18085183209fcacc40858aea02141ca83b90b7e23c46b181871eae34ca042c493042e0ee40428d631a7915d610e82168a07516c69e42179996257c10b447980c22e0c5e18d950f821086443848887c711e40308cff0b4209941f187c1110e2ec42df84630bc50f8e1f18420894f493446c86512ab102161ca889f010a206223cc4790926129c60c8c1f12be55da253c4790772129c6b18d2e894f124cabb87c11036221c44f8a0f1995124e132891b141e326223cc06104ca11e45cc4489941e2f0a23ccbc72aee1f0440d889f174d113e4188b8e889b0f8c6028421aaee2faa1f1cd950bee33bc0b58c80864355dc67f41cd830607343424071a0320c84829406180c201c21a9c6951a250ce6334939c8223069419c406180c20694088826506734d940ca83d3277e1cfc0e58359053e0ec423c80d4853f035471386811e39029625f813e80c301840528bff0e82332a030c111046a0294030829f04160ce461183c10b7a34cca6588cb11b227fc3b04339984e34dc31d8c6a853f20bc03080a5022215d43a286a50af616142cf8265053d018605283390416167c0308c5511ba2334470879107820c2c2dc83532996176c5f24353814a1cd4105839d0f62316c1288c1880c3029469e8061185d0ce628183530b72029419c820b08d60c2c1da83970b3e227c368819700be208460d849321d50ce608880a50b3e1d14132882f0b0a15ec352829f8912463440d889f145108d6a8480f301de00dc0cd844f07c102960528bff014a044411a8ce12be232f211ac23518823bc46654235822220bc79580f70b0a15ec2c38199046a1bd467042358a2e144c0ac803707f6490412e87c5016221144608cca814b04440528235053e0ce41f195f1089a301a19cc4a718450a7e05282350b7a0a7c1e08111067215d42108a1f11ba1d7c38395711a9e57c4683442189ea166c6b99505084231322cdc659189115d630b8808867316841e085bd094e0ce40cb8d63135202cc62c85e301ee04bc357444daa0a10861b89490853f099410586170aea325a11ac265014a11341058617194d02962dc80a50542082c14f8c5511ba23844728791104610842d0889f06b2300c11a86b50b35176e35a85fb0b37130c28dc5b90fd9108605283bd0542082c185829f18aa237439b95e4853f044405282a1041616e42108c1b186257c414f8c0c88430294150820b06a60b0615083d505ca18b421040a5858231544728823014a227c28183591895140e052830b18aa237c40187110782202c79540a598aa238c43188dd0f8216e413284a3014a2fb2251cd9519310b062dc82c119c611361ac844d181a205460d444d86b2113468a881b113d11363e08d951a790b060888265193632cc5fb859d2be2322c06182c101490f8e6128d7318150f8627582da84970e44125435386b23452094cc49025230e211acc0d0bf6300a094cc4f0bb63112088c23502520d6460281110252540457c42358252044457c8c1f0b423be41da8cd0825308d44e88128846b04a41e985d7022208d442c85b91282221444388670f8255dc1f08352846b08d408883d5023a16e42a78941110e1f04abb950304ca2fca1f0c1ef030e146a11ac11115fa250444387c104ca55dc56f4129825208d4a808c1e846b04a40888af8825304442cd8235025255dc3e08887128221646b983e315d504a609483e104ca35cc56c950117d50f8613283e1089a54045f7444d8b7a09942a7950309462fa21f0c5f915f9) (q (ReplayFast.packedGroup 6 0x34e010823d013a2dda053c0350042029a04ec021003a08f45b7802101d2168401a85bf047a02742f985f9024a178a04ec0cf07525244010807f006a08f4069823d013904964428887249a1f046f982c4823301fc3ec8b4321c22d9a04ec09d0f521e848708b2681d3033c01a8021047a03a4af88b7916860e0c5b340e98042097a069cb37167a43845ae40cf847a00845a7802100fe08f459c8021047a2d7c010823d0bf216740c08034814f1ea4374409d8f522cb201ac021014e00d4010807f047a033c17e8141013a2ce2067c021047a018401a80cf0276034c0924035804208f401a8b16814f08f458b4035804201fc11e80a71672008411e8b4f006a008411e840b0f82206c44f8b42806b0e4407b83cf039600842d0801d047a25bc17d86ab006a1c542dd85f90232178c442888710961f0446681d502ba2d7c5b7893f16ee120425986c30db6100201ac02112de1aac1c8803512de0bec1e780f704ae0b5433386ab039600842d0801d047a0ebc08c81f30bf24adc2bd89d725e21d5c36b8962814f08f40108061047a029c0108b4e814f00842d0823d0b7617e411e8b2f0bc60edc34040358b4208f401a84c316c6187c5b04035803a08f42dd85e313ae22144438b6316e6252c5bd884b0f82233424088ab03ae07543a586c30966029c01a815d0d1e1a4436d835c819f0bfc010801d047a033c26986e70d7a2d7c11e85f90d4a2ddc5919619209d033e010823d003a0bf4067409d804208f404e81a50c1e03a204ec021003a08f41e585d9027610149df936501ae03bc079818702e602741e581cb074e36647a541738b6a175c39f848502a902765b7823d0bf216ec293819902e6084404e4199847a2d742328b6082e712e45b4409d813a220c5904141abe2008411e81a501d3112c16140d3a6ca061c9df80ef01ae175c2028021003a08f45af8b772c5e3b346fe8dc101aa1c1c06986ab01d104ee010823d003a033e092876d16de008411e85a10b7617e40678b5e824b0084374411984ae0c4a074c0e904a2030c13e904105524122074cb1d11560c2c1de84bc819f1ad4067850d24dd018604d820b161500861ac8020805333fc2ad8c88804303a4030811905f600a401085bf0b42118c2f18887119a049468983a324f20eac1b78c88824b00842df85a10052118c2f188870f8203a403081190be604941ab8924824b00842df85a10052118c2f1888511b2018408c82fb197a022c1d040e980c2046417d8029004216fc2d080e908c6178c44387c1119a49e470a941f0d860eac0ac86d72ade1462074c0291a2600842df85a10052118c2f1888710821f0408c8061075e17cc97886f50d1a03a467c94b707f637a428c83f7191503a603083af25e2046401085bf0b42178c44288d9249a049412b82fb00520f1c4c480e92ab21c1c1bd8cbd030e13b41d08549084e20da092c06102320bec01480210b7e168447685e3110e1f044668125004216fc2d0802911da178c44387c100c2046417d8d1306ae095c2d0828902b257dc644412999fe153c6834119805204a42318029004216fc2d085e3110a221c92687c1023104a6014812908c600a401085bf0b42178c442924d1a2a32f44508df3030e3d5c3144129805200842d083c709d1049670a8141283d046697f821680af35240b58cb080530084030812500520464170812907720e5402b4129877216fc637817318b500a61dc839500c20ebca4881bd00520b844cc83df1032493497f87a102d6318a092c2fb0233253c2ca802981320ee409d402180522ec4030802100520bec08c8099024a4efc9b28db901ae03bc079818703ee0a342dd81cc824b0494010802902320264030858708c60bec094828f2a123ffc06b812d0ca20fbc73c832c82530184010802905f60c5c2c34125804200a408c809900c20bec1d78283020a04a4a8295091ffe11dc1bd837d024a25b408a84f113c620dc32b854a8253008401483ad00c20bec2c38283033204a21d6c06105f6161c1418317846a0a3e62581999a2a341c26f8cbc8233176403084d70b0e0c640e5846305f604649b283d31d9a08640ca80d5270e0c5c00088ae8233176426b8463020a312c4da92348053018401082fb0232018417d8587037a02640148199277e4d946dc86bd01de03cc14681f72a1a11f4a1d804f0e6242d20ccc0610b0e0e5417d82e12be626641ef816b10322364631926f1a9100a617082bd0b7608d404c85a100c2562c4cc84bf02b207240cc81952a1a00a4207854b027106f62ec81bc804301840108147051e2ec2148c4f710fd0a3e0308021028e0eb41478489110e49e41d58bc72b6a2e62147c42100c21f0446692791c2a4904361828f0522056436b897b0a310eb6030814717ae01842f98395028e122444788230af20f72144c3af0dea23bc28c41418d864b2c6ff40958d1a52da010c021012a2ec408cc5bb0b422e3c1db87e91785025603093bf26ca36e407780f3032a04640148093028202542dd9365023207dc0c393bf01ae176426b81cd8326168467a8d07097233fa0c9c037081e508c4874095812601842c3839b0b760af470381928043018401083190b0e0252010c021012b2ec42d08b8f012a2f6434289d6804304140308587039a026427983ad2a0a542411a847706f60dc406b80f302b23ffc1f7896d0042) (ReplayFast.packedGroup 6 0x7ac4218ca483d70014107813b03d634cc0fe8c670be6069461184ab19ae3724185868d1ad63c7413786411a7d07f60fe8c2305060d7c5e6896b1a7d07f61db89cc83d70014683413b8bb21b3c002813b29f207f43ba81eb18dd07f62ec86cf000a04eca7c8c4b03d709ec428884e827712dc3ba8d4e80ff0a4444a4061a93e57da01ac20904210016002807f07920bf432583590fb2001403f815506b200d409d95f100c104ee09d80d32aee43843df8b4303d6338a0aac3c905fa126c1ba859680ff00d43bf803500fe0d5cb0f8c8880ff00d403f887706be3c743468a1102aa1dcc6e48d3c82ab00d403f887706be3c743468a111b9233d203fc03500fe25640aa87731a920a9c671415599fe438465e407f806a00140a3807f142100a60148cea80ff16e428f807f0ee6352469e81298a9e026a03fc129013633d201ac005006a0f4403f82fd06b2192c3ec407f806a001403f81a506ae04645cc85f3053501fe03f87d882331f4c644409b8b42209201ac005013600d40d281552be204620aac1a502a907760408b5f16ee35f4591415581a605545a18ce10aae058c0c58a5e82ab168418580f516ee37cc3e788030faa06441df85b916be17e44f48e170a460d32069cb1701ea2e9a053ccbd0eea338204dc359006b00140d285a1063216e428f80350be6026c0de80590a9e55dc87087c11472332a04dc5f30dea3c74346809b014e1c1ca9b8bff1b92332a053c5f30bca57f204dcb831b922f0a02cc5a10b72147c66881bd183e07f46974035800a069412f8005034a213c1248df30fa21e440c883bf0b4200142dc84c31c2e54dc383852909023884afe400580b2029c04d800501a600d43d0820b167232c437d8b9918fa0f143e34035800a034caf88081014e01640028b43165e2de45b383d71b8200d2069c059014e026c4138059014e018640b80f503b90166053809b00b231f402c851f014e082c0d3809b000a2ce40c687a1079a4e346f34059800a029c069805918820664af880f5161243845964059800a0554053809b2be205fc1d480d3080a0bfca3e806100b2155c0b190aa80b32c7402c8b3e80c3001405395f1061603d406580610c822c4a076c0ed04ed03d62d080f481db032c58b80ed17ad05560698005079a029c9c6815504ef16e45d38b4319c20f0c0c5887882ab147c0d38223019643a40c68b1681a700141e6873f014e026c28f8dc10712175c45480d5059e4d947138707071e061c343815501a606ee6208199965e31bc076c5570d3d034e2cc80d31686155c0dd40d3877a0cd45918b7700370b8c00d40a786b2001200dc20904a21cd41de830b04ee1d1c3ee4005814e001400d809b03320d7c15480d30b422cbc62080f50f41034e1af839501a62ce45cc8bf305ca0c6a069c35f0102034c5a180ed04610aa615e8081165e03b45918d6b16bd06660cc81198102046406941998b4216e4105813b0a9e55dc3e088870bbe02042fc413b8b422d9c66880f58aae0662053c00500361dcc07a8c710276029a153d0e106ae587a09dc77311020d7cb0f8a110582338a053c0f500361dcc63885b91a92153c09d8959014e34f209dcd4909c6153c2d085b90a3e082c18c957702d604ec3e187c10dae2184443850b0bbe0fec25f84c71a520264a8690711b790a6e64c8c7d03fa2fca09dc54f10c903d600d80050b7203d42d9835f0dea3c74a48829f08060dc41c784a926de1dac2c2851702b249043df87c1249a206c09d8df31dea079209dc363171d03d600d80050b72147c2d0813b051e0d5c0de80f51932327c2a780a681eb16e407a854f21c2029c66540f599a234bc118830b01d6278415680f4837b2f1c14d8bc3037a2e62147cb8f18821e848708c6283030e542548bc7089e4b8c5cc41738b420a6c41c8bc28277082c454936505061c1c0c3817318c633441608c1e803732f400285b90a3e006c5d88df3249a22143e687c10b42118c67a85df1b2a04a41af8c088037168462580050416006c09d4173890e55da09dcd150d6a093479e8a1111ba0d7c3e083208037147c45480d5277e4d9414f87070d56035c0c3812902e500162d0800501361e642ab801b195e0664670401b8aae16843ba8c89033232f2002c005109e097c6f9924d1032006c0c08d130037006c002884f04be37cc3e887910faa1dd462582490b7203ac09d401b800a213c12f8df3249a206400d8d1303030e541b18c6e80370014427825f032216841df8e170eea118a002c5d90d9e147c2eb88a9277e4d941e993ed000a03bc0c381950036024c0c085550a9e0a3c69381931a8d0a3e3ba8ceb032604a20c0c0d70bb21b3c06a86ab11521c1c2d08181049105ce2318172851330243ba8c2c84bf1764367823d9d96338210bc7352bc9084618582be83d749346c0406180c2082458340cb8786032a0ebc163136101ce216946300e607aa0eacdf303220e44118830b07d907362ef83b7110a223c42587ff104622ac1a582ab07b106f65159576833306340dd4181898605ce2dc82a682bb00144544141a90a157209dc9e90a4224d2092d2b5085a03a6039813681a70bdc58b40cf8e6a1b7ca0940a78b3a201a04ec4810ac620fc49e4035849a2c8a013c02707c5008611e802116be008411e809d0bee033c01a85bf014e0bf42fc85e3110e1f0406996310815))))) (q (q (q (ReplayFast.packedGroup 6 0x1403880a70136587a053c01f0072029c644407180e2001447e408181a20214ad14071814e007c0388c990772102406940718072007c08c80d303b6020464085f317d602fc03840d3800a026c01a40a7800a026e1ab82d080e300142ec8263148100e61aa801f06b21f6201ac01f000a2b7a00fc039006a00140538a11003e083c2dc887706be01c404d854f01b21dcc69e84cf01a5036601c8035000a029c508801f041e21dc1af809b0a9e01c42dc88c301a708b4abb40a780e200d401c839910ee02eca8587c50fc60824178827904ea1a341b58f1d0c82026e01c803519fe1dcc6a44071807200d400289e4807300d403881d306b200d400285a1013655dc3e088871646007c09180390a9e17ec2ef409b813657c41ac8b6680e300d40e98399014e026caf883590176542c3e287c30fc61fdc178807102d62d9a053c359006a074c0028ab8813700d41ac845e80e3082413c82750d1a0dac195960e80b354e483e8cbe807316e42de8b72806b016401c80050bb200d4a7c85f3023a034447e84db00e240bc042c0bd01763062038c5b9000a2b1c57a8dc901361a342a78f1d15f100d6002803901b2274408e80d50d5622a4383805907a6175c0e5808500e21cfc18c8e270d1223f4053894d006a034a06cc085000a233a042c0710722016401c8005010a2b94185800513a204742dc8ae50b42035435588a90e0e2b4414f8af915ea23f42a781cc810b001455f85bf000a01c4568805900724bfc9268885010a048c1af8af9113a23f437f408595a24bfc9268819076e0e4456583d880e3016401c831900e2001404089d1023a0f4c06a88a90bae072c39f8e27053e1a2404280a7875e262c4b98e7c810b16e408a81288103132c00285d9122501c601c800515d5016601c817900e222a4397800500b2007c0ae80390bae0f4c09185d901021dd45e984db010a11f4675408180e200e405388a901aa01643558707000a048c4948d1309960bd401a4071807200144948071109e0ee4719924d103201fa038c0391a260e7442780051252097c1df92e50491016601c8059000a0a24494807105e2001449484cb0bb25674a5d407180b200e4053830b01aa1aac454870705120e640028929159601c439a877518960ef41288655277d01c66898c6f0fc23bcc09040598072213c14480051252097c02c94f9023a37cc3e6884109fa344c707824880b300e4144800512522b2c040801515221aac02c807081030efc18580391be608c43e68d13042e312a038c6ed189500e601c8359000a01c412d812301ba0e9c06a86ab1152175c1e6873f028a1cd41ce82690102155ca8a81630f861ef40df40818e0e0c645978b4305d6088c16588050fb61fac12782bb01ae39f2038c3590072175c97e80d5063200142ec80d9022603b41d495f10de605fc04080d10bf6136ca3e91192c3201c2076c35903b9036601c899f09a60d6401c80d50d56267c002801501ba034c0cc80f501b22c8a06ec005157203d457240d397fe26046204059863a03841e18572807300e44cf800500b20e9c091922905c20be406995f10b4223f42dc8319051e06f432280dd1a5d034e02c8005074e48a417c812306b203b40dd40598072267c00280d32be2168447e85bb02e60c6409d80dd00b1034e01c899f000a00541ac81450b3e034c0a58df301ea1f3474d8b22829712b45a1414596ee03d467040dd8b721d8cabb4039800a0d6455c803915e903661de830b0736542c05d825105ce1efc3e2948f0fce1f8c2bb87390e76215415c827501ae036406e81f904561c541068187029504ee66b8c23050e54e2030c39b0632081cab7961b00c1045628f89a7022904a66238be10252311208ac5a10b7604542ef898106a1045644387c1089900d63f08ef30b7200a43f08819006a0e0203fc391096100d6295879680530e44370401d87965162002c00500520072002c00510a600a61ac8029006a01fc132961e80ff00a401a877f022a25641dc8773027601fc1af8503142101fe0148773006a04ec69e877f022a25640f585bb028a31c426183b91a92156c2ba8d29030e140c50883af13760bec12b94a108f201fa0a2c77325fe0fa43e68a110f820d7cabb8d48822b07ac01a80290ee6541411a8d65076635240a28c70806b07ac00294f91522274442186ab006a1e845cc89e1193100d609d81eb05ba0dc4a48837b09e200a4a7c89d109522a44355800510861c840fe8187006a15d469789e118c500d6a48818117862e9c5e384c30b7655ac2ad86d7177a1d440bd8732805300a40028843191100a6108877f042204ec01a835f19fe26ec1d78cf503d60c6426185bb022a359417d825712b25284abb87bf249a212c014847903fe15f42bd857f090209bc45d85450f46107434d868b096509be0c38376822b084467a811512b234541f58c4a822b084408285bb19ea130c09d803506be07ac18c819b2a125374014896d00ff04542f04035842233d40f5813b142200d46b28bb31b2a1f0444387c5108a1f24061859d0986177c03f8dc913ba33fa03fcd150e6e01fa01ac211142233d401a89591b2a1efc926827f0b7607940758c4a806b0e640f58235197a00d467f421183d604ec0fe818705ba0dc4a4883b313a22ec42ba8cfe83fb0b741bd84f106e21c84548869311761bcc3a941eb800a) (q (ReplayFast.packedGroup 6 0x1402680551aaa0014013804d006a352c5e880051952337400285c507721cd40c88f6b03aa54dcb038d4318da1c1c0ac83d12bfa1da40868344806b0014013804d26ca07dc6a580051952001466e9365034a4efc077828d0126175c1e993ed00c60c2c69c80351a8604440c984d7027d00d62e084e3138a1e544f44027800a013402a8d55000a009c026805519521b3cada8d42804f00140268d39000a013402a8d55000a013401a839500c600e40288d57000a31b43b8802680a30f3c07b882f025e051c2cb81370b0a15ec12e86b2807300146568ca318f61dc42b5871b17e2051c2ed4035800a01546aa80050e6a3af42d5839500aa00d45e58b9712e22f540a58ba50b861204388856b0616092c62a8603022a237446f88e1030e1b6c36e87f5119a203c3d888030f223bec298834b0d1e0a8c11382370e4a0c8c12a81590156072425a809909822eea01ac00509ea01540d785e700a21b3c00284810bce1cd42d5839509ea5664478819711d2206440d80c10dae204c3e088cd0292507c4e38039063e00d42928d4c80a30014656877100b9013600194b30b5e222c0268d3b193234bc7b58cca809b000c02685f109aa52cc2d785991116018424080c4809b17c426a94b30b5e160c44585cf0e7e08143fc83d326ca4efc45480d50d7a225c71381950a96049c38f86d306064dbc344838d07620a64397804d00a232446938d1d02d61b7c47b40c597ae2f345de8bc7173217042a884e302d6033a030c003296616bc2f884d500ae12fc44580c509020182062cd4f194a34fc7b58cd680c317240ed839500c2031409e90e1047903162718caf18fa3ccc35340618772327c6a38d1d19a2032c39a841f0322375411881e118c643b406b82e1049e0f44a9e4003800601842d8858b0be217b426a85850b6e05ec02b80c51aa232c469e8d491a52141420f8e6a818b17c426a8737018a2f345e18bc70a0a2e62062c0c51a66348469f80c302823652062c63b1a3204ec697409d856a327a030c00300c20e4c6a88d5919621cd404e8bd90ff257cc6718c711a7a0c2c172825101861a54a26409d99620bbc1188ce280c3000c0308d4f0ee202745e687f918ce139c699409d8ee216b40d08cd680c30184131809d0ff22f5c5cc8771174e0314125409d80c202746578c6f049a338204ec771013a1dc406e8c5b0ad6310206ec77107760e4c13182e504a20d8413e8180813b31f42b58c9880c3018431d8d3a80c3170c1dd87370b5a1dc40c2924d11b255647978cc529b614cc1334003800601842d885f10bda12fc26a85850b6e05ec06e8c27194e34dc6918d41075e14242d583fd2aee4a6c732809c81bb1cdc03085b10be217b42c284d502f616dc25f8c23194a34cc6908d3f075e14242d583fd2aee4a6c04ed1510f7e1f14346849680c3308c6a78d510ee2329404e8c6702e60bec6a887710b5a335c18582df00c2259204ecd510ee232940bc878a80af518c21692b520e20722001c0030b6217c42f684d50b0a05ec04e8d49185e34f402b8d28813b16c42f884d50bda16140bd80dd0e6e027460c85ab0902307c2b1892c82f71bd4a3c8f1c813b17c426a84bf0b62162c1af83af25361a3404e8bc30846332a04ec7370b5605ec2d58737033202742118cd0833334748708cc282f72ef404e8bc6827b08748bf8cd10aa2330a06ecc9917e632441af8c9f00af14241fe855122a1000e001813d1a7a356465885ab0b8212042f8954709aa015c6a480dd1a5104f63fc85c3027a05ec3b88d672a8e34ec6378ce10b320adc6a3417b8ff20e540c0817b18de1c6c67041818ff2316c38d8cca82f716b42e187370ff217440138c410f360c2c30188dd11c21204aba8187101e1e4463192f90a621aa406b84bf096905e6472882307c504f62e187f90ba232bc64c8c7d186e16b435a84810622094c64883a5193d000e0018c2f1a7a35645ec8cb10b561cd42e2861b18e20bec2f884d51a52054c240841f22be338c6f984992a6d000e09e800302f21dc45eb842319c105e609e85c30e6e0e540bc8bd7178616b45d3830b0e22092c62a81152aea237446f86d7178e1fd440185af069608dc191848102b23ad44074179843a338410e8bff04ae0bec248400380061dc42f88bd71a7631bc25f85ab0651000e09e8003178634ec62d85ad2b6a05e46974003835e04240bd8bd7152e000c637417b82f62e3c1dd95b124dd05ee2d585c307761cdc1ca95b1198a183402f891f11e22064246876682f30e544db82af08fe1b0c4e3941f10321b5c18f84a7006904f609e8b9880bb0ee42d683952b3223c402e881882e734fc2d3891c82970014ae08bd4828b0fcc569413d995e1dc49d68c7c82771544aab40dd8aa20372094c5d1080d048e0028c288243079c63e4119800a355208ad3e90e91044e0028ca881eb001467940ed8ee22f62073c00517a1037627180ce81b3001457f40d3800a31b205fc00515fe029e002813c813700146a14081800a355a038c0051a19018636b8060807323649268737078e3cbcaac94db198a07ec073403580c2446a010d5f11ab1007e9518c5a800b001401085d90a6e001600f8039006a21dc00280a70ee62724b0f87ef0b420e5469e868d1d3900d6132809b00e2007c00285d9006a2e6410585f30996020204dc039003e099408c4071803e) (ReplayFast.packedGroup 6 0x88c4d29128843b03643aa8b0106aa2bac1cb821d2aa108ae55c8afd03160d5457583b901b21d5458090f90ee22c0c2e7877902822be2113c6fd2c15087606c87710eaa2c0210bc3b90746087410b83df1032493404a822715fa37cc572422787460f7c40d87c101b219b457c94e706ae2ae210ec74501b256d457c8ae5113e087440d866d0029085e17085ad0746025410b87c1119a1edc3a580b304e21a34563940b05d22b4210bc81b2b310846ada83d51ed61dc467189d11d95083e2d68a92841b1c541e982fb04ae54f2105d50905b604b42be9334840b08d40264195a77e03bc9b281950d2e1fe435085d10ef222a4713860108261cbc486404d86ae01320ffd1cb123107f62e883a482231dc41cb83bb0b860bd446b805f1f2a23a408894e883f7315452288e483ef07dc0fd8c0883ef07e45c18c2317fe048c2e885ed0ef216c460f8c2d1ed602540fe8395031a07dcb1941fd86ae2c8a0fccc23024617140fd8c09077207f4591818b2b4207e43e680950f821d54a738c2d183e1cd42d696070b5e1bf40ac851709c2203c2408c1883fb2ffc0fd8c0907720e546118df3249a20641ec82f5158e0d5c01341fb83f60d6459141fb83f20d5404a41678aa6059a047c62b011d05b627585cd0b5e1c8405082dd1eae392c332837f1d8254640b641f983f2048c5c181fb0b5e52cc61783c7299a308cb0185ab183107ee09181f91706307cabb87bf0f8649343fb8bff06164d8c4e28c2f111630b20fcc1230ba23b0c3bc8c1f185a3dac5ff41f78aa6307a014c189005258d418a881882cf059c7b041eba5062bf20f2c979178507860c5818d174d077618586df2951074e18581630645044e013835a81930eac1c68d6f005e032408941cd81ce05cc090821d00e104fe4d1924482270dcc7e440e1a5fe034a04ec471008a106204ac113013a32bc2d880951ace2e6204ec113013a0254aa38b98813b327c04e8b3901c232942a9817f1019038608980e1013a2ce40b2813f1912044c04a8b992c5a061c04e8b3925d22b7c04187ba827f02545cc8c7d013a2ce41da88d70ee22744658409d905a02545cc81cd15be02746528db91aca32c461b8771027d02760e68adf03a6327c2d2873519324a8c04e87be83a702545cc9547022507360898095173217440e68779193d07362d281cd19120e5c0898095173231f43fc8c37077a1cd40138db92a1232c406b85c70ee21ad464c926f09022374a5387c1119a203c9af856f0d8507369748112828317140c5861c822319fc363862509490386a668c9e812b025456f80e11912044449987cc8223025456f80e120fa322204ac0e119120ee408980951672044465285c503162a0c3e687d10f9e1f043c8878f29ce327c2d785f10bda13542e78c91193232c420f85590a7614f43ad917e82232ce408994cd193e05fc0b281130be242ac26a855f192102560a08bf301c2322408980270b9a533464f85f10bda32642d384bf09aa16c42e48481192232bc1fe87350d8a02cc0e688f903a627a440987d5107e025408841d389f213fc8a88dc522f504462e480e119120ee497f81e5186e035c08841cd8b9212fc0708c8907721efc3e2924d108a4bfc0f294b7186e035c346811185f604420a0c0e11912044c0e68b39004e533464f85f1193213540618d95028232420e6c113035e073465294cd193e05fc64c81650186404c2478c99193e3244a1e8ddc839b038464483b915061f343e084a281c3044c07092e915bd00160028ed2837f0014ad641bd800a0fc2031c00500c5015600280548013001400441bb800a286a0d0c0052a9906660028828830b00145454181800a15920bcc0050acd05ce0028d4a829700145ba4149800a34e2090c00519b903860028ca9024232c4a368caf02922fcc53a826905c230dc0708005195251b46578c99017a0d1a0a4c5ad250e1f144228e0f193104861e38149194a38cc3e687c109462fcc13481208293001465481090b9a3b0c6578c99017a204461b826901a21a945149034828f098483e4121824230da09fc475193104f667f87711a8d04ee6938ceb025f1dc4694411584ae577493a40fba1de03ec836411180a2095c9c48136821b1c9c96e40538b6217a200fca3f003e19dc33c80c5045e123c02940dd872e0ba431e40cf872a4e84a734053818a037455f810315ca088c067830500a603ac84140dd818a2b42029c2e915d5007e33b8679018a08bc084801f01ba1d5405585b128da53ac183821b08e604344a8810300a5043645480d50e564f7c3a740dd947e19e4062810d171e043406e801f021219e40628c4b25e6267c355801518b6038c2e28e731cdd043606e801f0cee19e4062822f021a0384084810302120bac1119083019e0c12086c109018a2ec45eb92f31dce088c9db872b02060e1484483e72109037600f8cbd019f1cbc773401f8cf2033c33b80dd0be211cc2368005018a310417a810907aa0c143ac801f0e8a1d540558777186e086c5f288e70926082494c8fb3064a36148d2401f98820ed4637839707b2206c3e0801e81bb0edc33c80c505ea04241ea83050cee08bc51f83850206420c1118ba70812332a067c2f5021219e406283d51131031602e8060815716c40ff406187a2515202ec83d29dd01461b893fc8073170427185511dd900d60028d0d004f))) (q (ReplayFast.packedGroup 6 0x42fc8608f8725b6117486142018f0244aa0cac2fb0272044406c82ff039e33fc2d18ceb07fa312c683855109c606545d88357012a05ac285885d0ffe0f0c65e82232bbd06566838ceb01b2065410041cf822204e40bd82ff05c20d5c01380950b9a082c941857d0b6208a40ce803b039e150c397822b121a50d484e422b9a3a163c5de41cf8fae4b0430585ff0e0a073a114c1c90a8e151483893bc843b03b45eb4211872e3cda0fec7d7284e006400681c906ae060a0f5c63f04d5079e2d887552506009a0a4cc4b1762079c6834139827205d40b8817700c6070c0ea82fb05fe05240138c4b1a0e2ec42d794b303cf34540f38cbc83ab152c97c4149827205dca668062827304e40998148827307540bd82fb022207f426a81c9252e4e4409c41d585fe07ac0ea8011001a04440bd81c905f60844a6681ac84230f8499a86bd01b208146258ceb1a0e080668a86b9197907ae2d7811083ab04442f685850df105ee09a81498be204420a0c8bb232d04461ab8062820f039c05b807110ea034a058c259018e02c424184cc81b304440a480d90012041c05d8cf5030e58b45e181891995041e0838d3b017633d41d481490b6202540b68d3d01b200249419491199634cc3418d2e820f05b469e8141178602540a4817b2ab21f3c401810702da34f406c80090e32332a0bdc16d1a7a172c1e380d9001205242d783692c0d050604a81490b1634ec2e8814082db044404a80bb19ea0524a368d3b0b9e050606c80090c0e1f0c3fb8ccb064e1b7c3f2411181760d5467a40bb829202ec08892051a75023e3aa85b109d6023a088c0bb01b200240a48111012a3b3c69e816d042234ba088c039006204443df924d028241f45e1414182221f0440d80bb13a2332c69e8771137d044605d80d900120524a0f94e702b2089c69740bb81b200240a48d3302222f0c1dc85c52b42062c05d87cd1a761f040a086072c0e34bc04a815902331bf446441119a66036400480390062291c0bd8d3d077602ec69d8ecf022102ee69980d9001200e401881490eaa02540ea8c1901760bcc08c41d582921d5404a80d900120d7ca5c8d2f0dae154c432417b839634cc1ca80d9001200e4018814907a603544548ccb0cc61c1c1da818d084a34bc2d7817b012a0cd43f085ad05e634ec4d58c1882f70e5406c8009007200c46658d33031a109469783b50e7e220469d895718321a64184834d103a050a01cc1d51a7a052401c8bc30ff2316c35a81050402135468c80d9001245e42af855902f634ba01cc1d51a7a171c06c8009007207ac697403983aa34f40a4820109aa00e40bdd4cd1a6500e668c85c701b200240a4818b2b42107c2ac87cf043a1e3c69d80390a7216c469784e102f50876926821790321dc423f42018be205220f5d4e70ca61efa0eec66d103507560a481d503ba34bc2d785cf01421c842f789491c9613549dc41dd81b200240ee8bc303aa53e462d8f3129cd07764e881d581b200246998ccb031a0754697839508490756815814883a31d5404a4119872a074206cc357012a332c06c8d2f02923dacabb8d3b0f7e16c42c5924d178637cc08340d986ae025418580d902322f0a0a1c3b5096104660a485af296634f47e18107a50634ca06cd5470291030621584fb0cca184a05bc0550231014e1dd83f4806303640298b010b6200c46b38abe80a703642f880d900622afc0298aeb016e1dc45818af513a22bf42e8877915f2138c9df80d707a61dac35584bf0b8212047998592816f036405b881b119a030404a8d8915f200c4aa38abe818302dc40d88cd0e8a03040838af481832b940298aeb076a0eac05b881b119a1f0440c88d901b200c455f85d100be1edc34680b31bca08541ab8ab929ce2be42d789cf15fa315458183d3018a1da43b583050e3e137205bc05315d60e5c9958ae480a72b941aa809501b200c455f954715f21b7c1ac8ab902c60e8c2d6962d030e1d140ee830b064e1fcc3fd87ff108e1e4c30a93e315fa274458183c115ea3d0c1a683490d1e1a4424a80c1016e09a4384850f04522b42018c22b15720d6406c8053160216c410e803116062b9421181ea80a700c45818aeb0ee2085a018caeb043a03642e781d515fa53e4050872105ba0dfc0a180531602084457c85af09d64f0ca8c803080a7036416e837129f22b442e785b100a64a6c3ce84bf040107560ea8aea82872b1c575814315a1075606c85cf043a2b94a9b90e10e0e2be43b4806106e22b44a4881d50e6a2c02115c21d01b208ac5808735045a2bf41178aeb122e1dc45818ae52a6e0754383806115a108be1168afd0b8a087406c822f16063b9c38383e515c908be1168afd04562c0410e83c70b5a580a116cae503120efc1168aeb04562c0410e80d90b5a058c19a96070e0e172c7738b02845b2b9410e83b904562c041ce8735061608b43b88b0329f22b441528028845b08741158b0103120c2c1ce87352aa24cac581881929f20ac4568422b81b216c49418ae503120874185816304562bac1dc8391035e076c57e81a72b420c6c1168e310f9a0ebc2b88ac6845b08ac575821d02ce524457c422b81b251b458185cb043a57c457c95770f7e49349808ae4840303642e7869b15ea08043c2421d812a0d5c0ed8ae5043a069c115421d9572087458194f915a20d54575830505d2) (q (ReplayFast.packedGroup 6 0xa4053801b00623704091401b803600a40908063014e22a40188707016e00740d2873500b6034a00dc06300520e6c0908071014e00c405b8dc10246055400d80d280e3020403880d324de23743e08063006a052c6d785ab01b101c6040803500c6052c09095ab02e6185c05f402980c600d40a581210052034c053803100e202d4040808b2b56185c0b940b58052034c0538031034a01c60538031016e018c0388121076a00d40a580e70312026e2e488788053018c0388391054200a4073809b0102022c0df87b48053018c1c88121076a00d40a5830b00520bb415280310e6a02da04dc12100e20ed403180350296026c176803100aa02dc05a827b115205cc383818d0b5a0cd205ac0b702420ed401a814b041e018a04dc071017e04841da8063006a052c2a680b6811702fc02a86ce80c702541aa8062803b00d40a58121030e06240c680e7003a05ca031c09501ea00c405b8071072e04841da8055006a052c03181730116020436795511b2e039c40c881b11b2233477d85c724de1d8406986ab12de0682045c0f5006202dc2d685d30e7e048401a814b00e20ed402a87210116039c0e5827b01aa0f4c46b805f032e026c34680b309d625242a193b9084e1e1c0d0408b806a048403880f50062052c29780b701ba53e40694063824200d40a5818d012a03d401880b700e20e5c212809b00aa018c1da86fd011602d44548707023e034c07b820d0246516c06c40b581ea00c402a80b700e20e5c031873f024200d40a5818d0a3e0ed407381a715060c6c87a87cd05c206f417787470f820f440918b6d1c71022e09080350296063404a80f5006202dc0388397084a16b402a80630e7e147c1da81851b2e017c4748197039a206440d86250ffe1f04a0f816102b6022c38587130dca22cc377868f01b1022e04a80f5006202dc1cb8121076a06141a7811f069a08940698309061e1e9c3728123116602d43bd4063824201c404086cf03f500d605f80cb00c6088c548835706b200d2031c12106ae02541858063016e032c07080eb04e6022c07383d1050a0efc16b8123049e09f406c40eb816e04841ab8095061655d404d8359006a06f411a81068197032c02a835906ae01c407586cf29f2044a075c12106ae0254185835900e2032c04594f9004d022e0908081011605cc0c8933881970414065835906ae1c8401a40cb81a622a407380eb0ba6032c0b940eb9152039c06980b70ed20f3403883970c31038607080eb1ffe05ca075c0e101d63b3407380d3019704841ab80cb0129038607580e10ba6043439089a081c303ac0d280e706b20d5c07040eb844201540908081045205cc115819101d60e2a0c8c121030e064479580e6845702041148173024202dc02a80d306b201c436783970e3508a67ff808b86b2020402a86cf00e202dc1cb8d6501ce04841e083dd10320d5c031808a84470154075c3590d9d038603883b902e602dc04a80270b5a580c0a540ab890215b2002c00501c202ac0758fe88433105c20a863f119108460d3826d173e426a105c5af294508063bc817e83e316c402a404f8c9a5854027960a8363058c04a417ba096488424a91fe8223044486890db08a24362088c11121be10e486a4111888a04420b5c41323963692099ccc319d634741da80ce822310ec86940f3a6ba17b2077c0bd19dd03ae07084411fed038600280ab08ae10fc7f540ab88b61164221400586ce48ac22e84472439000617d82ff0156015400081bf01c1000600281cb0156018c17d93bf07a603bc079800126ca0864a6a8a3f2139038608286cf2325001605582fb05fe0b8403880b7000a0e5c1ec8819249a038407340ab81d61aac05580d501561744075817b05f60bfc17081cf2be61de4067891481570bec0bd80eb022205ac2f8813509aa04cc4c285b1075e02ac94d88a70cbe0a2c950909c826703642f88135026613544c280891ee63e747d1849508a23e9c09f8fa4822303ac355817b02220bec2e780a10ef2184c01981a70be204d43978139289e4272096c4a9072a0f6440c881b249a1f04a738bc725fe318a075c38702d60bec0759157229e3b1409a84d5272e3e748a98241292644aa075c5f101b207c426a81b10d7a0bec7628135026604b4105821101d609041009493204d080626a848b177a18b462940eb85f63b149cb812d026604d47b98f7901d612541008fa6842311542288fa284174e5c7d2903320de082c229917684174e5c0758495230208061458d5b213907c60d882fb22de04d4099812d09aa1af47d4903720e607c4229917883e303ac24a91890516448411c8247226a368c8c140eb98a203ac5da41b185f60bfc088817b02d606c42f8810522ae04d47d484d529aa0d6c3aa9179036e114c857833b02762a220d8c2fb020a05ec2f88135036105ae0b585f0839f12bc68a41b1a2f23ea40da90f2832b15f42f5416b89aa4b2c09a817b05f605ac09c8511009e105c31a8733274642720b5c4d502d604449aa8415299a069a0b5c1110ba217c4099812d09aa236c0f681f125960df40b5829d20fe53346fe417b822200220b5c371258d00be1dc8210800300bc000413987f204e40d881b721dd04e67d181b31f1d0446088848f05f605ec09c80d905fe073c67f8ceb07fa312c0ca8fff197a088c0b58095112644aa0b5c16b0402) (ReplayFast.packedGroup 6 0x41e19b87be8193006c815812d05ea00c426a80250192157c49040b5816a15a41f24105877e04145f28c6305de033a082c395077e53e40fc82ef0636033c69f40f78abe009207ac11d29be0052079c4370a5614a488440eba20610dc29691e681cf095c1d383c9071901a6075806901ce03cc288847a81e7053403b835906aa068caa3817e81cf0d641aa80e681d70d641aa873101cf05fc37185af0ce5032e2e680f281470bd41758c4a80ab015406584d501ce028c90292b481470ebca4880a301ce071c02a80a30eaa05fa051c055240a028a064c2e918c5028e02a80cb01ce0ebc0f887530bda161406481c5011a024c2a080a281930154065800901ce07c41d7875301d6135406480250e621d5408886390ab2264a075c0550196039c1d781f101d5032602280c881d74a6c2f6815f27b9039e02a94b9075e52440f88055019613541d7816b01ce173401287550e622434216946300ae026eaaf809a81cf01540f885ec81c3072404d40a3800204c4051829481bb004400c809e81a7261c06981b3036e3e4a069d0dd214206d47c540cb8be20152064d07f03d6105a05fc5b1003502ee20f8024816b0074af5833481130224012400588fa001401240b180ee4f3a045c90d004901c61fe8025804a006c058858b01160d641aa954700e209b4abb941f1a3d02c600d8359016202d405d85b12be205fc9418210817702c404a80b50116181c69340b1816202de3aa801a816302c40458d27016a323468e40b586b22d62058c08b01620564a0f88811a4d02c608c801a81170d5404a87bf249a006c058808b016e02d49748014816f0d64004808b003602c43e18861177a551c6908d270c2a3472045c0b10f8621843df924d00360d64032858b2be21b5c0458b0f17720a045db408b803651b4694858b2ab22e7c00d858b28da0d6401c808a8163330c00d85cd07361f0c3fb87bd06b200240b181d3064e081c36b80b1177a0f2cb168d832506061c21481b926a201f4a0180f30e5e4272058c7c30fee0e6c0e9816306161ef43df87ff03120efc1a482390371022e5878b5b2b062ac2026c0bd2b3500f6add95c4804b00946754039a5d2006a012c0250036022c0268c52804b022c01c8025018605b2012c08b004a16ac0b640258072578c3e288450036016c01e84bf01160f442e78d2702da16c40fa8481093a1dac3b480950d1a198c35b874f004a1b5c68e956b198500f602d84bf011600e42d6816d0d2a36540619486807300f45de80391a5202c400d85cf07a21dac35580e320fa17243e887912b5e05b205acdf3198502c6045803d177a30441e8801b0b9e1da43838031002653e46488d212a6e330a052d02b0035022e01c8d28807b006c3fc84d900b500e601c8031007a304405287711122346201ec0bf0eb20f5409d80bf1a4e022c648803d19860e5c0a1881b003600e41ea8cc31032236462a811d0cda00f44668efb0d1a1f043db80b3249a0eac68e8de5191a3b6483e821316b2314c0948bbc8117006c052808b2b6a02fc661846b113e02c440d40a5817e349a045c3d5017e1d6409d403d806200e600d808b014a2ef400d8039090202dc2e687591a4e02d42d4803d042d029605b801b00b600e424084bf0eb21fe44c280bb014a2d6205dc3bb0eb2006c1ea950901ae079c05a94a6816f006c3ac83d51a4202ec5de80c90012162c1028d27016a02dc68e40c981762ef400d80a58116006c3fc8c5300721d6469380b509ce49bc05288dd0f82507a05dcd210eb202ec05fc08b003502ee05a93ad198502de27185c3198600e462a84811e66237205ac3d5027500ae3b883bb072e083c01540b19a4234743368d26814f02f405d408b8b62029c00492830115029e04081d10b1634749028bbd02ce3482045c3590b62359c05381e701162ef2053c3590b62359c5d580811a3a029cabb81d0814f172c39b87c906b2339c76b8ce88117022c01840a5825e17444178159072e3044af9800107ba206c0b28e1511d234749658dfa80eb104c8e58074813704e4004408b81761d5404a839112cd0136174804d0012173c3bc83d5026501361ea808b1b7217c402684d881170e5430c8bbc81031bd478e88c928ea527203cc52b22c901d637993d880e309b4a0f8c9280c7173400d405f80ea08cc9e495fd29a9016e2f8801a806b1fe400d402b91d2235c7ca805300be1b1c33f870f0de1004e00d82030e7e0f4478380f104ae000401583ab0162004ca618945022a02cc01a80d90902016c2d687b70f8a2114052849c806b00ac69d80350056006c9748d130b9e0f4412b800104061cfc78380f105aa0eac058801300ea01e44a2811501660de43df924d19c237cc6a7805da5124a0a01ac2030e7e0f4478380f104ae000416a802b075602c400980750e2a2f5c101873f07a23c1c078825700020b5401583ab0162004c03a8715006a2f0a02dc68d052e0854062403580364ba41d5802b00020f44101873f1e0e03c44a281150166095c16a80b1002601d438a807904421aac5d88ba709020e8c2d6873504ae0eac18c80610e0e01743908215179a0a5c2e0868d031e23d4184834b100220143e08841119a203c3c881d9093e1d34364853b0f11004e00980c880534d9403793be803b4a2c193401b824200d40a5801b01ce06241df8063014e00c404d80b68037)))) (q (q (ReplayFast.packedGroup 6 0x4d41ab811300fe042439795fb025201848c580ad005a3fb42948ff880af028c00d805700eb020403a40578036000400480a300b604d402b888b0b6205ac0838087023e04840a881611fd10486096813302423f7a08fc15702be3fdc08f8fe082bf06ec091920e82af480490f80251fd5041e3988a350cf6041c3a74087810e489c7f7814b240d015e1ab808100ad04fe7fe9237025e4892094cfaf22ba048c8b4410982123fe47f1813f1ff9042608492110232485a084c14b004a48da059c781015a3fb47fc811f1fc502b60569211025e480a056c0250246488201ac03500720412051c48f003501fe01c800100fb30241a980d880df3e8c0968f9e80cf3e940af8fa280b316ac6ca948500fd011e00d80a302ae095c170804700b217440c9405980ce02cc023805b0146055c12b818d001212fc170819102520164037807d1eea046c7c087ab036649347bb81df076654f203ec18d01060022037c06f05c2016c25f80a302ae095c0238067016606440948059067641941218f7880b301f49c4811b07a21eac926805880df06341ad4067808e06341ad80a302ae095c17083ab281625fc163870d0301011e051815704ae0634170835b0756011c14a832f0e1a0682023c2e102120634004815701460d6c033806f015a04e402380cc81ff1cbc7ae406f815a02dc12b806f034603fc77780a1079e268c95b8e94832b06540d2852d0a6a42420d2c7b320bd068e0d3806f1b321c34add81a8834304242088180832f56ec0d64195a126425c2959062831b008c0c880a3031a04241708411031e0bd41d980d909924b9404a83a3016e344a0c9c3cf2a7a07ca0c8c2f51761063e06882571e750636011835903030b840ab80a305ea2ec465e80d9077e54e497287cd071e210493a81738d1a01320b0cfdb027e3faa0afc13f1f3904a617a810181c62ec207ccf9f023e3e72048c04b2665021e043812d023e4862043d2390242484a011c02306b2028a039c0bd01b1008e011801a807f242c0fb40239daa03e41e785d103de54140948edd02120b841ac858b023a008c0398091010e3f04a03803f0202055e17a82f118110406940862f0531021e043815681230d64084800309b20012011c2e1002202440af810117ea008a080c01101220d640c9810106ae0bd46898cbd1ed602520afc01101220d647a281930202070c39885f108da025a0abc0bb1f3d05460a5914c82030bd467f40f18e62232400d40e58a023614946814c8187135400d409d82060404037962c805b00b46834093831a03945c2408d97ae0ee4834407f81861a5424e407986b2000e00d81c5038e01e400192f902ae057c7a0400380f2000c022841506ae023400d81c5038e0b4c95a807f03223d7203fc0930169000e00d81c7041601e404e814106ae023400d81c5038e01fc2f889d9178e025c3968613013204740018bac813322ec941409782a2266a03fc079013a05041ab851f00ad01e6046801b038a071c04b809906ae060408e80f10be211bc234820b1eba1cb403c807f178e05442838dbc80ff17440f78031076601fa078cbb10ba24d940949307020a05840e79146813b006c04e84730be101e68bd807921e90276046801b038a071c1ab872f013a17b445d88b11eba04740ab8092813b17442e695fb1eba0474049c1131759023600d81c70126023439888c9013902360c78093038e006c046819502e502360c784d9031e024c022801b038e0234098813514b2105c965816d0bfe1634277869701e24abc9884093832e024c0e281c711621cc428c83570e5e3d7408e802719f6389464241978126063c95a8141832e45848bb811f22a501fe04a80d900fe206c3e089548127071400d805d17ea0d5c0c78141085e4e142ff84d9012604d410f9310832f065c096813f2299065e8af812122a1064639688c8831f0264018807d01b202f407184c502361eac3d6924d0f8206162b08e32830317342f885ed08d24a2202ec5cd00b905e6296901e82e7011420a816d8b5e1be20b5c1e90e5a4f6420186a30c221ca20a0c5cd032a28cc0a040f181e20a4a0b3d045203a14ac8214163843a2ec20b0c0a30061057e0e381c50036055c2e881ef079e321c97c41578ba207bc1bd92f9012604ac2a5819502ad056e21a867482ab10d40c0414d886a05e2012c4530049052e22a8024827f11440124087810e009209dc559004904ce2248024825f111c012412d888a0092091c43d0049048621d8024823f10e4012411988ba009208ac45b0049044622b802480b3560c02c4069891e01a2086d43d03fd030605080c0804f0f54013409d8c6a0272083c6090bfe04fc02a86a2805b00b46a740c98c6a0cca05ac11d2be20052009cbcd0142335c0098d068143006ca7c80a1016a1c84a6692830be2032c45d8077258a1ccc9028302816b006c2e9872113a2032419f801f016a17a40ca86590b3502d639080c9067e007c05a84d88193267ca7c80c9020b0c04000830481930b741b8837b29f2174c06483430e6200cc98840c981421c8419e8733003e514205ac0a10e424a0c065848f24be22ea009c01b0b9e032415094f900c21c1c3978107016a02540098779020902d60c483bf0169041e1ca83d50062047417a831a8193041ca73801b0b9e03243bc8c628193006c2e7818903b60ba409680c90d51) (q (ReplayFast.packedGroup 6 0xe600082d90016030c01c813b11f6319a01cc00b0cde000416c80c30e46319c05d921f238a08fc8f1400b80720154330865d0cbe036402580c30002002c0958d7705b201e400484a1007e05ec05d80cb18cd00fe07b813b18c60544633400b8072197c2ff80c30016104c19980f08073000402580c30cf618d401c81372842002a01cc0c30cf618cc000804b0c6218dc31a80412c2e4e1409580c30102012c000807901ba00e428e803e80733bdc250803880d7104c199841701c202346fe40418002030c079867b0c6a01dc00082d9018619ec319804b0c6218dc31a8081026e01ac02580c3000201e404f80411216146404b8c1e80ef030c095800a80eb172405d92bb1cdd012e0258131018601d4088800b00a21f5ca1381fd013501d60918075009604c406195fb001501d6025813100df030c028404b818601bc098804b0262030ca19806f1f4a45dc097916080df50f4046862280cf030c00240578bea0382028c06700a204640a5915080a345dc0129152809701bc08c813322bd01261c280308073025c6314037809a20fc424924d0f920612017c0d9098a00c2013c4eb0321006e00d819b000a01dc03c8001004e4acc96085ff00aa087c10d8049026e014401c82b2804f4acc013401b8036001496086690131006e0ce807f003641c2013c0012621006e002807f000205dc0b8817502d602340a9802706b203040a44005800a01e403a808a800b00dc002800100f2022c0868129011a015c008800d035a2422002c00100f2022c01b810d024204242c292cb000a1a3414c802f024e21cc02580c70c7e49f40b6801b128a070c03d93a30e6500de03c808b0d4a021c1ac835700fa4b2c00080270246032c2be803b182d006e01b816c8007000c00d403b8076006a03ac0750035017602e801a8327134400d40998132006a0b6c16d003506469e6801a813b027400d406980d2006a0c6c2270035032e065801a809f013c00d41818402006a060c0c10035023e047801a82d7075400d401f803e006a062c0c5003505a6309801a82c33b0c00d415fa9de006a0abcd6700350546725801a828b3b5400d413fac2a006a09ad62d00350196032801a825b360c00d4129aa8e006a091d283003504863bc801a823f05a400d41138d52006a088c5af003504262e7801a820f174400d40f98bda006a040c055248901fe03c81c8805b023400d8081072a40ac1ea807f11f21efc3e080f9249a206c6c0802d2a5d01fe00d8081072a40ac1ea815900fe54bc40c85c9020d01fe00d8081035e40ac0ed802d041604ec0c5807f0431041e1dc83d5249a078cad081b3005a45fa07cc7bf249a56846a84055880601544d140f38cbe4acc9a882d881db363c00d40eb803616242c085ec81d301b49e7408b88f6022a067c0cf0862022a067d2a508f5032633280b3a582000403680e8815b02f480d40a3828a0bb46374089823204447e7407f8bea43ba030c0891f2e3e941228f9a8073095c45282d4806b03cc07540038cb619eca45872f000500be1b8949a8017002c7d191510246457a005c0f9004a04bc8a640038c26018476240018006029401a807f0016028c3d2800105c235ac06c4013816e0252000c00b00fe0004611400380fe00bc01a800300fe002c01c801300fe002c69f800b006a01fc3d2800305c2033a051c07f005f00e4683800b801600e40468cff006a2ec40508d150b9602b468980030c4e32f2005c0a1006a002c056821d011a000c051802e815b481400d40a387720234050800305c21dc40678d48805f0ee417080cf1a8d002e1ca8003006a028400d85cd035e0b8400585af09d6023c01794d31032206c6b889e71ab100be5ec8bd703ba21ea005c001000600d417080d90b563a2c04a80b700161d045c18c1f02ca00ba046d4cd003501fe051851f006a000c0d781a7016e02340c580010d4a02cc03f90f081470b8400080390006023405680a3074603b418d80390006075c0c585c52c0e507c1e383bf0f8603244308615196d03b617080010072000c04680ad01460e8c18d82e1000200e4001808d015a028c0c585c5014a000c01c800101da032460682090b5a0d9443c40ed878e21e404a40ad803603b478e848f015903b604680ed078e02cc001818b0b8a00e40848553020d04260eb8eba820f02cc01c8cfe81db006c2d894b3016600e468a40c9800600e40008beb19160e7c0528c7519064c049b693808167023400182e1072a0c6a051cd1303560c6a046c003006a028c05b808d016605945e380a50af22f5c1708035000216b407681e507b502ce00080392a860b8406483b507b2206c3e080b2819300d45d340b3806a507c5eb40ad8036000404086a48147000c0d7803906b5023601a80391761015e045907f010d000e00d848f0005002e0468c2c8007006c02b920500ae006c004803900065334005872f03fa032a005c01b299a02841ab803900060004352803505c2028c084807f145215e40058604814700e400180011afe1e0420981c90bfe511484e4087827e021c09681331ff1021e7f68119244100ee2e68bf5007635d202bc0090146015c00d805b010e188c00086a5026a00d401c8357022601fc0568107016614440644107839208ec10c40c9a0561ccc46481e9066502b639880c911924b6a043c0010036016c3528039020a) (ReplayFast.packedGroup 6 0x452c082803d00dd0106037800700360024011914b002a04140378023007b051406b892301b100ae015806f002a011a015c0070056006c00a803d01b201bc0a7864900d6312a01ec031002a344a015c06f07764bb406c401b800600ba003c007007a00545d8801b0f820db200dc06f002a00c402a878d01b1001e0378003003600c400a802b0142001c06c80bd2076005c0cb402b80de356468a814717b1006e0188015001200ac00d8d591a2a2f641d185c9015e338a015c0090062005401e8bb112ea2f5c2e3802b174d00f60378031002a01541e3807c8037000c00a80a1023a069c00d40398a7e01ba018c02102c1006e28f801a805b062c049402581ca009200ac02100060d641aa8031002a072c096813507964fb40758181227a37f46cc809d019a00b4073805c802b008409080148037006c87c401586b20d540bf8031034e002409c802102c2000c01c80d9006200541ac8d0f237a069c00481e100de012405e90068073000c01c93af006200541ac8d0f237a0d540bf81a7001225740f0803d0362404201cc0030062005402d800108d20d6468791bd034e065401c804904d200f2018c00306b20d54020817f006200b413480d100bb00f4809402d86b20d54016403186b20d5400481b10042000c1ac803107963ba41aa804102fe01bc03990128063000c024800302060d641aa804102fe00240189379033e01bc06c80bd1ee240340db90048063000c1ac8355008205fc00480d9006202f403191bd00f6018402e4063a00e40340d9900480c300041ac8355008205fc0048469027101060108001022601049ad81930e5a118409f4041804213ac089811106aa00041ac80691d82009c396804080a7000c024403d800602140184037824200860018063007a005405b80b500c21b5c0838021178a2e54ab58ba28043000c01e806300a6019400a80b70af603d434680610dae2bf401083c71c6600dc3e687f5192e0c9c664403d800600c4000800300c6014c0328359020e0d540d3803d00ee215c0f081b1213501de083805306b2018c0d3806502fe04e201ec003020e014c1ac8063034e0d5402d80650102036403b8139007a02b203bc10700a60d6403181a70af61614237846900ee144a040c10700a60784032402180c604246a8806f00a6019408381090b6e2f6406c818b01c636cc33e87d50102154c2908d4913d20082040c00300a60d64031810701f5014e00180830102018c08e8107021216dc5ec8bb1072a2e9c3888052810703640018107010204245ec873702c602dc04a8063176200c408e85b7017a4a8c04187c5178e21140b98f1c8107138c2c84081800600c408480811a2a0ee483e924d1032042468a839507b2042417a8d148103000c01883c71c661f343e08081016e02544aa80d88103015403ed2e501b101ee0018009005e034a03bc72d1eb901c6001810280df000c018406b81ae0512033c159031901561ca805480cb0d640044061823a019400a40578012020c01840558746344a028c0790115013e1ac8100809700ec5fa952d00f2000c025802f1f9d012e03c8fd1009600ec0d7867108c23f2c31081991f12013c0ad864f17ea3efa027c8a3258605540a6851f0a024e7c7ea94432335012e03c800309b202247e8811523d500ee025806300f219c404583572ade466c01d857d01f1012e03c86710116012c1ab956e8097000c1ac811d0ce201e488a804b2336091c7e6852b0a523e449e48fd6809701e41238fd0808b01e41ab81c906b20474838805b008a012c84e944328761ccc953808a80974ac45fa8f5c808b119c07f400780f20d6405280a1039245fc87c811d06ae14b40229071254e001a022d17f22d214ac87c404188c203b201fc13d1a9100e601c803f1ac2412a01fc52902f100e681190570a564132016c1b10011006e0f08cd703122f32008c1ed03de0f3c643400bab3a0412000c05b00021362002c11112c1000e02d8001802200140618001008a296420b80a524f9000600180050016030c000801100ce002496580608023004401c8003800a030c0014011800a002e02580c30191001600d802d0002030c00580050022019c00492cb008a0182016c04b0002006c06192cb082a41fc0888299121600b40ab8b82805b0004061801b2596012c83f82991216105400580050022019c004811f18120364061802c80370014008800b0071004602580c30165001600d866b01864acc2ff800b000a004401c84130666105c0a8804500ad00e606181408023030c00d92b3001619ac2ff801108260502008c0c3256600140a8801101160ccc02084168023044408380c3025607b40e093a50022105c28a401b800200e400d812b0941006e00580390542006c2ff80c3007e01ac04540419bfa038201fc04b000217fc06181250016030c028808d0825006e2ff804b018600040028079024a04dc00d816f0566105c0284039801600e40258001018600140928357003500e600580c3007204ac03792cb213900e600082d9001217fc02580c3007219a4020804f024a17fc3348169007e31c2027c00105b217fc00580d90186104c6318071241e470c11f91da807f047c62583bb00120364061804f011e1bf401f8c6e8083047c625800901b2030c07b813b18c6319c0b4804f011e31c437e8c6f077600fe04a87710d99))) (q (ReplayFast.packedGroup 5 0x3e00780130033001428f80b1086605a2009c015008e001428f800f02ba000400f8013018a01c408291ed220a422c025802d0011004e00780050a3e17fc9ce92a500da005c0228fa2801b001428f85ff254a01b40068019006e05f4070400f801e004cace8015008e4502009c01b003a001428f801b0056000400f808b002601aa00ec07900dd006e877801b0022002200dc001003e0144000801f002a016c2378047002600ec8f640138002003c062801f081a50ec0af82c91f6900460f08004801f00dc000801f0022022c00980d507a63b1420d800f00c10046008801380e2014c836401180f2021a002c031002a01dc05080050022001c00d80d9002600740238096803b035c014816326923c6c0c380490b5601a43e287c30f8221143de881b011e01741fd803d037205640b28027007d004e0028007002a01dc050803901b201a43e0881b00ba3c6a002c01500ee02846898d150b8e03640028c4b039e0214009884c800b001c00d801500ee0044150800480271f040314005802a344c06c85a90902028468a85c70e6a28540d7807300aa004c02c804d0f7e1f1434786910e8e236442588130f5e2114270808f07f632f41e0801d004202543588005007e13942fe802f00ae0102009c0150c0e3234a0f809500ce04f2008c009002a01dc05080070022058c06c8055002615e403a4011802a01dc0cd801080bb0e54370403980721dc4044404d80ba5214026406f8142069a022c8ff00dd000e001804480af000c02b4097924601ba039c07300dd024600180908127000c0c74047808e01ba016c02d00dd0136026806e811f02ac037408d828601ba044c0030145008601080030975021e0018e46810b38140374083821601ba040c003274d01fe481806e80fb1afc037407b800646f203bc003023900ce010803280eb4b9403740178006005a035c34100dd01a6951806e80cb000c07e4063a84a01ba030c0030042394a02ec78d00dd013e00193f4809302f40374041823601ba01ec10f00dd00be03780db0f060c3403780db01be0ffc3be80b90155004e001806f01b216ac05e8bb1005e013c01e8d15078e4b94264801300a900f6001806f09021724050811d197a39bc03a87d1003e3c82015c0031a590046001802103da191cae9801100fe0d5c09081828053038c03740239af201ba005c02101f1001e00a8007005600f468a800300de005405280a126ca00a4005917f023a008c004805d0aa603ba005c0150016452a01ec06f004200ac0038395008206bc01e80a701b24a8c3e0881b26560124323887d19c6017600189f92b7640ea024c0031c8e00e201ec01b002a) (q (ReplayFast.packedGroup 4 0x138c3df87c9056a27a439b8d16800702fc000800701b201a41ca87c11036023478d4001800a147c000801f0026031479280030c86003419d800b0222002483880ce801b004c000801f018a000c321800901c2006404540098026000c06c815f002a001428f807901d2010c004804700f6013c00e4003806e004c006800102be0b24004801f0152001428f80028013004c0af82cd001e00140048553006e5674008801700462f1a00bc013028a01ba006c015008e000400f80170026005402383d1018a000400f800501b2006c006801d00f6024c048808a803b01240b3401b802a011c000801f000a147c02f80652335004e000801f002a004c0238105002f012c8a140138026005c00a8047020a006c00480210e2a004400e4021802a005c082801b06b6002403e80470e7e01c404080d507a6389c08b86890661007638a805320b9006e00a80470002007c02d800f000a06bc03c804b1fa647cc88380250a56477423091e4802f003c000801f002a001428f8047020a006c00e80790096441c295852d23ca47d419c92a7002e020a00ec01b002a041402380330002007c004805b003a11a408b944300fd007600a8047000a1cb401a401b803601bc39688a88037006400a8105008e003c000801f000a00ec8f285290e5a47d2009c08700dd) (ReplayFast.packedGroup 1 0x16000400a8005000e02fc2cc811101b200fc00180091a26018c06c40098b82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38709 : (runProg 6 (evenMask 217) (s38709,get4 s38709 0) p38709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h56 h80 h91 h92 h102 h103 h108 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38709 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,Z6874,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4506 u91 91),Z7735,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,(R Z5453 u91 91),Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z6160,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u20 Z153 20),Z3741,(R Z7094 u128 128),(R u20 Z153 20)⟩,⟨Z1122,Z4688,Z1122,Z1122⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5599 u102 102),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4023,(R Z7331 u128 128),(R Z349 u103 103)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4899 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2150,Z5736,Z2150,Z2150⟩,⟨Z2990,Z6556,Z2990,Z2990⟩⟩,⟨⟨Z509,Z4250,(R (R Z7474 u16 16) u80 80),Z509⟩,⟨(R u93 Z1492 93),(R Z5213 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z5996,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,(R Z6741 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z6925 u108 108),(R u65 Z29 65)⟩,⟨Z936,Z4550,(R Z7777 u108 108),Z936⟩,⟨(R u39 Z1782 39),Z5493,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2525 49),(R Z6208 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3795,Z7180,(R Z192 u84 84)⟩,⟨Z1148,(R (R Z4719 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1950,Z5637,Z1950,Z1950⟩,⟨(R Z2782 u120 120),(R Z6398 u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4072,(R (R Z7407 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1327,Z4959,Z1327,Z1327⟩,⟨Z2191,(R (R Z5775 u56 56) u120 120),Z2191,Z2191⟩,⟨(R u124 Z3031 124),Z6592,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z556,Z4348,Z7498,Z556⟩,⟨(R u29 Z1509 29),(R (R Z5249 u91 91) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6028 u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3359,(R (R Z6785 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R Z6970 u128 128),(R u65 Z63 65)⟩,⟨(R u20 Z999 20),(R Z4598 u102 102),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1824,(R (R (R Z5528 u56 56) u91 91) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6258,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3855,(R Z7220 u108 108),(R u14 Z265 14)⟩,⟨Z1175,Z4799,Z1175,Z1175⟩,⟨(R u39 Z2031 39),(R Z5666 u91 91),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6438,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4106 u56 56) u120 120),(R (R (R Z7427 u16 16) u80 80) u108 108),(R Z405 u80 80)⟩,⟨Z1353,(R Z4997 u91 91),Z1353,Z1353⟩,⟨Z2235,Z5842,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6642 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z593,(R (R Z4407 u56 56) u120 120),(R Z7577 u128 128),Z593⟩,⟨(R u29 Z1566 29),(R Z5279 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6074 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3452,(R Z6811 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R Z7061 u108 108),(R u1 Z101 1)⟩,⟨Z1091,Z4654,Z1091,Z1091⟩,⟨Z1845,Z5567,Z1845,Z1845⟩,⟨(R u113 Z2605 113),(R (R Z6304 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3884,(R Z7274 u108 108),Z308⟩,⟨Z1201,Z4837,Z1201,Z1201⟩,⟨Z2083,(R (R (R Z5703 u56 56) u91 91) u120 120),Z2083,Z2083⟩,⟨(R Z2967 u60 60),Z6480,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u14 Z470 14),Z4215,(R (R Z7455 u16 16) u80 80),(R u14 Z470 14)⟩,⟨(R u29 Z1470 29),(R Z5027 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2260,Z5956,Z2260,Z2260⟩,⟨Z3235,Z6680,Z3235,Z3235⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4456 u56 56) u120 120),(R Z7651 u128 128),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1631 u16 16) u28 28),Z5420,(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R Z2458 u16 16),Z6118,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3528,Z6842,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R (R Z6886 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u20 Z894 20),(R Z4519 u102 102),(R Z7740 u128 128),(R u20 Z894 20)⟩,⟨Z1736,(R (R Z5460 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6170,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3760,(R Z7106 u128 128),(R u20 Z161 20)⟩,⟨Z1133,Z4692,Z1133,Z1133⟩,⟨Z1928,(R (R Z5604 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u113 Z2720 113),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,(R (R Z4035 u56 56) u120 120),Z7341,Z353⟩,⟨Z1254,Z4923,Z1254,Z1254⟩,⟨Z2157,Z5741,Z2157,Z2157⟩,⟨Z3012,Z6564,Z3012,Z3012⟩⟩,⟨⟨Z518,Z4316,(R (R Z7479 u16 16) u80 80),Z518⟩,⟨(R u93 Z1496 93),Z5228,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6006,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3326,Z6752,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z6934 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z953,(R Z4556 u102 102),Z7792,Z953⟩,⟨Z1811,(R (R Z5499 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2529 49),Z6224,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R (R Z7194 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z1153,Z4732,Z1153,Z1153⟩,⟨(R u39 Z1984 39),(R (R Z5643 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6412,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z385,Z4078,(R (R Z7411 u16 16) u80 80),Z385⟩,⟨(R Z1331 u28 28),Z4968,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2197,(R (R Z5785 u56 56) u120 120),Z2197,Z2197⟩,⟨(R Z3051 u91 91),(R Z6599 u128 128),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4356 u56 56) u120 120),Z7506,(R Z562 u91 91)⟩,⟨(R u93 Z1530 93),(R Z5257 u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z6035,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3384,(R (R Z6789 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R Z6981 u128 128),(R u65 Z67 65)⟩,⟨(R u20 Z1008 20),(R (R (R Z4606 u56 56) u102 102) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,Z5536,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6272,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3868,(R Z7231 u108 108),Z285⟩,⟨Z1181,Z4812,Z1181,Z1181⟩,⟨(R u39 Z2037 39),(R (R Z5674 u91 91) u102 102),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2901 49),Z6454,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4115,(R (R Z7432 u16 16) u80 80),(R u1 Z421 1)⟩,⟨(R Z1381 u28 28),Z5005,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2239 u108 108),(R (R Z5849 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3181,(R (R Z6652 u108 108) u128 128),Z3181,Z3181⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4424 u91 91),(R Z7611 u128 128),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1581 93),Z5297,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6082,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3458,(R Z6817 u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R (R Z7070 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1102,(R (R Z4660 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1851,Z5575,Z1851,Z1851⟩,⟨(R u113 Z2615 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z318 39),(R Z3927 u91 91),(R (R Z7294 u16 16) u80 80),(R u39 Z318 39)⟩,⟨(R u20 Z1206 20),(R Z4850 u102 102),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2107,Z5711,Z2107,Z2107⟩,⟨(R u124 Z2973 124),(R Z6490 u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u14 Z476 14),Z4229,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u14 Z476 14)⟩,⟨(R u29 Z1476 29),Z5040,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2297 45),Z5964,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3260 u128 128),(R Z6706 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z767,(R Z4470 u91 91),(R Z7659 u128 128),Z767⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5431 u91 91),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6130,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3539,(R Z6849 u108 108),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z6901,(R u65 Z21 65)⟩,⟨Z908,Z4531,(R Z7749 u108 108),Z908⟩,⟨Z1754,(R (R Z5469 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2515 113),Z6182,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z3765,(R Z7138 u108 108),Z176⟩,⟨Z1139,(R (R Z4696 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1937,(R (R Z5613 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2751,Z6366,Z2751,Z2751⟩⟩,⟨⟨Z360,Z4046,Z7383,Z360⟩,⟨Z1278,(R Z4928 u102 102),Z1278,Z1278⟩,⟨Z2182,Z5746,Z2182,Z2182⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨Z531,Z4326,(R (R Z7484 u16 16) u80 80),Z531⟩,⟨(R u29 Z1501 29),Z5234,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6014,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z6767,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R (R (R Z6939 u16 16) u80 80) u108 108),(R u1 Z38 1)⟩,⟨(R Z985 u84 84),(R (R Z4575 u56 56) u120 120),Z7808,(R Z985 u84 84)⟩,⟨Z1815,Z5508,Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R (R Z6235 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3830,(R (R Z7199 u16 16) u80 80),Z244⟩,⟨Z1160,Z4741,Z1160,Z1160⟩,⟨(R u39 Z1996 39),(R (R Z5649 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2804 39),(R Z6422 u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z392,(R Z4087 u102 102),(R (R Z7417 u16 16) u80 80),Z392⟩,⟨(R u92 Z1336 92),Z4977,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2204,(R Z5801 u102 102),Z2204,Z2204⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6608,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z567,Z4370,(R Z7546 u108 108),Z567⟩,⟨(R Z1552 u78 78),(R (R Z5264 u56 56) u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2358 109),Z6052,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3401,Z6793,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,Z7012,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R Z4615 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R Z5542 u102 102),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6282,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3876,Z7248,(R (R Z297 u78 78) u102 102)⟩,⟨Z1191,(R (R Z4822 u56 56) u120 120),Z1191,Z1191⟩,⟨Z2048,(R (R (R Z5689 u56 56) u91 91) u120 120),Z2048,Z2048⟩,⟨(R u113 Z2928 113),Z6462,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4194,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z441 65)⟩,⟨(R Z1385 u28 28),Z5010,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2244,(R (R Z5859 u56 56) u120 120),Z2244,Z2244⟩,⟨(R Z3206 u128 128),Z6660,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4436 u102 102),Z7618,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),Z6092,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3464,(R Z6822 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R (R Z7077 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1111,Z4670,Z1111,Z1111⟩,⟨Z1860,(R (R Z5583 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2628,(R (R Z6320 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z329,Z3983,(R (R Z7302 u16 16) u80 80),Z329⟩,⟨(R u20 Z1213 20),(R (R Z4864 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2121 109),(R Z5719 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6540,Z2979,Z2979⟩⟩,⟨⟨Z489,Z4233,(R (R Z7465 u16 16) u80 80),Z489⟩,⟨(R u93 Z1484 93),Z5045,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z5974,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3268,Z6713,Z3268,Z3268⟩⟩,⟨⟨(R Z774 u80 80),(R Z4486 u91 91),(R (R Z7672 u108 108) u128 128),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6138,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3559,(R Z6856 u108 108),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z6909,(R u65 Z25 65)⟩,⟨(R Z930 u84 84),(R (R Z4539 u56 56) u120 120),Z7757,(R Z930 u84 84)⟩,⟨Z1762,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2519 113),Z6198,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z185,Z3773,(R Z7166 u128 128),Z185⟩,⟨Z1144,(R (R Z4714 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1946,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1946,Z1946⟩,⟨(R Z2757 u56 56),Z6382,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z372,Z4062,(R (R Z7403 u16 16) u80 80),Z372⟩,⟨Z1307,Z4936,Z1307,Z1307⟩,⟨(R Z2186 u108 108),(R (R (R Z5757 u56 56) u102 102) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3025,Z6580,Z3025,Z3025⟩⟩,⟨⟨Z543,Z4342,(R (R (R Z7488 u16 16) u80 80) u128 128),Z543⟩,⟨(R u29 Z1505 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6022,Z2329,Z2329⟩,⟨Z3351,(R (R Z6780 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R (R Z6944 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u20 Z992 20),Z4587,(R Z7821 u108 108),(R u20 Z992 20)⟩,⟨Z1820,(R Z5521 u91 91),Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6246,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z260,Z3848,Z7203,Z260⟩,⟨Z1170,(R (R Z4747 u56 56) u120 120),Z1170,Z1170⟩,⟨(R u39 Z2001 39),(R Z5657 u91 91),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2831,Z6430,Z2831,Z2831⟩⟩,⟨⟨(R Z401 u80 80),Z4098,(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z401 u80 80)⟩,⟨(R u92 Z1346 92),(R (R Z4987 u56 56) u120 120),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2211,(R (R (R Z5807 u56 56) u102 102) u120 120),Z2211,Z2211⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6632 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4394,(R Z7563 u128 128),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1556 29),Z5271,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6064,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,Z6801,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R Z7033 u128 128),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R Z4620 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,(R Z5553 u102 102),Z1836,Z1836⟩,⟨(R u49 Z2591 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z303,Z3880,(R Z7258 u108 108),Z303⟩,⟨Z1197,Z4827,Z1197,Z1197⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5696 u91 91),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨Z2952,Z6472,Z2952,Z2952⟩⟩,⟨⟨Z459,(R Z4206 u91 91),(R (R Z7450 u16 16) u80 80),Z459⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5017 u56 56) u120 120),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2251,(R (R Z5871 u56 56) u120 120),Z2251,Z2251⟩,⟨Z3211,(R Z6671 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4450,(R Z7631 u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5309 u56 56) u120 120),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2435,Z6108,Z2435,Z2435⟩,⟨Z3512,(R Z6828 u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R (R (R Z7081 u16 16) u80 80) u128 128),(R u65 Z130 65)⟩,⟨Z1118,(R (R Z4679 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1867,(R Z5591 u91 91),Z1867,Z1867⟩,⟨(R u124 Z2668 124),(R (R Z6328 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z340,(R Z4002 u91 91),(R (R (R Z7306 u16 16) u80 80) u128 128),Z340⟩,⟨Z1229,(R (R Z4885 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2140,(R Z5724 u102 102),Z2140,Z2140⟩,⟨(R u124 Z2986 124),Z6548,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z505,(R (R Z4239 u56 56) u120 120),(R (R (R Z7470 u16 16) u80 80) u108 108),Z505⟩,⟨(R u93 Z1488 93),(R (R Z5053 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5984,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R Z3289 u56 56) u60 60),(R (R Z6733 u16 16) u80 80),(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4496 u91 91),(R Z7686 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5443 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),Z6152,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3568,(R Z6864 u108 108),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z6880 u128 128),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4507 u91 91),Z7736,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,(R Z5455 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2508 113),Z6162,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3756,Z7095,(R u20 Z158 20)⟩,⟨Z1125,Z4689,Z1125,Z1125⟩,⟨(R u109 Z1917 109),Z5601,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4026,Z7334,(R Z350 u103 103)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z4900 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2151,Z5737,Z2151,Z2151⟩,⟨Z2991,Z6558,Z2991,Z2991⟩⟩,⟨⟨(R Z510 u78 78),Z4251,(R (R Z7475 u16 16) u80 80),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z5998,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,(R (R Z6749 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z6930,(R u65 Z30 65)⟩,⟨(R u20 Z941 20),Z4551,(R (R Z7781 u108 108) u128 128),(R u20 Z941 20)⟩,⟨(R u39 Z1783 39),(R (R Z5495 u56 56) u120 120),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2526 49),Z6210,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3797,(R (R Z7188 u16 16) u80 80),(R Z193 u84 84)⟩,⟨Z1149,(R (R Z4720 u56 56) u120 120),Z1149,Z1149⟩,⟨(R u39 Z1978 39),Z5638,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6402,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z380,(R Z4074 u91 91),(R (R Z7408 u16 16) u80 80),Z380⟩,⟨(R Z1328 u28 28),(R (R Z4962 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2192,Z5778,Z2192,Z2192⟩,⟨(R u124 Z3033 124),Z6594,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4350,(R Z7500 u128 128),(R Z559 u91 91)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5252 u91 91),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2334 45),Z6030,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,Z6973,(R u65 Z64 65)⟩,⟨(R u20 Z1001 20),(R Z4599 u102 102),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1825,(R Z5531 u91 91),Z1825,Z1825⟩,⟨(R u113 Z2558 113),(R Z6266 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3856,Z7221,(R u14 Z267 14)⟩,⟨Z1177,Z4802,Z1177,Z1177⟩,⟨(R u39 Z2032 39),(R (R (R Z5668 u56 56) u91 91) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6440,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z406,(R (R Z4107 u56 56) u120 120),(R (R Z7428 u16 16) u80 80),Z406⟩,⟨Z1358,(R (R (R Z4998 u56 56) u91 91) u120 120),Z1358,Z1358⟩,⟨(R Z2236 u108 108),(R (R Z5843 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6644 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4408 u56 56) u120 120),(R Z7590 u108 108),(R u92 Z594 92)⟩,⟨(R u29 Z1567 29),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),(R Z6076 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,Z6812,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,Z7066,(R u1 Z103 1)⟩,⟨Z1095,(R (R Z4657 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1847,(R (R Z5568 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3885,Z7280,(R u39 Z309 39)⟩,⟨(R u20 Z1202 20),(R Z4838 u91 91),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2084 45),(R (R (R Z5704 u56 56) u91 91) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2969 u60 60),Z6482,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4219 u102 102),(R (R Z7457 u16 16) u80 80),(R u14 Z471 14)⟩,⟨(R u29 Z1472 29),(R Z5028 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2266 u60 60),Z5958,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3237,Z6692,Z3237,Z3237⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4462,(R Z7653 u108 108),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1632 u16 16) u28 28),(R Z5422 u102 102),(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,⟨(R Z2459 u16 16),Z6120,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3531,Z6843,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z6893,(R u1 Z18 1)⟩,⟨(R u20 Z898 20),Z4527,Z7742,(R u20 Z898 20)⟩,⟨Z1737,Z5462,Z1737,Z1737⟩,⟨(R u113 Z2512 113),Z6172,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z163,Z3762,(R Z7111 u108 108),Z163⟩,⟨Z1134,(R (R Z4693 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1931,Z5607,Z1931,Z1931⟩,⟨Z2731,Z6350,Z2731,Z2731⟩⟩,⟨⟨Z354,(R (R Z4036 u56 56) u120 120),(R Z7342 u128 128),Z354⟩,⟨(R u29 Z1255 29),Z4924,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,Z5742,Z2158,Z2158⟩,⟨Z3015,(R Z6567 u128 128),Z3015,Z3015⟩⟩,⟨⟨Z519,Z4318,(R (R Z7481 u16 16) u80 80),Z519⟩,⟨(R u93 Z1497 93),Z5229,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6008,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,Z6756,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R (R Z6936 u16 16) u80 80),Z35⟩,⟨Z954,Z4562,(R Z7797 u108 108),Z954⟩,⟨(R Z1812 u103 103),Z5501,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z6226,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u1 Z206 1)⟩,⟨Z1154,Z4736,Z1154,Z1154⟩,⟨(R u39 Z1987 39),Z5645,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2787,Z6414,Z2787,Z2787⟩⟩,⟨⟨Z386,Z4080,(R (R Z7413 u16 16) u80 80),Z386⟩,⟨Z1332,(R Z4970 u102 102),Z1332,Z1332⟩,⟨Z2198,(R Z5796 u102 102),Z2198,Z2198⟩,⟨(R u124 Z3080 124),(R Z6600 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z563 u91 91),Z4362,Z7509,(R Z563 u91 91)⟩,⟨(R u93 Z1531 93),Z5258,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6042 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3392,(R (R Z6790 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R Z7002 u108 108),(R u65 Z68 65)⟩,⟨(R (R u20 Z1010 20) u28 28),(R (R (R Z4607 u56 56) u102 102) u120 120),(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨Z1829,(R (R Z5538 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u49 Z2577 49),Z6276,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3873,Z7234,(R Z294 u78 78)⟩,⟨Z1182,Z4815,Z1182,Z1182⟩,⟨(R u39 Z2039 39),(R (R (R (R Z5676 u56 56) u91 91) u102 102) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u49 Z2907 49),Z6456,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z429 u13 13),Z4117,(R (R (R Z7433 u16 16) u80 80) u128 128),(R Z429 u13 13)⟩,⟨(R Z1382 u28 28),Z5006,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2240 u108 108),(R (R Z5853 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3182,Z6654,Z3182,Z3182⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4430,(R Z7612 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z5298,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z6084,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3460,Z6819,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R (R Z7074 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1105,Z4666,Z1105,Z1105⟩,⟨Z1854,Z5576,Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3974,(R (R Z7295 u16 16) u80 80),(R u39 Z320 39)⟩,⟨(R u20 Z1207 20),(R (R Z4855 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z2110 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),Z6534,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4230,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u14 Z478 14)⟩,⟨(R u29 Z1477 29),Z5041,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z5966,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3261 u128 128),(R Z6708 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4475 u91 91),(R Z7660 u108 108),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6132,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3540,Z6850,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z6902 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z926,Z4534,(R Z7752 u108 108),Z926⟩,⟨(R Z1759 u102 102),(R Z5474 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2516 113),Z6184,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3767,Z7143,Z178⟩,⟨Z1140,Z4702,Z1140,Z1140⟩,⟨Z1940,Z5615,Z1940,Z1940⟩,⟨Z2752,Z6368,Z2752,Z2752⟩⟩,⟨⟨Z365,Z4047,(R (R Z7398 u16 16) u80 80),Z365⟩,⟨(R u93 Z1286 93),Z4930,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u108 108),(R (R Z5748 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3019,(R Z6574 u108 108),Z3019,Z3019⟩⟩,⟨⟨Z536,Z4331,(R (R (R Z7485 u16 16) u80 80) u128 128),Z536⟩,⟨(R u29 Z1502 29),(R Z5238 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6016,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,Z6771,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R (R Z6940 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z4576 u56 56) u120 120),(R Z7811 u128 128),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1817 u103 103),Z5515,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z6238,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3842,(R (R Z7200 u16 16) u80 80),Z247⟩,⟨Z1161,(R Z4742 u102 102),Z1161,Z1161⟩,⟨(R u39 Z1998 39),Z5652,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2805,(R Z6424 u108 108),Z2805,Z2805⟩⟩,⟨⟨Z395,Z4094,(R (R Z7418 u16 16) u80 80),Z395⟩,⟨Z1342,Z4978,Z1342,Z1342⟩,⟨Z2205,(R (R (R Z5803 u56 56) u102 102) u120 120),Z2205,Z2205⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6610,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z569,(R Z4374 u91 91),Z7552,Z569⟩,⟨Z1553,Z5267,Z1553,Z1553⟩,⟨(R u109 Z2361 109),Z6054,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3412,Z6794,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z7013,Z88⟩,⟨(R u29 Z1050 29),(R Z4616 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,(R (R Z5547 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6286,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3877,(R Z7250 u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨Z1193,Z4824,Z1193,Z1193⟩,⟨(R Z2056 u56 56),(R Z5692 u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2934 113),(R Z6466 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R (R Z7447 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R u92 Z1451 92),Z5011,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2246,Z5862,Z2246,Z2246⟩,⟨(R Z3207 u128 128),Z6664,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4442,(R Z7622 u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1595 93),Z5305,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),Z6094,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3465,Z6823,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R (R Z7078 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1114,Z4671,Z1114,Z1114⟩,⟨Z1863,Z5586,Z1863,Z1863⟩,⟨(R u20 Z2644 20),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z331,Z3991,(R (R Z7303 u16 16) u80 80),Z331⟩,⟨Z1215,(R Z4869 u102 102),Z1215,Z1215⟩,⟨(R u109 Z2122 109),(R Z5720 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2983 124),(R Z6542 u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z499,Z4236,(R (R Z7466 u16 16) u80 80),Z499⟩,⟨(R u93 Z1485 93),Z5046,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),Z5978,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3274,(R (R Z6716 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z776,(R Z4488 u91 91),Z7675,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5439 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z6142 u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3563,Z6857,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R (R Z6917 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z931 u84 84),(R (R Z4540 u56 56) u120 120),(R Z7769 u108 108),(R Z931 u84 84)⟩,⟨(R Z1763 u102 102),(R Z5480 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2521 113),Z6200,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3774,(R (R Z7173 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1145,(R (R Z4715 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1947,(R Z5624 u102 102),Z1947,Z1947⟩,⟨Z2769,Z6386,Z2769,Z2769⟩⟩,⟨⟨(R Z375 u16 16),Z4065,(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z375 u16 16)⟩,⟨Z1315,Z4953,Z1315,Z1315⟩,⟨Z2187,Z5768,Z2187,Z2187⟩,⟨(R u124 Z3026 124),Z6584,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z545,Z4343,Z7489,Z545⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5246,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2330 45),Z6024,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,(R (R Z6781 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R (R (R Z6945 u16 16) u80 80) u128 128),(R u1 Z44 1)⟩,⟨(R u20 Z993 20),(R Z4594 u102 102),Z7833,(R u20 Z993 20)⟩,⟨Z1821,(R (R Z5523 u91 91) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6248,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3849,Z7213,(R u14 Z261 14)⟩,⟨Z1171,Z4773,Z1171,Z1171⟩,⟨(R u39 Z2002 39),(R Z5658 u91 91),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6432,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z402,Z4099,(R (R Z7424 u16 16) u80 80),Z402⟩,⟨(R u92 Z1347 92),(R Z4991 u91 91),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2212,(R (R (R Z5812 u56 56) u102 102) u120 120),Z2212,Z2212⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6636 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4404,(R Z7565 u128 128),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1557 29),Z5272,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6066,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3433,Z6803,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R (R Z7053 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4649,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3881,Z7259,(R u39 Z304 39)⟩,⟨Z1198,(R Z4829 u102 102),Z1198,Z1198⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5697 u91 91),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z2953,Z6474,Z2953,Z2953⟩⟩,⟨⟨(R u14 Z460 14),(R Z4207 u91 91),(R (R Z7451 u16 16) u80 80),(R u14 Z460 14)⟩,⟨(R u92 (R (R Z1460 u84 84) u91 91) 92),Z5020,(R u92 (R (R Z1460 u84 84) u91 91) 92),(R u92 (R (R Z1460 u84 84) u91 91) 92)⟩,⟨Z2253,Z5875,Z2253,Z2253⟩,⟨Z3216,(R Z6672 u128 128),Z3216,Z3216⟩⟩,⟨⟨Z724,Z4452,(R Z7645 u108 108),Z724⟩,⟨(R Z1628 u28 28),Z5312,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2452,(R (R Z6110 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3521,Z6839,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3737,Z7082,Z139⟩,⟨Z1119,(R (R Z4680 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z1868 u108 108),(R Z5593 u91 91),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6330 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z343,Z4007,Z7308,Z343⟩,⟨Z1230,Z4888,Z1230,Z1230⟩,⟨Z2144,Z5732,Z2144,Z2144⟩,⟨(R u124 Z2987 124),Z6550,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4240 u56 56) u120 120),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z506 u78 78)⟩,⟨(R u93 Z1489 93),Z5056,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z5990,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z6734,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4498 u56 56) u91 91) u120 120),(R Z7687 u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5447 u91 91),Z1712,Z1712⟩,⟨(R u49 Z2499 49),Z6154,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3569,(R (R Z6868 u108 108) u128 128),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3577,Z6884,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4510 u91 91),Z7737,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5457,Z1734,Z1734⟩,⟨(R u113 Z2509 113),Z6164,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z159,Z3758,Z7102,Z159⟩,⟨Z1128,Z4690,Z1128,Z1128⟩,⟨(R (R Z1920 u102 102) u103 103),Z5602,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2714 113),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4027,(R Z7336 u108 108),(R Z351 u103 103)⟩,⟨(R (R Z1252 u84 84) u120 120),Z4903,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2152,Z5738,Z2152,Z2152⟩,⟨Z2997,Z6560,Z2997,Z2997⟩⟩,⟨⟨(R Z511 u78 78),Z4252,(R (R Z7477 u16 16) u80 80),(R Z511 u78 78)⟩,⟨(R u93 Z1494 93),(R Z5223 u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),(R Z6002 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3324,Z6750,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R Z6932 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z944 20),(R Z4553 u102 102),Z7782,(R u20 Z944 20)⟩,⟨Z1789,Z5497,Z1789,Z1789⟩,⟨(R u49 Z2527 49),Z6212,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3799,(R (R Z7190 u16 16) u80 80),Z194⟩,⟨Z1151,Z4730,Z1151,Z1151⟩,⟨(R u39 Z1980 39),(R (R Z5639 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6404,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z382,(R Z4075 u91 91),(R (R Z7409 u16 16) u80 80),Z382⟩,⟨(R Z1329 u28 28),Z4965,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2193,(R (R Z5779 u56 56) u120 120),Z2193,Z2193⟩,⟨Z3037,Z6596,Z3037,Z3037⟩⟩,⟨⟨Z560,(R (R Z4354 u56 56) u120 120),Z7502,Z560⟩,⟨(R u93 Z1527 93),(R Z5253 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z6032,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,(R (R Z6787 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R Z6975 u108 108),(R u65 Z65 65)⟩,⟨(R u20 Z1002 20),(R Z4600 u102 102),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1826,(R Z5533 u102 102),Z1826,Z1826⟩,⟨Z2574,(R Z6268 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z270,Z3861,Z7224,Z270⟩,⟨Z1179,(R Z4804 u102 102),Z1179,Z1179⟩,⟨(R u39 Z2034 39),(R Z5671 u91 91),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2839 u103 103),Z6442,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4108 u56 56) u120 120),(R (R Z7429 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1376,(R Z5001 u91 91),Z1376,Z1376⟩,⟨(R Z2237 u108 108),Z5846,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,(R Z6648 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u92 Z599 92),Z4418,(R Z7598 u108 108),(R u92 Z599 92)⟩,⟨(R u29 Z1568 29),Z5292,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),Z6078,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,Z6813,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R (R Z7068 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1096,(R (R Z4658 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1848,Z5571,Z1848,Z1848⟩,⟨(R u113 Z2613 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3886,Z7281,(R u39 Z310 39)⟩,⟨Z1203,(R (R (R Z4845 u56 56) u91 91) u120 120),Z1203,Z1203⟩,⟨(R u45 Z2089 45),(R Z5707 u91 91),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2970 u60 60),Z6484,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4226,(R (R Z7458 u16 16) u80 80),(R u14 Z472 14)⟩,⟨(R u29 Z1473 29),Z5036,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2267 u60 60),Z5960,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3258 u128 128),Z6694,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4463,Z7654,(R (R Z748 u13 13) u16 16)⟩,⟨(R u92 Z1637 92),(R (R Z5427 u56 56) u120 120),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2460 u16 16),Z6122,(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3534,Z6844,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z6894 u108 108),(R u65 Z19 65)⟩,⟨Z900,Z4528,(R Z7747 u128 128),Z900⟩,⟨Z1752,Z5463,Z1752,Z1752⟩,⟨(R u113 Z2513 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z3763,Z7112,Z172⟩,⟨Z1137,(R (R Z4694 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1934,(R Z5608 u102 102),Z1934,Z1934⟩,⟨Z2734,Z6354,Z2734,Z2734⟩⟩,⟨⟨Z356,Z4042,(R Z7370 u108 108),Z356⟩,⟨(R u29 Z1266 29),Z4926,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2159,(R (R Z5743 u56 56) u120 120),Z2159,Z2159⟩,⟨Z3016,(R Z6568 u128 128),Z3016,Z3016⟩⟩,⟨⟨Z522,Z4320,(R (R (R Z7482 u16 16) u80 80) u128 128),Z522⟩,⟨(R u93 Z1499 93),Z5230,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z6010,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z6758,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R (R Z6937 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z4563,(R Z7799 u108 108),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1813 u103 103),(R (R Z5504 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z6228,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R (R Z7197 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1155,Z4737,Z1155,Z1155⟩,⟨(R u39 Z1989 39),Z5646,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2801 39),Z6416,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z389,Z4082,(R (R Z7415 u16 16) u80 80),Z389⟩,⟨(R Z1333 u28 28),Z4972,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2199,(R Z5797 u102 102),Z2199,Z2199⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z6604 u108 108),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z564 u91 91),Z4364,(R Z7511 u128 128),(R Z564 u91 91)⟩,⟨(R u93 Z1533 93),Z5262,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6046,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3393,(R (R Z6791 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,Z7007,(R u65 Z69 65)⟩,⟨(R (R u20 Z1011 20) u28 28),(R (R (R Z4608 u56 56) u102 102) u120 120),(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1830,Z5540,Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6278,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3874,Z7235,(R (R Z295 u78 78) u102 102)⟩,⟨Z1184,(R Z4817 u102 102),Z1184,Z1184⟩,⟨Z2041,(R (R Z5679 u91 91) u102 102),Z2041,Z2041⟩,⟨(R u49 Z2908 49),Z6458,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4118,(R (R Z7444 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R Z1383 u28 28),Z5007,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2241,Z5856,Z2241,Z2241⟩,⟨Z3183,Z6656,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4431,(R Z7614 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z6086,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,Z6820,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z118 65)⟩,⟨Z1107,Z4667,Z1107,Z1107⟩,⟨Z1856,(R (R Z5577 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z321,Z3975,(R (R Z7298 u16 16) u80 80),Z321⟩,⟨Z1209,Z4858,Z1209,Z1209⟩,⟨(R u109 Z2115 109),Z5716,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),Z6536,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z483,Z4231,(R (R Z7463 u16 16) u80 80),Z483⟩,⟨(R u29 Z1479 29),Z5042,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2299 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R Z6710 u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4478 u91 91) u102 102),(R Z7667 u108 108),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6134,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3542,Z6851,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z6903,(R u65 Z23 65)⟩,⟨Z927,(R (R Z4537 u56 56) u120 120),(R (R Z7753 u108 108) u128 128),Z927⟩,⟨(R Z1760 u102 102),(R Z5475 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2517 113),Z6186,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z180,Z3769,Z7147,Z180⟩,⟨Z1142,Z4706,Z1142,Z1142⟩,⟨Z1943,(R Z5618 u102 102),Z1943,Z1943⟩,⟨Z2754,(R Z6374 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z366,Z4055,(R (R Z7399 u16 16) u80 80),Z366⟩,⟨(R u93 Z1287 93),Z4932,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u108 108),(R (R Z5749 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3020 u60 60),(R Z6576 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z539,(R Z4334 u102 102),(R (R Z7486 u16 16) u80 80),Z539⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5241,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2326 109),Z6018,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,Z6777,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R (R Z6941 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z988 u91 91),Z4582,(R Z7814 u128 128),(R Z988 u91 91)⟩,⟨Z1818,Z5516,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6242,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3843,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u14 Z255 14)⟩,⟨Z1164,Z4744,Z1164,Z1164⟩,⟨(R u39 Z1999 39),(R (R Z5654 u91 91) u102 102),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2807 39),Z6426,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z398,Z4095,(R (R Z7419 u16 16) u80 80),Z398⟩,⟨(R u92 Z1344 92),Z4981,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2209,(R Z5805 u102 102),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6614,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z574,Z4382,(R Z7556 u128 128),Z574⟩,⟨(R u29 Z1554 29),(R Z5268 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6056,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3417,(R Z6799 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R Z7015 u128 128),(R u1 Z89 1)⟩,⟨Z1065,(R Z4618 u102 102),Z1065,Z1065⟩,⟨Z1834,Z5550,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z6290 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3878,Z7251,(R (R Z299 u78 78) u102 102)⟩,⟨Z1195,Z4825,Z1195,Z1195⟩,⟨Z2074,(R Z5693 u91 91),Z2074,Z2074⟩,⟨Z2942,(R Z6468 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),Z4198,(R (R Z7448 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5014,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨Z2247,(R (R Z5864 u56 56) u120 120),Z2247,Z2247⟩,⟨(R Z3208 u128 128),Z6666,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4447,Z7623,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1606,Z5306,Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z6102,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3467,Z6826,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R (R Z7079 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1116,Z4676,Z1116,Z1116⟩,⟨(R Z1865 u108 108),(R Z5587 u91 91),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z332,Z3995,(R (R Z7304 u16 16) u80 80),Z332⟩,⟨(R u20 Z1218 20),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2136,(R (R (R Z5721 u56 56) u102 102) u120 120),Z2136,Z2136⟩,⟨(R u124 Z2984 124),(R Z6544 u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z500,(R (R Z4237 u56 56) u120 120),(R (R (R Z7467 u16 16) u80 80) u128 128),Z500⟩,⟨(R u93 Z1486 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z5980,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3280,Z6731,Z3280,Z3280⟩⟩,⟨⟨Z830,(R Z4490 u91 91),Z7676,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5441,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),Z6146,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3564,(R Z6862 u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z6920,(R u65 Z27 65)⟩,⟨(R Z932 u84 84),Z4546,Z7770,(R Z932 u84 84)⟩,⟨Z1765,Z5488,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z6202,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3793,Z7175,(R Z190 u84 84)⟩,⟨Z1146,(R (R Z4716 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1948,Z5632,Z1948,Z1948⟩,⟨Z2778,Z6390,Z2778,Z2778⟩⟩,⟨⟨(R Z377 u16 16),Z4066,(R (R Z7405 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1316,(R Z4954 u91 91),Z1316,Z1316⟩,⟨(R Z2188 u108 108),(R (R Z5770 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3028 124),Z6586,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z547,Z4345,(R Z7494 u108 108),Z547⟩,⟨(R u29 Z1507 29),(R Z5247 u91 91),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),(R Z6026 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3355,(R (R Z6783 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,Z6959,(R u1 Z45 1)⟩,⟨(R u20 Z995 20),(R Z4595 u102 102),(R Z7845 u128 128),(R u20 Z995 20)⟩,⟨Z1822,(R Z5525 u91 91),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6254,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3852,(R Z7214 u128 128),(R u14 Z262 14)⟩,⟨Z1172,(R Z4775 u102 102),Z1172,Z1172⟩,⟨(R u39 Z2003 39),(R (R (R Z5659 u56 56) u91 91) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2835 u120 120),Z6434,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4100,(R (R Z7425 u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R u92 Z1348 92),(R (R Z4993 u91 91) u102 102),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2214,(R (R (R Z5813 u56 56) u102 102) u120 120),Z2214,Z2214⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6638 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4405 u56 56) u120 120),Z7572,(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1564 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z6068,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3434,(R Z6805 u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,Z7056,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4651,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R Z5557 u102 102),Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R (R Z6302 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z306,Z3882,(R Z7265 u108 108),Z306⟩,⟨Z1199,Z4831,Z1199,Z1199⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z5698 u56 56) u91 91) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2964,Z6476,Z2964,Z2964⟩⟩,⟨⟨(R u14 Z465 14),(R Z4208 u91 91),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u14 Z465 14)⟩,⟨(R u29 Z1468 29),(R Z5022 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,Z5919,Z2255,Z2255⟩,⟨Z3232,Z6674,Z3232,Z3232⟩⟩,⟨⟨Z741,(R (R Z4454 u56 56) u120 120),Z7646,Z741⟩,⟨(R (R Z1629 u16 16) u28 28),Z5418,(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨Z2456,(R (R Z6112 u16 16) u80 80),Z2456,Z2456⟩,⟨Z3525,Z6840,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z7083,Z141⟩,⟨Z1120,Z4686,Z1120,Z1120⟩,⟨(R Z1869 u108 108),(R (R (R Z5594 u56 56) u91 91) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2681,(R (R Z6334 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z347,Z4011,Z7320,Z347⟩,⟨Z1235,(R (R Z4890 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨(R u124 Z2988 124),Z6552,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4246,(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z507 u78 78)⟩,⟨(R u93 Z1490 93),Z5209,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z5992,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,Z6735,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4499 u56 56) u91 91) u120 120),Z7733,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5448 u91 91),Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z6156,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3570,Z6869,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z6885,(R u1 Z12 1)⟩,⟨Z883,(R Z4511 u91 91),Z7739,Z883⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R Z6166 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3759,Z7104,(R u20 Z160 20)⟩,⟨Z1132,Z4691,Z1132,Z1132⟩,⟨Z1925,Z5603,Z1925,Z1925⟩,⟨(R u113 Z2719 113),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4034 u56 56) u120 120),Z7337,(R Z352 u103 103)⟩,⟨(R (R Z1253 u84 84) u120 120),Z4922,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2156,(R (R Z5739 u56 56) u120 120),Z2156,Z2156⟩,⟨Z2999,Z6562,Z2999,Z2999⟩⟩,⟨⟨Z512,Z4314,(R (R (R Z7478 u16 16) u80 80) u128 128),Z512⟩,⟨(R u93 Z1495 93),Z5224,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z6004 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z6751,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R (R Z6933 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u20 Z945 20),(R Z4555 u102 102),Z7785,(R u20 Z945 20)⟩,⟨Z1799,Z5498,Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z6222,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R (R Z7192 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1152,Z4731,Z1152,Z1152⟩,⟨(R u39 Z1983 39),Z5642,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2785 u102 102),Z6410,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z383,(R Z4076 u91 91),(R (R (R Z7410 u16 16) u80 80) u128 128),Z383⟩,⟨(R Z1330 u28 28),(R Z4967 u91 91),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2194,(R (R Z5784 u56 56) u120 120),Z2194,Z2194⟩,⟨Z3042,(R Z6598 u128 128),Z3042,Z3042⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4355 u56 56) u120 120),(R Z7505 u108 108),(R Z561 u91 91)⟩,⟨(R u93 Z1528 93),(R (R (R Z5254 u56 56) u91 91) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6034,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3378,(R (R Z6788 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z6976,(R u65 Z66 65)⟩,⟨(R u20 Z1005 20),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1827,Z5535,Z1827,Z1827⟩,⟨Z2575,Z6270,Z2575,Z2575⟩⟩,⟨⟨Z276,Z3866,Z7225,Z276⟩,⟨Z1180,(R (R Z4809 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u39 Z2035 39),(R (R Z5673 u91 91) u102 102),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2895 49),(R Z6446 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4114,(R (R Z7430 u16 16) u80 80),(R u1 Z415 1)⟩,⟨Z1380,(R Z5003 u102 102),Z1380,Z1380⟩,⟨(R Z2238 u108 108),(R (R Z5848 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3169,(R (R Z6651 u108 108) u128 128),Z3169,Z3169⟩⟩,⟨⟨(R u92 Z605 92),(R Z4422 u91 91),Z7607,(R u92 Z605 92)⟩,⟨(R u29 Z1569 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6080,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3456,Z6815,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R (R Z7069 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1099,(R (R Z4659 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1850,(R (R Z5573 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3888,(R (R Z7293 u16 16) u80 80),(R u39 Z315 39)⟩,⟨Z1204,(R Z4848 u91 91),Z1204,Z1204⟩,⟨(R u45 Z2090 45),(R Z5708 u102 102),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2972 u60 60),Z6486,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z475,Z4227,(R (R Z7459 u16 16) u80 80),Z475⟩,⟨(R u29 Z1474 29),(R (R Z5038 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2268 u60 60),Z5962,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3259 u128 128),Z6704,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z750 u13 13),Z4466,Z7658,(R Z750 u13 13)⟩,⟨(R u92 Z1643 92),Z5429,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2461 u16 16),Z6124,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3536,Z6848,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z6900 u128 128),(R u65 Z20 65)⟩,⟨Z901,Z4530,(R Z7748 u108 108),Z901⟩,⟨Z1753,(R Z5464 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2514 113),Z6178,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z174,Z3764,Z7133,Z174⟩,⟨Z1138,(R (R Z4695 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1936,Z5610,Z1936,Z1936⟩,⟨Z2742,Z6362,Z2742,Z2742⟩⟩,⟨⟨Z359,Z4043,(R Z7379 u108 108),Z359⟩,⟨(R u29 Z1267 29),Z4927,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2161,Z5745,Z2161,Z2161⟩,⟨Z3017,Z6570,Z3017,Z3017⟩⟩,⟨⟨Z524,(R Z4322 u91 91),(R (R Z7483 u16 16) u80 80),Z524⟩,⟨Z1500,(R (R Z5231 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6012,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,(R (R Z6764 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R (R Z6938 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z4567,(R Z7801 u108 108),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1814 u103 103),(R (R Z5505 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R (R Z7198 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1158,Z4738,Z1158,Z1158⟩,⟨(R u39 Z1993 39),(R (R Z5648 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2802,Z6418,Z2802,Z2802⟩⟩,⟨⟨Z391,Z4083,(R (R (R Z7416 u16 16) u80 80) u108 108),Z391⟩,⟨(R u92 Z1335 92),(R (R Z4975 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2203,(R (R (R Z5798 u56 56) u102 102) u120 120),Z2203,Z2203⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6606,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z565,Z4366,Z7527,Z565⟩,⟨(R u93 Z1535 93),Z5263,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6050,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3395,(R (R (R Z6792 u16 16) u80 80) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,Z7011,(R u65 Z70 65)⟩,⟨Z1042,(R Z4614 u102 102),Z1042,Z1042⟩,⟨Z1831,Z5541,Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6280,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3875,(R Z7237 u128 128),(R Z296 u102 102)⟩,⟨Z1190,Z4819,Z1190,Z1190⟩,⟨Z2045,(R Z5687 u91 91),Z2045,Z2045⟩,⟨(R u113 Z2921 113),Z6460,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4119,(R (R Z7445 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R Z1384 u28 28),(R (R Z5008 u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2243,(R (R Z5858 u56 56) u120 120),Z2243,Z2243⟩,⟨(R Z3205 u128 128),Z6658,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4434 u102 102),(R (R Z7617 u108 108) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),Z5302,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),Z6090,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3463,Z6821,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R (R Z7076 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1108,Z4668,Z1108,Z1108⟩,⟨Z1857,(R (R Z5582 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2626,(R (R Z6318 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z328,Z3982,(R (R (R Z7300 u16 16) u80 80) u108 108),Z328⟩,⟨(R u20 Z1212 20),(R Z4859 u102 102),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2116 109),(R Z5718 u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z6538,Z2978,Z2978⟩⟩,⟨⟨Z488,Z4232,(R (R Z7464 u16 16) u80 80),Z488⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5043 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2302 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3267,(R Z6712 u128 128),Z3267,Z3267⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4479 u91 91) u102 102),(R Z7671 u108 108),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5437,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6136,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3551,Z6854,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z6905,(R u65 Z24 65)⟩,⟨Z928,(R (R Z4538 u56 56) u120 120),Z7754,Z928⟩,⟨(R Z1761 u102 102),(R Z5476 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2518 113),Z6194,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z3771,(R Z7156 u108 108),Z182⟩,⟨Z1143,(R (R Z4713 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1945,(R Z5619 u102 102),Z1945,Z1945⟩,⟨(R Z2755 u56 56),Z6378,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z369,Z4056,(R (R Z7402 u16 16) u80 80),Z369⟩,⟨(R Z1304 u91 91),(R (R Z4933 u56 56) u120 120),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2185 u108 108),Z5752,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3023 u60 60),Z6578,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z542,(R Z4336 u102 102),(R (R (R Z7487 u16 16) u80 80) u128 128),Z542⟩,⟨(R u29 Z1504 29),Z5242,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z6020,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,(R (R Z6779 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R (R Z6942 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u20 Z990 20),Z4586,(R Z7818 u108 108),(R u20 Z990 20)⟩,⟨Z1819,(R (R Z5517 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6244,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3847,Z7202,(R u14 Z256 14)⟩,⟨Z1167,Z4745,Z1167,Z1167⟩,⟨(R u39 Z2000 39),(R Z5656 u91 91),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2828,Z6428,Z2828,Z2828⟩⟩,⟨⟨(R Z400 u80 80),Z4096,(R (R Z7421 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1345 92),(R Z4982 u102 102),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2210,(R Z5806 u102 102),Z2210,Z2210⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6630 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z580,(R Z4386 u102 102),Z7557,Z580⟩,⟨(R u29 Z1555 29),Z5270,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6062,Z2382,Z2382⟩,⟨Z3420,Z6800,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3697,(R Z7020 u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z4619 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,(R Z5552 u102 102),Z1835,Z1835⟩,⟨(R u49 Z2590 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3879,Z7253,Z300⟩,⟨Z1196,(R Z4826 u91 91),Z1196,Z1196⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z5694 u56 56) u91 91) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2946,Z6470,Z2946,Z2946⟩⟩,⟨⟨Z455,Z4202,(R (R Z7449 u16 16) u80 80),Z455⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5015,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2249,(R (R Z5865 u56 56) u120 120),Z2249,Z2249⟩,⟨Z3209,Z6668,Z3209,Z3209⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4448,(R Z7629 u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1621,(R (R Z5308 u56 56) u120 120),Z1621,Z1621⟩,⟨(R u109 Z2424 109),Z6106,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3496,Z6827,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R Z7080 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1117,(R (R Z4678 u56 56) u120 120),Z1117,Z1117⟩,⟨(R Z1866 u108 108),(R (R Z5589 u91 91) u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2662 124),(R (R Z6326 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z334,Z3998,(R (R Z7305 u16 16) u80 80),Z334⟩,⟨(R Z1225 u56 56),(R Z4875 u102 102),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2138,(R Z5723 u102 102),Z2138,Z2138⟩,⟨(R u124 Z2985 124),Z6546,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z501,(R (R Z4238 u56 56) u120 120),(R (R (R Z7468 u16 16) u80 80) u108 108),Z501⟩,⟨(R u93 Z1487 93),(R (R Z5052 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2307 45),Z5982,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3285 u56 56) u60 60),Z6732,(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4492 u91 91),(R Z7677 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5442,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),Z6148,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3566,(R Z6863 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z6923,(R u65 Z28 65)⟩,⟨(R Z933 u84 84),Z4547,(R Z7776 u108 108),(R Z933 u84 84)⟩,⟨(R u39 Z1770 39),(R (R Z5490 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2524 49),(R Z6206 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3794,Z7176,(R Z191 u84 84)⟩,⟨Z1147,(R (R Z4718 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1949,(R (R Z5634 u56 56) u120 120),Z1949,Z1949⟩,⟨(R (R Z2781 u102 102) u120 120),Z6394,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4070,(R (R Z7406 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1317,(R Z4957 u102 102),Z1317,Z1317⟩,⟨Z2189,Z5772,Z2189,Z2189⟩,⟨(R u124 Z3030 124),Z6588,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z551,Z4346,Z7496,Z551⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5248 u91 91),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2332 45),(R Z6027 u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,(R (R Z6784 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z6963,(R u65 Z62 65)⟩,⟨(R u20 Z996 20),(R Z4596 u102 102),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1823,(R Z5526 u91 91),Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6256,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3854,Z7217,Z263⟩,⟨Z1173,(R (R Z4780 u56 56) u120 120),Z1173,Z1173⟩,⟨Z2030,(R Z5662 u91 91),Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),Z6436,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4105 u56 56) u120 120),(R (R Z7426 u16 16) u80 80),(R Z404 u80 80)⟩,⟨(R u92 Z1349 92),(R Z4995 u91 91),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2215,(R (R Z5839 u56 56) u120 120),Z2215,Z2215⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6640 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4406 u56 56) u120 120),Z7575,(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1565 29),(R Z5278 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z6070,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,Z6806,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7059,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4652,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,Z5566,Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R (R Z6303 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3883,(R Z7272 u108 108),(R u39 Z307 39)⟩,⟨Z1200,(R (R Z4834 u56 56) u120 120),Z1200,Z1200⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5701 u91 91),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2965,Z6478,Z2965,Z2965⟩⟩,⟨⟨(R u14 Z466 14),Z4210,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u14 Z466 14)⟩,⟨(R u29 Z1469 29),(R (R (R Z5025 u56 56) u102 102) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2257,Z5954,Z2257,Z2257⟩,⟨Z3234,Z6676,Z3234,Z3234⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4455 u56 56) u120 120),Z7648,(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1630 u16 16),(R Z5419 u91 91),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2457 u16 16),Z6114,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3527,(R Z6841 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3739,Z7091,(R u20 Z147 20)⟩,⟨Z1121,Z4687,Z1121,Z1121⟩,⟨(R Z1870 u108 108),(R Z5597 u91 91),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4015 u102 102),Z7327,(R Z348 u103 103)⟩,⟨Z1241,(R (R Z4894 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2146,(R (R Z5734 u56 56) u120 120),Z2146,Z2146⟩,⟨Z2989,Z6554,Z2989,Z2989⟩⟩,⟨⟨(R Z508 u78 78),Z4247,(R (R (R (R Z7473 u16 16) u80 80) u108 108) u128 128),(R Z508 u78 78)⟩,⟨(R u93 Z1491 93),Z5211,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z5994,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,Z6736,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4500 u56 56) u91 91) u120 120),(R Z7734 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,(R (R (R Z5450 u56 56) u91 91) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z6158,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,(R Z6873 u128 128),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38709 ok38709)
