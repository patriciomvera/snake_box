import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s16723 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 891797947497889800) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 7969930297422576746566) (lf 95119232770189) (lf 95119232770189)) (lf 15101272217) (lf 3391835)) (node (node (lf 13624270987) (lf 14496235547) (lf 13624270987) (lf 13624270987)) (lf 106115288719513) (lf 7315726437) (lf 954862087988478004)) (node (node (lf 7822230220957885309060) (lf 1130538759688732742) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 97926681115943859833552900) (lf 17114718439) (lf 12886179868)) (node (node (lf 10478164998020038606860) (lf 135249863294996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 6510223437) (lf 16443580601) (lf 17047076990))) (node (node (node (lf 1597587) (lf 882790748511567884) (lf 1597587) (lf 1597587)) (lf 1071961176664227982) (lf 1728667) (lf 3309929)) (node (node (lf 10671480971) (lf 891802896575283236) (lf 10671480971) (lf 10671480971)) (lf 1564843) (lf 15369543845) (lf 14228676692)) (node (node (lf 118208171532435) (lf 78074452492296) (lf 118208171532435) (lf 118208171532435)) (lf 57729259987013) (lf 7986913395) (lf 12886196254)) (node (node (lf 303139) (lf 114361557975096) (lf 303139) (lf 303139)) (lf 64327135043605) (lf 2089153) (lf 116560447045686))) (node (node (node (lf 13221666949) (lf 1130511268542185492) (lf 13221666949) (lf 13221666949)) (lf 101716973625493) (lf 6376054815) (lf 3277175)) (node (node (lf 663561) (lf 1130533259983028262) (lf 663561) (lf 663561)) (lf 12685058205) (lf 16040911047) (lf 6715425574329711493144)) (node (node (lf 48929945346057) (lf 7969741112153366380552) (lf 48929945346057) (lf 48929945346057)) (lf 57729796874249) (lf 2023543) (lf 105565331488822)) (node (node (lf 100617059360903) (lf 135253889826896) (lf 100617059360903) (lf 100617059360903)) (lf 65426780905495) (lf 3391773) (lf 15033958496))) (node (node (node (lf 13355901063) (lf 1130522263792844822) (lf 13355901063) (lf 13355901063)) (lf 100617327796375) (lf 123710025179345) (lf 105563720015902)) (node (node (lf 117110136283283) (lf 972885282054144068) (lf 117110136283283) (lf 117110136283283)) (lf 9371810785588483047582) (lf 1639370194860933196) (lf 116558433779736)) (node (node (lf 119307280490633) (lf 8707908112678497615880) (lf 119307280490633) (lf 119307280490633)) (lf 16040845521) (lf 140204310421687) (lf 139654084264062)) (node (node (lf 7046750217) (lf 7969885242734605287460) (lf 7046750217) (lf 7046750217)) (lf 9076798002144061472918) (lf 3162439) (lf 16107880534)))) (node (node (node (node (lf 1138821) (lf 1130522262853320712) (lf 1138821) (lf 1138821)) (lf 1062952877763674276) (lf 104576584825608356753915930) (lf 3318163)) (node (node (lf 95118293049483) (lf 16846225512) (lf 95118293049483) (lf 95118293049483)) (lf 12953526453) (lf 7315693637) (lf 12214362166)) (node (node (lf 47832447000599) (lf 1130533262801600592) (lf 47832447000599) (lf 47832447000599)) (lf 1026937276495052932) (lf 9372026984762366017710) (lf 131951864938524)) (node (node (lf 990895282651873428) (lf 135249997512726) (lf 990895282651873428) (lf 990895282651873428)) (lf 5839167571) (lf 1777849) (lf 954868686199095348))) (node (node (node (lf 4630618117) (lf 1130531059214909452) (lf 4630618117) (lf 4630618117)) (lf 16308936883) (lf 1810525) (lf 3342701)) (node (node (lf 11745222791) (lf 1130537657895387172) (lf 11745222791) (lf 11745222791)) (lf 1466523) (lf 7986815079) (lf 1966275)) (node (node (lf 118209782210711) (lf 101164197019656) (lf 118209782210711) (lf 118209782210711)) (lf 44535120453641) (lf 9224480056519836713138) (lf 117658348077086)) (node (node (lf 1400995) (lf 108864805060676) (lf 1400995) (lf 1400995)) (lf 119311307415701) (lf 139654084690112) (lf 139650191573046))) (node (node (node (lf 4764852231) (lf 1130517865612050452) (lf 4764852231) (lf 4764852231)) (lf 6936804533563976614036) (lf 17114587351) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 1130511270958104632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228309023) (lf 15503777959) (lf 7896026202248525037592)) (node (node (lf 48932092846101) (lf 7969822176946659196936) (lf 48932092846101) (lf 48932092846101)) (lf 12175328511995280900106) (lf 69826975031351) (lf 116561118855252)) (node (node (lf 1035923583015338118) (lf 134154915053656) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 119311441748167) (lf 3408159) (lf 16106750024))) (node (node (node (lf 4899151881) (lf 16845668388) (lf 4899151881) (lf 4899151881)) (lf 9076653869361651925142) (lf 942183) (lf 11678351523)) (node (node (lf 99516071190661) (lf 1130533261996294212) (lf 99516071190661) (lf 99516071190661)) (lf 614467) (lf 1080994218402152620) (lf 864778000342958108)) (node (node (lf 972878684850667668) (lf 78074720927756) (lf 972878684850667668) (lf 972878684850667668)) (lf 16040681615) (lf 2023669) (lf 131953610571830)) (node (node (lf 3825508361) (lf 7969876236634862157862) (lf 3825508361) (lf 3825508361)) (lf 48934106603593) (lf 3457353) (lf 1130481580922486792)))) (node (node (node (node (lf 1138823) (lf 1130534357481406472) (lf 1138823) (lf 1138823)) (lf 1062952877763625100) (lf 2056413) (lf 3473761)) (node (node (lf 94567463469188) (lf 16846274670) (lf 94567463469188) (lf 94567463469188)) (lf 516157) (lf 16443580645) (lf 1597632)) (node (node (lf 87421443301523) (lf 1044953871208480856) (lf 87421443301523) (lf 87421443301523)) (lf 98531217821732469624815622) (lf 16175194345) (lf 105564660285470)) (node (node (lf 10551960965571011592206) (lf 127554355527716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16309215443) (lf 2089211) (lf 954862082686779444))) (node (node (node (lf 9463472261) (lf 1130531059349127182) (lf 9463472261) (lf 9463472261)) (lf 1482805) (lf 6241820701) (lf 3309935)) (node (node (lf 122893) (lf 1130511269750145062) (lf 122893) (lf 122893)) (lf 2056347) (lf 7449927751) (lf 702645109585575960)) (node (node (lf 7896026205551489900690) (lf 127552476479496) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 48933703852101) (lf 13724904574675183108148) (lf 11678351436)) (node (node (lf 125906229502117) (lf 114362497499206) (lf 125906229502117) (lf 125906229502117)) (lf 9002984002601856041108) (lf 3318163) (lf 116561118134348))) (node (node (node (lf 9597689991) (lf 1130537656821645332) (lf 9597689991) (lf 9597689991)) (lf 9002857884217955877012) (lf 17114587295) (lf 3383707)) (node (node (lf 46732801155093) (lf 1130522266074546232) (lf 46732801155093) (lf 46732801155093)) (lf 12953575599) (lf 16175145189) (lf 954868684320047128)) (node (node (lf 10330573028832560971784) (lf 7969876220142187741192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 44535388872717) (lf 13798732086115580952630) (lf 11543347272)) (node (node (lf 3825524773) (lf 135255903092846) (lf 3825524773) (lf 3825524773)) (lf 119311441649815) (lf 3326247) (lf 14227767368))) (node (node (node (lf 9195012228) (lf 16845832248) (lf 9195012228) (lf 9195012228)) (lf 1515577) (lf 1876131) (lf 11544059980)) (node (node (lf 117108525670533) (lf 1130517868967493702) (lf 117108525670533) (lf 117108525670533)) (lf 1663171) (lf 16175194347) (lf 11544002588)) (node (node (lf 237595) (lf 118756651761676) (lf 237595) (lf 237595)) (lf 999913480043151502) (lf 2023641) (lf 1573038)) (node (node (lf 860217) (lf 8560181064089500958776) (lf 860217) (lf 860217)) (lf 53332287332377) (lf 3424597) (lf 738675560167014408)))) (node (node (node (node (lf 1204363) (lf 738675560435449868) (lf 1204363) (lf 1204363)) (lf 855780147877691534) (lf 2056415) (lf 3195235)) (node (node (lf 2080497675) (lf 747687708499165220) (lf 2080497675) (lf 2080497675)) (lf 1548459) (lf 15906676933) (lf 16107724876)) (node (node (lf 118208171548823) (lf 1130533264412213352) (lf 118208171548823) (lf 118208171548823)) (lf 15503777927) (lf 132507057856721) (lf 100066161770526)) (node (node (lf 999886538786652302) (lf 118758396592166) (lf 999886538786652302) (lf 999886538786652302)) (lf 1744981) (lf 14093884496544902398014) (lf 131954281726006))) (node (node (node (lf 10000375941) (lf 1130493676355878932) (lf 10000375941) (lf 10000375941)) (lf 64324987297813) (lf 6510338135) (lf 3277173)) (node (node (lf 663567) (lf 1130522264866586662) (lf 663567) (lf 663567)) (lf 12953559221) (lf 16040927463) (lf 11543969816)) (node (node (lf 1253401) (lf 7969732104954111623176) (lf 1253401) (lf 1253401)) (lf 48933166948361) (lf 16443547861) (lf 98967589847092)) (node (node (lf 1026919682631049378) (lf 118761215164496) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 65426915254343) (lf 3326223) (lf 131955623985236))) (node (node (node (lf 10134610055) (lf 1130494776001740822) (lf 10134610055) (lf 10134610055)) (lf 65424767508503) (lf 1585320401457348696) (lf 711654507528044572)) (node (node (lf 99516071190675) (lf 891820488761327684) (lf 99516071190675) (lf 99516071190675)) (lf 17114325175) (lf 16040960235) (lf 954846689523990552)) (node (node (lf 101715094462601) (lf 8560181037701221892104) (lf 101715094462601) (lf 101715094462601)) (lf 14027415751) (lf 17114783927) (lf 16107536460)) (node (node (lf 319497) (lf 8560036937906308562980) (lf 319497) (lf 319497)) (lf 9076798002144061571270) (lf 3178821) (lf 1966156))) (node (node (node (lf 5033287691) (lf 13288824902) (lf 5033287691) (lf 5033287691)) (lf 1405154423445291032) (lf 1892515) (lf 1597612)) (node (node (lf 7822122132367603810436) (lf 1130531063107223622) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 55531042086981) (lf 16175194287) (lf 810733699665920028)) (node (node (lf 1269907) (lf 118756785979406) (lf 1269907) (lf 1269907)) (lf 1071978770662473870) (lf 2007273) (lf 16107552844)) (node (node (lf 11611234443) (lf 8560181070686570725444) (lf 11611234443) (lf 11611234443)) (lf 14564384981) (lf 3490135) (lf 828747552714588168))))) (node (node (node (node (node (lf 286731) (lf 1130512367248523272) (lf 286731) (lf 286731)) (node (lf 130303739125925) (lf 8560226107782356140102) (lf 130303739125925) (lf 130303739125925)) (lf 1008925627905638552) (lf 3440987)) (node (node (lf 7453250302387237781643) (lf 14496784472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12953526455) (lf 7852597349) (lf 12080144436)) (node (node (lf 1237015) (lf 1130522267685158992) (lf 1237015) (lf 1237015)) (lf 125358554259650) (lf 140203773452463) (lf 1144019868938387484)) (node (node (lf 103914386137229) (lf 108861718052886) (lf 103914386137229) (lf 103914386137229)) (lf 6510223433) (lf 16443449529) (lf 864791196093300788))) (node (node (node (lf 7158066364012550996100) (lf 936833944040112140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8781505959233624260750) (lf 2056395) (lf 3178861)) (node (node (lf 11745222795) (lf 1130512369127571492) (lf 11745222795) (lf 11745222795)) (lf 1564827) (lf 9003074085041038983332) (lf 14362001475)) (node (node (lf 118209782145171) (lf 8559928836122088685576) (lf 118209782145171) (lf 118209782145171)) (lf 40136939708425) (lf 16577896691) (lf 1144019869072605214)) (node (node (lf 319523) (lf 118759604551736) (lf 319523) (lf 319523)) (lf 102762974726248130400632900) (lf 1974497) (lf 1080981570527608886))) (node (node (node (lf 13221798021) (lf 891797948303196180) (lf 13221798021) (lf 13221798021)) (lf 134702591025317) (lf 8523603999) (lf 3309943)) (node (node (lf 1543675923) (lf 1130534359494672422) (lf 1543675923) (lf 1543675923)) (lf 12684992669) (lf 16040911015) (lf 864790094702608408)) (node (node (lf 48932092846103) (lf 8560036922513145774088) (lf 48932092846103) (lf 48932092846103)) (lf 57730333745161) (lf 69826975260759) (lf 12215222326)) (node (node (lf 127005875364007) (lf 127557845188696) (lf 127005875364007) (lf 127005875364007)) (lf 103366625961301253300994070) (lf 3440925) (lf 1966272))) (node (node (node (lf 13356032135) (lf 1130537656955863062) (lf 13356032135) (lf 13356032135)) (lf 135801968320663) (lf 123709890961617) (lf 954849988058832926)) (node (node (lf 86321931657349) (lf 1130522266879852612) (lf 86321931657349) (lf 86321931657349)) (lf 106115624304824) (lf 132507057873069) (lf 117657945423896)) (node (node (lf 119309428007049) (lf 8781695088973470040072) (lf 119309428007049) (lf 119309428007049)) (lf 14966988943) (lf 140204310323383) (lf 17047060606)) (node (node (lf 466981) (lf 8560262117887677497380) (lf 466981) (lf 466981)) (lf 9076798001593970114710) (lf 3211591) (lf 16107962464)))) (node (node (node (node (lf 1204357) (lf 1044920334828765192) (lf 1204357) (lf 1204357)) (lf 1062944631225090188) (lf 1827037) (lf 3375457)) (node (node (lf 95118293049477) (lf 15838961772) (lf 95118293049477) (lf 95118293049477)) (lf 12416622745) (lf 7852564549) (lf 12885491779)) (node (node (lf 30238650327059) (lf 1130534362313244752) (lf 30238650327059) (lf 30238650327059)) (lf 1630279) (lf 132507192107241) (lf 10469605404)) (node (node (lf 990895282651873420) (lf 91270471270436) (lf 990895282651873420) (lf 990895282651873420)) (lf 14430150867) (lf 15638143161) (lf 963875885453852724))) (node (node (node (lf 2483200005) (lf 1098963530625744908) (lf 2483200005) (lf 2483200005)) (lf 12282388627) (lf 6510321749) (lf 3162479)) (node (node (lf 11745353871) (lf 828753601303609382) (lf 11745353871) (lf 11745353871)) (lf 2056371) (lf 7047274567) (lf 17046683715)) (node (node (lf 118209782145159) (lf 107761266884616) (lf 118209782145159) (lf 118209782145159)) (lf 57730333745223) (lf 1675403390463279188) (lf 16107421726)) (node (node (lf 1466531) (lf 114362363281476) (lf 1466531) (lf 1466531)) (lf 9003002018649834406084) (lf 3187075) (lf 12885524552))) (node (node (node (lf 2617434119) (lf 972862741596012564) (lf 2617434119) (lf 2617434119)) (lf 9002857885867424759972) (lf 14967038111) (lf 3219847)) (node (node (lf 1220629) (lf 1130512370469748792) (lf 1220629) (lf 1220629)) (lf 8523341879) (lf 9076870068535266164902) (lf 100065759117336)) (node (node (lf 10330573011789929414664) (lf 8560117987306438590472) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1925323) (lf 13798732086116386390102) (lf 117660630483030)) (node (node (lf 1035927981061849222) (lf 135254426697816) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 119311441748119) (lf 3490079) (lf 622664))) (node (node (node (lf 4899151881) (lf 11141341222) (lf 4899151881) (lf 4899151881)) (lf 9076626847213796245654) (lf 106994141370981130044981282) (lf 13087654060)) (node (node (lf 117108257235077) (lf 1130537660042870852) (lf 117108257235077) (lf 117108257235077)) (lf 680003) (lf 130307833233580) (lf 86871887822876)) (node (node (lf 7969822186296669536392) (lf 90169349013516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 14966907023) (lf 16577896681) (lf 12215238710)) (node (node (lf 7046897701) (lf 7969885243834116915238) (lf 7046897701) (lf 7046897701)) (lf 53332287348809) (lf 3293515) (lf 1130484879457419272)))) (node (node (node (node (lf 1204359) (lf 1130537656016338952) (lf 1204359) (lf 1204359)) (lf 96218744414351) (lf 1810587) (lf 3514795)) (node (node (lf 94568470126730) (lf 16846323828) (lf 94568470126730) (lf 94568470126730)) (lf 1007679) (lf 15638241477) (lf 13086851144)) (node (node (lf 118207768879251) (lf 1130531064315183192) (lf 118207768879251) (lf 118207768879251)) (lf 12027736550504384708614) (lf 132507192074449) (lf 11544018974)) (node (node (lf 10551960982613777399830) (lf 135250937036836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14430134419) (lf 2056435) (lf 12080218164))) (node (node (node (lf 10000343173) (lf 1130485979774369812) (lf 10000343173) (lf 10000343173)) (lf 31339638464533) (lf 6241755165) (lf 3342703)) (node (node (lf 5435940877) (lf 1130512369261789222) (lf 5435940877) (lf 5435940877)) (lf 9224227824150015983770) (lf 7986798663) (lf 85772107743256)) (node (node (lf 7896026202252887867526) (lf 135249057988616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 57729796874309) (lf 1675403389523623988) (lf 1425580)) (node (node (lf 125905692565637) (lf 118760544075846) (lf 125905692565637) (lf 125905692565637)) (lf 9003002017000365523092) (lf 3350935) (lf 16107700300))) (node (node (node (lf 10134560903) (lf 1107970730417373204) (lf 10134560903) (lf 10134560903)) (lf 9002857885867424645268) (lf 1843297) (lf 3408255)) (node (node (lf 46732801187861) (lf 1130531062167699512) (lf 46732801187861) (lf 46732801187861)) (lf 12953575583) (lf 131957033582820) (lf 963875883574804504)) (node (node (lf 84122774184073) (lf 8560172030501967134728) (lf 84122774184073) (lf 84122774184073)) (lf 59928820162573) (lf 16577880279) (lf 1409096)) (node (node (lf 2617548809) (lf 135256305746036) (lf 2617548809) (lf 2617548809)) (lf 135804116164807) (lf 3326265) (lf 1966152))) (node (node (node (lf 83572078723204) (lf 13153894427) (lf 83572078723204) (lf 83572078723204)) (lf 31339772813337) (lf 1925351) (lf 13087637580)) (node (node (lf 117110136348821) (lf 972886381565771846) (lf 117110136348821) (lf 117110136348821)) (lf 1728707) (lf 132507192090799) (lf 105564794486812)) (node (node (lf 253979) (lf 135249326424076) (lf 253979) (lf 253979)) (lf 1071971074081079438) (lf 2023609) (lf 139650863054974)) (node (node (lf 860169) (lf 8560262128882793775160) (lf 860169) (lf 860169)) (lf 48933972287513) (lf 3359063) (lf 1130493675550572552)))) (node (node (node (node (lf 1335435) (lf 747682759690207244) (lf 1335435) (lf 1335435)) (lf 1071961176664260774) (lf 1826971) (lf 3309923)) (node (node (lf 2080497671) (lf 828752501791981604) (lf 2080497671) (lf 2080497671)) (lf 1548443) (lf 15906676901) (lf 622659)) (node (node (lf 118207768879239) (lf 1130537662458789992) (lf 118207768879239) (lf 118207768879239)) (lf 1035945575395639430) (lf 16175177937) (lf 105563720056862)) (node (node (lf 999903581552459926) (lf 127554489745446) (lf 999903581552459926) (lf 999903581552459926)) (lf 64327403610181) (lf 14093884496544365527102) (lf 12886392886))) (node (node (node (lf 11074117765) (lf 747682760227078164) (lf 11074117765) (lf 11074117765)) (lf 101716973740197) (lf 8523620447) (lf 3309941)) (node (node (lf 106505) (lf 1044926383417786406) (lf 106505) (lf 106505)) (lf 12953559213) (lf 16577798375) (lf 105564794454040)) (node (node (lf 13745439023113) (lf 8560027915313891016712) (lf 13745439023113) (lf 13745439023113)) (lf 57729259970569) (lf 16443547829) (lf 954862088592457780)) (node (node (lf 1026915284114751620) (lf 127557308317776) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 48934106488855) (lf 3195157) (lf 14228652116))) (node (node (node (lf 11208351879) (lf 1130504671606538262) (lf 11208351879) (lf 11208351879)) (lf 65424633159703) (lf 1585320401457348688) (lf 94568940011548)) (node (node (lf 117108257235091) (lf 1130512371275055172) (lf 117108257235091) (lf 117108257235091)) (lf 12819226783) (lf 9224444023324234301610) (lf 10201137176)) (node (node (lf 119307280507017) (lf 7969930263337716285448) (lf 119307280507017) (lf 119307280507017)) (lf 14027415695) (lf 16577781975) (lf 131955623821396)) (node (node (lf 860199) (lf 8560118002699601379364) (lf 860199) (lf 860199)) (lf 8191327264458147414166) (lf 3195205) (lf 17046683724))) (node (node (node (lf 9597722763) (lf 16845946950) (lf 9597722763) (lf 9597722763)) (lf 106115288719541) (lf 1925315) (lf 13087801518)) (node (node (lf 7822230220957885309074) (lf 1130533262130511942) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 46734412128261) (lf 17114718443) (lf 864791194482688028)) (node (node (lf 1269899) (lf 135249460641806) (lf 1269899) (lf 1269899)) (lf 1712209) (lf 2007257) (lf 1425484)) (node (node (lf 15772000427) (lf 7969930296323065118788) (lf 15772000427) (lf 15772000427)) (lf 119311441764505) (lf 3539287) (lf 1130504670667014152))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 936833943771676680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 8560262136579375169606) (lf 130303739076749) (lf 130303739076749)) (lf 778333) (lf 3490139)) (node (node (lf 1155085) (lf 16846094424) (lf 1155085) (lf 1155085)) (lf 12416639129) (lf 7047258181) (lf 105565330628662)) (node (node (lf 30238650343447) (lf 1044949473161969744) (lf 30238650343447) (lf 30238650343447)) (lf 116561454579844) (lf 16040911023) (lf 954848888547246108)) (node (node (lf 846763051944411276) (lf 114359276273686) (lf 846763051944411276) (lf 846763051944411276)) (lf 16107962577) (lf 1908953) (lf 105565196451892))) (node (node (node (lf 1089541) (lf 1130517865075179532) (lf 1089541) (lf 1089541)) (lf 12282405043) (lf 1663131) (lf 3195245)) (node (node (lf 96217938911367) (lf 1044925283906158628) (lf 96217938911367) (lf 96217938911367)) (lf 2056383) (lf 1892455) (lf 15033172035)) (node (node (lf 100615985488007) (lf 90169080578056) (lf 100615985488007) (lf 100615985488007)) (lf 48933703852103) (lf 16577880275) (lf 86866519457822)) (node (node (lf 1351843) (lf 127555697705016) (lf 1351843) (lf 1351843)) (lf 102762089264516544363790356) (lf 1974465) (lf 16107618358))) (node (node (node (lf 4764803079) (lf 1130512368053829652) (lf 4764803079) (lf 4764803079)) (lf 103915996881045) (lf 1843423) (lf 3342711)) (node (node (lf 10134659219) (lf 1130537658029604902) (lf 10134659219) (lf 10134659219)) (lf 864795044384964764) (lf 16577781959) (lf 810731500642664472)) (node (node (lf 31337759285257) (lf 7231952413996934955016) (lf 31337759285257) (lf 31337759285257)) (lf 99135164195684672269221896) (lf 69826975260727) (lf 12886310984)) (node (node (lf 819750800901554310) (lf 129756868477016) (lf 819750800901554310) (lf 819750800901554310)) (lf 103367511432038939215151126) (lf 3522845) (lf 17047224446))) (node (node (node (lf 1122313) (lf 1130538756467507222) (lf 1122313) (lf 1122313)) (lf 7010591510958326464662) (lf 1013431976714764496) (lf 10603749406)) (node (node (lf 99516339658901) (lf 1044942876092203076) (lf 99516339658901) (lf 99516339658901)) (lf 565315) (lf 132507057823917) (lf 16107372568)) (node (node (lf 828746454143238280) (lf 9003056017858387312648) (lf 828746454143238280) (lf 828746454143238280)) (lf 16040730767) (lf 140204310192311) (lf 12081020980)) (node (node (lf 303113) (lf 8560118003799113007142) (lf 303113) (lf 303113)) (lf 1777753) (lf 3260743) (lf 698134917183275016)))) (node (node (node (node (lf 1335429) (lf 1130531058946473992) (lf 1335429) (lf 1335429)) (lf 1062952877763674252) (lf 1810643) (lf 3408225)) (node (node (lf 774704907278172292) (lf 16846258284) (lf 774704907278172292) (lf 774704907278172292)) (lf 12953526425) (lf 6778560549) (lf 1573027)) (node (node (lf 47830836371475) (lf 1130537660848177232) (lf 47830836371475) (lf 47830836371475)) (lf 12027736550504451858498) (lf 16175194349) (lf 116558702215196)) (node (node (lf 8117414155484147122316) (lf 101166076067876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16309199059) (lf 1108019664322756792) (lf 12886376500))) (node (node (node (lf 4630683653) (lf 1130511268139532302) (lf 4630683653) (lf 4630683653)) (lf 16308953267) (lf 6510321741) (lf 3211631)) (node (node (lf 783713206178758790) (lf 1130504672680280102) (lf 783713206178758790) (lf 783713206178758790)) (lf 1400987) (lf 7047274535) (lf 17047249022)) (node (node (lf 6715326495144419672198) (lf 114358336749576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 48933166964745) (lf 1675403390463279156) (lf 139648580960286)) (node (node (lf 10773348927598900822020) (lf 118760409858116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8117540287063797563540) (lf 3285391) (lf 116561118134344))) (node (node (node (lf 4764917767) (lf 1130522263658627092) (lf 4764917767) (lf 4764917767)) (lf 9002857885867424759956) (lf 2089183) (lf 3416479)) (node (node (lf 29139004497941) (lf 936849887965347896) (lf 29139004497941) (lf 29139004497941)) (lf 8523341855) (lf 1621353597059760200) (lf 105563317403672)) (node (node (lf 10330573028832560988180) (lf 7305793433487435923464) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1663115) (lf 13798732086116386258998) (lf 1573036)) (node (node (lf 8486322024707295297670) (lf 135255500439656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 122610110881991) (lf 3522847) (lf 139646433067080))) (node (node (node (lf 83572078723204) (lf 16845684774) (lf 83572078723204) (lf 83572078723204)) (lf 9076653869361651826838) (lf 1892581) (lf 98967590559796)) (node (node (lf 117110136316053) (lf 1107993270875504708) (lf 117110136316053) (lf 117110136316053)) (lf 1614019) (lf 1957999) (lf 94568469594140)) (node (node (lf 972878684850667656) (lf 91268860657676) (lf 972878684850667656) (lf 972878684850667656)) (lf 16040648847) (lf 16577896633) (lf 12886327368)) (node (node (lf 7046733833) (lf 8560262118987189125158) (lf 7046733833) (lf 7046733833)) (lf 53332287348761) (lf 3391821) (lf 10402988040)))) (node (node (node (node (lf 1335431) (lf 698139315498287116) (lf 1335431) (lf 1335431)) (lf 105015105872015) (lf 1827027) (lf 3539297)) (node (node (lf 94568470126724) (lf 16510050422) (lf 94568470126724) (lf 94568470126724)) (lf 1564861) (lf 15638241445) (lf 589891)) (node (node (lf 87421443301511) (lf 1130537661385048152) (lf 87421443301511) (lf 87421443301511)) (lf 15503909063) (lf 16175194321) (lf 105564794503198)) (node (node (lf 10551960982613777399822) (lf 101166210285606) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16309182611) (lf 2056427) (lf 139650057355316))) (node (node (node (lf 11074084997) (lf 10403086356) (lf 11074084997) (lf 11074084997)) (lf 64325255864357) (lf 14832803997) (lf 3482023)) (node (node (lf 122889) (lf 936839992360697894) (lf 122889) (lf 122889)) (lf 1548349) (lf 7986798631) (lf 864778000074522648)) (node (node (lf 7896026205551489900678) (lf 6125057697579801018376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 44535120437257) (lf 16443662549) (lf 105565197271092)) (node (node (lf 125906229436549) (lf 127556637229126) (lf 125906229436549) (lf 125906229436549)) (lf 9003002018649834291348) (lf 3449251) (lf 1572940))) (node (node (node (lf 11208302727) (lf 10403102742) (lf 11208302727) (lf 11208302727)) (lf 1499191) (lf 12986944728738600517712) (lf 3506559)) (node (node (lf 83418980840614172431630340) (lf 1130537659237564472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12819292335) (lf 7449976939) (lf 12886147096)) (node (node (lf 101715094462613) (lf 7674737322161552801800) (lf 101715094462613) (lf 101715094462613)) (lf 59928551661581) (lf 16577880247) (lf 116559775957068)) (node (node (lf 7046750245) (lf 6789149506826970382372) (lf 7046750245) (lf 7046750245)) (lf 135804653068487) (lf 3350935) (lf 14227767372))) (node (node (node (lf 10201669766) (lf 13154607172) (lf 10201669766) (lf 10201669766)) (lf 3825655833) (lf 1990887) (lf 1409187)) (node (node (lf 117110136283269) (lf 1130522267014070342) (lf 117110136283269) (lf 117110136283269)) (lf 1613893) (lf 16175194343) (lf 963865988238589980)) (node (node (lf 1286299) (lf 101164599672846) (lf 1286299) (lf 1286299)) (lf 1071978771065159822) (lf 16577798329) (lf 11677565000)) (node (node (lf 7046897673) (lf 7674737355146901635140) (lf 7046897673) (lf 7046897673)) (lf 53332287234073) (lf 3424599) (lf 747682759421771784)))) (node (node (node (node (lf 1597579) (lf 1130494775330652172) (lf 1597579) (lf 1597579)) (lf 1071952929991475342) (lf 1728715) (lf 3178857)) (node (node (lf 1215988393071165446) (lf 1130504672546062372) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 2056381) (lf 16443547845) (lf 1597516)) (node (node (lf 118209782161559) (lf 1130538761970434152) (lf 118209782161559) (lf 118209782161559)) (lf 44535120453701) (lf 16175145169) (lf 105563720089630)) (node (node (lf 999903581552459918) (lf 135251071254566) (lf 999903581552459918) (lf 999903581552459918)) (lf 48933972254741) (lf 9408965512754617893054) (lf 963870381587365942))) (node (node (node (lf 13221601413) (lf 828747553519894548) (lf 13221601413) (lf 13221601413)) (lf 99517816152213) (lf 6510338079) (lf 3162487)) (node (node (lf 5435924489) (lf 1130531060959739942) (lf 5435924489) (lf 5435924489)) (lf 12953559197) (lf 15638257863) (lf 954858788715397144)) (node (node (lf 31337759301653) (lf 6789149491433807593480) (lf 31337759301653) (lf 31337759301653)) (lf 57730333810761) (lf 16443416757) (lf 131953476337716)) (node (node (lf 1026919682161262724) (lf 130855843250256) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 65426915254295) (lf 3277077) (lf 14362869846))) (node (node (node (lf 13355835527) (lf 882790749182656534) (lf 13355835527) (lf 13355835527)) (lf 101717107859607) (lf 1585320401457315920) (lf 819740898585133084)) (node (node (lf 99516339626131) (lf 936856485035114564) (lf 99516339626131) (lf 99516339626131)) (lf 17114325167) (lf 1941613) (lf 131951596503064)) (node (node (lf 119309428007063) (lf 8560226073697495678984) (lf 119309428007063) (lf 119309428007063)) (lf 16040730823) (lf 16577781943) (lf 14228488276)) (node (node (lf 3825524745) (lf 7305793448880598712356) (lf 3825524745) (lf 3825524745)) (lf 9076798002144061571222) (lf 3260741) (lf 117661971955796))) (node (node (node (lf 13624254603) (lf 13959913552) (lf 13624254603) (lf 13624254603)) (lf 101717107974297) (lf 1990851) (lf 1425443)) (node (node (lf 7822230218758660702340) (lf 1130534361642156102) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97926681079912863791333380) (lf 140203773485231) (lf 100066027552796)) (node (node (lf 10478164980977407000588) (lf 114359142055956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 53331750395977) (lf 2007225) (lf 14228504660)) (node (node (lf 11745452171) (lf 8560226106682844512324) (lf 11745452171) (lf 11745452171)) (lf 14564384921) (lf 3277145) (lf 882790748243132424))))) (node (node (node (node (node (lf 1106053) (lf 1130517864806744072) (lf 1106053) (lf 1106053)) (lf 846771849111306380) (lf 761939) (lf 3539291)) (node (node (lf 5167620109) (lf 15570526312) (lf 5167620109) (lf 5167620109)) (lf 106115288703129) (lf 7852630117) (lf 954863182198366262)) (node (node (lf 47830836387863) (lf 1130531063778312272) (lf 47830836387863) (lf 47830836387863)) (lf 125357547602052) (lf 17114718383) (lf 10469572636)) (node (node (lf 990878240020267148) (lf 118757322850326) (lf 990878240020267148) (lf 990878240020267148)) (lf 1728595) (lf 1908921) (lf 105565196484660))) (node (node (node (lf 4630585349) (lf 1044920335097200652) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 9224371956932425629850) (lf 3309933)) (node (node (lf 10671480967) (lf 1062939682415673380) (lf 10671480967) (lf 10671480967)) (lf 1466539) (lf 7449944167) (lf 15033983072)) (node (node (lf 118208171532423) (lf 91268592222216) (lf 118208171532423) (lf 118208171532423)) (lf 57729796874311) (lf 16309182643) (lf 10603790366)) (node (node (lf 1368227) (lf 135252279214136) (lf 1368227) (lf 1368227)) (lf 134704738771141) (lf 1843393) (lf 1144046258962284598))) (node (node (node (lf 1543626759) (lf 936833944576983060) (lf 1543626759) (lf 1543626759)) (lf 134702322458773) (lf 1827031) (lf 3449251)) (node (node (lf 12013723795) (lf 882806692436803640) (lf 12013723795) (lf 12013723795)) (lf 1564735) (lf 16577781927) (lf 98966247473176)) (node (node (lf 48929945329673) (lf 7305739390291907379208) (lf 48929945329673) (lf 48929945329673)) (lf 7181279307) (lf 69826975162423) (lf 12886310988)) (node (node (lf 1035927981531652258) (lf 130856380121176) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 103367511432038939215052822) (lf 3359007) (lf 116553870311496))) (node (node (node (lf 204809) (lf 11007123492) (lf 204809) (lf 204809)) (lf 9076653869361651925158) (lf 942181) (lf 13087522846)) (node (node (lf 117108525703317) (lf 1130531062973005892) (lf 117108525703317) (lf 117108525703317)) (lf 581699) (lf 131957302051044) (lf 139648178307096)) (node (node (lf 972861642219094152) (lf 9076842994153359736840) (lf 972861642219094152) (lf 972861642219094152)) (lf 13624729743) (lf 9372058511608756486326) (lf 105565331505206)) (node (node (lf 860197) (lf 7305793449980110340134) (lf 860197) (lf 860197)) (lf 53332287348821) (lf 3293511) (lf 698136016694919176)))) (node (node (node (node (lf 1597573) (lf 1130533257969762312) (lf 1597573) (lf 1597573)) (lf 8707709974640019669132) (lf 1810635) (lf 3440993)) (node (node (lf 85771370446980) (lf 15973179502) (lf 85771370446980) (lf 85771370446980)) (lf 864792845495992472) (lf 15906709733) (lf 1572931)) (node (node (lf 47832447049751) (lf 1130538760359821392) (lf 47832447049751) (lf 47832447049751)) (lf 12027736542807803314182) (lf 132507192107217) (lf 139648446742556)) (node (node (lf 1302559) (lf 114360215797796) (lf 1302559) (lf 1302559)) (lf 14295916691) (lf 1040507) (lf 1144019870549000244))) (node (node (node (lf 4630814725) (lf 1044920335231418382) (lf 4630814725) (lf 4630814725)) (lf 8929043885775664726162) (lf 6510321693) (lf 3285391)) (node (node (lf 1006739465) (lf 882796796832153638) (lf 1006739465) (lf 1006739465)) (lf 2056363) (lf 7986864231) (lf 783712107270209560)) (node (node (lf 7895918115861830975622) (lf 118756383326216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 57729259986953) (lf 1675403390463148084) (lf 12886327468)) (node (node (lf 99517413499013) (lf 135253084520516) (lf 99517413499013) (lf 99517413499013)) (lf 9003002018649834406036) (lf 3293443) (lf 1572936))) (node (node (node (lf 4765048839) (lf 1130531059751780372) (lf 4765048839) (lf 4765048839)) (lf 9002839869819446395028) (lf 1826975) (lf 3359103)) (node (node (lf 46731190542357) (lf 1130517868027969592) (lf 46731190542357) (lf 46731190542357)) (lf 12953575607) (lf 16175145191) (lf 105563317436440)) (node (node (lf 10330573028832560988168) (lf 7674728314962298044424) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 59928820162629) (lf 13798700558169410289718) (lf 139650863038590)) (node (node (lf 319525) (lf 135255768875116) (lf 319525) (lf 319525)) (lf 122610110881943) (lf 3326245) (lf 963886874261880904))) (node (node (node (lf 83572078723204) (lf 12349300792) (lf 83572078723204) (lf 83572078723204)) (lf 9076653868811560468630) (lf 1876163) (lf 12886310947)) (node (node (lf 99516339626117) (lf 1130538759554515012) (lf 99516339626117) (lf 99516339626117)) (lf 1630403) (lf 201218077835366) (lf 963864888726962204)) (node (node (lf 972878684850651272) (lf 114358605185036) (lf 972878684850651272) (lf 972878684850651272)) (lf 1071978771065159878) (lf 2023657) (lf 12886327372)) (node (node (lf 466953) (lf 8560172056890246201400) (lf 466953) (lf 466953)) (lf 53332287332425) (lf 3391829) (lf 16845438984)))) (node (node (node (node (lf 1597575) (lf 10403020812) (lf 1597575) (lf 1597575)) (lf 131403384938639) (lf 1827019) (lf 3162467)) (node (node (lf 1171471) (lf 16846340214) (lf 1171471) (lf 1171471)) (lf 1548467) (lf 16443613413) (lf 1597512)) (node (node (lf 100615985504407) (lf 1130538760896692312) (lf 100615985504407) (lf 100615985504407)) (lf 14430036103) (lf 16175177961) (lf 11678236702)) (node (node (lf 855771350710796430) (lf 114360350015526) (lf 855771350710796430) (lf 855771350710796430)) (lf 8929188018558074372242) (lf 2089087) (lf 105565330669622))) (node (node (node (lf 13221568645) (lf 738675560972320788) (lf 13221568645) (lf 13221568645)) (lf 64325255864341) (lf 123160135106716) (lf 3195253)) (node (node (lf 5435940873) (lf 1130517866820010022) (lf 5435940873) (lf 5435940873)) (lf 4094074909) (lf 6912794663) (lf 86871619387416)) (node (node (lf 7896026205551422750854) (lf 6789140484234552836104) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 57730333745221) (lf 16443662517) (lf 98967589814324)) (node (node (lf 810742502000967812) (lf 135253218738246) (lf 810742502000967812) (lf 810742502000967812)) (lf 1761367) (lf 3547567) (lf 963886881375436884))) (node (node (node (lf 13355786375) (lf 16845553686) (lf 13355786375) (lf 13355786375)) (lf 31339772698647) (lf 12986944728738600517712) (lf 10201096216)) (node (node (lf 86321931657363) (lf 1130538758749208632) (lf 86321931657363) (lf 86321931657363)) (lf 12819292319) (lf 7449960523) (lf 83567984574488)) (node (node (lf 119307280507029) (lf 7969885227341442498568) (lf 119307280507029) (lf 119307280507029)) (lf 100344237589254090412032012) (lf 17114783959) (lf 117659287601228)) (node (node (lf 466983) (lf 7969741127546529169444) (lf 466983) (lf 466983)) (lf 135804116066455) (lf 3547567) (lf 15033172044))) (node (node (node (lf 10201669764) (lf 16845930564) (lf 10201669764) (lf 10201669764)) (lf 3825639449) (lf 1892547) (lf 1409091)) (node (node (lf 6641530511650192507012) (lf 1044943975603830854) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 46734412161093) (lf 132507192058031) (lf 11678220316)) (node (node (lf 1302683) (lf 114358739402766) (lf 1302683) (lf 1302683)) (lf 1071978771065127054) (lf 16577667257) (lf 1425480)) (node (node (lf 11745468587) (lf 7969885260326791331908) (lf 11745468587) (lf 11745468587)) (lf 12691760790363645214744) (lf 3473751) (lf 1130494775062216712)))) (node (node (node (node (lf 1335443) (lf 828747552983023628) (lf 1335443) (lf 1335443)) (lf 1071961176664260750) (lf 2056403) (lf 3211625)) (node (node (lf 96217938911371) (lf 882795697320525860) (lf 96217938911371) (lf 96217938911371)) (lf 1564851) (lf 16443547813) (lf 14227767363)) (node (node (lf 100615985488019) (lf 76974940848136) (lf 100615985488019) (lf 100615985488019)) (lf 48933166964805) (lf 1085498367919587536) (lf 954868684722700318)) (node (node (lf 8191210140077751713934) (lf 108863999754296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 64327403610133) (lf 2089201) (lf 12214435894))) (node (node (node (lf 11074183301) (lf 1130504671472320532) (lf 11074183301) (lf 11074183301)) (lf 134702322573477) (lf 8523604055) (lf 3211639)) (node (node (lf 663565) (lf 1062940781927301158) (lf 663565) (lf 663565)) (lf 12685058221) (lf 15638257831) (lf 11678187544)) (node (node (lf 48929945346069) (lf 7674593206973476683784) (lf 48929945346069) (lf 48929945346069)) (lf 48933703852041) (lf 1103514964915290292) (lf 12081004596)) (node (node (lf 10847144912192639614982) (lf 134154378182736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 65426781003799) (lf 3424537) (lf 1144031965982212182))) (node (node (node (lf 11208417415) (lf 1130511268676403222) (lf 11208417415) (lf 11208417415)) (lf 135802102669479) (lf 1585320401323098192) (lf 10469531676)) (node (node (lf 117108525670547) (lf 1130517868833275972) (lf 117108525670547) (lf 117108525670547)) (lf 17114325151) (lf 200118431989860) (lf 10201169944)) (node (node (lf 101715094446217) (lf 8560262102494514708488) (lf 101715094446217) (lf 101715094446217)) (lf 14027382927) (lf 16577650871) (lf 1966252)) (node (node (lf 7046897703) (lf 7969876235535350530084) (lf 7046897703) (lf 7046897703)) (lf 9076770979996205891734) (lf 3293509) (lf 139652204838996))) (node (node (node (lf 11476787339) (lf 16846028880) (lf 11476787339) (lf 11476787339)) (lf 12416639157) (lf 8929278100447367282850) (lf 1425571)) (node (node (lf 7822230220957683957892) (lf 1130537660177088582) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97926681115941660810297348) (lf 16040943791) (lf 963875883843239964)) (node (node (lf 10478164998020038606868) (lf 118757188632596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 5436448841) (lf 16443580633) (lf 139654084280446)) (node (node (lf 15772016811) (lf 8560262135479863541828) (lf 15772016811) (lf 15772016811)) (lf 14564368537) (lf 3359067) (lf 1130511267736879112))))))
set_option maxRecDepth 524288 in
private def p16723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b20c0c171030105f60b8817c86030b94180419382e6064a0c8c173032106fe0d181be8b33163c2cc431385ce0c4a2cdc58f0b35175e19b8a688b9b175c2e645c58bae17122eac6130bd5174e2ea85d28b7317542dc43498c120d22002c6090009179e30485e68bd318d42f445af8c9a16ba2f6c64d0bd917fe32885fe8c0718bc320446b8c3611aa204c6070811180630184088bff17fc20445eb8c0a10222d7c60108110d262f58348800b16bc002418782ea061a1c6c5930719297e1768a5e94470b445114a5585da2952527c05f149d294e25f8a529497016c52540c982f20322294c5930a51071e0d381c6830b05d40c2418d82ea06320dec1a5037906e60d281b8837706940dd430585da0c1226dc59509b50c6e177831a845f06ac117439785e60e5a0ccc1770331067e0bb819e832f05dc0cb430785da0c1a181c2ed0605098e02f826295431134550464b898a192a54cc05f153128c60318a3094830bb45204ac387160f62560c11100450846029815900e5082e105829904212afe2078374957b13e428f4a69805a29a255dc40b081e0dc255cc4990c91286616a8a18956f183422b4ab580aa072a2e8c5d50ba128ee0b080331475295e2248a56947701540394263834e098c51d4ab3883a0f8a558c1a704be131c0e341cb834e072a1d1c3a3155f18342f7c64d0bdd29a6172848514d10c46173831085ff0b9417f4aad89560c3a555c0a300450c461dd831080fb01f421341cb898e072a550c50714ad0f560af8aa087a70f541e9436b86d6109a325c2ef00c20f5c18d46378c9618dc2954aa980820c1a52ec43b14b918962af8a2a86ef192c312437386e6105c1bb453189160e842984a9b89120d5454d430989260ea4184413f818604fc553c39d005a0352552c161154128ae0d38a2a9547157c13543b582a601ca1d8c3b1081a0ed2550c03300e52a7e2af83de830f10d40c34a71883a105c1ec45db8bb6192c0278a70953b10741ec464985da192254dc4d509c1117e26a845e88f311dc23c80228c9300f418343d387a6109a30cc4b109dd177e325861908d516c62d885de8c7b192431e4a718bc629c20e5c25f0395009e172802705fd0c2617683088aa307fc159454d8aa211a42a643e1804e0f82184c04106112a6625f8a4e952f069c0e54a9585ce12cc1dc83109527058c03a4a9185be11445304a8f8bce2a3c26645ab8b5617621e7c3cf0796109a547c6090c410f86172848b07360bfa1efc3df082a0f82546c3fb14df0e2c1ee45238a46127423f4a69873a0bfa1d3c49d074e29ba296c64b0c6e14b2136c4b307820c420adc15b14d109ae135829f04d9094e00580070259093e1298297049d28ae0318a2a826b039c21a83ae826304d4009813093232a34547899103d22692547c1ed03ea2632546c931125207ac49241b7834a00ec0db408186ee0dbc04080ac951701ec0464a898142008a0cdc41906e102560bb809503352a1e06280fc950b01ec0564a83888e109a540c07b012129f606f8a7c82030b440804a7f8816103c1b7419b889e066a53ec43508b929ee104821103f2023a0cec2db0339062e0ba818a94f301ec0474a7782f605d4047438d871a14a253ac1a903f2008a2f0c2d105c516ae2d585e1061d29ce00a847e94e312dc187c2e7061d18e631786388c8f07dc10c423391aa08cc42845f18c8e17c2537c2ed006e0c22292c47f0b26149421342fd85ca0bf2186c2e7061929b632485e094d729ac4cd81cf132129ae0f381db131529a6029806e94cf0b94242833305f901fe0fb807f0159299653280bf016225da532c969017225ba04ac0c501f1024e04980090129284e16b8a1294c705cc1648105032529860bb819a820307dc10f40fb81f6002c0804077834a00d424f8243037901d603b800700e9297e020830494bb116c2cd8a5b8c9e182a52cc60f0b7f191c2df4a5785ba167252ac4930605294e24a84d28393069c0e44a4f834e293a528c1a709920722527c25d039503fe13483dd044a0e2c07f4a4d834e12fc0e44a4b80fe084c0564a49845a0aca523c53d0b19291617784bd063517f611282668b5b16b42fe83f68b3b16442ce41c5834e0712521c2ed061118ee17681a50086008a2ddc64b0b7518ae324862a8b6316c431d4a418942010c1834a3f8c12177a2e7c39d0db116ce2d985ce810705ec0414a358c5e17f230ac35f06ba087a2dbc5cd08b616dc30a45c7946a171a51ec4ed043d07362c881cd0986131c2ce4a3b898e072a063c0c7025928e6062812c946f02ac10f4a358ca2182a075c0f101be008a06dc0db01d6008a0c4c435031128ce1b2836d13610676227817701560672518c1a709920732514c175145128be06a85dd0b7b18bc2de4a2d8c96176a515c4c9039517ce32885f28bf3170430645f58c2617e22dac5b50be928a615e818a88bf11ac22f85d8944f176c325861e944b07dc10d4a2385760b8a510c287141109be13782a70445287e0d481ab056528760fb820c8b8319342e04a1b85e20bcc2134a19844a285e0fb82bf0565285616080e508b9284e0bb81170335185e2d5861708d528460628022941f05dc0ce4a0d87160eba505c6510b8d172e32a86130b95193e328864e94130ae4171445f8c92185a0c4c17501ce062222ec1750311101622f840508b9281e26d82ad084d) (ReplayFast.packedGroup 6 0x1f9a30cc31f0ea117ae05f88048b670a6c156820d06a6009417a87ed09c200dc43a8033006a0d542d988370eb2073c41d84c3159d16ce2f5835d0ea216cc43c8321110d17ae2d98035117e186c53245b3806e00d4019857f02ea1bb414d84130552108412883b30e72034c3aa44e18fca00dc01a80331032079c4138579102a2064410829b08260aa4210882b04a20ecc27042f58176205a0d0c1e5114900961a9800d001e0a6c156820d084a106c1518413084217ac334821b004a07940f981ef05ea0aa42108819104e207c24a84bf0396068217ac0bb004906e63138a3f05f9068623f81b90a51009615682a30cd2086c209841b084a10842f58353001a003c154802503420bd433581e703c6202c3fc84bf0926072c23f85810a51068601287e50cd2223c26a87fd1536188c31586190e6100961a9803705360ab410682a30cd2086c447817508361084012866b1042079c0f188e5118e2ad454c8a9311da217447083dd077a1bbc0438756804b0ab4151866906a600d420984250066135410d80250536083420d84210342206454d86230c5602fc277898f0962185445041a18536104c154842103ce078c0d08355104e205440f8581152620ac1d7825109c30e8411c873a8343122426a81750dda138431186270c5218ac51f85b309de0c040d084a5095e034c54b883d04be214a398c2ad05461f9440080bf0c2a2012335c66b008600dc3f8466b8ffa00d444f46698cd219ac39887f4903710f45b547f58fe21fd40f981c9097e2292398c66b0cd21fd40f281e7039212fc405466b902e0d4c14d82ad041a19a401b87310cd6227a398c03703ce073c398835511ca2934457466982f605e431d8353006a0a6c156820d0cd21f940ec881b039212fc0f988268cd319a4335c3550e6119a63fe81d9115e072425f81f311c90d4e1a9829b055a08340bc82a302f619a4335821a91330bbc1bc467982f605dc056435385360ab41068353054619e410c86688ce705e40bd88dc86a7229c14d82ad041a19e41b283531036073c0ed88191602209a1a9c17902f619cc44c83530c7622d40e7898e91bb06ec0d2846f004519ce0bc817b0ce219cc011489991320d4c1a788209133208c1aa88dc8feb22640e781e50fe9226644c81d90fe122fe45f81e703b6226245fc8a5039e22ea453c29b055a083433c817902f622fc54a8023034a229a54ac29b055a083433c88bf152a229e0e788a68cf305e40bd866b834e19e4011466982f205ec335866900452a5623781ba8b5b0ee42d68a948373090c0dc4b7b885e2ce257ec0f515f92de60908127004516be21d858f02e210bc2d74b7783fa087a5bac2d7089604a453047bf887210ec3df4b73889604640cc4b71889604645304b6f85ae04940cb4b6d883a105c1ee4b6b832a2da62e3845896c70fec5b14ab38c9e282c1668b57032a13b404b837893fb111c55983788e4710ec21e872292bb27f44ae832314050886223831706f1087611082a104392d9e223811307fa0f720c3c0e7030d2d4e1608b5296cb155c5504b598aca2d625b1c0e707592d8626381c696bf0e4c0644b5d80b607125adc64b0c0e099a5acc11d04d12d5e16684430b352d561a6808296a703940c24b51893606ea5a7c25d00be28e251ec09714792bae27284e308fd17d61678aea878b17d41e24b4d844a09325a5c0ed075d2d2626181c6968f193c2cd4b45851a0b8a5a1c49b03792d06072824c967f0e2c1ed4b3d81da093259dc05b00452ce6066817e966f094459ac2a704111956079845c8bab175432a4b338a9216622fac5f50ca92cc6081854104d12cbe24a80350375284602c8a1095ab0e8456a461b80b6186a289c51309a52cb601d81ba9657127c0dc4b298926134a58cc03f16312c9e2258a0e964b072450c8a96964700fc24f824703792c7e01e83048943128458f4b21818a090407e4b1f8086290a1e6c3cd0792109a100c20105652c7624986489637010c57d436b86ce0daa58cc495162f09040de4b15897a134a589c22504d11b0611b813d0d812c4601a815a8be317c43004b0f893e06f2586c22505aa09a2585c40b07b92c2623681ba960f0afc50e4b0582260322581c03500aa2bea580c49503752a0e1c58a8295ff0e7417f4afd8a7a0ec257dc4bf092a2be654b81c9037a28640dd4af7894206f257ac2bb05c60a841064af3894206ea578c311077616b62d685e495df113c5304aed88160dba30dc2170c350c46026831095d70a041714ae988b216bc3064ae7898e0722572c1ff08fd2b8e20a841d06e92b8630f84cc95bf289c2664add85b20aca240c48109992b6e22985a88d93050c12c83bd0d912b662288a0e95af0384064464d8052193256ac48b05fd2b4e01b8ad189260c1a567c4f903912b3615e845c95970b4c0cb4ac985ae065a563c22701912b16018807095530154038462f8c5e276c0ed89d48b5712ac2d54a4580ae2912534c03700e1228e228819e91432284451842684df0b541374a67889e0662503c48f0a16134a328c4c1063519361a88a668c83105420e83708c6b0d34011462f83e2075c4ec461b89860722309c44f05be283a304c12f02660b5c2278a0e8c0f132418d460585da2aa20e6c1a7039917ae2ca8a068a4700c4036426d85da148a0d6c2e704d905fe0b8817e832b05cc0ca41a18342)) (q (ReplayFast.packedGroup 6 0x89c50b409f814a027a44fc1af01d2093a44dc97516ba265244cc1af14f1223e06e80ef0045222e5bc8a60839b073402d8ad8910f0a9c14c82ad10a9027e04f802290f30bc444c4875845214a2298c5310fe121be125824d007e06ea435c55714ad136e1a584da8ac7089c01145618ac61582433c21b10a6087a42ec9bb131e07544cb484b88ba212c0c54855943e2b94159485380b62a5a425c0390121211e160818b08ba00e4540484384520aca107c20f04a11cee178873a907b0064099483b88a20b7c2ce483781e6063241ac50308fd15862b0847e8ddb10d437645598ab22a82417c2d7056520ae08181688cab0b0432a4827821e11040c9482381da0ec22aec0610045099e23f85550386099a107c2a7041d15562aa855d08fd208627884f508fd207e160845c9033111c1ba44f7857e06c40fb820889e713cc27b847e81ab163c52e402b8056035220dc34308350aa619c82a8902f12741814481894e1202187c045061d205616c8b5890170e4c5b3480587162d8a400c2c116811ff615b8b388ff300b457f434985d20d2231dc4430c7518ae165862a89d30ffc27447f5897a2ca21f0c33907c11fc60168ad482ab05545a74655886a19520d6c4950379013602681ac896312c426a84ee8fcf0af40c4419f889e067a3f2c04315e5181e03186068e630b34505864f0e611d661698b708e63110c31d81930a82040c1ee46ef94822ae410346ed88ba062c03d80ea8ce703c40c6463b859a1662315c43f166518a62218a0b0c9e064c12c8598830310cc0c0419f85b602ac0cf44e3844e138a2f5c439085e11622e7c129159116ce22c85b194b61662274c40b082a14f45a544e38436087c03d8b3a88f30afc59a824a8303021c0c0442585be228a06ac39f0472035220dc48515be0f820e5c17902f6072a209c059026d0d4e00b8a728553051c2e741cb834a00ec01141c7911606860e383530342081401285b300b6072a0d0c1f30341072e1a981c703e602d441741c7838e12ec50385b1040a00940e587ed0552138c02d80630c550aa62ba81c7838e072c2d882050fda009402f84e3082600940308425083601641bc41c7838e072c3f684bf0b0e138a0e3c5b1040a00940038b01091e06f400b81a5055210840e3824308f1071e24785b1040a009400381bd002e072c3f681a5055a0a8c154842104d2138c02d81c7043e136423f85370a51138e0ec84e888f314a423f84e308f1081601d82048b63072c2d887f10396078c2c387f88b63161c31445318b6214c21a9c1cb0fd9081624d82050375072e1a9886b00aa072c01286730c750d4e0e581d710dd072e20d842100ea04e40af816302b21d642f581a703961cc41ee86ef0c0e0d4c42a8879110620d443a8895009a1bb2377c4bf050a2a5a2f5c07502b2058c20d84210fca17ac3778a448fcb17ac3ac80750aea05640b1815f027229a442a886b10f2220c41a8875112a012c18f86ec8eb3014402a80570bd6106c21287588ce70814339475988260de23abc58b04991d56156829b02ea05ec04780930ea300ec104430f86460c3a39cc241075d19e622181948c471334513864c8c33018c52845eb910e076c43545b383b207cc45d44e983de22aa209c015002e12e4311435388260d4c190833711e5104e46c88e5065623821a9c5b311ed00960128353034a069c45f435389d2104c01a873906a5104e1a9817b02f2008c23784e903b6079c0f880730826219c435886f037a09f454b45b3863e24421a9c887004b0d4c0128425055a106c151848f0a32134c25c84bf097a086c33c837886a700942d985eb06a61864482435389d20d4c2f585b30986009454b8751093600d40de81f104fe23323a8c7510bd702fc2f5473983ce219a2f5c5b3004a17ac30c88268bd70d4c2d9861b09d2069c2128179083605ec2f5803500460bbc1b845eb83ce20622d9c5eb09d20d4c0d3817902f61ce448285b305de008c01a875183ce263a39cc4e906a6069c2128179083605ec39c80350ea11ce62f587388ea3008c39dc2ef06dd1ce605f881903ce209a2f5c42509d20d4c20d84bf152e0dbc15182a9148a01d4142811d0bd518ee43381e310dd0d4e012863b117e123c1a9851709a51cc60bc817b05da00dc011463b90fa05ec0bc81a509d200d40118731102e05ec0bc81a5006a008c31d887506a20c74349473185de21e2339c0350ce5186624784d90a1d17ae2af826889d313a430c85ea8ddf15d41ee45eb8bd61f92311c48f0552108426c847f0b0215d4294450f8a16139a274c623110e13a4287842508361bbc25e83788ddf138401244e985360ab42748207004a146428782a314a6086c33c46ed873a16b2335c875064621e2315c42508360de2314c1e503de226a274c025091e1464274847309a5143e01284d90a1e18a4315848f09d119a6334832d06462382334c8d9067223ca315c623110d18a6311888709720094287829b055a081c24d84d28c4707cc3f64619818202ec41145b3884a106c1b744e18a3211e624784d2882705e40bd847886a7109420d84b9097a0dba17ac47309d50096445835305360ab4106802505ea16cc3118421082600dc01983ad09c218a41aa87510eaa18ac42586190662210c1ae88468c570e744414629806e21d2311c2f5004a0d4c14d82ad041a13842f580b106ca) (ReplayFast.packedGroup 6 0xf9c37140438086083a07cc2bf1675025615f80a1117e22bc12680f9072a025407c82a1003e2b622d9c43b0b650e5e11382ab04520e5a56ec2c1117e093412581a5111d16de520824e832310f42db819095af089c56b4a9d844e2c1217ac46d05e9082e105820914f60a9c2974009948200224f2c2411799278e04780b68edf02d405c892c8e1710bc216870a832b101430685c10c16282c04b8715087a0654056c2910ede06043794009875a091c1d540078012001c05647ab87021eaa226c44d10760b7c3258a6093b7044c0b449d9885e10ac38649d7857e2cda2b1ca9d06dd080e15f8203035e158a24cc499060525be05a80b1123d0f361ac83cd062e1d5401240bd857e082c10481f7169d02de05e80b712de02bc49640b7816602dc48f49d580ae252e01a80708b8f171c0c940bd92ee25a405e8920927710f45b48192926f00d445241ed8b22089456e41eb92fe272429889ac82cf059c120816c83ab24ec4a5893703aa07b40f5494b927607d40ef81ea926f24dc0f089d4927724ec4a581d103d207aa4a5c9e503a6252a49dc9db13b2077449d493993c624e40ea81ed128124e649c81e113ad278e4f1895f03a627b2107c2bf007a01041074bd197a225bc05d892c97a302fc060891e84a329ec1058209007209425e7c05900b62b025e6ca4104860ec25e5c42d0f692f264cc89a303be270a5e3c3830f95158e2b182b28ecf206c1648766978b116c2e38194978724bc0f989c297831c4440d82c90e812efe216842b0fa92ef620e837897770fd4034838306892ee61eb8b6b16f120f6008883c969714d45a54805886a20125d9c435031528365d98a0c976f022c0718184976b00d40364bb38032004c0564a17889e285a445c44b11152db60818541012e13b45b6859c8ce710d4161808b0ce52ec61698aee975f112c5374b9d85aa2e725d6c03f040d2e9e2238730970f04a40cf43918aa60e441ec411587f604540114525898a14922cec3851031140624d84e689f70b64226850109f616722b0c557174d1406226847f0ac214042ce4527970e09a2117c527072608ba55fc40b157d0e561ca85289757129c20d48bb9416193c45d46378c6e187a5a2c2d316892ea62368508974f0fe453742239416193c33c8b57012e13b411148f785b223da2e1c4bd08fd05360a685c2974b070410c4ba384c208625d0c53507192e7e01a81bc973b282c32788c7054e22ea5cdc55f023a2a8c30c8ace96b704945ad4a8d823a111c5464b99856e10c4069817e91770b3445d48278592209a5cbc5c102fd2bde0218af6972b002c009806c969714e423f49a580360034047453396962692297c03b00720922233c53308ce14ba41ac4fd10692e4e126803f04952e46008800701212e3e22182cd032518a61668628806300c45544679859a19e2596c2c1165928261688a08965b03945968b52971b040c0c84491892a12441274975888e25d20dac4ed012e0872077c0ef036a093a5c5c1a9034e086a5bbc8a116ed2e26112853b0a6e099a2a8c5950aa1141627f850508fd2a2e5c28a8a970f049408f802296ef08745bb81c10045210e2c98842970b00e401d824e952f2a5c10f49259262249c0ea89249097103c1a6884a97070e4c213414d8b7e05325c0c1a50356092a5b1c53d086a2d8a596cb7f165a0922463c443059a282c32788c696ff092424f824c96fb15041f14b6b869a0de2476c44f11d92d9e16080ef049e00ec0c2413380c204ca417c225105d2d8e079893c941b0164096494381c2093249ec3f9141924d61698a0e83d724f449a81eb1285226e52689a5113607844944b61883e10441d64b29949a2ca44944b5982de05941fe8136969f2a140038a78822b04545334b4b83aa26525a0c05100aa086254bc505152e086259dc2a7047e082259cc2bf035e28f2599c08702f9105e20b8b318112020a594c1f303b2279257fc05f14cd2bce1fd8a6695cb0e442a9853710e92b665758ad589b611fa567c3fd07bd2b2619089548b970b342e54ac1844a0992558c2f713f52aae17b892a952b298402c8a0e95130afc077808b030929ce036852300660612532c3fb032d29763fd81f11019296e205840f06f1295e03f8a8504192946223836e898f131c02d81c8919b0144038800901590e5e1cb8426821f1104166862b021e23324c5ca5103d207744c54a51924e07444924a4d949a077c0ee8930949b266c0fa8926847b08f415944df889e298426f8a0e947b00c41034a3780b201fa2e5c1f70432289404b84ed0b9619e2513c055152d172e2e58b56943f0f942c648f383ee23ca27bc4e509ed23ce16d88f2942f040c5304837886a20da482cb491209281e5588b49146207145ae805f13f925d632083da92232d8451881c500be0f7a482ca3116ba0dca472c225115e28642c988e484a30a9c12848f78aca1672479c4f9146d23b614f822707f6283a472c22514320b542ca826691c3111c30348dd8a7a03b412744df82220fea228c1ff09b50dde1bb84de839b0b7c22881cc91b328ac1ef44e3853e0a9c27148cd8b96064a463c63b1662064a45fc1ab0ac522ee5ab8a3d0cf110a62148a14916b16540fd82b2915f0afc0d8853b049522ae0cc88a7822a2b02452c05100e1228e0d8853b049d0fee0538a88826b0fec1c58134914302a455540a582f2))) (q (q (ReplayFast.packedGroup 6 0x23cc01085a5089e21e41ba83730a3e10741a580bd09ca21d435e81a508fe0c644cc46bd93da24e2105c2bf0415192e11282d716b62b02302c9511676257a2e7c607165116de09981968abb1074207855c8b63159c0308a668abb16dc1d94527889e149a07ac21d0e5d038622788790a7a0dd41b9841d081e0d342d883ab01ea03843028a6708e215722d8c41d081e0eba2b3c0ed01c2182453345278c960662263c5b108b511f65a3860a8837200414f8a0e847f2ca45a48b6f039102f651885cf0c0d0246010844f126a0674397400b8032002c0484021817a008411f86550a22186c594853d0a1a1624209c9e502cd08fe2d2823e85eb073c0f2893e847f008411f85110c362ca2128c1a516a108fe01084f90a2a0a2c2c489ed16d226e210ac2bf041222641064167857e094205ec02109f20852010c02102ce0bd428d80bd0caa281205ec16705ea02f428e851b057e08fc52b805b16510e3e23c8a4107610bd601080bd0a7a195417a8bd086c707d44d042f5970a29e2179c4c71651093e20c842306dd059e11f80bd0042167c127837b06c60d7c1ad85a50a7a2a040b3870b166d093e05e80210a7a19545454247854e0894433423f817a008422780ab014e14f456a824708ee1cec28e823e848f0afc123824b049e06ac07a88ec848f0afc05380a1034a06bc1fd88bf128508562d2872e82cf0b0441b40f9811e06bc59a852e817b1694010859f02ce19542c480f906f60d8c28d835f06b61c2c4f280bd166d03e62c4858704fe00840b386550a3e03e415f89e514d6292c5ae82070dde028c57e808e81f3161c28f858904fe008417a885301f1080e1c78ad682cf09fc05580210b12161c0b3419590ba24941c186d682cf2d7407cc9e514d50256034814e80ff05dc41740218b4a211c010828b00fe03e41bd851b012a0f941fe857b02ce28140ca416781ca20040b28225044e104a04ac2bf012903e64238021051601fc07c80970b3e2efc0b383e50e4a2c120b3c28b057e05b40b78a3701ca03a453c8207025f091c2c68263165103e614582bf0a2e161404ac16d02de01640728a0514ad01fe010828b108e028403f844f142602ac20d407f889e0a2c28e85790a2e161439d816708f100862d28847057e167c229807f012a04bc10183630a360d7c5df80f907ca100c2b8857b08f206bc10a80a9014628140ba8add05e600841f1812d1282286210ac09714ae1c5402c805b0ecd03e618182bf178627b405480a303ee2814104817508fa03e4123881f08220acc10a8b2888fb2a240ba858d11222b7450c82f308fa008423b8567025a0f6a101c12f012a025c2cf8bbf04060f94392892d03e626ea101c12f0a3e13740e3807f0b4a02544238bbf0b3e149c5c680a901462ca44c88941042a2c9423b8202825f169404a807f108e167c28e856f0af2145c2c28479035e04bc4ec8a050a4f025c4f68a7e825f025c0ba8bbf14fe27b405480a315ba008439d8419088e286409787c7138226843648984812b01fc2d284530156025428e876d0d7a2f0c2018b7508372d74594423f83922ca204ac0a7014202ac227807f108e025c229873b012a08fc2018b7516ba226a11fc41b0ad226440d281af047e2ca45ae82d70a4d106e2c68ae71651025605380a1099e15bc2bc851708f206bc56e809480ff169442380970b3e09fc2b9857d0b0e162452e841b06f60d8c28d835f00fe28140ca8a0d137901fe5e1807f00b226f61ef86d280ff0afc03f82090482207c20683d90da5106e28f8499177e29fc3e389c1137e26f449689bb083626aa52ec5890b0e169405589ed17851af61fa83ef0d7926660e2899913db1db4368c3f507de1b423b3c26b0ecd250652e81ef03e6234a11dc9ed1281080615f823b0482207c0c2841104012a76447845c82cf06940d788a702cd281615f80a303ee2c1c104803b011d27fe54e89ff064628125a8c1a904112d3e54e895116770c844ab4a9d865e0cec4fb48478b4a167c423837b06c60d7c1ad8bbf153a2cde5a7871095172a2c5e84847908e0a2c59d851716a215ec59b4b51851605bc0748b51132113ae24d84ea9677211c1458b3b0a3d2f064dd899703c224b25d5c447041d2e360d2899096d3030449746b58d6a0fd438d4b4f887a116c3058ab30f89211e5df85a5012e167c4238b4f06f614741af8a9d16d20f9438886d30322040c1ef855b0abe214c5944b698e5e10145e08bc30c16089416a8571141609a4388872317192d3e4238b3b0a3e26441028bd0967715e459bca8117a12c164d081ef12592a065c28a8094ff1c944dc4847977e169404b827f0ae61624423837b06be2a745e087110da6064408183de908f16242c3857304fe169456a88469123224444487ef10ee2eac44946d780ce0e0436b48478a3e0bd439780a9160a0b044238a7f1472094c540818494ff10342058a7f07ba0c6a20dc4af08352b562d28a9d81561cba437c4cf09a215e428b886f03560a9c56a47cd87262a72392c38307021c943e682cd10352c160498bd093e726844dd81f512590c0e520830314be12741274949929207bc0f8895e929325240f989f28f8f0e041c187c707e21b5a4f6c1d903e627b24a0c94103b6257a4ccc99903b6270a3eec42b0f751b4e36986d107da1eda369c3f107ce1b4a107c20f0dc20fb43ee420f87e2) (ReplayFast.packedGroup 6 0x212c5c8800b00120de41e8831503d609aa00ec403088e21e457282c1170211e404481b101e62b740fd89fd00be132a004c4470582212c0ca8378800700840488009044a02f41f285a501f20dec202860d0b821c2c28d85710b1215ec097802108a6083c04289a50eaa024c5c2808f02aa0afc10581b1060e004400c801d03f2100c126860911ca136c1c680cb04d609a423f817d0c0e0b1c252800312761bd408386ae801302f41f280090b4a0dec202860d0a3616242bd812f0042167c09b820f02ab111c43c89a501262e14047820b036220bc5b541378b821c2c10789a501262e1404782bf002204dc0e28b28826f00741078b85010a138c0aa824c81f302f42c4812f00420ff407c85cf06e503e605e83fd07fe16242bd85a507ca0024010859f06f6146c5df80f9080a18342e0822510020ffc5df820f010a26943aa8093170a023c15f801d049a2394065817d0de503e607c8a1501ca200452d8165044e018409b40f9880a18342e08221057e083c04280f9002200645ac8155819605f437d87030dfe043c374412f8b0a02f2074c2ef10320c5c31a40bd8b4a02f4070c51506e902f60aa80bd057e00840b383750a3603840b7816d01d203940978a7a81c302f41ba851b0042059c0aa8949041e038452d8341031e19540ab418f857e094418184a3071e1b4a070c2bf04a20bbc0708655148e082c07c84c503620044417831a81c30bbc15f8251060603842e74167857e147428b839515c6094417784bd09a215bc2bc86d682ab008411485a5017a0afc100802106e6146c128839502aa0a2c2be8167031e06c41c786d31785080601082290516161c1778155017a0afc010857d04fe28ac048851b02ce09440c781b1105e08ea0aac0210452002414585a504fe008417083950caa02f42cf8a5b0682080440f8155178603d436943958a3a14441b942e1817a0024010859f0b4a161c145827f145608a4100c65502ea087417082010d790e3e1a0844710f220da07ac44707b502f607a80bd02de03940498021041d0dd60108090868310545de43198b8e116a123c4c908fd08fe3dd83e70f7903d601080f50453145404840f5804203d432a8220832b28ac59440f5817a008407a851b0a3a0654110c093041f25bc49080bb12d1065609982c1109606545d58378832b0b0442585cf0442065400585cf062a2e3459481eb85de0724515845105aa091c5c48b9316ed0656160818505de2e344478b5503fa18645944133925e02d44bc40f5804203d404980b681eb02f40108ae306e60bbc160813301ea132418a820f179104ce2b7857910ea21ba07acabf03160dcc4258b9110320c6a05ec5a5026600242d2828b017a19542c3827f01ea0dec3858bc30e2210f422d860b14161b541fa8a630f2d03d605e828b0b0e09fc0108373145627940ca40bd8012169414585870ae609fc01080bd06f6145407a8a2b14b62f0c5158bbf0e2207ac049896f0daa24840a0819083d7207c0aa89bc817b169405e813389f21cba05ec28b0b0e15cc13f857d00420dcc51580bd0f8e2f0205ec231127226e44e1892f1392272c12087e5068214840f5409d84c60f62048c76f124203044bb40098042113c04882bf013a143428a84f909ea13c41288009026616242bd857107fe0fe423c80bd036219041b8887505e211fa004c09d0122143428a8511004204cc29e8229148e11e42938abb0c820022114c53d0a1a063e20989e50d9104ce010809d09ea13e4288823f0042024404e82bf0a1a094427884f50a2a1444227857d0ae604cc3208371008621d417884a308fd04ce1778021013a0a2c2b9827f0afa024415f850d04a214442278043094620841148ae5072a04cc0cc41578012082a079c04308060386251882e813b024415f80e10af616245c0844f004221e422988f3013a146c272837506e60d3441780f3017a100a079c2bf1702113c44f88aa813b0084227809101c223cc15f857b0b122e042b8858510f211e40d8809d07fe0fe405e8379083a157443a856703f62bfc26540bd817a16c4325824d053e089c2db409d8042113c04880e10af6162423c8a410362161428f88f3057e2e042b885a510f2063c22980f306f2107443a81fb094a000e3b68157000607c44a28321128d000e4b3896512c6248c4a9896112b2148424384d505ca0124258862d0c66177c2dc80030139055e0f981ef13de0c8c4f840f3857e2e04227887902ee0d644178403083610dc1cb8a6702ae0932070c0210122113c43c82bf06321bbc39280e10a7a291c28d847904a20e3c0d780ed01e6283c53382a105ae2ee4106883d01f11c9618c80910042113c37788f30b4a21e415f83030ece146c12884a30e4a0de420e883712921db41f783eb0f6d20de57283d90ab607ea392c0910042113c377831911e61c92417cae5062a07ea251c53b09451d9e47983730e4b02f459446ef90f20afc28e84cf09a215bc2bc851706ea094420e86d790ea07ea18cc021012215f418c80e113ca146c0b386c981e6275a18cc28b0b0e15cc13f857d012223cc010844f0632146c02186c906f210741ec823b038a017c0cc404380860c12364c021012223cc05e82bf0632146c128828b0b0e15f4227887904762b9418a81fb094706c425141fb88fe07ec56c423b841e08ea18cc28b0b0e15cc13f857d0122)) (q (ReplayFast.packedGroup 6 0x285410a41498002051e18584230335013e0b184ab028e20b402785e70c42058c0f881f311921ffc03b82210999051e000830b126e1ffc0f088b10c36093a027c0491559013630d8370808b000443f402980520bf2013c4e70a16093a000c02707ca0c240b185930002013c473880d008a013424f8b2316c2213c29f82a9028e0e74121816b0b5a234c48e81dd04c622f2026c309009e239c01383e502c6104420f83ab009a246a027c001009e07cc3ff404f8612009c1f280010b262504027849f1646050e1218b610a7d013e01383e5083e10441d5800102c601340f98812809b0e6c3e840018612013459180771112013c00081f1107d013e184804d00ee0574444400182c60c24013804d00ee222425585d70bb229b40008569061a235a000c1630612009c01a804d161e08c444485d70bb229b42ee85bd02922a9c0008aac809b0c24444802707ca107c20883ab006a058c2558221009e23ac026831110c608440278142809b058c2f18a2d0ff22144026814383e22352027c1f50362013c2b9802702c612ac0ed88ad11620e6c0a1404f83ea009c1f2841f08220eac027886d03be21c2027c035004e058c100821910b2013c02688330b56175a10cc03504210806108885e836307d401383e5083e10441d5820103620e6c1cf885f108208640ac8396836307d410084190616009c1f2841f07b210441d580350612058c50f81b104222192100c02707ca107c25584110756058c18885e50c0608041cd8270840323bc458852104b608020fac027044212ac1f2841f08220eac0b181f504520c442f2860304e20e6c1cf88ef10821484100825504b2289c464846d08f109c61dd841906160f9420f83d902c61f3a114c4190616009c1f2841f08220eac11081f507b200d40b1822904222194138885e8453009c1f2822103ea0c242c641f58956009c0b18ab504c607d418881f110b507d62558163151d05760f888c88287050c5784027882a009c43881f503be1fbc107886c804f009c44b8577004e15cc48b404d806a09040af8b9501f9009e1ca822910ee160c259830902c60134588815d004e12141d38399072e121c409848b0c3a29b4187448b82c61332187c4b3061d121e24284b30742133430e8a6d061e1faa1d3c027090a0c24026815d1622160c25981630822107c1d384790766121c40987eb08fb2b7c3f843a782c611b4527847d074e204a23ec4850a4218dc2664027861201340ae8b110b06246c406848b0a42009c2ee863908fa14aa243c0670db111f61cc83a1072e213a013c48b02c61fc4013884f07320e5a026c88902c612cc24284cd0c3a29b4026885684530c244898395045207cc4044395910a10541ca8309090a12cc0b184cd0c3a29b402689411622215a1cac30911ce23240fa81df0ffe083c4584219843222c2114c03511c6121425981630822107c03b83ab122a133430f861d145a29b41ca804d109a2184120822888f300fc58b4415861222221d3c1e111890c2624a82e102c60abc1528309099e12540b185950b26069434b847e8613294c10d877684e30e6c0d8c3b90f9d058e0d883a715ee12840b1841504e20c2443d87ef065a22121d3c163082a0e3643d87ef064621da170c4b90a2509c614e84110556107c29e8757075d06c60d8888884770e3440183210ffd06c620a816310f60cbc3f74163882a00d44a581b1035a2bdc13888f9047601d402a88b302c6077c4654271882a06c457b8035035a252c02a827106422222138c8e7116208ec549821983be23220d8c0751296014420c8017082a16542118593034a06c413888f9092a086423f42719296105402a88b303be232c0b182e08363252c02a81b106560c8423c827103be0a7415588b9116205841d34479853a0aac170816302c223241d3c3a704990b8620a8411083e08ec17084a100ee1ce20d8c94b00a2106420a84230362222410cc4b906f106c615282af1296014402a8219002e16542c981a508fe06c4510872e88a3114423c88f5063a240a23cc331063e23c2228c8db11be0c944714415882a27542284415882a104c0f98a4111cd114620a8a410ffd105620a833b083510ce46781df116d106e4ea87ee882b2224209c1a5092a0e3a123c5950b260bbc123430d87720c321cbc03f16410e5619087f0871f16542c982ef0b850bf61aa82fc871b0cbc19d88da86eb0dd440488f50646238a1bac3750ffe0cb446d4375863e0ce440142e191a20cac465429b8ab60f6211dc23b06420cac471423b91ea0cdc46d422982a62a1a113c8f911ce0c8c4064221890a120c475420f80aa252a105c2bd030908061dc84b30a9d07ae1538ba2838f0ec41c581c50756102c59f41c580a600cc1da41b986aa00a40dc8a9a832b262c4c6899503a624a20c7c32313bd05b61c183810f91059e452837882cb10ec2634157955e115a0aac2d3111504de167828305c504be08282c9127503e6112827d167903ce2198b3281d30adc5bd40e189fe114206cc2ad038e137414d820c817b110c55940938da21eb41f886cc811f10ec23e84588043111c2b1401d85162372004c0d90f99000e07080bd0af6162400182c117022d9c32a80f90042114c0048373157e207c06e80e908050026010820f0042114c07c80bd0006195420184470a3615ec2c482c117022d9c2b8812f003a) (ReplayFast.packedGroup 6 0x52615e85f480e712240dc406d855e07d2031c14900c60bbc178806d08c62bb2036c06300da11840b180730d2e0bbc176838d0376286a036c14900d906de17a898e82c71004031414982c616940a4418f8502288a0b1c1630291005e0c780e8801f005c007807103bd058e27c867a829307c40b18063036e052400b800f080201bc34b81bd06fe1a620fac001041106de35381b708ee11ec284816303ea018c1f284ed0cce1ab4166808e82c7018c1b0820108c611dc23782ef05da1a5c0b18a1b0422134c1024211802e003c200806e83770bbc17681ba840b08ec113420188ee11ec284819d0d4e0dec03183e509da1014305864f0cce2d5c35641f585de0bc422780ab06e107c62cf86a8837b0bbc17681bd12ba0c840f0c32f129d077e17782ed136226ac191892c837b0bbc17689f50166280a0ddc66b0fd906de216869c836714f41ff882280d70fcc035815083470ae40d141b185be2dc20d1c22504f609320cdc22504f60b3c132418f8bf210120b3c38108b5058e00b800f14ee0092031c0630d2d01ce00b800f00e505761698b26828f0a1c504414385a2191a060c40b08b9018e007801700e2018c06081e50285030617682ef00c611bc23b80c10cd20dd400b800f15f2051c19181d913d5051e17681d913d1050e060806305de0bb40c789e08183018c19c832d05da0bbc060866906ea005c00781d903ca279c57d89dc818327fc1968343067227e2031c063028614740ae82ef05da051c18f832b12a5018e03180c082bb0bbc17686048287050c17682ef169e257c0a4c46f08ee134a0a1c46f08ee0bbc0a4831f0285052617682ef08ee11bc4a689510656134c4a94147929a0cdc4ac4143866e134c4ac40c185de0bb4060895112ae0c744ad40c185de0bb40608329066a27da060c2ef05da27ec1918a00817310f4164831880db111439d406380c60bbc176806c81670cec564406d80da2534192894e80db0cc418f895480c70ce417782ed067e0cb44fa405787420c0202ac05507a9013e1d087f1046e28ba026c2bd0dd900be01789c313720c9c4d94045808a260c1de89b6808b0eec1dc8988805f00bc4dd832b136100be19e8325136900a626c8ba909cd009e01782fe8003290400080c1004d0006013837b0002058c0d28029092a104c46d804511f60d3c12785950b2612e4349847e808b145c0274029800221ec0148057009a223417785950b26069424d824708fe1304022404d834a0134474849b048e076c458404d82c6129c0138485099a187c516864d034a2234102849b048e013202bc02905de009c0b18595055e164c15281a51232239c102849b1052091c23f83510982086c3ba402993aa00a2022c1db118500a60148027101a204402281db0fed011630d80b90fd100a601389d50ffe0d3c27684dd06f6058c28f87c8804f000401380450052018c02b88f880c71254209880305c2018c47e4029808a009c014800102c616542c98411083e069405988db11f20b94244849502862c640368845076623fc3f883a10bb2051c350847e828f129425c84bb097e23f448088b309aa14840d18616828700040f788ca8167104c022888880ef014c1da406d8b26127c59180b280c700d427684230832059a022c04503e6106a022c00110f500a60008163008a236c47d849b00c623e40368803006a06f411881f1119601dc12088ff00522112036c06303e623e2031c51900c6200c0ec8a531165018e01a8aa91166075c2c388ca808b069420980451232126c12388bd03b2015e4ea880c808b0abc152804503b621b2022c6150c31009e00081a511e2104c48380271212126c12381db116d009e013800111e2104c4838143121a237c2428163008a22dc515806304aa097c48785210952015c48584cd0c3a18f42a783b70ca1015e242806c808b00044788143121a011446f81470366015c0a4406d89aa12041bb861e80af104c48381e1100e015c0af806c8293104c48384ad090a058c23e8848828f104c48384ad0346121417282ef02c6165421185930562106420881a50a4a11e423f890f1092130429087f108be242a0a1c00111e2104c4838593034a127c5918247086602ce2c18142808b058c02288250166242446f83550f9502ce2ca84ea808b237c0b1803b036e06ec118849f121a009c12088490a6214842b9890e804f00044788413004e241a014c4850fe214c4516846915c1009e0f888ce80030114013800102c616542c981a502ba00a424a84b906a611fc0078b01037a02cc157829d041a051c1a78692828f003c20881470c3623040ec880f0a46285453c40b38b2a143a014c02700520d3c1a880b31232081441440b382ba009c0148351016500a60ae8029017220c430d88bd03b224dc406402982ba00a4059c0010616108c20c83710c36013401d81db03e622943fb404d83b62072014c15d004e0004185816308461064059804d0292246445e84890bb600a20a4c02702c60522059c027016605740b1849b0292066c418861b1179066e0138411083e07640eb880d11a601dc23c891b0766213c1d087d4829312ac2428622809f1654280402780020c2c2ca804f11ce12540a4802711d105260a4815d8616000412741498292137402788e7092a06942c98595097211fc00781bd0376186c4588353055e10440ec87ff176a)))) (q (q (q (ReplayFast.packedGroup 6 0x652007c447001e00561c583f914560a6c429400f801a08d4051807507f200540078a6b032a160456883b0802b080c1478194801b067427c838b07f2111c00f8015001a069c5c5825f043a0a5415182a5003601c4039812d14de0f6c1b383d3086a015a039c471001a00540388307100a015e4d28bd0803706a40d2838b088e0d6c2138435134a081c192801a80ab036c4ed8022809f1f6c0c0870e808b10d4075893c806328ac04e402d834a008c0fe81e316120722015c0c114c1009e01389cd005607cc499402b805a00ac107402d804e273401a81e48057009c0ed89cc804f00c44998027130200ac0af8074805700b402a8992804f00ac4ce802d1326009c0e889a6804f015c0168993015e26bc2c589cb004e177431c839d0b02274c11c8466805b01144e5858b006224cc02289cb162226240398981018602bc4d7802d00ae269c09e804f065101ce0188933008a272c0b08074808b0f94015899d006224cc03989b7096e098c1188057015e26bc05d8053131201141ef83110bc616ec09f89811632269c13582570f3902ee018894b126501ce1318b2f092a069452284bd09a62b940fd4057806224cc05789af0b0a272c18f89b700ae27544c940578056073c4ce4055934e00ac0e8899c80630764015c031126602ec4c980730176264c02b8031126601544c08a99065a162c2c089890bba272c4e980c30b7a00aa05dc0311266225405d80b512e625ec01d805b053901ce0f489a680af00c449980551302051409d89a715322622018c03112e6015c058897a80af00c44b980af135e225413d8993091a12fc02a89810c36274405f89c106be13844db89cf06aa01cc54d831f0c4e272c51f857f00ae274a02ac141126601544e581ef03d20caa02ac141126601541db8607008a2a640f3414180aa0edc51d8a451396071402240558636015405789af1532262419685dd146a162c2c089cb13a60ce40a0839b07ed0cb605789af0b1616044e583e113a5015602a893286370c6c0f38932863700cc554420f955226720f7c9931632079e0f789a683cb079c4c940af83ca264c05781e7139907960f28933041e02bc4e681db1339079605781f3139902be0578ad3126502be0f2897b163a02bc4b941e583ca014402d81d9126507960f28993065a24cc44a831b03b307644ce41e583ca29a4499432d80a229a2195c58b134d0ca62bf89d285e303a42fc82f084bf0b5412f424384fe090a143c593050d036621880d880af00b402b40b3866602ca0f5c29f03d50c6e0008b1a853b000457d41d38542074a13dc0011605098e24a8b9e80db0a74036425f9716098a121c2d504bd010e24c8042844f0b0413d41fb848607ea110c27f0441074e1578226803b00743f281b2835719fc346867500ee06aa046c31b06e5006e0d2800d003602344b581a712da00540e98071123d06ae16881aa864f0adc0c04325864a196a142c28517350c96043867084a310f453141b58cf206d45ab41ab835206ac15d825103430684159431d90562e3a18cc4490ac10c3e02c806115750c3651581b8861306cc520801c849b089413e824c86030fac1c1840485ff041c1f6893a85fb283c54a821885eb10e415542f187da17aa177c1f70112028c5aa42ed851605a2170c55f023a2b3a167c07b0072003a15cca0f052a062a108c47304fe089423a846d0421009e246839d004d0aae2158458850f0aac14e8001049214fa007c00f14210136007804c82ab003c0aa427b801e2a720fdc00f03f509c60078b4a822b003c08a4269801e229a133c00f09f509960078af284c7003c5bb425f801e2e22127c00f0a09091e00788348487003c4104241801e299211dc00f09bd08d600788a08467003c1fd409f801e027a114c00f10a9089e00788868443003c4724219801e1bb210ac00f15d508460078266840b003c2794201801e15520fac00f16f1036e00780da81d7003c07541e3801e29d20bec00f08fd008e007802282f700dc182407782f601dc0fa800102fa1fec0f187f282fb00040f281ef113901de44481f500020a7415580770af2092a03bc1f5111205f42c280530af2104420f8077092600dc52183b5075d01de152829d05c615e403b8001055e164410085a90a2e147426882090421080620f8411075621dc4498885054a0a74171839b0f221a0418f887b082210642328001055e0a74152835f06ba0e3c10f848f04121cba0bec57903ea01dc152829d05c6106420885910556107c2c2856f04d20f740be83ab0f1e1e0c3c2878b0f1215241f4891682fb05f439a40778b0a15e410280330ade01dc2bc82a5055609a410a82010002088410c88688443107c20c83dd05560a9413488d110b622b446b825b077a1e8a10cc2351125085620f841907ba291421185110a3a0dba102c001040a227445482371071084639b866d071e1142102c233046a08e441f4201897e289a0fac17b0b0e22220bec001055e0a741038ab900d905ee0f3800110d10366067817c814b003c16a81f7044a2864052817b01b214bc0118bcf1749072e18a89fc804b003c0e5802483e3077c49881d91335077e0f981db124d06f613e8b0c8377000c1c2400f801e1a42031c2cf00c506e61688a2482cf10ec0b3406384f62c4a007c5a500c60e1400741638c5e078c299400f8d2e018c3538383001d) (ReplayFast.packedGroup 6 0x1c820b8c31707bd057e38e84530e360e140af4169881a1172089c113004504d6544813482bf0fbc558413581ca00245a980890046046c1fe82ec80630b0c21a83f901a600c422e41278176049c02a81e30269057609a80548283016c0cd411582ae2dc414f8b730232028408a81ab16bd044652c8150813f022c011404d84fe2c32015c2db03ee0b0c0ab802b009a027c0a08417141d00ae08880d70055055e1618bb681930224206811502820322009c2bb051a1782002c005002505562c98a488027004c23540058026001209ac34d1661045e3de85a50fc103e6051819481e30a2c451406d83ee0b5450c85cb108601b40e180a281bb0a24504407d8206018a03dc83b06da1092009c0dd0d56004c0b882e905d6074c217843b0b1e01ec09a8ae880f703c403e828d01f201ec2e2801303a610bc0bf80cb022e0554332411780fa03c400981d3085e0bac174858f02e210ec57483e50eb205a4351811703521a220aac07b0b8a004c0e9842f02fe032c03e843b05d60ba42d7858f02e22ba41f285c9063903e6078807d051a004c0e9842f05d60ba42c7817108762ba41f285af0ca60a4415a82b70b321a0c2a084e9036614f452380f90d1216940d487f515861a8a03ec65703a6004c21782eb05d2163c0b8843b00fa2ba2078c1d30876004c21782eb05d216bc306845b07061a2a054c53d034501ee00981d3085e05c417582e90b1e10ec204405d87162e9a009c1cf00261a92018c18301e200c40b180a900ba0682009c65f00f6004c09ac69f07de1a5203dc01300f6195c03ec3f50d2901ee0c3869507d61a8c4028135093a192201ec1c907b100c6225838b086a05d40cc8a0f05720154152807c8027004c351865f0d1e065c0e9843b0b1e00c4332869b032e074c2c7842d02ad00c6172844b007a057c065869f0062297c439403d88960b94173815d05a6082c03d8a6102aa00f44d683d11351066e54480ba832f0374355415785d60ba40b9843d15d103762d0868e80b70e4c09080dd158d004e32f8013039e0b94175869b0d4a0e0421c842d00b6032c073869f02ae0e9202dc05b0cee0216161818480b7073c352842d08720e0417282e90109013616d809f032d00c617282eb05d210ac0d640138cae076408380130cb2042432e82d7142d004e0ec81a5020e042400981030cc21a1416b8aee80270af408381030026117421a81d10cc5004e081810700260af407880390cc6062c16980308027040c083810900262b2c33240138206004c0268bb10cc5004e081801300ba016c0ed80fd03361a1a0edc2e505ce26a41d489b283b3074c17382eb08720f0c2fb85e905ca2eec34a415f857a0b4c0af41d3839e1a920d2c1cf0d4a06940ec8399076e074a0ecc42b087e163c17582e915d1074e0e784031101074616980311599021604283570bda2ada0d2c1a5039e0bac17386a50d56199421c82ab0c1617cc1e18103152106960e782eb05d205cc2208107034a17ec2da85cd03260a4c300842b0d49073e2d3868e8393184c1b6844c838f0ef431d417b935a05ec49741ad8be20e920d5c0d7022906a62c782eb05d210fc2ea862a834f089413e8814834b0bac1738107078506862258b3e82a3019c13b8150832b07dc14b822b0412287401dc03b004506065e387d682fb059c2fc83268037005421a8175003505be00a8447086a05d41fc838b07b2006e18b807715060d2c1a6801a82cf10b40b340f7804603dc07e80891765034e161818a819f033c0b786b101a61b620b7c0cd01a21c12067c6f90d8a033c3c8401b8356006a0b1c1ab059d05860d5821082bf06ac17e40a583560292026c1ab009905560d5815482b306ac1134145835607ea08ac1ab022905060d58268827f06ac133413b83560992075c1ab048503860d5824e81b706ac12340c383560902060c1ab047502fe0d58234817706ac119409f8356027a057c1ab044102a60d58218814706ac10a409d83560812039c1ab040101560d581f4808b06ac0be40238356008a018c40b14c1007e0818b7c803709c4022400f87160fe4537862507b5003627c8015088e0034007838b07f2087400d8a2b00622cfa00dc21d07f2157c16a8a6f043e293c0f58299055a0abc00d401587160fe422383150535003e05480a3001a003c06d83f9088e007c2af801500e60fe402a80db02de00d401b816907ae058c2b581c680e715b42ba83b114d207c200fc0a90146003400780db07f20e2c2238a6f07b2202c54680310046007c0ac80578b0e07c200fc16f13aa00dc1d8857914d5006e0ff8ba1045209c4268858c801f01dc00f8213088e0fe4007855f14de098412e838b07b20d7c18a82d50152028c006801b0b4a01cc55e8057034101ce5d084d102fa145c0704057957a163452384970a6a07ec162401f87f20e2c007855f00ea111c1ec8315001a0b5427c821b054e07fc138852903a613440f8400f888e005400683f90716003c1af807507220a6c0f884e109a203840be400f803e1694007401f815206741c583f9088e290402b8a6f003e0f6a02bc25314720ec429e8b0e803f0c5400683f90aa60f5c00f83b1007e08d410181ad16862af200fc5390a7a07ec595401b87160fe42238175086a01140758a8306d60eb41a583d9053609b2007c19d088e005403a83f9001e094c5378a6b0aea)) (q (ReplayFast.packedGroup 6 0x89413f88af027d00f61c583d900c229ba00ac015028900661c28309003100ee2d4844b07f20e2c01e403787021c22017c5c1009d005e0178007002e00dc00683f90b3e1c8c385838b088e1dcc01d860b0e621c8201dc11508b5005e0038037002e00bc03b8453086e0ff44ec859f088e1c8c08a87af08b618442f487c50b1e1eec1f788831372220428d851d0a2a27144e189c709aa01bc25389b306b20d7c2138979070e13bc05a8ae90c620d1403c82f7069100de01788f30ee1005e01d804900ee16242bd85850ae20f9401780070b3e111c2298437006e0dec28d84050c16282c1e6805507c6107400b80bd0e41005e373878f002e1c0a02ac1030f8a2e3c390403781f601541c1803707a20e0c4be89bf1342261411b813d0d8d015607d8453019e25f41c08180807701242c28571000e114c0178077088e10dc04280890a360154530819907c60a5415080a701420e4c106803b041101560bb8447079e0d341ad8055141e0a541508751041902260448383006f26c44dd803706420c144d54037936226ec190832f135600dc496408981f6033c08a897c810b05dc22383d10792044c0cc4049800e00bc04980fb12fe0124067851d138601bc4d9831706be25e409980b10a4625c2037c321065e05ea024c0fb12fe26e41c180ce805f114c223802f010a040c003804900de04740b685a916ca1c2c38a80b90ed1021618c85a880df114c1fc80310b522d94385810302da1ad421e845b0c16183450585c1015a064a00cc253141a04b4037801913c501261fc838b0b5200f62ab803c8063114c018402f805e0ff4024405182f22e0a025c985076e009c1ef8a310096265a024c4530b522d94024404b809612d412d854d0c8a17440df404988a60e140b689b90eee0fbc3be402f95b600bc00380510b1215ec2b28027076e165c12a854d0c8a174c07d804908a605b41c2897d130a26fc4d0813d046e09e2024c5850aca009c1db859704aa153432185e7088e23dc2c883d10796114c0b68385086e21f44dd89b1084e12a41b48313009225da028c0fb08a605b41c2897d13720144067402f800e114c2ab802701f605b41c2897d019e10dc0178051137216142bd8589010a26fc4d0898504b21b02042c253060a0f440ad80b280a30fbc1fa86e0805f21f42c8861310760724548836914660f3c01789b914aa0c7c4d54031870a05b44dc400780620b0c00384350ce60c6402880e7020a02240c6405186320fe42ab844907160f64030843516c619cc161805101be03da028c2c308b9001e0188557000e0ff44058051159e061c18b818880f710f45e240518062155c003880b0236027c08183fd0362167c229805101c6054c08281e316aa0e140b68a5f177e025c49689ab1372064419c872680a300c42ab80071016046c04f8084807f05b40af871e800f00c42cf85570892114c0288007007e0e140b6807b00c2030c0458b1f00de25f44dc892d055226aa061c03100a2001c01f808480f70b0c1ec81850726190402c809e807f167c2248453018a071401f8061013e0e140e48a39016e0db447b403f8b3e155c22483d90306058c1c28640800f00c40288b650b3e0b0c22983d1000e0e140c2814108ba0c3c5428aba800f01441e8803116ca167c22981c5000e2c7c1c2816d125a26ac4d883230ed9001e06283d116ca167c229803f01a60e141878abb1472001c09380fc807f07140628b6505be161406181290b1200fc0e681d480a300c45b2859f0aae11241618453070a066c0288185011605a403d8317150a01bc048416982d20f8a0cdc44907be061c1ee83170335014601885570b3e1124229838502da014449685850b120d8c4dd4051954a0c5c028864107c5066e1c98188824f09fc0cd40c3824e030a0cdc2d90aca0b0c0ba8a8903da2c4c0fc812b0246008a0cbc3810f65065603a80028313027c0694187881a2c2a0c1c40d01a5010e40b804282ff000411e40b392ba02cc0f089f482bb0fbc3bb4141811205020acc3150ab60f7a0a0c08b00a9020e207808282770e141b9411386d60f8a07ac11d0379006e1c5801b01e9041608d8112813f022404f403180621f12035c42d0fb50176051814509a2128a020c2c3081a0e4c069845d011603f2018c03100822f2c1fc8115087a116c02e860a8083010401887dd02fe182c505864f0cf22e3c31d8b57012e1504276806b020a04561c187aa80d71f740bf860b0c9e2d5c276863b0a82282c5c781030cf2025c30785bf0c2217a403586d50f7603441f88150820b040c020803102ea114c5448ae5022a04144fe831700de04ec03481bb125904ee3b680af0f2d045635d811513fa0bbc18b840f02b1045635d81cb0b3a13dc0a2406b8f121b0c3c389fd06161e1417b8bba80831f1401882c303121f74166843d008201ac5c784590b661dc4081860b0a8207dc3278acf117606d416a8a2a80d70b0c0c487bb07de1eba020ca0b0c16059c3da4031822a1c843e2806b00620b0c09d808b151206143c387890d8600cc020878500d22aaa09dc06b0062016c0c3878880b7112c02d81410276060c0ae418788961e1c36183f1060a1e1403482f7135a24ac037815b00a206620c1c2a1152a078a035c03116ea2efc0bf860f0b7e1b543dd879b01a209cc03587ae82ff10ec0b384590f620fc43674115822a) (ReplayFast.packedGroup 6 0x1f43b5405980a61d9402c877080bb16843b8405b8c1a010202cc2d314410156315879a800f1e4c00386c680a7006435f405187021b72027c103012901361128b2c801f110c0b9858f001e1cc2022c2bf00d9010e41386ca80631adc37386e3021e1b2a00ac273002a1ff2016c3ed08760b2c2a4802d080e16ca00cc00700321f62016c62b0212014a00cc0070b4a1ed200ac0cd0299001e00a842d000e114c1c0802d0032045c21c83ed08ae182c2f9859f0ee202ac283819f1542040c2a083c7061604ea016c019008a0054003872107da041c3b88559154204c42b889868033168400ac0190f8a00643a6802d0032001c08b81670c16193c315879b000e10b401882d702ce183c2df82c3000e045c1f6844f14c22a54081811f013e06140658015029500b60038019022e1efc021842d07da1164305864f0c56183c2df804d0f360b5c13f8225115e0afc0bb88b500e62c4c08f8125020617f4033814b01962d34124853d050e06bc016807e809b1e340be8700808710b4018c043022d006601880070032045c2d2804d085a10e41f684590c1e16fc3d3810900a100663b18381085a00fc21c83ed08ae169400c80dd0efd006630685c100321c3a018c04f0061014e2a483c4809f001c08b842d08760fb422c860b0c9e18ac2d287a5009b0af409b4031808a00c4378842d08760fb422c860b0c9e18ac30685c1010e014c07980d901961d0c054875c80631694018804508760fb421684550c16193c31585a50f4a0aec09b4045800e045a021c721059a0bfa01dc0af05620152011c55f05aa05d4160827f00720894572804d00761544022812301d62dfc0778023049607f40214007800e013c3da405180ce09d40a7404f800e16943ec400f870e17fa003c04f033a001c37280070b4a1b52003c00716ca013a003c05b00b205b402c80030ec20164027842d087a116c305864f16ae18ec2a084ed0006182c5058679012e2e3c081843d085a0144026826f088e1cf400780070eb5016e001871280b3000c02bc5a50e9900861fa800d0fa10006000802080ab09fc01a40538ffa1cfa028c60b1416298c3d2404f80061cca025c5a50ee1007e3278a0b088e02f45c7863b083a007a024c0e30355010e122817e80830f9c17a403f8006045a01cc2d502c100d615f80a480630df43e9402987ea1f4a002c2fb05f20012013ca0f0542020c15c402595ca14ec022402183ee070401080250565008611681c301f100663ed83270f29000e00185a5003216242c283fd00ea114c1c2816d13e5006600185a500320aec229802903ee03741688021051a00d40138039007e01041b2844710ce0a6c2108030807307dc2af811d101605ac05f803917590106001802908a600642d2802105760b4401a8027007e0a34223816d0722010410b885314a2107414d4041837206dc594849501c100fe1b6830c806b07dc5a08071006a28f2013c38502860a3416880b7004e157c170811d101623840b5803901fd009e0a182d103ee2a5c515811b12e90086001802905a203740fb82bb00ea00fc17181370ae606740138057042e28ac010402786be111c013842107b100fe08081430986288c1418573149e2362014c0030b4a114c014803f0eb20a34466816d070a0a1448889a1125a07744cb403f8052000c15d807500820d7c01f804307be15bc179404180ea00a400185a5057600fc02180330081010e171813705a62832020c0411222186454f4041965206dc2b78495162a0f7a01fc00300ea0a0c2c3891103e100a600185a508a60e140148003051a1694142891102da26840eb8996807b18a44d1402980ea000c2d28453007d006e21686de8033000c2d28453070a000c00c82bb026e04d406e801b0b0a05b44dd890500ea077a00dc45300060064014828905762a2402d8137026a037448280750122006c0b6856f149a2682014c2bb05122a2402d8137026a111c06e85a115ea062c014840d081e1674506803d062e0d7c5398bd080372a1402c8170803305d400182bb0032006c0fb82d1144604dc2b98589051a009e223802700ee0aca01dc1c102562a8a018c41f045e0aca00dc00300620aec53e84351452027c1fc801b02de017c029856f0ae62ca2018c003057604dc3be803b07fa0574018403b888e00cc0018019177e0aec2298717008210f422d860b141600ec17182c700f6064c04b8103007a0c5c539803f870a024201ec3e30ae20f6a01dc4470ae616242c38a0707b229ac4ea81f080670e043bc4027845e0f641ee8317018d006600182d3089629840a0820b05762a543ac812101ee114c019838517a1005e15b8700802b01a43d7400781a20fc40888456800700540018006802b2b6c5b280078032001c00b802701da03c45728014804f005c003801907fa015414583028033001c0ca8016800f114c2d480070e16155c2cb8197002e114c1c28027003206c402783090096010c081803f01721e62013c557004e165c00b8231076e15ec2c289bf1376148425484830a9614b431f40198aae112400b8ae5000e114c018809300760c6401e80490031000e00b800709ee2b9404e81f708a6111c0068003028a10dc59c805d0ab60c5403b8a7106f2014405f405d87fa065202acae5057e111c02e815909ea0c5414d8119023602041a0851b14ad013e0d385a88093))) (q (q (ReplayFast.packedGroup 5 0x16025872b00921dec020811702ce182c5058b8f00660b34216807b01aa059425785410032150c1df83c10d7e05cc216843d02ce182c00f858f15d20d1c5058b8f021a043c081860d0bde026404d805d02fa1dc433e86f70ed61f9c140826b0efa186400283a5006208dc4cf4049808e1e02008c0110071011e2d0859f0f85010e2e0805a8083000c01c403d807e00e2013c60b06021c1a008c03d01ae01240138011013d00f60ab80c1053e0b0c0c280c908b9009e22780e301ae012405d8026806b09f401a403187ce00c200cc139003100e602b875e804b10f4037845880470e14046401f9416193c0e38b8e803b2e643dd400f8f8a043c3cd40098462014c00d801d0011002e38c872d0c561ca2004c19d0012006c01e800b0e410026004800f00be167c011400f803600f4072800900be0a2c01c85a5004a1d243a0874f001e0fbc3a2400f888e0b2433783fd087a116449d881b0b66023c30586110206011c08580990a8e1514007801f0bd205ac26b830b0e8e04540328745000a0d1201cc0e5058205d411282d500d20932004c01b007a10a407280090b42009408b8039047e10f422c860b1416209c3cd403985ba164414580e5058205d41128039049a2dfc0364009803600f40ce84290516002408b800b0082182c50588270f8a2e743cd404180821ee2011c03d022e067400d800b0e9e014416685b3021e24ec2a080430e81002e14580e504162e44005804d00cd002600d83fd00c6006c01e802300120a2c072819d04162e44033cac516b1018e21e8453032e116c3058a0b0c9e1f141668b8f0b3605945b6867880bf10ac3ae40518e920f9c3a54043820606f2012c28b15ca0ff42ab886b0a0613f406d80250922163201ec043087a276402f84590c16006c1458063007a045c028822500ce0b54463874e80cf089416888c70ec5014621e806708b100f60318043087a276402f84590c16006c14583fd00a21d0c01e876280c7010c21e89d900be11643058a0b16ca045c41385a10ab21d02028c55f01e9010e0ce871280771e8431587de806310ac02083890745006e038823100ba00ec00c80710036167c0018030803701c401f84390032018c028801b08b6182c50580430d6d01c600c86b88063018c018406f972e1832036c537045101a62a880ea80cf182c32787430c561d8a031c231033a0172030c3eb0db5017e3a983ef0eb901763b2805380a601643b8805d0b4a1ccc030842f0f021c5c01f8033059a10ec087816508b615043058a0b00bd018639987810e2e018c030803e80c71bdc3f3877c80c30f9c21582cd021e24ec2d981030a82018c3b5405f971e) (ReplayFast.packedGroup 4 0x960078019000a0adc21780470dce0bc40668117004a2e1c3964019801e000400c86b2805f288c002400f801e005a013c00503ee000437588bb004d005e0158041002d00ae0008700802f007c0008017008e00f42f5802f0c19008e0238ada803b000402389d9003a008c21d84590c16183432785c1005600f45cc803a80570004011801d0dfa00044ec843b08b2182c327862b0079007600089d9004610ec22c860d0b8200ac0748033001e00044ec80230876116430685c1003a00ae00080230e1a00ac00089d90876116430785bf0c1a17040218032805700e40008005031e1c02011c01f008e00f401887de803f000400f4011857622ec005cb450015003e002818f0071000600c80010daa169437280018002001401c802b00221c82000c03d000210b4007810f0f3e05245e58000801f0004023806a8003000401c8005007a011c009800e800300e40028001007a012408787a5009200f41668439000a00e40fb800308a60b540a4819708b601ec06a860b012e13b411181c10386008a000c2c302ea0bbc27c81f705aa055451281c30002028c1044049800a011c3e28011802600e2002c049000a0164008817d0ef5004637b8019000a004435f404381a20542019c0330d6501060be87b480672e64370403180862e6200fc0470e1d)) (q (ReplayFast.packedGroup 3 0x10ec000842f08b218342e080e9087610bc22c860b0c9e1b2c315803f0d710006005801d001e000c00080050d661bf40168117002210140068036802300041fc8273059610ec305860f1416193c2df82510b321bac2a08707009e2eba005c00f0006007c2178005008e1b9c3d48015025e040c0cf872c800700140238039007a000c0fb80170bd6182c327800b004a0b440084025807a005c2f5860b0c9e0154005c017007a17ac305864f141600e4001804700320aec3d488270015006602387c4802f007c015803905760014168803d168a009a007c017001e0064012842f0876116430685c101d20a0c0028a230d71) (q (ReplayFast.packedGroup 2 0x51c00387210002006c01e8009000a051c087879b008a0ac401a40078002006c00281470045000e000801b000a051c00c40018002001c002803900261e34000c00100060014005803f022e003435c83f10041003601486b880170fb403040038072000c146802e8007000401e83eb0f5d000600780030016) (ReplayFast.packedGroup 1 0x30f86168c00040038b4e000600085a50005000600087e280071f04000c005033a000c000801b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16723 : (runProg 6 (evenMask 217) (s16723,get4 s16723 0) p16723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h62 h72 h80 h84 h100 h102 h103 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u23 := (R u24 (R u20 (R u8 Z1207 8) 20) 24)
  have u22 := (R u24 (R u20 (R u8 Z1213 8) 20) 24)
  have u32 := (R u24 (R u20 (R u8 Z1218 8) 20) 24)
  have u56 := (R u24 (R u20 (R u8 Z1220 8) 20) 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s16723 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5994,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1127,Z7769,Z1127,Z1127⟩,(R u124 Z2287 124),Z3735⟩,⟨⟨(R u65 Z233 65),(R (R Z6321 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1445,(R u49 Z2523 49),Z4442⟩,⟨⟨Z511,Z6596,Z511,Z511⟩,Z1737,(R u103 Z2830 103),(R (R (R Z5146 u32 32) u62 62) u126 126)⟩,⟨⟨(R Z695 u16 16),(R (R Z7200 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u8 Z2045 8),(R u124 Z3093 124),(R (R (R Z5586 u23 23) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6062,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1199 u88 88),(R u109 Z2324 109),Z3799⟩,⟨⟨(R u103 Z341 103),Z6366,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u93 Z1490 93),(R u113 Z2558 113),(R (R Z4668 u62 62) u126 126)⟩,⟨⟨Z551,(R (R Z6733 u16 16) u80 80),Z551,Z551⟩,Z1821,(R u49 Z2895 49),(R (R (R Z5266 u32 32) u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7436 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2156,(R u128 (R u124 Z3297 124) 128),(R (R Z5691 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6196,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1347,(R u45 Z2395 45),Z3855⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z6432,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,(R u93 Z1532 93),(R u113 Z2613 113),Z4979⟩,⟨⟨Z574,Z6811,Z574,Z574⟩,Z1837,Z2999,(R (R Z5443 u22 22) u32 32)⟩,⟨⟨Z979,(R (R Z7466 u16 16) u80 80),Z979,Z979⟩,Z2209,Z3452,(R (R (R Z5745 u32 32) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6268,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1400,Z2466,(R Z4211 u32 32)⟩,⟨⟨Z495,Z6542,Z495,Z495⟩,Z1604,(R (R Z2757 u22 22) u56 56),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨Z606,Z6869,Z606,Z606⟩,(R u103 Z2011 103),Z3038,(R (R Z5505 u22 22) u56 56)⟩,⟨⟨(R u20 Z999 20),Z7532,(R u20 Z999 20),(R u20 Z999 20)⟩,Z2240,Z3642,(R (R (R Z5858 u56 56) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6004,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1143 u88 88),(R u45 Z2312 45),Z3756⟩,⟨⟨Z281,(R (R Z6328 u16 16) u80 80),Z281,Z281⟩,(R u124 Z1452 124),(R u49 Z2528 49),(R (R Z4507 u62 62) u126 126)⟩,⟨⟨Z522,Z6612,Z522,Z522⟩,(R Z1762 u100 100),Z2835,(R (R Z5161 u56 56) u102 102)⟩,⟨⟨(R Z720 u80 80),(R (R Z7305 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u45 Z2084 45),(R u128 (R u124 Z3097 124) 128),(R Z5601 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6080,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1287 93),Z2329,Z3817⟩,⟨⟨(R u103 Z345 103),Z6392,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u93 Z1494 93),(R u49 Z2577 49),(R (R (R Z4716 u56 56) u62 62) u126 126)⟩,⟨⟨Z557,(R (R Z6782 u16 16) u80 80),Z557,Z557⟩,Z1825,Z2942,(R (R Z5301 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7444 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2177,(R u128 (R Z3314 u126 126) 128),(R (R Z5707 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6204,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1354,(R u109 Z2420 109),Z3866⟩,⟨⟨Z455,Z6496,Z455,Z455⟩,(R u29 Z1565 29),(R u113 Z2617 113),Z4996⟩,⟨⟨Z581,Z6832,Z581,Z581⟩,(R Z1894 u39 39),Z3018,(R (R Z5457 u22 22) u32 32)⟩,⟨⟨(R Z985 u84 84),(R (R Z7471 u16 16) u80 80),(R Z985 u84 84),(R Z985 u84 84)⟩,Z2217,Z3462,(R (R (R Z5757 u56 56) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z6296 u16 16) u80 80),(R u8 Z159 8),(R u8 Z159 8)⟩,Z1409,(R u49 Z2496 49),(R (R Z4314 u22 22) u23 23)⟩,⟨⟨Z499,Z6552,Z499,Z499⟩,(R u49 (R u1 Z1678 1) 49),(R Z2782 u126 126),(R Z5062 u32 32)⟩,⟨⟨(R Z614 u80 80),(R (R Z6886 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u103 Z2019 103),(R u128 (R u124 Z3079 124) 128),(R (R Z5528 u23 23) u56 56)⟩,⟨⟨(R u20 Z1003 20),Z7590,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2244,Z3656,Z5960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6016,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1147 u88 88),(R u109 Z2316 109),Z3761⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z6336 u16 16) u80 80),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u29 Z1468 29),(R u113 Z2550 113),(R (R (R Z4548 u32 32) u62 62) u126 126)⟩,⟨⟨Z539,Z6630,Z539,Z539⟩,Z1789,(R u128 Z2871 128),(R (R Z5211 u22 22) u32 32)⟩,⟨⟨(R Z746 u16 16),(R (R Z7405 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u109 Z2121 109),(R u109 (R u93 Z3147 93) 109),(R Z5610 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6148,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1307,(R u45 Z2336 45),Z3824⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z6412,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,(R u93 Z1498 93),(R u49 Z2587 49),(R Z4911 u100 100)⟩,⟨⟨Z561,(R (R Z6787 u16 16) u80 80),Z561,Z561⟩,Z1829,(R Z2970 u60 60),(R (R (R Z5422 u22 22) u23 23) u102 102)⟩,⟨⟨Z927,(R (R Z7453 u16 16) u80 80),Z927,Z927⟩,Z2186,Z3326,(R (R Z5718 u32 32) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6224,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1358,(R u109 Z2424 109),Z3881⟩,⟨⟨Z475,Z6508,Z475,Z475⟩,(R u93 Z1581 93),(R u124 Z2665 124),(R Z5005 u32 32)⟩,⟨⟨(R Z591 u16 16),Z6841,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1937,(R Z3024 u60 60),(R (R (R Z5464 u22 22) u100 100) u102 102)⟩,⟨⟨(R u20 Z991 20),(R (R Z7484 u16 16) u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,Z2224,Z3506,(R (R (R Z5772 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z6308 u16 16) u80 80),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,Z1413,(R u113 Z2510 113),(R (R Z4334 u22 22) u102 102)⟩,⟨⟨Z503,Z6572,Z503,Z503⟩,(R u113 (R u65 Z1704 65) 113),(R u103 Z2816 103),(R (R (R Z5100 u22 22) u62 62) u126 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6939 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u103 Z2025 103),(R u128 (R u124 Z3084 124) 128),(R (R (R (R Z5540 u23 23) u32 32) u62 62) u126 126)⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z7699,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,Z2255,Z3710,Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6046,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1195 u88 88),(R u109 Z2320 109),Z3767⟩,⟨⟨(R u8 Z302 8),Z6350,(R u8 Z302 8),(R u8 Z302 8)⟩,(R u93 Z1486 93),(R u113 Z2554 113),(R (R Z4608 u56 56) u102 102)⟩,⟨⟨Z545,Z6656,Z545,Z545⟩,(R u103 Z1810 103),Z2878,(R (R Z5256 u62 62) u126 126)⟩,⟨⟨(R Z772 u80 80),(R (R Z7416 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2136,(R Z3234 u64 64),(R (R Z5659 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6180,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1327,(R u45 Z2383 45),Z3847⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z6424,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,(R u93 Z1527 93),(R u113 Z2602 113),(R (R (R Z4964 u22 22) u62 62) u126 126)⟩,⟨⟨Z565,Z6799,Z565,Z565⟩,Z1833,(R u124 Z2986 124),(R (R Z5434 u22 22) u102 102)⟩,⟨⟨(R Z931 u84 84),(R (R Z7461 u16 16) u80 80),(R Z931 u84 84),(R Z931 u84 84)⟩,Z2197,Z3390,(R (R Z5734 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6244,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1370,(R (R Z2458 u16 16) u64 64),Z4123⟩,⟨⟨Z488,Z6534,Z488,Z488⟩,(R u93 Z1592 93),(R u113 Z2708 113),(R Z5014 u100 100)⟩,⟨⟨Z599,Z6850,Z599,Z599⟩,(R u103 Z2004 103),(R u124 Z3032 124),(R (R (R Z5477 u22 22) u56 56) u102 102)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z7495,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,Z2236,Z3632,(R (R (R (R Z5812 u56 56) u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6314 u16 16) u80 80),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1436 u32 32) u60 60),(R u113 Z2514 113),(R (R (R Z4364 u22 22) u62 62) u126 126)⟩,⟨⟨Z507,Z6580,Z507,Z507⟩,Z1729,(R u103 Z2823 103),(R Z5117 u100 100)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u103 Z2029 103),(R u128 (R u124 Z3089 124) 128),(R (R (R Z5555 u23 23) u56 56) u102 102)⟩,⟨⟨(R u93 Z1076 93),Z7735,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u124 Z2271 124),Z3722,Z5986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5996,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1128,Z7770,Z1128,Z1128⟩,(R Z2290 u100 100),Z3737⟩,⟨⟨Z244,(R (R Z6322 u16 16) u80 80),Z244,Z244⟩,(R u124 Z1446 124),(R u49 Z2524 49),(R (R Z4463 u62 62) u126 126)⟩,⟨⟨Z512,Z6604,Z512,Z512⟩,(R (R Z1759 u100 100) u102 102),Z2831,(R Z5147 u32 32)⟩,⟨⟨Z714,(R (R Z7298 u16 16) u80 80),Z714,Z714⟩,(R u8 Z2048 8),(R u124 Z3094 124),(R Z5587 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6070,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1200,(R u109 Z2325 109),Z3810⟩,⟨⟨(R u103 Z342 103),Z6368,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u93 Z1491 93),Z2574,(R (R Z4687 u62 62) u126 126)⟩,⟨⟨Z554,Z6742,Z554,Z554⟩,Z1822,(R u113 Z2921 113),(R Z5267 u32 32)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7437 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2157,(R u128 (R u124 Z3307 124) 128),(R Z5694 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6198,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1348,(R u45 Z2398 45),Z3856⟩,⟨⟨(R u1 Z408 1),Z6436,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1534 93),(R u113 Z2614 113),(R Z4980 u32 32)⟩,⟨⟨Z575,Z6812,Z575,Z575⟩,Z1838,Z3011,(R (R (R Z5452 u22 22) u62 62) u126 126)⟩,⟨⟨Z980,(R (R Z7468 u16 16) u80 80),Z980,Z980⟩,Z2211,Z3454,(R (R (R (R Z5748 u32 32) u56 56) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6284,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1406,Z2472,Z4227⟩,⟨⟨Z496,Z6544,Z496,Z496⟩,(R (R Z1653 u80 80) u88 88),Z2764,(R (R Z5045 u62 62) u126 126)⟩,⟨⟨Z611,Z6870,Z611,Z611⟩,(R u103 Z2012 103),Z3043,(R (R (R Z5508 u22 22) u62 62) u126 126)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z7546,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,Z2241,Z3644,(R (R (R Z5864 u56 56) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6006,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1144 u88 88),(R u109 Z2313 109),Z3758⟩,⟨⟨Z290,(R (R Z6330 u16 16) u80 80),Z290,Z290⟩,(R u124 Z1455 124),(R u49 Z2530 49),(R (R Z4515 u32 32) u100 100)⟩,⟨⟨Z524,Z6616,Z524,Z524⟩,Z1765,Z2867,(R (R (R Z5163 u62 62) u102 102) u126 126)⟩,⟨⟨(R Z721 u80 80),(R (R Z7398 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u109 Z2110 109),(R u124 Z3098 124),(R Z5602 u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1292 93),(R u45 Z2330 45),Z3818⟩,⟨⟨(R u103 Z346 103),Z6406,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u93 Z1495 93),(R u49 Z2578 49),(R (R Z4731 u62 62) u126 126)⟩,⟨⟨Z558,(R (R Z6783 u16 16) u80 80),Z558,Z558⟩,Z1826,(R (R Z2967 u60 60) u62 62),(R (R (R Z5308 u56 56) u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7445 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2183,Z3318,(R (R (R Z5708 u32 32) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6206,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1355,(R u109 Z2421 109),Z3868⟩,⟨⟨Z459,Z6500,Z459,Z459⟩,(R u29 Z1566 29),Z2626,(R (R Z5000 u62 62) u126 126)⟩,⟨⟨(R Z587 u16 16),Z6833,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u109 (R u103 Z1911 103) 109),(R Z3020 u60 60),(R (R Z5458 u22 22) u32 32)⟩,⟨⟨(R Z986 u84 84),(R (R Z7472 u16 16) u80 80),(R Z986 u84 84),(R Z986 u84 84)⟩,Z2219,Z3465,(R (R (R (R Z5759 u62 62) u100 100) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z6298 u16 16) u80 80),(R u20 Z161 20),(R u20 Z161 20)⟩,Z1410,(R u49 Z2505 49),(R (R Z4316 u22 22) u23 23)⟩,⟨⟨Z500,Z6560,Z500,Z500⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2785 u102 102) u126 126),(R (R Z5071 u62 62) u126 126)⟩,⟨⟨Z615,(R (R Z6932 u16 16) u80 80),Z615,Z615⟩,(R u103 Z2021 103),(R u124 Z3080 124),(R (R (R Z5530 u23 23) u62 62) u126 126)⟩,⟨⟨(R u20 Z1004 20),Z7598,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z2247,Z3668,Z5964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1186,(R u109 Z2317 109),Z3763⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z6340 u16 16) u80 80),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u29 Z1476 29),(R u113 Z2551 113),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z542,Z6632,Z542,Z542⟩,(R Z1791 u39 39),Z2872,(R (R (R Z5220 u22 22) u62 62) u126 126)⟩,⟨⟨(R Z747 u16 16),(R (R Z7409 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z2122 109),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5623 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6172,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1321,(R u45 Z2338 45),Z3825⟩,⟨⟨(R u8 Z357 8),Z6416,(R u8 Z357 8),(R u8 Z357 8)⟩,(R u93 Z1499 93),(R u49 Z2589 49),(R (R Z4919 u62 62) u126 126)⟩,⟨⟨Z562,(R (R Z6791 u16 16) u80 80),Z562,Z562⟩,Z1830,(R (R Z2972 u60 60) u62 62),(R (R (R (R Z5429 u22 22) u23 23) u62 62) u126 126)⟩,⟨⟨Z928,(R (R Z7454 u16 16) u80 80),Z928,Z928⟩,Z2187,Z3328,(R (R (R Z5721 u32 32) u56 56) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6226,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1359,Z2435,Z3882⟩,⟨⟨Z478,Z6512,Z478,Z478⟩,(R u93 Z1582 93),(R (R Z2677 u84 84) u100 100),(R Z5006 u32 32)⟩,⟨⟨Z593,Z6842,Z593,Z593⟩,Z1940,(R u124 Z3028 124),(R (R (R (R Z5471 u22 22) u62 62) u100 100) u126 126)⟩,⟨⟨(R u20 Z992 20),(R (R Z7486 u16 16) u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,Z2229,Z3587,(R (R (R (R Z5784 u56 56) u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z6309 u16 16) u80 80),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1416,(R u113 Z2511 113),(R (R Z4336 u22 22) u102 102)⟩,⟨⟨Z504,Z6574,Z504,Z504⟩,(R u113 (R u65 Z1705 65) 113),Z2817,(R (R Z5104 u23 23) u32 32)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6944 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u103 Z2026 103),(R u128 (R u124 Z3085 124) 128),(R (R Z5541 u23 23) u32 32)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z7712,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,Z2257,Z3716,Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6050,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1196 u88 88),(R u109 Z2321 109),Z3773⟩,⟨⟨(R u8 Z305 8),Z6358,(R u8 Z305 8),(R u8 Z305 8)⟩,(R u93 Z1487 93),(R u113 Z2555 113),(R (R (R Z4615 u62 62) u102 102) u126 126)⟩,⟨⟨Z547,Z6664,Z547,Z547⟩,(R Z1815 u100 100),(R u128 Z2880 128),(R (R Z5258 u32 32) u100 100)⟩,⟨⟨(R Z773 u80 80),(R (R Z7417 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2150,(R Z3235 u64 64),(R (R (R Z5661 u32 32) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6182,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1335,(R u45 Z2385 45),Z3848⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z6426,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,(R u93 Z1528 93),(R u113 Z2603 113),(R (R Z4968 u23 23) u32 32)⟩,⟨⟨Z567,Z6800,Z567,Z567⟩,Z1834,(R u124 Z2987 124),(R Z5436 u22 22)⟩,⟨⟨(R Z932 u84 84),(R (R Z7462 u16 16) u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2198,Z3413,(R (R (R Z5736 u32 32) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6252,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1380,(R (R Z2459 u16 16) u64 64),(R Z4130 u22 22)⟩,⟨⟨Z489,Z6536,Z489,Z489⟩,(R u93 Z1593 93),Z2731,(R (R (R Z5019 u62 62) u100 100) u126 126)⟩,⟨⟨Z600,Z6856,Z600,Z600⟩,(R u103 Z2007 103),(R u124 Z3033 124),(R (R Z5490 u22 22) u56 56)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z7516,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,Z2237,Z3633,(R (R (R Z5816 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6316 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1440,(R u113 Z2516 113),(R (R Z4380 u23 23) u32 32)⟩,⟨⟨Z508,Z6584,Z508,Z508⟩,Z1730,(R u103 Z2827 103),(R Z5127 u32 32)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2030,(R u128 (R u124 Z3090 124) 128),(R (R (R (R Z5557 u23 23) u62 62) u102 102) u126 126)⟩,⟨⟨(R u93 Z1077 93),Z7741,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2272,Z3724,Z5988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z7776,Z1140,Z1140⟩,(R u45 Z2297 45),Z3739⟩,⟨⟨Z247,(R (R Z6324 u16 16) u80 80),Z247,Z247⟩,(R u124 Z1449 124),(R u49 Z2525 49),(R Z4471 u32 32)⟩,⟨⟨Z518,Z6606,Z518,Z518⟩,(R (R Z1760 u100 100) u102 102),(R u103 Z2832 103),(R Z5150 u100 100)⟩,⟨⟨(R Z718 u80 80),(R (R Z7299 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R (R Z2082 u72 72) u100 100) u102 102),(R u128 (R u124 Z3095 124) 128),(R (R Z5598 u32 32) u100 100)⟩⟩,⟨⟨⟨Z35,Z6072,Z35,Z35⟩,(R u93 Z1281 93),(R u109 Z2326 109),Z3811⟩,⟨⟨Z343,Z6378,Z343,Z343⟩,(R u93 Z1492 93),Z2575,(R (R Z4703 u62 62) u126 126)⟩,⟨⟨Z555,(R (R Z6779 u16 16) u80 80),Z555,Z555⟩,Z1823,(R u113 Z2933 113),(R (R Z5268 u100 100) u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7438 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2158,(R u128 (R u124 Z3308 124) 128),(R (R (R Z5703 u56 56) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6200,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1350,(R u109 (R u103 Z2410 103) 109),Z3857⟩,⟨⟨(R u65 Z434 65),Z6440,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1552 u126 126),(R u113 Z2615 113),(R Z4981 u100 100)⟩,⟨⟨Z579,Z6829,Z579,Z579⟩,Z1840,Z3012,(R (R (R Z5454 u22 22) u32 32) u100 100)⟩,⟨⟨(R Z983 u84 84),(R (R Z7469 u16 16) u80 80),(R Z983 u84 84),(R Z983 u84 84)⟩,Z2212,Z3458,(R (R (R Z5752 u32 32) u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z6288,Z141,Z141⟩,Z1407,(R Z2483 u80 80),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨Z497,Z6546,Z497,Z497⟩,(R u49 (R u1 Z1669 1) 49),Z2773,(R (R (R Z5052 u56 56) u62 62) u126 126)⟩,⟨⟨(R Z612 u80 80),Z6871,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u103 Z2013 103),Z3044,(R (R (R Z5519 u23 23) u62 62) u126 126)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z7582,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,Z2242,Z3647,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1145 u88 88),(R u109 Z2314 109),Z3759⟩,⟨⟨(R Z294 u72 72),(R (R Z6332 u16 16) u80 80),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u124 Z1458 124),(R u49 Z2532 49),(R (R (R Z4546 u32 32) u62 62) u126 126)⟩,⟨⟨Z525,Z6620,Z525,Z525⟩,(R Z1786 u39 39),(R u128 Z2868 128),(R (R Z5176 u62 62) u126 126)⟩,⟨⟨Z722,(R (R Z7400 u16 16) u80 80),Z722,Z722⟩,(R u109 Z2115 109),(R u124 Z3102 124),(R (R (R Z5606 u32 32) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6132,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1293 93),(R u45 Z2331 45),Z3820⟩,⟨⟨(R Z347 u72 72),Z6408,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u93 Z1496 93),(R u49 Z2579 49),(R (R Z4732 u62 62) u126 126)⟩,⟨⟨Z559,(R (R Z6785 u16 16) u80 80),Z559,Z559⟩,Z1827,(R (R Z2968 u60 60) u62 62),(R (R Z5312 u62 62) u126 126)⟩,⟨⟨(R Z908 u22 22),(R (R Z7446 u16 16) u80 80),(R Z908 u22 22),(R Z908 u22 22)⟩,Z2184,Z3324,(R (R Z5710 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6208,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1356,(R u109 (R u103 Z2422 103) 109),Z3875⟩,⟨⟨Z471,Z6502,Z471,Z471⟩,(R u29 Z1569 29),(R (R Z2649 u56 56) u60 60),(R (R Z5002 u32 32) u100 100)⟩,⟨⟨(R Z588 u16 16),Z6839,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u109 (R u103 Z1912 103) 109),(R Z3022 u60 60),(R (R (R (R Z5462 u22 22) u32 32) u62 62) u126 126)⟩,⟨⟨Z988,(R (R Z7477 u16 16) u80 80),Z988,Z988⟩,Z2220,Z3467,(R (R Z5760 u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z6300 u16 16) u80 80),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1411,(R u113 Z2506 113),(R Z4318 u22 22)⟩,⟨⟨Z501,Z6562,Z501,Z501⟩,(R u113 (R u65 Z1695 65) 113),Z2787,(R (R Z5093 u22 22) u102 102)⟩,⟨⟨(R Z616 u80 80),(R (R Z6933 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u103 Z2022 103),(R u124 Z3082 124),(R (R (R Z5532 u23 23) u32 32) u100 100)⟩,⟨⟨(R u20 Z1005 20),Z7612,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z2249,Z3672,(R (R Z5970 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1191,(R u109 Z2318 109),Z3764⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z6342 u16 16) u80 80),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,(R u93 Z1484 93),(R u113 Z2552 113),(R (R (R Z4583 u62 62) u100 100) u126 126)⟩,⟨⟨Z543,Z6644,Z543,Z543⟩,(R u103 Z1808 103),(R u128 Z2874 128),(R (R Z5224 u23 23) u32 32)⟩,⟨⟨(R Z748 u16 16),(R (R Z7412 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 Z2128 109),(R u109 (R u93 Z3151 93) 109),(R (R Z5652 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6174 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1322,(R u109 Z2362 109),Z3830⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z6418,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,Z1500,(R u49 Z2590 49),(R Z4926 u32 32)⟩,⟨⟨Z563,Z6793,Z563,Z563⟩,Z1831,(R u124 Z2975 124),(R (R Z5432 u22 22) u32 32)⟩,⟨⟨Z929,(R (R Z7455 u16 16) u80 80),Z929,Z929⟩,Z2188,Z3333,(R (R (R (R Z5723 u32 32) u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6234 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1360,(R Z2456 u64 64),Z3885⟩,⟨⟨Z483,Z6524,Z483,Z483⟩,(R u93 Z1590 93),(R u49 Z2682 49),(R (R (R Z5010 u32 32) u62 62) u126 126)⟩,⟨⟨Z594,Z6848,Z594,Z594⟩,Z1943,(R u124 Z3029 124),(R (R Z5474 u22 22) u102 102)⟩,⟨⟨(R u20 Z993 20),Z7490,(R u20 Z993 20),(R u20 Z993 20)⟩,Z2232,Z3613,(R (R (R Z5800 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R Z6310 u16 16) u80 80),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,(R u20 Z1421 20),(R u113 Z2512 113),(R (R (R Z4362 u22 22) u62 62) u126 126)⟩,⟨⟨Z505,Z6576,Z505,Z505⟩,Z1712,(R u103 Z2819 103),(R Z5109 u23 23)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z7071 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u103 Z2027 103),(R u124 Z3087 124),(R (R (R Z5542 u23 23) u100 100) u102 102)⟩,⟨⟨(R u20 Z1009 20),Z7733,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z2260,Z3719,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6052,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1197 u88 88),(R u109 Z2322 109),Z3793⟩,⟨⟨(R (R Z326 u23 23) u39 39),Z6360,(R (R Z326 u23 23) u39 39),(R (R Z326 u23 23) u39 39)⟩,(R u93 Z1488 93),(R u113 Z2556 113),(R (R (R Z4616 u62 62) u102 102) u126 126)⟩,⟨⟨Z548,Z6668,Z548,Z548⟩,Z1819,(R u128 Z2883 128),(R (R Z5259 u32 32) u102 102)⟩,⟨⟨(R Z774 u80 80),(R (R Z7421 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2151,Z3263,(R Z5666 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6190,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1341,(R u45 Z2386 45),Z3850⟩,⟨⟨(R u8 Z366 8),Z6428,(R u8 Z366 8),(R u8 Z366 8)⟩,(R u93 Z1529 93),(R u113 Z2604 113),(R Z4972 u23 23)⟩,⟨⟨Z568,Z6807,Z568,Z568⟩,Z1835,(R u124 Z2988 124),(R (R Z5439 u22 22) u56 56)⟩,⟨⟨(R Z933 u84 84),(R (R Z7464 u16 16) u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2199,Z3417,(R (R (R Z5741 u32 32) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6254,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1394,(R (R Z2460 u16 16) u64 64),Z4143⟩,⟨⟨Z491,Z6538,Z491,Z491⟩,(R u93 Z1594 93),Z2734,(R (R Z5025 u56 56) u102 102)⟩,⟨⟨Z601,Z6857,Z601,Z601⟩,(R u103 Z2009 103),(R u124 Z3034 124),(R (R (R Z5492 u22 22) u62 62) u126 126)⟩,⟨⟨(R u20 Z997 20),Z7522,(R u20 Z997 20),(R u20 Z997 20)⟩,Z2238,Z3637,(R (R Z5841 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6318 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1442,(R u113 Z2518 113),(R (R (R Z4413 u23 23) u62 62) u126 126)⟩,⟨⟨Z509,Z6588,Z509,Z509⟩,Z1735,Z2828,(R (R Z5136 u62 62) u126 126)⟩,⟨⟨(R Z693 u16 16),(R (R Z7194 u16 16) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2041,(R u128 (R u124 Z3091 124) 128),(R (R (R Z5570 u23 23) u62 62) u126 126)⟩,⟨⟨(R u93 Z1082 93),Z7742,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u124 Z2278 124),Z3729,Z5990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6000,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1142 u88 88),(R u45 Z2298 45),Z3741⟩,⟨⟨(R u8 Z262 8),(R (R Z6326 u16 16) u80 80),(R u8 Z262 8),(R u8 Z262 8)⟩,Z1451,(R u49 Z2527 49),Z4487⟩,⟨⟨Z519,Z6608,Z519,Z519⟩,(R (R Z1761 u100 100) u102 102),(R u103 Z2833 103),(R (R (R Z5155 u62 62) u100 100) u126 126)⟩,⟨⟨(R Z719 u80 80),(R (R Z7300 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,Z2083,(R u128 (R u124 Z3096 124) 128),(R (R Z5599 u32 32) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6078,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1286 93),(R u109 Z2328 109),Z3816⟩,⟨⟨(R u103 Z344 103),Z6382,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u93 Z1493 93),(R u49 Z2576 49),(R (R Z4704 u62 62) u126 126)⟩,⟨⟨Z556,(R (R Z6780 u16 16) u80 80),Z556,Z556⟩,Z1824,(R u113 Z2939 113),(R (R (R Z5275 u62 62) u100 100) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7442 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2176,(R u128 (R u124 Z3309 124) 128),(R Z5704 u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6202,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1353,(R u109 (R u103 Z2419 103) 109),Z3861⟩,⟨⟨(R u65 Z446 65),Z6494,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1553,(R u113 Z2616 113),(R (R Z4989 u62 62) u126 126)⟩,⟨⟨Z580,Z6830,Z580,Z580⟩,(R u45 Z1879 45),Z3017,(R (R (R Z5455 u22 22) u32 32) u102 102)⟩,⟨⟨(R Z984 u84 84),(R (R Z7470 u16 16) u80 80),(R Z984 u84 84),(R Z984 u84 84)⟩,Z2214,Z3460,(R (R Z5754 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R (R Z6294 u16 16) u80 80),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,Z1408,(R u49 Z2492 49),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z498,Z6548,Z498,Z498⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2781 u102 102) u126 126),(R (R Z5056 u62 62) u126 126)⟩,⟨⟨(R Z613 u80 80),Z6872,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u103 Z2016 103),Z3051,(R (R Z5521 u23 23) u32 32)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z7588,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,Z2243,Z3649,Z5958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6012,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1146,(R u109 Z2315 109),Z3760⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z6334 u16 16) u80 80),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R Z1460 u84 84),(R u113 Z2549 113),(R (R (R Z4547 u32 32) u62 62) u126 126)⟩,⟨⟨Z531,Z6624,Z531,Z531⟩,(R Z1788 u39 39),Z2869,(R (R Z5192 u62 62) u126 126)⟩,⟨⟨Z724,(R (R Z7403 u16 16) u80 80),Z724,Z724⟩,(R u109 Z2116 109),(R u45 (R u29 Z3121 29) 45),(R Z5607 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6146,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1304,(R u45 Z2333 45),Z3823⟩,⟨⟨(R u8 Z354 8),Z6410,(R u8 Z354 8),(R u8 Z354 8)⟩,(R u93 Z1497 93),(R u49 Z2586 49),(R Z4907 u23 23)⟩,⟨⟨Z560,(R (R Z6786 u16 16) u80 80),Z560,Z560⟩,Z1828,(R (R Z2969 u60 60) u62 62),(R (R (R Z5420 u22 22) u23 23) u32 32)⟩,⟨⟨Z926,(R (R Z7451 u16 16) u80 80),Z926,Z926⟩,Z2185,Z3325,(R (R (R (R Z5715 u32 32) u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6212,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1357,(R u109 (R u103 Z2423 103) 109),Z3880⟩,⟨⟨Z472,Z6504,Z472,Z472⟩,(R u93 Z1580 93),(R u124 Z2659 124),(R (R Z5003 u32 32) u102 102)⟩,⟨⟨(R Z590 u16 16),Z6840,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1936,(R Z3023 u60 60),(R (R Z5463 u22 22) u32 32)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R Z7481 u16 16) u80 80),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,Z2222,Z3496,(R Z5768 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z6306 u16 16) u80 80),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1412,(R u113 Z2509 113),(R (R Z4325 u22 22) u32 32)⟩,⟨⟨Z502,Z6564,Z502,Z502⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z2810 u23 23) u39 39) u56 56),(R Z5096 u22 22)⟩,⟨⟨(R Z617 u80 80),(R (R Z6938 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u103 Z2024 103),(R u128 (R u124 Z3083 124) 128),(R (R (R Z5533 u23 23) u32 32) u102 102)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z7691,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,Z2253,Z3708,(R (R Z5972 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6042 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,(R u109 Z2319 109),Z3765⟩,⟨⟨Z300,(R (R Z6344 u16 16) u80 80),Z300,Z300⟩,(R u93 Z1485 93),(R u113 Z2553 113),(R (R (R Z4584 u62 62) u100 100) u126 126)⟩,⟨⟨Z544,Z6648,Z544,Z544⟩,(R u103 Z1809 103),(R u128 Z2877 128),(R (R (R Z5233 u23 23) u62 62) u126 126)⟩,⟨⟨(R Z771 u80 80),(R (R Z7415 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2133,Z3211,(R (R Z5653 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6178,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1323,(R (R Z2381 u102 102) u126 126),Z3843⟩,⟨⟨(R u8 Z360 8),Z6420,(R u8 Z360 8),(R u8 Z360 8)⟩,(R u29 Z1506 29),(R u49 Z2591 49),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z564,Z6795,Z564,Z564⟩,Z1832,(R u124 Z2976 124),(R (R Z5433 u22 22) u100 100)⟩,⟨⟨(R Z930 u84 84),(R (R Z7459 u16 16) u80 80),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2189,Z3339,(R Z5732 u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6236 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1368,(R Z2457 u16 16),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z486,Z6528,Z486,Z486⟩,(R u93 Z1591 93),(R u49 Z2693 49),(R (R Z5012 u100 100) u102 102)⟩,⟨⟨Z595,Z6849,Z595,Z595⟩,Z1946,(R u124 Z3031 124),(R (R Z5475 u22 22) u102 102)⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z7494,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,Z2235,Z3620,(R (R (R Z5809 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z6312 u16 16) u80 80),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,(R u20 Z1427 20),(R u113 Z2513 113),(R (R (R Z4363 u22 22) u62 62) u126 126)⟩,⟨⟨Z506,Z6578,Z506,Z506⟩,Z1723,Z2820,(R (R (R Z5113 u23 23) u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7074 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u103 Z2028 103),(R u124 Z3088 124),(R (R (R (R Z5549 u23 23) u62 62) u100 100) u126 126)⟩,⟨⟨(R u93 Z1070 93),Z7734,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2266 u60 60),Z3721,Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1198 u88 88),(R u109 Z2323 109),Z3794⟩,⟨⟨Z340,Z6362,Z340,Z340⟩,(R u93 Z1489 93),(R u113 Z2557 113),(R (R Z4667 u62 62) u126 126)⟩,⟨⟨Z550,(R (R Z6716 u16 16) u80 80),Z550,Z550⟩,Z1820,(R Z2889 u88 88),(R Z5261 u32 32)⟩,⟨⟨Z776,(R (R Z7435 u16 16) u80 80),Z776,Z776⟩,Z2152,(R u128 (R u124 Z3295 124) 128),(R (R (R Z5678 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6192,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1342,(R u45 Z2394 45),Z3852⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z6430,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,(R u93 Z1531 93),(R u113 Z2605 113),(R (R (R Z4977 u23 23) u62 62) u126 126)⟩,⟨⟨Z569,Z6810,Z569,Z569⟩,Z1836,(R Z2997 u126 126),(R (R (R Z5441 u22 22) u62 62) u126 126)⟩,⟨⟨(R Z962 u23 23),(R (R Z7465 u16 16) u80 80),(R Z962 u23 23),(R Z962 u23 23)⟩,Z2205,Z3434,(R Z5742 u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6256,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1395,(R (R Z2461 u16 16) u64 64),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨Z492,Z6540,Z492,Z492⟩,(R u93 Z1595 93),(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z5027 u62 62) u102 102) u126 126)⟩,⟨⟨Z605,Z6863,Z605,Z605⟩,(R u103 Z2010 103),(R u124 Z3035 124),(R (R (R (R Z5504 u22 22) u56 56) u62 62) u126 126)⟩,⟨⟨(R u20 Z998 20),Z7524,(R u20 Z998 20),(R u20 Z998 20)⟩,Z2239,Z3639,(R (R Z5852 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6320 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u124 Z1443 124),(R u113 Z2521 113),(R (R (R Z4414 u23 23) u62 62) u126 126)⟩,⟨⟨Z510,Z6592,Z510,Z510⟩,Z1736,(R u103 Z2829 103),(R Z5142 u32 32)⟩,⟨⟨(R Z694 u16 16),(R (R Z7195 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u8 Z2043 8),(R u124 Z3092 124),(R (R Z5583 u23 23) u56 56)⟩,⟨⟨(R u93 Z1083 93),Z7748,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u124 Z2284 124),Z3733,Z5992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16723 ok16723)
