import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050675216444) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 1080971123556745246) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 1080950779504492574) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1130538762373087342) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13356032135) (lf 3359007) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 92368640737296) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 7527172397661583638574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 675618015336906766) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961376916589078724614) (lf 3490135) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959233624260750) (lf 117658348077086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663119) (lf 1130512367516958732) (lf 1663119) (lf 1663119)) (node (lf 9298226494919463764140) (lf 96768029556772) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777031044682629126) (lf 810737552788455440) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730988573316399126) (lf 12885688384) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951430) (lf 1130538757541249062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852433461) (lf 1108019660563857524) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1204363) (lf 17114718431) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 918828892922937388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 810740298346299432) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351))) (node (node (lf 11342520455) (lf 3326247) (lf 11342520455) (lf 11342520455)) (node (lf 11068532865973856059428) (lf 6715326490739862650896) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 864791190456238134) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 1062946278613024782) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 149534722342924) (lf 3195235) (lf 149534722342924) (lf 149534722342924)) (node (lf 8855234388183685070992) (lf 138549740404776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1974473) (lf 1130531059349127182) (lf 1974473) (lf 1974473)) (node (lf 132507192058031) (lf 96768163774502) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 11543273516) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558569) (lf 139651667968076) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 134152231018612) (lf 778333) (lf 778333)) (node (lf 8523800691) (lf 1044942872669519940) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 78582687194285503361908741) (lf 3227907) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1384489) (lf 864790095440904244) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 1134999473396383784) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1044909887320424456) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 7084333429808762830864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 9298077857433082495048) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 9076842997451894620174) (lf 16040943787) (lf 16040943787))) (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 105564793733166) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 96767426347030) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 202317723697256) (lf 8707755006783841157158) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 10551960965571011592206) (lf 13422362659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1007679) (lf 6346436652957855711262) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 138005084799032) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365782) (lf 9076870070726705397868) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 963880284506996808) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 1080958476085887020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 882802293383659532) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552868493) (lf 3260741) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 8855355968876922372112) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124504285601153092) (lf 1130511267736879112) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127639725) (lf 891809493309505558) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147925139) (lf 3506557) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 131953475846196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098995421161226388) (lf 90170356072484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16175145137) (lf 1098986073030033476) (lf 16175145137) (lf 16175145137))) (node (node (lf 1351843) (lf 1335392) (lf 1351843) (lf 1351843)) (node (lf 2056363) (lf 7822203200455068467230) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1130534361642156102) (lf 16980353229) (lf 16980353229)) (lf 1693418338862825560)))) (node (node (node (node (lf 286727) (lf 16980549821) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 810740302842593320) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 7822194198753371848744) (lf 8523358271) (lf 8523358271)) (node (lf 193520556802136) (lf 6051198663690790535176) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 40133315338247) (lf 3490079) (lf 40133315338247) (lf 40133315338247)) (node (lf 7181033515) (lf 100065222246416) (lf 7181033515) (lf 7181033515)) (node (lf 13490512007) (lf 963865984212058158) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 792724803412082702) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745239183) (lf 3359067) (lf 11745239183) (lf 11745239183)) (node (lf 132503030849709) (lf 139648580960286) (lf 132503030849709) (lf 132503030849709)) (node (lf 1958111) (lf 1130538755796418572) (lf 1958111) (lf 1958111)) (node (lf 62129856929839) (lf 1044931881579905060) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429642899) (lf 900827137522073616) (lf 14429642899) (lf 14429642899)) (node (lf 105015642742935) (lf 112163608428616) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 16845766712) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664576181) (lf 1044943972181000248) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7158066364012550996100) (lf 17114734785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 1135014320024813612) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325151) (lf 9297978760649094119464) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 7305658325498614562824) (lf 1990891) (lf 1990891))) (node (node (lf 11342520453) (lf 3440941) (lf 11342520453) (lf 11342520453)) (node (lf 97318390292645) (lf 9371657637358869921808) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745161) (lf 8855401025763917086774) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 891790796243009550) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 97316511015053) (lf 3178857) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 16174915729) (lf 96767426330644) (lf 16174915729) (lf 16174915729)) (node (lf 17114718443) (lf 1044931881714122790) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237129) (lf 13087653934) (lf 1237129) (lf 1237129)) (node (lf 4362543157) (lf 138552693194836) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 107762541953080) (lf 778315) (lf 778315)) (node (lf 7986667575) (lf 9076861041537218084932) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 963877534855512118) (lf 31338833174537) (lf 31338833174537)) (node (lf 680003) (lf 7379481350381815316524) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 8560172030501967134728) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217674763) (lf 3522875) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488437388) (lf 9371729694952907980816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7181279307) (lf 9371909876321398472788) (lf 7181279307) (lf 7181279307)) (node (lf 62129722712109) (lf 792724803814735892) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 117659421818926) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 1130512368188047382) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194345) (lf 9076861025044543668262) (lf 16175194345) (lf 16175194345))) (node (node (lf 12819095703) (lf 13691543628) (lf 12819095703) (lf 12819095703)) (node (lf 1548467) (lf 7379454321087469649950) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 107762542116932) (lf 2056395) (lf 2056395)) (lf 1144050110474928310))) (node (node (node (lf 2617434119) (lf 3244301) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 963886879429279828) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907571875973) (lf 7379517380278345973806) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986864231) (lf 1098975075497836556) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155279) (lf 9298113855443775946768) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886871749) (lf 1044920334828765192) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 891795195497594902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408773) (lf 3408255) (lf 14295408773) (lf 14295408773)) (node (lf 31339772698647) (lf 109963377180726) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 138000521805862) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 1098987172541661254) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 16107724912) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 7896026205547059920926) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 129752774836312) (lf 8523620447) (lf 8523620447)) (lf 1693417238545760312)))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 963862690173468712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 7379481348182792060968) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 6124994647185017716744) (lf 843843) (lf 843843))) (node (node (lf 9740061023700435124228) (lf 3260709) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452171) (lf 116557896908816) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 819754094670823476) (lf 14430036103) (lf 14430036103)) (node (lf 7584161893) (lf 747675609374965774) (lf 7584161893) (lf 7584161893))) (node (node (lf 96217938911367) (lf 3375457) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607919) (lf 100066832859176) (lf 132504104607919) (lf 132504104607919)) (node (lf 13624729743) (lf 96767426281486) (lf 13624729743) (lf 13624729743)) (node (lf 69826438291503) (lf 882795691481956388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12282159239) (lf 1144021517400522768) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161190) (lf 131954818023496) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348809) (lf 138001998282822) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664330421) (lf 129749620555832) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483101701) (lf 17047716032) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 878307492130979886) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 7822320299542938452008) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 96766150508552) (lf 1990819) (lf 1990819))) (node (node (lf 13490069641) (lf 3408175) (lf 13490069641) (lf 13490069641)) (node (lf 103915728511141) (lf 7822176171160722800656) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 1144014369366736950) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110232232) (lf 882783598196326414) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456911) (lf 3162479) (lf 11879456911) (lf 11879456911)) (node (lf 7717969971) (lf 116559775957036) (lf 7717969971) (lf 7717969971)) (node (lf 5839167571) (lf 1044920335634071572) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 891803990382542886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253979) (lf 13087703092) (lf 253979) (lf 253979)) (node (lf 516157) (lf 138552827412566) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 10402594872) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 9076861042636729712710) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 1144021519950659638) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 783720899605282860) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 9076861008551869251592) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217674757) (lf 3440961) (lf 42334217674757) (lf 42334217674757)) (node (lf 61026049810447) (lf 7822239221555506102288) (lf 61026049810447) (lf 61026049810447)) (node (lf 1925323) (lf 129752774959212) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 891809493175287828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161207443) (lf 3539321) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 139649654702126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 1130538756467507222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177961) (lf 127555160834104) (lf 16175177961) (lf 16175177961))) (node (node (lf 1302673) (lf 14228414548) (lf 1302673) (lf 1302673)) (node (lf 1564851) (lf 8855193846986918133790) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1062957274601717828) (lf 6510321749) (lf 6510321749)) (lf 7986913337))) (node (node (node (lf 10134560903) (lf 3440913) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 131952334995552) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172896167502018) (lf 9371765740242601426990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 891789697939456012) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 94568603549726) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906611405) (lf 1130484879725854732) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 9076861016248450646038) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 12214599734) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 891803996086911014) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 134152230699096) (lf 16577880243) (lf 16577880243))) (node (node (lf 88253503491431971867082756) (lf 17046986878) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107765) (lf 9371810767442782191646) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1071984265065775208) (lf 8523603999) (lf 8523603999)) (lf 1007723)))) (node (node (node (node (lf 1138823) (lf 14093884496544365527102) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 878301994438541356) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 8855220874082240544808) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 738665109437841416) (lf 1925349) (lf 1925349))) (node (node (lf 9740205152083120300038) (lf 3211559) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 138548129792016) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 954862083492184116) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 882802293517877262) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6420178585566483398790) (lf 3490145) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132503030833321) (lf 116559507521576) (lf 132503030833321) (lf 132503030833321)) (node (lf 1071978770662473870) (lf 882790748645785614) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735787) (lf 882795692824231972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118208171532435) (lf 11275624488) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 138004279984232) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513849524) (lf 1108015258624950328) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 1135014320159031342) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581247) (lf 7896161319033439420456) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 1071953477465128968) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3424565) (lf 2885804043) (lf 2885804043)) (node (lf 103915460010125) (lf 7084324422609508073488) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 8855355995265201438784) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 9002902898769591320590) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316510998665) (lf 3309935) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282388627) (lf 138550008840236) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1130538756333289492) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 7305793449980110340134) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 12885426211) (lf 1302559) (lf 1302559)) (node (lf 1007677) (lf 17046683744) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 129752774836280) (lf 1810587) (lf 1810587)) (node (lf 140204310323415) (lf 1108013059601662040) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440740) (lf 1080971125838446656) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 46734412128261) (lf 7084369473998944649260) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 738667310608580620) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3547567) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328842320922066958) (lf 7822320286348798918672) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 42336231399437) (lf 96767426232328) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 9076861015148939018260) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46732801122309) (lf 3391869) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 90170355810340) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177905) (lf 135251742343224) (lf 16175177905) (lf 16175177905))) (node (node (lf 303139) (lf 14362632278) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 7379472335485979164702) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1044943975603830854) (lf 8389369941) (lf 8389369941)) (lf 7852597337))) (node (node (node (lf 11208351879) (lf 3277077) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 139651063988320) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670172895966150788) (lf 864786792409727022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 6124994650483552600078) (lf 15638257863) (lf 15638257863))) (node (node (lf 25839664226311) (lf 3391829) (lf 25839664226311) (lf 25839664226311)) (node (lf 8781505959783715651750) (lf 105563719991326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 96767426265100) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 7305658340891777351716) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 30238650327047) (lf 734173610343907344) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855654) (lf 109964048269376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1130531060959739942) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679221) (lf 1108013063494090856) (lf 7852679221) (lf 7852679221))) (node (node (lf 99517413531813) (lf 774708756708950046) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980123837) (lf 8855392005370522796062) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 1071986464089030764) (lf 2089183) (lf 2089183)) (lf 2056427))))) (node (node (node (node (node (lf 155653) (lf 14020088513050138345532) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 1144003926154002462) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 1134993975838244894) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 1130538762775740532) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020251147) (lf 94567664025616) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504384708614) (lf 7822320302841473335342) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 8559964868217642598414) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448974183116652550) (lf 3539287) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526761) (lf 10603986974) (lf 97318524526761) (lf 97318524526761)) (node (lf 1827015) (lf 1044920335097200652) (lf 1827015) (lf 1827015)) (node (lf 9298240007367613317292) (lf 882802294994272292) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10256777044238822162438) (lf 878307490117713936) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 131954281152576) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 11811618843) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329300533) (lf 891820483057057848) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 918841537910636588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325175) (lf 7379517376979811090472) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 792724803009429512) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3457321) (lf 13490004103) (lf 13490004103)) (node (lf 11068532857727317475340) (lf 7379409277394614468624) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745221) (lf 8855301946572114755638) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388457) (lf 1071953477867782158) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 149534722342920) (lf 3228003) (lf 149534722342920) (lf 149534722342920)) (node (lf 8855301943827497320592) (lf 139649252048936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1646737) (lf 1062934733740933134) (lf 1646737) (lf 1646737)) (node (lf 17114734831) (lf 882802295128490022) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145159) (lf 13087637548) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 117661971955796) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 138005085290612) (lf 761939) (lf 761939)) (node (lf 8523800679) (lf 1062957271447437380) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 954862087988478004) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 1144006672785342504) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1062924286098341896) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 7379481334988652527632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012041) (lf 7896161336625625464904) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234301610) (lf 9076861011850404134926) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 31339638579237) (lf 109962840309806) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 138000521674774) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 8781541983078813581350) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399830) (lf 13423108168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 417835) (lf 6420223629252828135454) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 138005219033144) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365750) (lf 9076897092324469669996) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402149) (lf 1135017070347386952) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747322053) (lf 1144008871808598060) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 96766419206156) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 3293509) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015240155303) (lf 9371864802941729341456) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124496039062568972) (lf 1130512367248523272) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307900154029) (lf 96767090294806) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408787) (lf 3539325) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1044925283906158628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974449) (lf 108863463030854) (lf 1974449) (lf 1974449))) (node (node (lf 1368227) (lf 786499) (lf 1368227) (lf 1368227)) (node (lf 2056347) (lf 783713203023888414) (lf 2056347) (lf 2056347)) (node (lf 138553297895628) (lf 1130538759688732742) (lf 138553297895628) (lf 138553297895628)) (lf 1693418338862825528)))) (node (node (node (node (lf 548871) (lf 16980484317) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 900812295390167080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 774711501327269928) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 6124985639985762959368) (lf 843877) (lf 843877))) (node (node (lf 22541129293829) (lf 3522847) (lf 22541129293829) (lf 22541129293829)) (node (lf 11745468587) (lf 105562780467216) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 9298122879135705120814) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 747675607227482126) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783081) (lf 94569274638376) (lf 106114751783081) (lf 106114751783081)) (node (lf 1826959) (lf 1130484879860072462) (lf 1826959) (lf 1826959)) (node (lf 62129856897071) (lf 1071953479344177188) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546503) (lf 1080971122617221136) (lf 10671546503) (lf 10671546503)) (node (lf 135802505322663) (lf 116561655005256) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 107763951951940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 1098987168514752568) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1089541) (lf 16980517057) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 1144008874291871788) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 9371765736944066543656) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 747672310840082440) (lf 1925315) (lf 1925315))) (node (node (lf 13490004101) (lf 3457325) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292621) (lf 6420223621556246741008) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532535098123534404) (lf 9371909859828724056118) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1080992019110461608) (lf 78071231610894) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956873) (lf 3309929) (lf 9731956873) (lf 9731956873)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 16174882961) (lf 85222083723284) (lf 16174882961) (lf 16174882961)) (node (lf 140203773485231) (lf 1098975077242667046) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220745) (lf 12080021539) (lf 1220745) (lf 1220745)) (node (lf 3825639465) (lf 139652204838996) (lf 3825639465) (lf 3825639465)) (node (lf 1007711) (lf 138001863180344) (lf 1007711) (lf 1007711)) (node (lf 69826975260759) (lf 1044943972181147718) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 107214598307894) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 891787498916200456) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740152582149) (lf 3350935) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 7822230214356251344912) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 1135023662652194900) (lf 1679563) (lf 1679563)) (node (lf 68726792478765) (lf 747678905762365460) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 11677728814) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 137998776336406) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074417) (lf 107763951239224) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12819095695) (lf 13690830915) (lf 12819095695) (lf 12819095695)) (node (lf 1548459) (lf 7527028273677414498334) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 138001863344196) (lf 1663131) (lf 1663131)) (lf 9372058511608756486326))) (node (node (node (lf 4764917767) (lf 3162383) (lf 4764917767) (lf 4764917767)) (node (lf 97318121808009) (lf 963886881576763476) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 7822239238048180518958) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 1062926485121597452) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828891648401546) (lf 3260743) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131403519221903) (lf 9371900831738748370960) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738501) (lf 1130531058946473992) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091597) (lf 8560181045397803286550) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295670933) (lf 3441023) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 91269867438118) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 127555160834136) (lf 16443662547) (lf 16443662547))) (node (node (lf 29140078370853) (lf 16912769148) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575917) (lf 819742000042917918) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 138005084799064) (lf 6510338079) (lf 6510338079)) (lf 1024123)))) (node (node (node (node (lf 1204357) (lf 14093884496544902529118) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1144021519011135528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 7527055300772736909352) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 7305586267904576503816) (lf 843811) (lf 843811))) (node (node (lf 9740205138888510980100) (lf 3309861) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 117657408552976) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 864790090944610356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258153) (lf 8560036925811680657422) (lf 7047258153) (lf 7047258153))) (node (node (lf 10671480967) (lf 3408225) (lf 10671480967) (lf 10671480967)) (node (lf 132503030849681) (lf 105564391079976) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040681615) (lf 138000521609230) (lf 16040681615) (lf 16040681615)) (node (lf 13503584177088541573222) (lf 90165859516452) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14429642887) (lf 10940039198) (lf 14429642887) (lf 14429642887)) (node (lf 1107989974220161174) (lf 138551887888456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288983) (lf 11812429912) (lf 6510288983) (lf 6510288983)) (node (lf 134705544077493) (lf 134148203937848) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630585349) (lf 139654890127552) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 963877534318641198) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028284) (lf 7896107275837910876200) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 882802293115224072) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490266249) (lf 3457327) (lf 13490266249) (lf 13490266249)) (node (lf 97318390243469) (lf 8855193839290336739344) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992018976014504) (lf 8560172033800502018062) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1187983) (lf 3211631) (lf 1187983) (lf 1187983)) (node (lf 12282405043) (lf 117659287601196) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 1130531059751780372) (lf 5704933395) (lf 5704933395)) (node (lf 16040911023) (lf 91265371144230) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302683) (lf 12215148598) (lf 1302683) (lf 1302683)) (node (lf 499763) (lf 139652339056726) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 16845045816) (lf 1810643) (lf 1810643)) (node (lf 140204310421719) (lf 1062977062656868440) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221666949) (lf 3457285) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 900827140743299136) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 8855220876281263800364) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 792714907673067532) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652990688889487364) (lf 3473729) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 7896026197850478526480) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 738675560167014408) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 882786896731209748) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 100067638165556) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 747687708499165220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177961) (lf 129754184122424) (lf 16175177961) (lf 16175177961))) (node (node (lf 1581215) (lf 14227767363) (lf 1581215) (lf 1581215)) (node (lf 1564843) (lf 9297915704756752678942) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130538759554515012) (lf 6510321741) (lf 6510321741)) (lf 7986815065))) (node (node (node (lf 11208302727) (lf 3457297) (lf 11208302727) (lf 11208302727)) (node (lf 792726454291169416) (lf 131954482479200) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7822338331541218279556) (lf 7527136368864564609070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 1044912086343942156) (lf 6912794663) (lf 6912794663))) (node (node (lf 17043571204107) (lf 3391821) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015105872015) (lf 95668115193886) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738445) (lf 738675560435449868) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 792724804888477732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650327059) (lf 10939924496) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633258007) (lf 131953610063926) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 1130512369261789222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 135251742343256) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274378863047984037892) (lf 17046683715) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107757) (lf 7896107270340352737310) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 1130534363923857512) (lf 1827031) (lf 1827031)) (lf 2072827)))) (node (node (node (node (lf 1204359) (lf 17114783983) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 864785697394393132) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 9297942731852075089960) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 7231862342004387381256) (lf 1990885) (lf 1990885))) (node (node (lf 9740205152083120300036) (lf 3227943) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926403964965) (lf 139647641436176) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 963869282746941492) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 891809492772634638) (lf 7047028777) (lf 7047028777))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 117659019165736) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679561) (lf 1130511268139532302) (lf 1679561) (lf 1679561)) (node (lf 16175194347) (lf 891802892078989348) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782145171) (lf 11274838056) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 13690994764) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 129754184507500) (lf 5973385289) (lf 5973385289)) (node (lf 1103514964915290292) (lf 1108019656671526968) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1144009973803499566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559217) (lf 954855486422417448) (lf 12953559217) (lf 12953559217)) (node (lf 7047258149) (lf 1098975075229401096) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3359031) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 7379472327789397770256) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 7896161332227578953792) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 9076689875064563744782) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940489) (lf 3342703) (lf 9731940489) (lf 9731940489)) (node (lf 16308953267) (lf 139649520484396) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 738675561106538518) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 882796792335859750) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 34636696838159) (lf 12886237248) (lf 34636696838159) (lf 34636696838159)) (node (lf 516147) (lf 138554572243056) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 138004547862584) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 1108015258624950360) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 1135012670153392192) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 97926090784102505085681668) (lf 819749696624312364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 8560027917512914272268) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 3178821) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594852366) (lf 7896107262643771342864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710733) (lf 138000521560072) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 792723704437309462) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243022085866012676) (lf 3416479) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 846776247694688404) (lf 116560312827956) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1098999269653364932) (lf 882795697320525860) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175177905) (lf 891820490170613828) (lf 16175177905) (lf 16175177905))) (node (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 7527046288075924013086) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 1130531063107223622) (lf 8389369933) (lf 8389369933)) (lf 7852597305))) (node (node (node (lf 13355835527) (lf 3162391) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881915957384) (lf 1135039060579942512) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1630279) (lf 8855301942174068244526) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 792716007318929422) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3359063) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 109961766567966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 96766419492876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 747687704002871332) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47830836371463) (lf 878288798419763216) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855638) (lf 112163071557696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1062940781927301158) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566549) (lf 1099008063262589036) (lf 8389566549) (lf 8389566549))) (node (node (lf 95119098552453) (lf 878296495940796446) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 9371900839435329765406) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 1099008061853302892) (lf 1826975) (lf 1826975)) (lf 2072701))))) (node (node (node (node (node (lf 90119) (lf 16980549869) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 1144021518340046878) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 1144001175227203614) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818524) (lf 792710509358055432) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1122313) (lf 3440927) (lf 1122313) (lf 1122313)) (node (lf 7181017131) (lf 95667175669776) (lf 7181017131) (lf 7181017131)) (node (lf 14430052551) (lf 7822338317239982850094) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 9076473702282449567758) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 3211609) (lf 96216999387275) (lf 96216999387275)) (node (lf 106114751783085) (lf 131951999451166) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958087) (lf 1130531059214909452) (lf 1958087) (lf 1958087)) (node (lf 1957999) (lf 891809494249029668) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 900799095143424016) (lf 10671546515) (lf 10671546515)) (node (lf 135801968418983) (lf 138551351017536) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 11812429880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329169461) (lf 107758045659192) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597579) (lf 17114833137) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 107213927219244) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 819747497601056808) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 747672308692598792) (lf 1892547) (lf 1892547))) (node (node (lf 9731907717) (lf 3375405) (lf 9731907717) (lf 9731907717)) (node (lf 11068532865973856059404) (lf 7822131135164449013776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166948361) (lf 9298023804341949300790) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 1107982274886811662) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 149534722326536) (lf 3309923) (lf 149534722326536) (lf 149534722326536)) (node (lf 8855301943827497287824) (lf 95669054717996) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1974417) (lf 738675560972320788) (lf 1974417) (lf 1974417)) (node (lf 140203907735727) (lf 891809494383247398) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7896026205551422750854) (lf 11678277678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655849) (lf 14227865684) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 135251742646390) (lf 761931) (lf 761931)) (node (lf 8523800663) (lf 1071964470836396100) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 10000343173) (lf 3260675) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 954870335466537012) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740152582155) (lf 3391803) (lf 24740152582155) (lf 24740152582155)) (node (lf 8707709976289488486540) (lf 7822203192758487072784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044945627757707400) (lf 9298122893429356281928) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 6125057704176870785044) (lf 1941613) (lf 1941613))) (node (node (lf 11879456905) (lf 3539313) (lf 11879456905) (lf 11879456905)) (node (lf 64324987412517) (lf 112161863598126) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972369477) (lf 85222217941014) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194349) (lf 9076689888258703278118) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551960982613777399822) (lf 13422362691) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124558540946620442) (lf 6641584558137745408030) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 891820488761327684) (lf 2056403) (lf 2056403)) (lf 1144050111280234678))) (node (node (node (lf 2617368583) (lf 3178765) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 1080976073842098252) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377215173) (lf 810743596881182766) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 1044931879969292300) (lf 7047274567) (lf 7047274567))) (node (node (lf 774698310208405636) (lf 3342661) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 7896161305839299887120) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285601153036) (lf 85221278679048) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091621) (lf 891795194289520662) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283283) (lf 3359103) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 139650057355316) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098999269653250196) (lf 1062939682415673380) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986913395) (lf 1044943977013116998) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 1597536) (lf 1400995) (lf 1400995)) (node (lf 9224227824150015983770) (lf 7084360459103108497438) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 127553751547992) (lf 1826911) (lf 1826911)) (lf 1693418338862694456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980484285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 918826693899681832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309023) (lf 6641611585233067819048) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 792714907404632072) (lf 876645) (lf 876645))) (node (node (lf 40133315338245) (lf 3178789) (lf 40133315338245) (lf 40133315338245)) (node (lf 11611234443) (lf 109960827043856) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 1080959575597514798) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161895) (lf 7231871352502177021966) (lf 7584161895) (lf 7584161895))) (node (node (lf 10671480971) (lf 3490139) (lf 10671480971) (lf 10671480971)) (node (lf 97318524493969) (lf 95668786282536) (lf 97318524493969) (lf 97318524493969)) (node (lf 1958031) (lf 747682759824424974) (lf 1958031) (lf 1958031)) (node (lf 69826572574767) (lf 1098975077108449316) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282224791) (lf 1135014318145765392) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 117661166649416) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 138001864065092) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461525) (lf 1107994367903711288) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 872488965) (lf 17047716080) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 1144021519279570988) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702584) (lf 7379562412976084877352) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 3522861) (lf 110512261111941) (lf 110512261111941)) (node (lf 95119232770189) (lf 6715371526736136437776) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532535098123534344) (lf 1080963973644025910) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8855486620552901755048) (lf 1044913185855307790) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97316511015049) (lf 3359083) (lf 97316511015049) (lf 97316511015049)) (node (lf 3557187603) (lf 109962706092076) (lf 3557187603) (lf 3557187603)) (node (lf 131955087179920) (lf 137998641856532) (lf 131955087179920) (lf 131955087179920)) (node (lf 16040943791) (lf 1107982276497424422) (lf 16040943791) (lf 16040943791))) (node (node (lf 10067542152) (lf 12080930868) (lf 10067542152) (lf 10067542152)) (node (lf 4362543145) (lf 14362083414) (lf 4362543145) (lf 4362543145)) (node (lf 778267) (lf 108862053597240) (lf 778267) (lf 778267)) (node (lf 69826975260727) (lf 1107994367903858758) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 1080971125167358006) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 7822203208151649861676) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 8560181037701221892104) (lf 15638241477) (lf 15638241477))) (node (node (lf 42332338626565) (lf 3375425) (lf 42332338626565) (lf 42332338626565)) (node (lf 25841409253391) (lf 9297969740255699828752) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 1144046255204073568) (lf 15772262603) (lf 15772262603)) (node (lf 62129722662989) (lf 7305658332095684329492) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 131953073193006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1130531059885998102) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974511) (lf 108863462883384) (lf 1974511) (lf 1974511))) (node (node (lf 14966841503) (lf 13691805772) (lf 14966841503) (lf 14966841503)) (node (lf 1548443) (lf 7822176178857304195102) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1044942876092203076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 7986913385))) (node (node (node (lf 4765048839) (lf 3244303) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289445) (lf 117660831187030) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747289221) (lf 7896026214343152943150) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 7305793435686459179020) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3293511) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 8855401004873196158992) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480325) (lf 1062934733338279944) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091565) (lf 9076689879462610255894) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283269) (lf 3473791) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 116560447045686) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 137999849816102) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 129754184122456) (lf 16443662515) (lf 16443662515))) (node (node (lf 29140078338053) (lf 16912449603) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389140541) (lf 8855301933377975222302) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 138005219033176) (lf 8523604055) (lf 8523604055)) (lf 1040507)))) (node (node (node (node (lf 1335429) (lf 14093884496544902529086) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 783720904101576748) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 7822203205952626606120) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 6125057697579801018376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605864921497911300) (lf 3326245) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 9664462864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 9298023803242437673012) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 9076545759876487626766) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 106114751766697) (lf 109962437656616) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966907023) (lf 85221681070094) (lf 14966907023) (lf 14966907023)) (node (lf 13503521126143666995246) (lf 1044925280483213348) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14429905047) (lf 10603749406) (lf 14429905047) (lf 14429905047)) (node (lf 1107986125593821334) (lf 139651399532616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973401673) (lf 16845766744) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980628) (lf 135247849783352) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409392645) (lf 17047617728) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427527) (lf 107214061436974) (lf 127005338427527) (lf 127005338427527)) (node (lf 175926223028280) (lf 9371846801737359360040) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 96766150770696) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 3506479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577765) (lf 9371702673355143708688) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 7896107289032050409536) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 891790797451083790) (lf 7449976939) (lf 7449976939))) (node (node (lf 11879456911) (lf 3244399) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 11543511084) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1062934734143586324) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 1044926379994841126) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269907) (lf 12214362166) (lf 1269907) (lf 1269907)) (node (lf 499755) (lf 16107044960) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 127553751547960) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 1071984262045827160) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 918839888039215168) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 792723703766220812) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797105876965343236) (lf 3506497) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11142112669538808283150) (lf 819734303461523472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 747682759421771784) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 891794095985967124) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 105565196386356) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319301) (lf 96768030367780) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856689) (lf 130853695766584) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1581201) (lf 14228676692) (lf 1581201) (lf 1581201)) (node (lf 1564827) (lf 9371702681051725103134) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 108862053744710) (lf 8389402717) (lf 8389402717)) (lf 7986815033))) (node (node (node (lf 13355786375) (lf 3490065) (lf 13355786375) (lf 13355786375)) (node (lf 1044931881915957412) (lf 138551552344160) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412634141899923931268) (lf 7822284274044454305838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 9076861010750892507148) (lf 16040927463) (lf 16040927463))) (node (node (lf 25839664226315) (lf 3457357) (lf 25839664226315) (lf 25839664226315)) (node (lf 131403384938639) (lf 98966650126366) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 1130494775330652172) (lf 15906480269) (lf 15906480269)) (node (lf 130307497500845) (lf 747687701855387684) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371475) (lf 9664225296) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 138550679928886) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 137999850078246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 1062977067220303976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414891845003001860) (lf 17047249022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 7822338308443889827870) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1130537662458789992) (lf 17114587351) (lf 17114587351)) (lf 2089211)))) (node (node (node (node (lf 1335431) (lf 17114783967) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 878307491996762156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114341567) (lf 9371729708147047514152) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 738665111585325064) (lf 1876163) (lf 1876163))) (node (node (lf 9731907719) (lf 3260711) (lf 9731907719) (lf 9731907719)) (node (lf 59926403915789) (lf 6198817656675055681552) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 1135006070466150452) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807456308923179341512744) (lf 96766553423886) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9346855575561) (lf 3539297) (lf 9346855575561) (lf 9346855575561)) (node (lf 132504104607913) (lf 11275075624) (lf 132504104607913) (lf 132504104607913)) (node (lf 1974477) (lf 1130512367651176462) (lf 1974477) (lf 1974477)) (node (lf 132507192090799) (lf 1044925280483475492) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 13087604776) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813353) (lf 131955086458956) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 138004548419692) (lf 6510288969) (lf 6510288969)) (node (lf 1135041811574325428) (lf 891820484265033796) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 1144021519413788718) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581245) (lf 9298113868637915480104) (lf 1581245) (lf 1581245)) (node (lf 7852630117) (lf 882780298319167496) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3424567) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 7822194185559232315408) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 8855401031261475225664) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 1044913185855569934) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187981) (lf 3375473) (lf 1187981) (lf 1187981)) (node (lf 16308920467) (lf 98967723868206) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 747682760361295894) (lf 14430134419) (lf 14430134419)) (node (lf 202317723713644) (lf 891803991590617126) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 52228882882575) (lf 12885450816) (lf 52228882882575) (lf 52228882882575)) (node (lf 516139) (lf 139654083887216) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 130852286480440) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 1108019656671527000) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 1543577607) (lf 1543577607)) (node (lf 10920940896786378424328) (lf 1135014321366990912) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 97926681079912863791333380) (lf 9371765739143089799212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 792724803277864972) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835723) (lf 3195205) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567594819598) (lf 9298059812248247402512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458639373) (lf 85221278416904) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057873069) (lf 7305658333195195957270) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1243039678052057092) (lf 3441021) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1098981675319574692) (lf 117659824472116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 990909030104334484) (lf 891802896575283236) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1974505) (lf 107763951403076) (lf 1974505) (lf 1974505))) (node (node (lf 352291) (lf 14362894422) (lf 352291) (lf 352291)) (node (lf 2056371) (lf 774706003769131038) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1062958374113345606) (lf 14832804045) (lf 14832804045)) (lf 7852466233))) (node (node (node (lf 11208417415) (lf 3211543) (lf 11208417415) (lf 11208417415)) (node (lf 1044931881915941000) (lf 1144046259834699888) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12027664485213765386246) (lf 9298023799943902789678) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577847527) (lf 675618013189423118) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 3408215) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715651726) (lf 112160789856286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663175) (lf 85221546852364) (lf 1663175) (lf 1663175)) (node (lf 8855504637150434525356) (lf 8560036937906308562980) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447049751) (lf 774708755769425936) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 116561118134336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 1130534359494672422) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 1108015262517346412) (lf 8389566517) (lf 8389566517))) (node (node (lf 125905692598437) (lf 89620801650718) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091061) (lf 963857188119035934) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 1108015261108060268) (lf 17114587295) (lf 17114587295)) (lf 14020088513050675347548))))) (node (node (node (node (node (lf 155655) (lf 16980549853) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 774711505823563816) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592287) (lf 7379472340983537303592) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818520) (lf 792711608869699592) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 22541129293831) (lf 3473695) (lf 22541129293831) (lf 22541129293831)) (node (lf 3154468875) (lf 98965710602256) (lf 3154468875) (lf 3154468875)) (node (lf 15503794375) (lf 918829987938271278) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 792723703900438542) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 3277145) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524526737) (lf 138549069316126) (lf 97318524526737) (lf 97318524526737)) (node (lf 1630351) (lf 1062934733606715404) (lf 1630351) (lf 1630351)) (node (lf 69826572574827) (lf 96768029818916) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282159251) (lf 900809545336029200) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418967) (lf 139650862661696) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 11812167736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664576213) (lf 108857557303352) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597587) (lf 17114833089) (lf 1597587) (lf 1597587)) (node (lf 96218610196615) (lf 1080971124496269356) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325167) (lf 8855256902879259574312) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 7231871349203642138632) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3391789) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068532865973856010252) (lf 8855148803294062952464) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 918834385984782390) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 882783596854050830) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731956877) (lf 3342691) (lf 9731956877) (lf 9731956877)) (node (lf 8855301943827363070096) (lf 98967589650476) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16174915785) (lf 1130494775867523092) (lf 16174915785) (lf 16174915785)) (node (lf 16175194287) (lf 96768164036646) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237141) (lf 11677491246) (lf 1237141) (lf 1237141)) (node (lf 35737953542185) (lf 131955623329876) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 138005219508342) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 1107993268392230980) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 1144013272338382900) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 7084333445201925619756) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 882780299661443080) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3506491) (lf 42332338626571) (lf 42332338626571)) (node (lf 8707709974640019669132) (lf 9297942718657935556624) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 9298113888429124780108) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 738671706507608084) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1450129) (lf 3391859) (lf 1450129) (lf 1450129)) (node (lf 31339638464533) (lf 116559910174766) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 137998776074262) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194345) (lf 1044926379995103270) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671546511) (lf 13423370312) (lf 10671546511) (lf 10671546511)) (node (lf 1564861) (lf 6715371534432717832222) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1130512371275055172) (lf 1728667) (lf 1728667)) (lf 1112522164304265398))) (node (node (node (lf 4764852231) (lf 3195149) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289447) (lf 1135019269370642508) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111478853765) (lf 7084369475098456277038) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1062946278478807052) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3162439) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221927) (lf 8855391997673941401616) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601103884) (lf 137997836812296) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057823949) (lf 882787996242837526) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147925125) (lf 3383707) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 96768164585510) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 1071965574777389126) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1466531) (lf 16107462768) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 810734800788160542) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 138004279394392) (lf 6510338135) (lf 6510338135)) (lf 1693418338057388088)))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 954855490918711336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341879) (lf 6715398561528040243240) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 666607515399782408) (lf 827427) (lf 827427))) (node (node (lf 40134926016521) (lf 3195173) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772000427) (lf 112159850332176) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 1144009971320225838) (lf 15503909063) (lf 15503909063)) (node (lf 7047274537) (lf 7305658328797149446158) (lf 7047274537) (lf 7047274537))) (node (node (lf 11745222795) (lf 3318163) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849705) (lf 98967321215016) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040681671) (lf 1130494775464869902) (lf 16040681671) (lf 16040681671)) (node (lf 69826438324271) (lf 1107982276363206692) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429708439) (lf 1144003925214478352) (lf 14429708439) (lf 14429708439)) (node (lf 855784546461073558) (lf 13422559304) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973401685) (lf 108863463579718) (lf 5973401685) (lf 5973401685)) (node (lf 139104664461493) (lf 127550328864824) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409359877) (lf 139654890127552) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774343) (lf 864786790262095907) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702584) (lf 864783493874843688) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 8707610875103090622472) (lf 1990851) (lf 1990851))) (node (node (lf 11342585993) (lf 3359023) (lf 11342585993) (lf 11342585993)) (node (lf 130303739125925) (lf 7379454313390888255504) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532535098123517960) (lf 1135007169977778230) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1049465172316979368) (lf 1107963581578018830) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956873) (lf 3244397) (lf 9731956873) (lf 9731956873)) (node (lf 3691405331) (lf 112161729380396) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 137998642118676) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 882796790993584166) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617616424) (lf 131955757547606) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 104576584825608356753915930) (lf 138001997414456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162455) (lf 9076843028238220197958) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 1144014371850010678) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1044909887320686600) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 3408193) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810471) (lf 7379517363785671557136) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 1144052852273938528) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662957) (lf 96766955814932) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 138550143057966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 1062934734277804054) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194289) (lf 11811881016) (lf 16175194289) (lf 16175194289))) (node (node (lf 8191210140077751713934) (lf 14227767331) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056381) (lf 756691605259616286) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1130531062973005892) (lf 1810525) (lf 1810525)) (lf 7986913369))) (node (node (node (lf 9597689991) (lf 3408145) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 1144031966183538774) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907840311429) (lf 819750796135940142) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798663) (lf 882782498684698636) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828891648401540) (lf 3342663) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403384971431) (lf 92369580261406) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758931085) (lf 1130538755527983112) (lf 13758931085) (lf 13758931085)) (node (lf 132507057627309) (lf 1044917583902081046) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087049461892) (lf 3506559) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 30239992635415) (lf 117659958689846) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 130853695766616) (lf 16577880275) (lf 16577880275))) (node (node (lf 55528894341157) (lf 16913031292) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074925) (lf 9298023791147809767454) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1062977065811017832) (lf 6376054815) (lf 6376054815)) (lf 1007731)))) (node (node (node (node (lf 1597573) (lf 14093884496544902398014) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 878297596391964716) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 783718700582027304) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 792723703497785352) (lf 1892581) (lf 1892581))) (node (node (lf 9740205152082650513412) (lf 3162407) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1417261) (lf 131951059927056) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 7822320306140008218676) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161833) (lf 96766553161742) (lf 7584161833) (lf 7584161833))) (node (node (lf 11745353871) (lf 3473761) (lf 11745353871) (lf 11745353871)) (node (lf 97318390276241) (lf 112161460944936) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040648847) (lf 137998239203342) (lf 16040648847) (lf 16040648847)) (node (lf 13503584176538450182190) (lf 1062939679261130788) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 100615985488019) (lf 13087522846) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220062870) (lf 116561923440716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287332425) (lf 127555161251944) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980596) (lf 1108013059601662008) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483134469) (lf 16913400000) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 1080971124630487086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 175926223011896) (lf 918826689403387944) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 1044931879700856840) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3391797) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 6641602564839673528336) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 918839883542921280) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133265261412394) (lf 8560181040999756775438) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (node (lf 16308936883) (lf 131952938975276) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 1130534358286712852) (lf 16309199059) (lf 16309199059)) (node (lf 9372026984762366017710) (lf 1062940778772758566) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269899) (lf 13087719478) (lf 1269899) (lf 1269899)) (node (lf 499739) (lf 16912449632) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 138004279394360) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 1099005860212703320) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920724715757726105608) (lf 918841539252813888) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 46734143692805) (lf 9297969755648862617644) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547845) (lf 738667308461096972) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11142328850567594852390) (lf 8855256889685120040976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 1130494775062216712) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1044916484390453268) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859460773) (lf 109963242962996) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 138000521789476) (lf 134705007206597) (lf 134705007206597)) (node (lf 1974509) (lf 134152230699064) (lf 1974509) (lf 1974509))) (node (node (lf 12886196368) (lf 14362001443) (lf 12886196368) (lf 12886196368)) (node (lf 2056383) (lf 7084324430306089467934) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 138001997561926) (lf 6241820749) (lf 6241820749)) (lf 7986683961))) (node (node (node (lf 10134610055) (lf 3522833) (lf 10134610055) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 139648916504672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 7896071250339426730030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 792714907807285262) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204103) (lf 3539277) (lf 17043571204103) (lf 17043571204103)) (node (lf 7010555477762724118670) (lf 100066161770526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 96766418706444) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 7231871364596804927524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832446984211) (lf 13087408144) (lf 47832446984211) (lf 47832446984211)) (node (lf 93694038668630720082395158) (lf 139650191573046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 1044926383417786406) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 1099005864239333480) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044026257412) (lf 878294296917508126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 7896161313535881281566) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 1130538761970434152) (lf 14967038111) (lf 14967038111)) (lf 2056435)))) (node (node (node (node (lf 1597575) (lf 17114783935) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 900827139401121836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 7822230227550390878248) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3309863) (lf 92918464454791) (lf 92918464454791)) (node (lf 11068316684945203691532) (lf 6420178585559972954128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166964745) (lf 1144013269855109172) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404841) (lf 1044931880103510030) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1224988445433233416) (lf 3162467) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7084346957107568115856) (lf 131952670539816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1679505) (lf 1044920335231418382) (lf 1679505) (lf 1679505)) (node (lf 16175194343) (lf 9076861023945032040484) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532423) (lf 11544059948) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 138552156323916) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438565960) (lf 130853696135278) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023543) (lf 8560181070686570725444) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 819754099167117364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581233) (lf 1080956277062631464) (lf 1581233) (lf 1581233)) (node (lf 7315693637) (lf 74772696727560) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3522871) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 6715398548333900709904) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490495625) (lf 9298122889031309770816) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 1107963581578280974) (lf 16040943819) (lf 16040943819))) (node (node (lf 11879456909) (lf 3408241) (lf 11879456909) (lf 11879456909)) (node (lf 8929043885775664726162) (lf 100067235512366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 1130494776001740822) (lf 16309182611) (lf 16309182611)) (node (lf 202317723713640) (lf 8560181054193896308774) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10551816850382935736334) (lf 13087801408) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516123) (lf 139654889193596) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 138004682096696) (lf 2056415) (lf 2056415)) (node (lf 135805189939383) (lf 9076861061328427384936) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 918844288233209928) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115941660810297348) (lf 7896071249239915102252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 96766418944012) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3227973) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510375) (lf 7822338300747308433424) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 137997836550152) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 96767090032662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981059645083369476) (lf 3473789) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1098981675319574676) (lf 12080382004) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098999269653364884) (lf 1130512369127571492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175145137) (lf 1044942877501489220) (lf 16175145137) (lf 16175145137))) (node (node (lf 417827) (lf 786467) (lf 417827) (lf 417827)) (node (lf 1400987) (lf 6715398556030482104350) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 1130533262130511942) (lf 16980353237) (lf 16980353237)) (lf 7047159865))) (node (node (node (lf 13355901063) (lf 3277079) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 86871082516496) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 9371810776238875213870) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 7305586271203111387150) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 3424599) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715618958) (lf 116558836432926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958091) (lf 137998104985612) (lf 1958091) (lf 1958091)) (node (lf 9298240007368015970476) (lf 8707610890496253411364) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832446984199) (lf 878297594512916496) (lf 47832446984199) (lf 47832446984199)) (node (lf 93696104730989123407757334) (lf 117660629778496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 1130537658029604902) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 1108016362028974190) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517145063557) (lf 107212987695134) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091053) (lf 9371909846634584522782) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1130538762238869612) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675347516))))))
set_option maxRecDepth 524288 in
private def p37688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e2602c823f0d0a19ec7c68fab1f121f5c7d74fad92aa223a7c6cfad1f0e1f4c7c64fad8fbe1f547d64f6780be018402d80591d1e3ad475481e3047e3b3633d8ea38fbe3ada741c05f00b6016422690370a0e3a4474587df1d2612dc7514e7d80be018402d805911be3c947a68f6303c608fc33d87df1ec9237e81b80d78a0e3a22002c00506ce017402f806100b6016406b800711be141c73c889583c61a1c11e886584ce21367418e7d0fbe3a0222dc84d1129001e0d380d70112046c061805f00c2219416f8f671d9a3cf479885490fbe3cfc3b0800b000e000429684d508b53d9e030805b00b2078c1728ea91d6a1f7c75b867b04ce08f216fc1a708a6017c02d808500b2113427e850705be3a2c74887df1d263a8e33c84930afe3a863eb8e9485bf11340f182df0d0e08f4249825f0312015c0148bc1836e0302432c1a701ae114c061805f00c2016c04280591cee06cc08b8185178221942624bc188a6017c02d808500b2113427e84b7178218360f182df0c1a030412f8057005139de08d81d697833a2c74887df1d250b8e17182df07c9035e02e806100b622240d3808900be018402c800b000e000406b88691e4a3d347688f6303c615243ef8f650cf608f41318f050c8e0d1c818845e90d3017c02d8059089a141c7448e971d3a1a1c249857f0fae3a9206bc1a7010e0224030805b120e035c43449078a0e12dc74b8e9d0fbe3a7a46fce7f05ca3b72432c8651d1d220649b890681af033c06b4879a0422202331c6610cc63dfa434c00b000e00047688e771ec52196133860d83c6183242dc1fb0051215e28390528c1b08f433d868709891376820888082b71c1417e400582b6074c5e08367010e022408d80c3000a215c26a84df09ba10640ae8b2d0c1a14b20aec05f00b60572306c3f70eae400a26ec30506162c2a002c15b03a62f04043808900ba016c00284d509be13743068b8f15f617ac0d881bf108f220442d884392221812306c05b087e10641b3805f02bb021402c80d7090e148425b85070a0a3a2475082fd03c608f4149828b04fa195437e40d788a6017402f8061010a0164004800700023b8479281a703c63b442628f630cf6152411e815d04c621e478288470c8e22440f9400580b601745e081d3087e056c04480c30016001400080d710ca21a441d88431262237c22e860b0c1a18e431f8ea3165a2e2457d83f7036206fc80188810dde216c5c8893d0e813a8e02d8061087e0b2c82e87350e2e3a8c2838f6682b7074c5e080870112033c42b815a91133b842838e7a90af1fb402d805d11122bec42b8b8e9cef152422dc15d205e116a444c7ed00ba016c28d8b9b15fa215e2f481b1037e222442b896f0f4e205a0adc05d00b6056c5ca8afb171e06c40df85eb1102216c48888270c0a23862ea8b9282b7415402d806100be017482b8419010a002c003800120b240fc0d881bf1102221442d8851114a22f482e87f50bf21cd4411879f07020ecc1e1832b20360a8431f845d11c2211c43c815b1cee1cd42fc841920920bb482d505d8a362e8282dc7f5104610f43cf83e506520e0282cc27b096e3c9282bc30b162a415628d8b16a0a7141417e50518fea08fc34086851045413e342823ca077078c11f4bc19782046c81d81d6a09b0a2c827503b8806102c5e08b410112103c2018bc120761004043904ca09f0c0c17e504d970e2cac589828b06061cd4825c11705f940ee067903aa083259c4884e779cf6069c73b503582c605a40144bc18112021c820840d0816074c81a80c3178141262838d8e978310342079039207e13542068bc115de2bc41fb828b200620a441382bf1fee2c1c0fe8af50efa1be41cf8f57208f18a43cb504585160bf2821c5dd0ab9410620680cf207f074c57e851b15f540962d485a507820ec4812503da04618125e0c30506162f0281dcb7b0a362de281cc1d3161140de0f18687047d40d60e98af2a06714d42b1503182be40be470902d926e21e2497c949125d40ae3b48794920b24142cf502992aa2372813c687047923ee4b388fa914f256c45350258c0a200c811cfd5122540864b389569203246c48048ff90a223fa80fc6f10c65407658481d3170d406e00580090002191c22e81f52033238c4878892a02f178427d501587ee400a482c8dd12aa2412809c77d07e22002808c9650e79403e14582f8a01b0a2c37a81fd05811ace30b87c28d631ac430b86b2a01719f43e1493f92b21b4c427893f0e8125964b28967127925060b6846d0ac9215642a8940a0133f2c4ab500787b20c02802c1e503ce0f92801c28b058940063f983ff0dee203a7ffc6970e7d3ff62018fe49ff73fa42174ff991aa048443ac85710e93fde0fc83fb057d3fd646788b792b622da4c4c44f08a217324c3c989130e00a27f9c58f0a62154a7f8c5310ae93fbe1998fea9fdb0fb45c94feb85160fec1f24fe99faa233a7f3c405080631a27f2c32b06f53f8e32b84769fc3223444bc953112d3f7e06181209fbb10dc21a48d792e210bc42cc85911ad3f6e4b688b3928622ca457c967115d3f6629a855e9faf07fc13c4fd592b625627e9c8cd1fa3259c4404fcf92de3f3648d88889f97259c4b24fc987f60b027e3c433086f25944b388cc886b10dc1d884348c1306c42f584070385181e30485a10c0d3f1636183df0b99) (ReplayFast.packedGroup 6 0x1b42404eb386660f92757c7d10f9e3e3a756c1e30d0218ca755c89710b93aa60378d1a959b3aa4566877b15953aa63be878115d1223e04a888f1d4f255442f4ea3888a11fc74dc0951d2b239c4a9885c9d270a2c17b476f8c661fdc3b785cc92b319d4355494b880a10ba427c959109e244c301485190a2252a748c5d50ff93a3e221845c9d1b254c4734e8b83b207ca3ffc7eb0ffd1ff63f587fc9d071fac1f887fe9cf31fdc3b585cc9ae30d1c31d803b03e9346e14580bd023103be0c785f7039d03ae075801101dd346646f8602800f10140034d0f8f1a1e1c3194d0d8fda1e94409493187e61b5c401491f87da17542f389078c0a237e21985a59232246c46a44e785160c1417e44e389c6169427348c18ba2165c2ff48958aea23fc442488980a611ca434c53d0a0e160a41fc85f107b003441f883c90cb181440c884d9f96244241dcf6b1ea21f5c7bc482390463d3c3ea8f7290471f7c3e98f588e2f109c21d460d8c9e098c35640878c7607ca002c00500ba021c030805900be3b74770805b1cfe0b941758eeb1dca1f7c7744579887e0bce3b18324810f001402e805f00b639e4002805d00b6016404382f305d6141c42645578f7a20d2179c087000a017402d805905ca2254112884d02bb1d8425b86b0810f001402e806100b62222002c00500be018402d80871d1e3c9408d8fae811315542ab85cc810f0014030805b010e3a6c044838d1d523aec3ea87d11d6e3ae43b0867b04ce0b7a044c00500c2016c0438e9b03c6343a043c0050236018402c81c705c6021c04482e5023200840db81a5071a0e241c1815d1bc636bc3eb8dd685d7078c33d82670475057608d82ea811301840028d911b1e021c02c811b038e0b8c0ae8389070602241f2415d9b22363c02c811b038e0b8c0d28021029e04641798d0c8113046c46f4087800a01842bc81e3000a021c044806100b2069c0ca8ed11e9a3d8c3ef87dd1eca3da433d875d0c9608f411f86a904c60bcc25e8f051eb60d1c80d84d509be033c0ae457985ca078c0ca8f8885c702f4176811885bf192c35540d786760f92002c00500be016c02c85071d163a443eb87df1d2a3a4c2bf844d096e19e4249400b86660e42003c3ed0865001634381e300b6016406b8507000e001481b823b04ce002a060c2970645002e2268059032a124c2588ea71d661f7c7584005800e046c06b805b00b200141c185070d0e11340ca818d092612c468d8d1900160b8a002c0d700b2001c08d80050112030c02d80850c1a2da2003c0d70a0e1a1c0f1844d00b20b7c24984fd0a42001c81b823b04be114c08d80c3010a01640d3818700ae00a40db80c1051a10fc19140078d0e016422682df092612dc2838007071a016c2758ec11d7e1f7c75740078d0e016406b81e3047a0c2c00342df81ae030c02c82df032a40da16fc485032a0b7a275c4eb1d7a1f5475544eb8fae1f4c756443b8fea208a06bc05b0d0e113402c80d7120e124a06bc48510d1002649b88c0800b0d9c02e805f00c2016c02c8005001239fc7708edd05ca3bb2004c36700ba017c02d8e7900ba018402d805903c61a1c11e850710ca2222002c0d7000a0d9c08d805f00c2016c02c85791e7235c47928e8f1ae6112c0e380090232140428580110042069421d8761097a19342758e8c8877017c0308f3d1e621f7c79f42e988963a0a004c05f00c2035c2bc8f2500b63a3c17082e9038e35cc6b883670236016400481a5029e0bae1f2800b8876075a004c0d700be018402d85791d1e001479c8f25021e142c2808f3d05d63d0c165844b1ae635c4043811b00b2002c004800103123cc47508ef90fbe3cfc3b084bd0c9a13ac2e6857b0a6a3d14238866909da3d0435a829d0c8207cc446883b123e24c430a87ad0e2d3a8622581e100aa00a2746c4770a6a17321abc35506ae0f922bcc0d7000a0d9c08d806100b601640f18579047e1a1433d8e8d1d763adc3ea8ea89d1b078c02c823f0cf61a140e381190a16004401081a50b0214d47468f9d1f3e1f7c7c14e8d8c4a185c741c4790a3611da2bcc0d700c2016c2bc8e9b03c60d9c687c06100b601647548eb51a1e3b3411e4d0f80c2016c1338ea28af3018406b82e51b22363c0028f5b05ea0bcc17681c706ce046c02c85010a1615e40d2814f1a1b0f9446fc43d03ad15e67b18f4d089636446c781e30fbe3d9425e864d0cf615e42e6853b0a6a18cc23884ed0d8515e625e875d09d5035e002805f00b6016406b8367206e046c46f85071d1a140c27e84b1089a3a2c2bc8e9081af3a0c002844d0236017c02d805901ae141c7468e8b1d2212c427e85030af315e424986831d4115e62588d0d1a1e15e42e6876309d540be2ee85cca0430fd40eb4f678af21732741c05b0186046c0028e830d0e0d9c02c80850c1a11347b384928c1b13f40f18687047a0c2c17281a7089a12c468c860d030a075a7b3c1e30d0e08f41858e99831e075a275c4eb0a593a0e1b3805903c61a1c11e844d00b602142838e991a263444258849309fa140c2bc85cd09d614b473e875d04f939f632d805508e9238e48788e2800b00141b3805d00be018402c8e7d1d063b74776c1e3047e1a1433d8eed1dd61f547724e8386ce001473e805d00be016c02c90371cf3141c73c4e7d823639f47418f671f5f071c7c6c43f03ad)) (q (ReplayFast.packedGroup 6 0x87a40ac7ed1029205e3f6881690271fb4409490d86064032485c7eb202520063f588008907111424148038fd6200a40cc7ed1031236625190e0917f236445f488b91b2222a43bc8d910ed231648d88c49197246c48c484b9196212a431c8cb10c52126487884891db243c47640419286010247ac94311e923c64a188f09147250c4514873928621ca45cc94d11711d9e4ad876690a7256c429484592b62112479c95b11e51ade4b386b68b5f259c2d748bb92ce22ea433c95510cd20e64a988388ecf251c3b346b7925a1ada30ac9270c2924264928614918f248c30a45af921216ba462c90d0b5d214e48585ae878b231c1e24845918a0f12020c85300810036422800c90832104006483990720032424c8490019212e425800ca0cb20143289064a123019c848507780da41da846c49f21193ebe0f08fae90771fdc41d41f38c8207ca75cc06d1d7103be0d980ee9ae309446b8488988962222306c67b0c190b8e03c82e282a706d40a947758fee1dd214ac1e5052908ee0f1823a8473078c11c421383c2084a108c1e1042108360f0820c841f0784107423783c608da239c44b08e511e622584788d871fe43614493889a124a19fc1e7067d150622885408417078410541cf8366073a407c7f3101d11d6225847488e3112c238438d80fa0e32860c5f9218124ce3418932a13b01e484e5037810240da73ec44b1cf940062f09000a1d713bc23a50e987b20f4c1c850e78052189411d50e58a6a1602871c18500510b2603981e304ca0b9411d42c385860f2c16450cd8b5e0f14866890ca0b7128c82d50e1807a416a86fc6b90df1426632990989fdf107c7f750cd9236231a450c8cb1141429612590a488bb00e4067845ca09f19f4866438d83c60e3482750dd907a23a286dc5c30b1543661658102a1af153c86ac91311f3256c47c505b888618e482d50d38372075a861c4452185054673c85cd02a21502868d0690f81117e221845e8443076c11050a583b6199c85250cf87fa0f92838c1db21220b4c83850cd90361f02865c11d012908fe03e81e3071a08fa83fc65120fd4326332847ea18f00bc04b50c5821e00a2861c56b0901419e3329066a1831cd438b50979d4e025a2bec57d212d145628a85cc9267113403f857f0925248638a86151266255449050bf8ebe1ab249bc069126d42f62ee855ea17309c485c50bb832a0e52432c5e910c942e63a586aca16f132c2e64949820621ae4a9886a926b252449a50b58e2a42ce45088cb1275230e4b388c30789057e0a48549007a057a858c7690f8142b62b58445215942be1fe835aa15b092433990ad192b0da483b456583c632522b0c5610b661592851c06d214511de2258476a15b41ac24050ab8cee1aaa854c5c30b7a160275fc3d905ed237646e895500da3afa43dc95310f5429e025816e8c1f183c30590a586d2088284cc44b009e4262851c66f20d602660ed80988db31ad436c50a18292060a84fc5390b99427617282ea90c31894313802886eb11141ba886120ee41ae83588eca1371134324804f0966426627c8474a12f15dc2e650958be61732473c05f056f3ae415b88e6a12719ac38a50918cd611fa847c04b01cd4236030866ea11717e421d438b870a0e2c1f25089868210ac1d7508789661ab2842c9551242185211ec1e30479420e75380929d7f23a475c409b83b6017c04cc6711d7d000604c800101354206221803308bd418e83186f8a0ff1da44028794a0fb0a4c1f24ea79d4e237283dc34102dd41e60199060a0ef076c3398220a0eb11140ed8673044212041b390738ace1f1a838c8ed20d6087a337c4450cde15a4240506f85ce0baa836c589012d0ade4a9885d012d0aae15b82ab07c941ae487889e9ddb19f440d8eed20d318a439b506788fe3a3449450658df6418e3148794a0c3110c321854708bd162643188cb11de11fa23ec44508f9161e2c385bb0b11417e29a8584a0bb1da432b8632a0b7152422f4fe388963f8a001c05d0306000c04b50598066025a82bc04b1dc141061ba904083031114240818110fe23aa430c66f0ade12021cbc90f10c10e561ca83d1072d35c60ec8d70a0ab1e5419b8702a083076c820489b913621b64a4886ca0a7076c124821f1d56025a820c66700d2088249bc1db02920da41108183113a21fe49b887e86cb07fc0b6836186ca0f241b0503f83621fb42f48415102e3f3c0e150278be612142c04c958102409a62bc18f0bee161262ac4bd0c9a1aa23cec79d192a0fcc62a479d87da0fa41f58c568f33101c2f58d188e071e7430d87988dff1c0c30c86fea0631fac2ed80cf12621b5c152901b92be22ae4a188aa915b23644564fbd85020b6a7d7c65b04253e6e05d80e49f2b1da43cb4f89883e0e3a7a2c6171e87186439b4f41819e2e6a79fc95311ce11fa0f9c1d9006e0a740f94f398ed23bb2798c0bb02313c9605d80e88f931fd43f988308f8b1f1431187c89df3078c11fc685047d139e20c84e6919325c41e288d9119122f64a688bc9ddb19f440d87c29dd70b04164828d01cd3b963e187c1071a160a770c0bb01cd3b460db80e6907714dc3ba4823904620ea766c1e5051a00a2760c66f00c211fc74a80989d4701847514ebf86d6088275dc01d0c653ae6339847f888a11fa75bceb70fb61f647ca4eb79f361f7c7de4eb5888a) (q (ReplayFast.packedGroup 6 0xbac448821f05a63b0c2838fb121ba0ada87cd0f910b922460968e510062227c1cb8097092a3eec2528fa9009e224286ec12d1ca2437424d804f1f51030606081f0a27719347d44eab85a60254755821e85d704b4728913b22863efc89e82eb1cea013489f514b9f5204b472884a51f750bae7be91431f7e00ac00782eb228b3d2409691451ca125262838ec285d704b4728909d05d63b0c165805b016e0474049894910b9450e096914b1ca144ee7e0812d1ca244ec73a9143229a44f689e8f1f0c9e09047be90bf9f7612540968e51093e3ec433c90bea27b04b489e8e50a28f04b4728849f1f75450e0968e51005a450c7d891471d86016c08e809310ba21ac8a6812d1ca2047405b805b229e3c7c1228f491efa020486c82eaa29f19e4120864f096e1ab43b08f7ca28f04b4728914f228e3efa8a7c07b048204b4728824d1e923df417291498d0e08ea8a1c12d1ca2450c7619149229b3efc8a5c2551f3145260968e51228f3df484e8f49228b09247cc5143805a047489b5141a26a11fa89dc12d1ca244ec89fcf1f227b093c7cc50dd825a394424a849b21b944de02d9136a2773e6489cc241025a394412a8f7d1f7e448e1599122a26f424489ace95012500f601e834703e944ce0348369044144c632c8210a25f0ccc20f8392a25b16c42c2512b87f6400a7ecc16b1fb144a60c48152a247193c10750958a6a4252890c03f0c8e43c41a388e508b607d2878c54908bd04b60968f7ca1bb3ea4448c64d12810ac633a90f082bf08f411d82111fde083a09cc65b042104b60968ec303563b641588f4900e6099409c8495028a40b405a8fa9008e010c78f8e7503b202dc7dd84971f62159475781951de23e64031834702bd04e67dd82b11e9201cc1328145205a3ea40d58ed9027239d401a812d1d8643b47e088911f62424447490290a92416c22f8fbf0c6a19ec26190bea05b012425f80b4827304b476182b11e9243b47e088911f624244474902904ca01cc0d58ed9008604e405a84c3097e3efc7dd88d91f513b9632d820e9bff15ac7dd489185623d241328073112239d40218139097202d2448c2b11e9209942b2836700e606ac76c812d1d8602dc01a814509723abc05a85670092011c0ca8fa91e3e3bc422181d900c600360a4800d03050ac60a081a922423efc8168fbb056206ac76c8ef111223ec403a86790976449c24980b51f5217cc02385490b0a3c7c29a8c3104863e62448c1ab1db23eec158812d1d86019433990c30ad623ac43f90a106d23e62425c149016e00d422290dd21850b26023820a8563051424a812d1d8601940d58ed91f760ac47df849d0cce128c7d88fa900ea012405a824104d63e6478f8d71111a225c10f82d30a0a3f02158cfbb028a12540968ec300ca076c0d58ed904e21d841588fa9092e3ec403a8679016a1ab402380430c963c7c73a8fc3069602dc891815f807a110c0a48ee502bd0ac63b08271028a12540968ec300ca076c0d58ed90092193489389410d5a01d40388e750cbe3ec477880b7006a11140a4856b109623bc24142a98be61602096cf9922562244120812d00de37fc6fe91291e3e011c8968fbf04963d2416482e50c2e08dc107821106660ac415483e5082e1484192512d898644ae4488241025a01bc05a80471e3e3e64894c25104863efc84e8f4891232244816c271126f44847df4891825a01bc7dd81ab1db244847df91271f5200f449b80471e3e191c7cc834703ea2244816815f2245449e02484c1016924de096806f22423efc84e82711e9202d425d8fb11f7619cc0d481ab1f323bc449b8ed8a24b141c7d85121a2423eea891c1a91de144863ef8f98a23f199c126821ea23b017c12690c685eb0bd488dc68120753f1617a8fc4a18701ac86151199222180a88bc60310a6244a88ac33306b5444e342823a90770cec41d5111852618ca887c5fb039d44363ef8f00a21719d432487430d550606339844500ca076c0a4803d107a03cc0c0510982920602762c5491d89441e2b590a0a157192c855510588460f92881c43f064d44063298478a1ff01a485250fda09e3c2a87dc1751079413e3b4904ea1f33a3475c50f782ca054a321c64308bd21062fd8421039d040e4208102a1eb01243268474926f15ac49b50f386d241c2878c7470d5143be13480730169403633b90b095db0f641c74ad795ae05f4576486da01a3c02420c86d108143b613280731ff943ae13486aca1c315647f150d18bfa073a6afc4cf178135766ae8d5f0b99003643f800ca173212444f50ad919a10c283ac6390d3941c675c905da0d641da829c4d300514146169889b8206226c10f503191de404e450821ea01b3c241258ef29ffb0b9c7e2c68104753b96816800c9d5f1a1c2494d0d80da41d20a8c98902a132563428ee4830301ac0c0496780be414a22ec44308b9256e33e90d092ab19ac838495380da42b24a6c3f32061251e0f1905092871fe47e24941889643aa498c6752171183e034860e925b112c82e437580da0dd2493c06d192924963e68eae810f076404349238fd624c248dc5ed1a1915e60a38578923317744a041bf836206fa0e2c1b1038907de0ec81f683e307640f841f583b207d2230c44308c1243e1cd8ffc838706c40e141c183620702111c1db044508760ed821c89031114240421f83b6) (ReplayFast.packedGroup 6 0x384a56ac05d00be018476e493780be127c33980971d2a120246ec047041d219e326908682bb192c30740c182ba1434060474b8ce6087a321c79b0f2a0ccc867414d829a0cfa17ac07905e918d68aa80968c1f19d43a386aa89671d243564357a12e418215bc02f218e3a9c82d412d8a9a190a080c011017a0d5c10840d580f23f12060c2b710ce3e64259812d1ca23b0c02d80d51f5200cc31a809510ba225c42f8fad02023d240ae80c11de20da4852860f043a3efc1658f7d0e96051c8a940c1834e0302433cf99096604b47288ec300b603547d480330c6a025442e889710be40a406081011e9207540d38fbb1de20e541b4860f15aa166422f46359f7605740968e511d863df43a780c1023612cc06a8fa9006604047a4805b012e217444b81a71f323bc44a990a50c1e3ec47df84b711b912ce8a580d5856e03547dd42b78202451206ac0d51cea0adc8288fbe856f0adc06a8e75025a3944761805b095212cc08d8f7d09de03ac159915a896737fc15bc4b3056e3efa259c0d520a239d215bc85d112e04047a4812d1ca23b0c02d8667056d0356060805301aa3efc25990e11f8512ce0808f49025a394406a8fbf0cce3b0c12684952196217444b805b056f08847cc81011e9203041b481a71de10356761812d1ca2047401681011e92016c7dd82b71f6219cc24f80d5226a12ca06ac0c11f7604b472882b71f62127c326815d0cea3b0c08e80b7005a014c23a84d50e921ab412090cb10be219c06a42b78a0a05720f8c02f094a43c2069c04d041d030606081471ef90306060843f1ef9030649b860b1db204b47288f9902023d24124802f1d86016c8ac8f7d0182025c4b3885f0596219c7d68323052e07c40698f1e83e30d1c0f840c19efa3b648ac89370c6a04b47288f9902023d24124802f1d86057424a91471f7e19d415b86ad10be21741368fad112e3c7c8ae83470596030249bced9025a39447cc81011e9209240178ec300b643747df911f126e025a88fc1011e9243747df8f7d1db245640968e511f3200bc761805b10be21744338fad112e35c488f8f1f05960c8c14b80d3856639d405b811d01a543767be8ed922b204b47288f9902023d24124802f1d860adc42f885d1f5a225c8a982cb22b90ade0968e5100b6057415b8097023a39d486e9156a2bb04047a4812d1ca20924761805b02ba087c3399156a2b305743a78f7ca2a70c94191826d052e3a2c78f48dd82ba14b428284d51f62237474751518cb6454a8a6c3e522771db419f44b3825a394402d84b3092a454289cc397012143ee028865906b2084247ec8fd0ae143260278472820304047be4dff825a000472846c18cb6015423c4613805a3a8a080c15d1d8604b47288dff02021d2c8a642e78d820a52080c15d05ce1a04120823b00fa0204007812d1ca245347d884451de209040968e5100b644ec7cc824f1e3e44e473a802d016e0474049885f10ba3a34435847f08fa040430990fa9bff05743408ec321923efc83782670e96020403e8fb11de244ec8ac885d1d1a3ec40968e511d86016c6ff847ca27704b47288495093644ec35650c982ba3b0c0968e51219245642509156a2b304b4728805b219639d48ac915b9e3e00c404b5159825a394412f82b3009a083c32d90591f5143260ae812d1ca23b0c02d90c922af14147d850c990ba3a3409690c91ca1186631486190f35432625090c8826b0b9409a50cb805a016c8655155800a00028a9c05508ed454623f8fb0a28f04b4728893789523eea0aec15d126d44fe169911ea24b12c428a4fc39f761f647e150918c8e43c20aec15d1ef93cfe79f888ca0a3193425e85149f83014c8704515809e2502288c5110a2919161a4864485d7192c35442b7825a0244728415d85d63f040968e51227e057473a82b704ce3d243369091224a3b0c05b811d20a144968a39124a1233f0415b82671e9219b40968e5102ba39d4016913f05d63aac76185072121453e3238e8e9d5719b4016811d1d55191632281f4856f0adc7dd513d893611fa15bc12d1ca244f40968e5102ba39d4016913f05d60adc7d4864d2286197c33c9091a0da3ec215bc12d1ca2057473a802d227e0bac84b82b688bb218c04b42b7a1223c7c32391510ec204b4728815d1cea00b489f82eb20c20adc7e1885f0c963eb43568e8b0cf211748a78fb0a2a312548488f1f025a39440ae8e75005a44fc1758fc1097a12dc7d48fb10c8e19ac8a78f3f111a236c22e8e8aa12304b4728815d1cea00b4175909122a2197c33c8fb1227e04b48368e50a2a3193c3b086ad212204b4728815d1cea00b489f82eb1f8212dc7d8866b20d9453e7e0866b025a39440ae8e75005a0bac75151438ec2448e25e86aca17f05ac1af50918c9e42fa4a4c4cd0d8522461998392826b04d419042b7825a394401680970122126c08e89491f6105760968e51056e0574015803122463c7a0aec2b70ec244fc1758fc1025a39440ae8f490cda424442e8097092a43747d886790a0e1ab4761864f05a63c7c448821ea1233f04336913f05d6225c746821f05a63b0c2838fb121ba11fa0aec2b70ec244fc1758fc1025a394484e8ec32286025c42e8e8d212205747d85143892a1ac289fc12d1ca2017c02d8f49213a3b0a89ed0bf094a44ea15bcfc104ce3d24336812d1ca2017c1368f1f0062)))) (q (q (ReplayFast.packedGroup 6 0x364c25290eb0cea19ec33c86771ace0be46c78da500be44e489a908ca1d71d4c32486aa92cf137c50b860b0482364c6c580451a5216e42e385490aba19242e085c70ea6130c35686790cee363c6d28581092e15a4661460b942e362c01584df0c920f7c1e68d930c161d0c35c896719b2011c02282bf1aaa34a437e86470a92135423088e508b600f46c249678c1619d426f8649002a005c35c86331b26285c6c5802b19f212942828d8f0c6a19be03084a510be21748148e8d20f219bc6d087691b49182e50b8d8b1b2643ac66c84a50056137c67c83df079a1d4c3058051057e3554323863510be40a483c8e8f1b42135440286fe8c17285c6c58d9321d633642528d9f005633e41ef83d50b72171c69480570aba152431a885f205207c43058b1904c636146b382f912ce485c1698d8f0a0e3442875cd93142e362c26f86490b72171c0228d290aba15243a984c3242a19ec87552159b3e0f7c1ea8d6705f2485468882d3168d485e89c9216942f137c02a80491aaa33649138a16a443227c4768482a27306dc0d9811b023a04646884a17809233640158d93142e19ec33c86771ace363c6d28569126d285e3a98c5489bf285c6cd8cf909be362c0248cd900aa355401583df07aa364c910849f0952363c6cb85070cf2215c688805b023a44e412082450476359a910c04919b201546aa802b2442489e1278d84a44348840f944df99f2366c50b85cb0b72171c22984df09f6489c14e8d5500a234a46c9855d0a922e5a913c5b90b96114c27d8cf91b36137c1e683df058a2cba912c4971bd1488e2838d22a27307cc89c8892a443224c1cb8634927323b449c521f8bd647d290ac1b70366485290ec67b047542d685a821e942f487450b5123889a1462510c1b70366487a50bd123079a0f7c16285cb036a0f542dc81b70366366c67c8d9f1aaa288414e84fb089600a40f182f91ace285c1698d11243f147c08c5123879a0f7c16285cb036a16e40db8d9b19f248746aa829d144213ec225802903c6359c89182410a0a07cc6c7888d0ce601b444b821f036627e4286851f1a2203ec4be512383c6359c313861f140e091c6cb8749224528866aa829d036a06dc51084df1b16112c01481e30c3e359c23a84bf097a336413b8245140d487667c8d9b0b9606d42dc81b703c23a8401484fb1b16137c4e6521b836a06dc10781e10c3a00a290cc407086128860da81b71442288c014521789363a8a90ac12f0231285e0da81b7142e28540145213845609ea908c22504f5483e0b581ac958b02ac0548aae8dcf1b6c373863295872b142cb8ac2a41b11442268582a2f317548bc520b8862482645e88d0a40f07940f182f6a40b14d42ae51e986b247a2901c29105f948063c4878f0c6547fe2f48f1f23fb213430151fb8c46185c3cd4f1f881e3c7a8fcc607024221de43b891ca3ef023c09251f5838a0a9e26e860285470a9c1da82a2a3e73f2c7e88415237a071438280f10a31436e2f990db0a3147c629a85f3090a409c2c1879f02e240fa5f8c5e90bd62fc220dc41b085220d28f7c4cb09f547b67a58f4f094a38c28f5c68b04ed47a632c8212a3cf089c13951e5845609ca8f1c5f30922146217fc73505f70bfc1e982faa3c317cc0c485849247174c4278922a3bf08941ca51bf8f7a46fa8eec22523b743a417c51d9a32e00a28abc3a922ad475e34587e0a3ab1e948ce51d392d6205a8e8cf571db23c028e7c8af05a947363428238a397175448551c9850225328e3c53d02a547160f583ab0d2e3c528e1c079046d470638691bca37f06541c951bd882a17c440c51bb9ea620147ab51b989a62f028dbc3f3172546d632a820ea0d3188c83451b38bb6200a464c7ed0f4e0cac4648816a3631dc40a6415b81e2056a45acfcd116946be10b82d4a35b0f0c1a751ab8f3e1f9a8d4c70d1029469e195839f069d46962e885990bfd083610686590caa203a78fc5e91e3d468e2cc8552a343176c491519f844e00a28cec5310b1e15d28cdc7a906f546660b88574a32f08c47c45195909224228c9c6e90dba18ca8b2c5ed22c94646204881692b70e3c1c8819512b5463e1f88785100146360fc833506b5036606f80d8a3170a2c18381090e6a109c17e51898cf61aa28c3c70d1031036606c8028a30b0c5c8c1c1f904e54606199835ea2ff1a5c7a8517d8ca611da8bdc5f11e9145e621791779fd2200a8bac21506f145ce45e8884a2e3195c23a516f8d0208e27d4c7a7102e3ea43f1516d9f9620628b5c53902a545a61228f28a2cf21644a851658f4a205a8b1c2bf0caa08428b0c6970e81457e0fc915b22bb2014160515b83f20d728acc5350b05455e3c087e4a2ab085c1bc5153874a3d428a5c7a70d2e1f8a8a3c079005145163869010a23f232c2ff50e181c20b12808d011103143762c98606a19f105440b8fcf0389429633e87c0a10f39e43cd4fc587b20b027e1c5d90ef620027dfc6d717753eee80488009f631f947d4c85112d53e6620c82fc9efb1ec440b4f49881e3c7e3d388169de30cac4614edd8cf608e2480c90112dd3b6632c820c9d87257c47a84e49d2b0afc14786f89ceb01441054e5182e21e7c1c94e29844a0bda709c64f04193846106820b0c2e003c11d4dff819e03ec0e28ad5824221cc443406995aa01a4036806b1c2101a656a8e2900d2) (ReplayFast.packedGroup 6 0x9341238ced008e3592471c45d1ba2019401e84df03e237bc0db81b311c6141c08c8ddd05ca199424c8d7b00da0874120824d016a33b2471c45d1ba207c46f781b5036e348c47184991bba113428289a50051238e22e8dd100ca00f426f8d07036a06dc4c3811d19da02d4120826b035637a46dc8d65224234d222ec1f11bde06d40db844b08ba00a44718de9134a14146ee849d1385269669181e31af60f7c1ea8df906020b4c4d248e3807a137c032845d03e237bc0db81b51d423594225802903c635ec12386670a0e3774036821d093a37a222ec03d1a0e06dc0da8ea11aca01940f88def009233b422e8ddd0a0e348c19084a91bd111760f88def04a600f4683806509be19942508061043a348c190c11d151908760db81b302320b2c172847f206235ea032c21d007b04f40f88def11363744032802b008601340258ced1aca34d4129803d20b637a201ec89b1ba2239422d803d1b7101960f88def064237742828df90cc2113444d8dd10c7206d40db80e524a600a428382971af607846918d6500ca0b4c01f824724550d2e7f08e8a864307c46f7889b1ba218e40db834b11c60c8426a845d01ca0a5c1598d65007e453c472845b1d160904129925919d91176471889b1ba218e40158043009a3a3c6768d6511ca0184129845c8643199444d8dd10c7206dc07380eb0056010c026829719da359403082531d160c84446489b809e226a471c4a1093233b46e88043113713bc768434b83e237bc44984ef1ba2126444984ef1ba2135423d81f11bde0f7c1e685c10b8e06dc1a58ced008603946f481a90582353c2c18a6124590d2e31c866500660d2c747489387be0f340db80e701d60134160434b80c2236c190ce8d227908760a384de83e308740f88ced24aa49620f8c21d20a237440d9803303e20c846bd805f0696224c6ee849b0ce63ae45e48ea311de046c450821f059603ec7988d22912735ec1a590511ba20f7c1ea85070a0a348c6fc830105a62b14608434b848a366c6b2804d0566486a190c1f1043a41446e883df079a0f542dc83db0b8e19ec11d8321089a215c9298761027e013402586ad1aca34d43258dfb06c6158c1a5854d192e2b2c0478c1e864341bc6cd41f1843a366c12090511ba200cc0d9813f04da35946dc803d1126238c0f8831503ad07c68288dd10c8e06dc0f880e4807b191c0db8e8b007a0a5c69a804b01c9087668384df043a377428385051a4637e405b832119da047402d90910482099c44d8d7aa123141c6918d07064233b408e867909be1d844338dd1028e2a34562c4a51bd10c8626f876124aa0514190852c843b137c68381b7036611ec8378d7b00da19cc92d8eb911d223bc0a390291142218c10e821f0596046469190cb19da495405a8ac501f62f2210ec241043a33b405a9127035600ac0238dd11bd234d48488d64a4b7137c84e8ced24aa051489392251ba1427624f8de8a0df172c2e0909d20de1462190c7610b960f7c0da83cd07aa16e40db84fb1d4219348a182c70cea19ec1808320a4b304ec92bc043016949561ef83cd036e09bc1388349058204ec02180e4a4a706d40db81e3010200a20f8c04b1a6a07c46f4488f8c8e00fc4478e8aa45748ac7455251a47237a2927c255000148b60da81b72459226e169866d113518466bd821d849236e207fc1db10d6225c10f821d01fe18440b98838a49b17c40e2524b9af609346f752499dca3592923c0512435491631b824d0d39490e25384a91b9149060409148a47f22ac469523d8856075a91dc1b303ad254e24f8952a47315ac49b523186920f7c2e083d50b8e33e49188d11023a3364038807300ea350417b8d8f1b26160c2b592379ace35041ea83db036636141c7836917d32fa407d8c6ca46317042e3806f00f601e403b8cd91b1e359c6a092311b26160c24f856b171948c66c9849512a636126e2cdc5246212642518dd49b8b37146e6849d1b9148c69188dd88c17194c02484bf0c1548d622685c10b72171c0d581a90aba34ac2c18d451b5236b46d88549246715ac5355231892e3792917c1b5036e112c0248028a45b07840238028a19f17c48675047a08e1bea915cfe1043d33ce018802d19e547a602891e89d37018474d908ca453143417b521790be024231ac02d0c6948560308480a2731ae475643498692365c6c987df1b0929862b58a60a26b362c875c6530c1518ee31c863b1b1601546aa4a1784060afa305c4ed08e90d2667c81b7036a182c1a480290896362c01c844d1b1e18ac43084df0c920f7c1e687531b26125c50b82bf1aaa1bf432384d51d1e239443190eb19b2290c6c250eb8986271a521c061049e025a50bc44d1b1e112c6c58d93092e00e431786a90986336403086ab0482098c6c28d6712ce428c42e8da5112e3a3468649678492025a1a4cd9319f207846aa8037079a0f7c15f862d0c16218426f8649142e0d2435386fd09aa12540f08d55097a12dc6c58d8f0c8e259c46d8e8e869307841e683df057e18b432487530dfa13b46c581e11aaa0f342dc83db0b8e0bac6d0855b1b0a0d742a383491485285e0f08d5503c6359c4cc82431b09259e0f18d6700da19cc0f08d55036a06cc44b8e8d218612046a08567034a0d9c6c2824320ed21860da81b710c1182e26f8cf907be0f540158a171b16182c120896719b2)) (q (ReplayFast.packedGroup 6 0x7c609b809d069106f66d88d2b1a8a06d42e085b90b8e06dc26084bb0aba36a42c18dad0a9215ac5358a69014600a20ddcd451b6217042e380b500ea160c6d6856b0c1636c469585b90b8e15746d48549092e330a0c0c241001e010c1a4875501561ac2064c181008e03240dd8db51ac6090c6bb41bb837609441258d52837735641238d6a8193011c0248241037606f46a28d2b1b62003c021834921da36f433080491b5200ac82d84a311b63a3443d90c31b5a45242b280c905ca0d9c2b38d1500c642820dec04704a21f7c6b041bb879a0f6c1ad8d311b6a358c1a38dcd1a6216e42e3855d1bca15245ad4181848206d41e685b907b6171c0db81811a6236d46cb808d06b6358c12183471aee078c039922f005237342ae8de50a9229120c0c1810376359c1258d84837701cc1a481af826e04ca0c0c241036a06dc046818104a2091c6b581e300e648bc91a80288303172c0da85c10b72171c0db8d3b1a4a35641258d5303c601cc91780290aba356c226920d1ac215249198d5c826713d476840c989723aba046c047007901960da81b70c5618b4014403d856a46d2006c00d00ca33b4261803d1bdd01966f480c91bba01946e8808d1aca00fc00684950b82171c0998d4f0b0606045218db88303003404280c900ca13146ee8dd1092a217c42e90291d1a41e484690c31bf637f4335900d103637e2099c133011a35941278db8826703246ee806100ca37440468d650c8e00fc0068495034e34d48788ea7218d03260328dd1011a359401f800d092a12dc6f782530266025c09981811a6a02346b2800d096e37bc1298de900ca3744323803f03b2110c24a8cd1036a06bc0d9885f20523eb422f8e8f03ea021c2a185d70a8a0d041f7816f214e003c68384df0532033c26c80c9107a0cb42838d23028e29fc0dd81a71a9d06ee0dd81bd219906060468d65001a12dc6f782531bd201946e88495056e04ce02d9222811b01946e8800d092a00f46f784c3096e33b46ee803300c2023409990fb0482098c0c080968267003401e8def098633b425b8ddd00c2125469a81330482098c8638181a1f235ea099c03d1bde37a43278db90fae37f407fc677013f1d74355408d9bd237ec3ee8db8807b00f46f4406580ca341c09e889a80cb003425f8ced097a37bc0f8800d097e33b401684b11bba018425e8def0cca1254836403d8fbe36e2006c03d02660034691807b00de0192006c133007a00346a7807100fe0196676909d1bb900360328dd1007a003c006808d19da00c40168d651a0e196c4a0408d801a01946e8803d001e0f7c1e6808d013e04ec0a28d07058a00dc924408d801a117409980651ba2046c046889b19da341c01a821c801b04cc0328dd1007a003407f811b1136341c918811d19da01d41388ddd1bd212746f740ff801a00f405080651ba2212c44d8d07016e0034120817101e206046bd803d00b233b4041832110ba099c07f4321807a0164048400d864233b4006814308bb00f403a81811bba05c46bd85c107aa0f6c2e38de90b0636e41c7856b06d22b4a006c03d064233b403a8ddd088a06046bd81db00ca374402c811b1136341c05b81ab1bd236e469a856b06d20032190c0651ba20c8408d811d1136341a190c18102e200f40788085010601946e88d9b0642492c33c876110cd0c860c08171007a03c404280831af60f7c1ea884b04ce2aac282830084cf0b4c22e4181826601946e8803d010201cc6ee8ced094237bc326867b0302450c6cd418184ce366a099c84b007a04cc0408ddd088a01f46a780791a460c84676818100ca374402c81b31136341c016811d219602dc5518985155e217c115883d02e62b3a099c32119da06040328dd1007a35ec3088d23026601ec03b889b1bba353c683802d24a118466bd832119da06040328dd1007a18446a7807f1bba19cc425889b1a0e00b408e8ea28c2303c46bd8321007a05c404186111097051c6cd4611864233b40c080651ba200f402c889b1a0e3aac22ec5051bf10c860c081b3007a01642e085c700de01cc03a80710286348c6bd8ddd1a9e37a42c186730ad6430c5f98adb11de03ec809418180ca374401e8059030233b4037807300ea01c40a18d231af637746a7889b1bd206ac0ed86731a0e212c69a418183e206046f741f184aa36e20c0c24100ca37443268d9b228619ec30840659b36019401e85c10b8e051c0f88ced00de01cc03a80711a4635ec6ee8d4f1bd2160c339856b21862b6c4748181043b06ac69a41f19b7207c46bd821d04aa093c6f78d650ec2183210ec03d03e235ec019806500b2025c42e8e8d1bd200f403e8d4f010237742e085c70ad6430c2c186651866099c6f741f18066019401e80591bd236e40f8824912ce353c42f885d00fe40a444b8e8d1bba41e404c87df1bf637f46f786770ed234320f8c17100ca37a40f8821507aa0f6c6dc838f04920da461187df04da37ba0f8c065007a359412286470066016400781b51bd2025c42f90291f5a117c87881f50a8641ec69a406580ca2b146764065807a01d49128ddc807b07c46f7845d1ba200f42518de8807b00f468381f11bde137c032845d1ba2238c10e8d23130e0c84676498791c611746e885b90b8e01146f4855d1a6a15245c5421d836e06cc28681190a0e37e41728ddd0cc235ec24c806d043a) (q (ReplayFast.packedGroup 6 0x1ade3f886b68ecf1fbc3b349c38606270a4aac5f112a923be20788ee856f01d415b432d8cfa0cb23a5c06d0e952b2e2ec918e958b129483c4aa39d6e1f343ea87d31f2522562fd889494d3015477244c1898243d2530c0811d5d291602a8fae948710547e88fcb0be225540e1879f02e216124e1c4270e6208a480749a58ba618124c3d1ad053d261673e9099057d255620a881692830ff40b5879106bd24c61128f8891df17b47be48e387d610b244ac425022e073a2bbc6830aee124a447c5e90c0521ee43386330fee0cdc7f5486b866a182a433c2290e42403a2bac5eb0b2605f42ba86090b460a9a420c1a11081212e44a81c286e33f2c40c88150b5a0dc4461475b87a60f1c18b82c08eab0e8421a47538bd61fb4302886512221c147e884e701e207123a1c4cb20021bdc80b82c30cae01541748791042119be301866d909a205a31dc58d1fe1184e20f8e288c230634210838e8c1b0f641e481f90581182e17c82fd0176451a2e5c3fb1f8a0d722c4c3ed1f8513e674285691d0113de03c8ef889d3211c0e244df8852434225cc07304ca02d222fc4e909ee173222ec0330c72199404b885f10ba40a4746845f0b1e48521bfc12720ad0df61bf83bb06f90ade25c925883e317742659094835f19ec13490ef0a521ab2099c1b5036e04ca096c65120c5025603b81a4801b025466c81f10a8a00340d78495056e0d2476884df09f204b215bc0a3035f00342e085c7035e0d24918807500e2160c15b8d8f1a82364c22e856b15b511763058dc4856f06bc1a4800d056e01d422e40ed8c8e03b20d7c545035e00322a2c00f00860d2226fc1b7057a0392076c03f01d904b66aa8d8b007e04b226cc06d12a912ee01f86471d1511762e585c100de14621eac6ef01cd0c8603c811885cb007c75d42b78c921d0c33a86a8825b00f400681b701ce039426a8297057a355432380ed9d1e40647454095801a0adc1728d8f064201840968649007a06dc3a983d51b1603b46c980331b1e01842e085c7069248c404a8e9b10ba19bc6d288971d1a19dc68686ab1ace08ac03e85830f8d0f5625e90ea8643125424d913485cb0adc00682e51b26129422e8d8a85cb364c190807b1a22113415b92531ace017c01e82e519f23aac2828d9e85cb0c8422682b724a601ec6b3805f025a19e4006803d0976426c04b8d8b10be2174814889720c20b946d08d9f0e8612241754321889a0adc9298d6700be04b401e800d036a06dc1a480290976426c0f08d8b1aaa191c190809710be40a47d6914f1d16135426c42b7801e0d240278d8b056e0c862528d92856f003c1a4804b1a5201346aa804f1b1600f46c291211b25099e37c80e30df504b60068267025a125484c8320825b04b46cb413383c20134014412d84ce04b4099800d1b16194c892413384ce00f400681b7056e003c02c80ed89ea04cc076811b052e0af426f42b787aa04b42268267007a359c02f854500960adc6944545801a13d401e81b5036e04cc01480ed0236078414b84df911e35521eac12d04ce14142269253009a02141ef83d509be0bf413e924089bf11ec82442b7856e364a096c267007a00340db8d8f00c2199426f84bb012a217c1cb90291f5a24ac2a284f501da013c025863b1b1634a434e845f025a1ce42a190651b41151601e800d052e0af40438d54897706dc25d44df80c200340db811b09be00ac01980e709f2362a26fc11b001a04cc08d8665007a00340268d5509ea03ac14b8f3f010d136614b80ec897700ac01980311b16355427c82bd01d9099e1338d8f06920164918803d1b2e128433286130cca12842c4924f19f90cb635c881b0e8a1cda133c3490102099c03d800f007a0034282845d065a359a22ec4b121d50cb66cf8cf30692016491882e5113e0e5c04a83219b2e129c6c542e58cda087c1698d1084cf0d2403d808100b200f400685050376367c6c58d671a22365c67c84a71d5506ee258808c819340f4401408d89da39f201ec00d007a03240468cd8819303240c0cd9704aa3612064c2412216367c04682410302032466c8349037602046c78267092a1d4c30642678cd6023412081810192336467c802d0692016491891408377359c1248d84819301340644181811a33649138d54807b003401e81810376023413341bb8482192415a87550376188437e851b0d6106ee32487550d55060612086490eaa04d633d86aa807b0034046803d026a0604172413599ba06ec674403d811a0874120803d056a0144026800f005601547fe875b026a0c8466e8ce90fbe3392190c08d043a0904190832d00b611746f28d031b9a129405b811d012644dc42e8dd910d64364920445d80b6490c12a8d2b19fa36a46d888d9023a420a10ec21d19d233541258cdc865b36f412a8df08643347c12a8d1484cf0c846698cd50486337210ec21d04cd0c86190824f0492354a190cd6b048a3562172cdb504a635620c0c2550301099e6da824d1ad5087612a82491aed06ee128825519a50606674824f1ac5032632a82bd041d02360d481ab0192130c1208181037619242e585c1043a43bc05a806f00ea02340de8d66811b02342e085c70b060f6c1ea838f07be0da413382f71b26363c688856b246e2b4a133c6490b9617040dec9310a3102361208d3d048635040468d3a837706f40dd821d8282) (ReplayFast.packedGroup 6 0x85407882d4a44f075c912c1b3031a184421083e507261a1414782e50475488e1fe831903f21bb4775860d2437059c1ad51e591c62cd28f0c6ef0581473e61b8bb7104a2ee28dfc7050f3e35aa8dace7d0ac146ce3d3909ca35b305c07d8bcea34710cc4668fcb16e2466e4778bad20f345140eb4c37986e41e28c7c1a9242144968928c5aa2b715942c34ddd88aa138a6e6c8d3085921ae1e883d910d530de6e683ed186e10246ee833322b610ca8c3c95522f33f3c0e1515b883e23347e88fcb229f412458185f11ca3255472881c2a29316cc2e184fa9bbb30dc6e6811b03ae10241f68433119a3f2c5b888ef228a2eb261bcdcd023630dc6ee8333044a18440eb4ddd9bba2ee28a3d203005143e60b5833521f137766e68c37023637740eb513d83d20d826eec7251ad61e7c18783ed16e2100c21988cd11760e8c08b8ddd112930de89e851d186d450e0d484df03ad44fe0f38e9aa27b046c6e690512286373408d81d707da102421988cd1f96233c7ea913721b20fec212913f06be05844f0913ca27f0fb42128409086623347e588cf1faa44dc86c81e7227d056e8de815b249945160c78894a2872ee408d81d71b9a3a8e39a8ea2a28348ec7f7513f866a44f62048433119a3f2c5b889e511de2eb47f880eea26f1ddc40085a11e922dc289ac4210c22063410a82d501e2443a893c7f9051e0f926ffc1b11fa222bc6ff88c2a24b45ec5ee4da98be236a21b8c37105ad21d643a8122a2470fb46e851218316438a88ec06f016937366e687fb1061432e369828105413ff68658b4a991b3ff46464dcd9b9a41e63fd8836a03306ac1b04dcd8e4637326fcc3fb07ca0d6c1018ecc9b9b37346fc8333184641e480c83ed08662d2c4668fd1219541e61998611031a085426f80f120f137e66e687fb1cee0fec21183330fea06cc6b5818d200a1eec3da84df1f5207e4567835b02c2059c0b58ff10c3a1e526e6cdf91b6a0fb421988cf1b9a444628e8b9aa1f306148b54ff182263fc287ac42d1fa6070a84ec8bb115e085c1d0909ca1e307e413a50cb960643345d650a1a1422d2a6fcc7fb219637e473b50a181f62c0a848c08f0d3609726fcc7f50bfa10a46b58faf1b6a0fb421988cf1faa42440788df9169542461fd81b3200a3adc0e7818b030a24cc84885191002134c3bb90d9005137e66da83ed0866233c7ea879f2122200c6fc8b70a12314746dc4df98d8a0fb421988cd117622bc3f58df907860e8c8508319212143be18c860c9bf30fb421988cf1faa233445783fb05aa085c6fc8b1d02d63512167c3c3059e0de2876c4110389431608a90c4a1d706d419a8fea9da3044476850d98406059c1b050d19d2e470c79050cd81f610446ac4fa98c2206347d4823aa197148441b50a781e2137a82dc3ad20b542865b88b1d042e42768aa83c305a9426e1d18b70a1333cc40078f24a1233d546c18f21059e230a841c463240941ee03e823aa0f32cd45a5906f880a001c14091cf1199418e3ca835e82bf0c24681815ea0c3403c7f58685066e1f1a82dc3a31849415e1ec82f8a0a3075c824c18d112937467e98432986f37441d68c36a08b0d845348560a06305c40d65019880a101c5f1501387f60f641a982be9ffb03ec6004ff1821a00a27d7c23f128e3ea603c84de85eb0bd44a3807d039d3e4e13f83e49efb085c1d08f209e7f0f641e583df1be13b961ec83cb06b93b4608580289d770804059827c9d73187c30e83d907960a441af835d00a205840144eb7889e448a757c3370ee93aae1ae835f00a2083a538ca7114e618ca753c80312c7354c4b14ea3884e35ac1458117112a41341c683009d431344361415f85160fec80782fd22560b040f180bb00f2224c0fc820302be3fac3128e9b866a00a2747c5fd0316073a742c1d71c5317f47144e8187f63fac80283370c6538a60d381ce9bff0b541b781be9ac71eec6b1487590ea23526ecc2f91bb20bf26fec291060137ee21387f50f761ed46f84df98b122e926f8d00522220f926f7c32907b20de410a83009bd3101c2018bea9bcb01347cd4db5880a36d26eec2fb02e208541be4dd980f208f26e8c435119e2e6c6e6cfd523422cd261bcc0b129a30da6decd1b1e623fda6dcc5db173536d62018c6e9b63109c8224dad866e0f926d4c0fb0389368630d86170f8d367e1f29005051e18ca6cdc07d128d364e03982369af70f0c16b4d77817a0a526b5c5fd085210ea6b2c7310c65358e3da86329ac31c1439f4d1f8dae347a6aec28f1291356e2018ffa9ab317bc0e24d558e5625224a6c3ed234225344b183bd1aa721642194d4f88420f926a2c31903f218341ad4d0d8d4e34326a0c171233534f62e1855c9a7705f42f781c29a6b1b448d94d3182d61582695c333031a0e4a694c70505ad349623185609a470f641634d1f819e0a9268ac2db0e3f22bc466471b8e361c7c3194d0d863202cc683c1f904f9340e1fd8309040a33f614582c099f312142c34cf38e3a1c843194101836e0402676c4111bfd33a6209914499cb103c7d44cdd80aa0392432c7ed10c9117624c845c835f130c0d74cd58cce4912669c3ed22f1259e02f896699a317448d14cc38826461a433c30910cd18ee2f3863a992f018489e4c23884646fa60fc53d23c12b6e05091e4959f0fec8ad47f1895244723f7c05f227d))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c8de4e81884e3a028a5c32906c54506184828b0cc544262128fea9a071ba46814663884a198a84dc1a10725416e7fb904b87b20d6a7e0c5f308461ef440a4fa9a39a40dc11b8e8580fa161a17ac5fd08520bd2686c3ed100131463de843a902b1c8c21d46938602097c17e43718b5a205a170cbdd1b52314212bc2150729057e466843481db0b84076815f06e20cbc204811b086623347e88fcb04ae2dc4199841f229d0dc6197840908660dc446683331fa222bc5da8b4b166a36a4386828116060b5c10a861086e30cbc20487ed086623344578bb516962cd45b8870d05020dc2331c7272095057e08d866320a20b840768663065e057a347c79f12a9198e07682e1023614740758b4b0cc62cd45cd80cf213648ca331c409065e10cc4668fd11b5222bc1998b3516060a0489a432f87d62cd212bcfcb2335057e204811b234503b6170881101da20d207cc5f1160503d60d3889481db3a1408d815f1d0a1bb4331816702c20ff417080ed01ea07e418c8adb0582279476640f585c23a1433180ed1f52102421a88cd1fa23f2c19983fd0fe62d2c6d4916501ea1e243c79225160503d619983fd0fe60d741028b03175a1844210922501de01e4311823a81db0a5c08d80f5048207e49118d0d063213548008fc121363c047a581ab23da03b207ac6ed02ce0ff408d80f50a3a1d8c77540f5a0b610d446688bb11a6228c7e5840903d22d2c5b88b1d2366085c3d389df13c603d407c825904ae20548aa86930d1e022c387832e8cc73a143f9866322823a141fe866306660d6c0fc835f0f1e1e243f9811b244d43be8ae83608cc7198c74282e11022046c0af88349e9b2ed45b8914b1639057e91d828b07fa1fcc37683091a060b0489581e10406075c2128feb066e0d54800815f01ce009467946639d0a0b8433183fd03f20d6c7a68b712136102421a88cd1f962d2c5da87a723513d3637690ee9a470b3c40a46639a463a141708811106a2dc482d8435119a3f442048b4b1b52416c21a88cd11760ff42048b1d0cc60d6c19487a722a9198e0f4905b086a23347e588ef11a6228c58e821704b2095c047923305663b3c790856522de473411b807d1e9a198c8848edea4671d8c72f4d239d0a0b84408883520b6030c3768d2316e22d2c21a81e911a6228c8d9811d163a085c12b51b3919a10248d98b1c8db71b6c4a451e582d60d82691c3fb1a460d6a8e7c1f906320b0a740c7310e563a028a8c2d5076a10ca49dc4cb09f6146c8a8445b88b624ea8ccc80f240237fe1498ea08663170c2c1432f865e0cc48ca4c378daa458238fc4d10e521b0a176cfd101f637fc2d581c485c330dc91991cf05c21c7c41b8bb906660ff408d82eca283046c8a042ed83ae107c0d9818d0c220f9417684de9f530eb458e471f986e48cc8e782e11d0a046c7d4883503ae108c19983fd0366063430883e509be085413f80f116962cd420283eb05aa1c7c2194fa9906a046c7d481d6a03f1e7c8cc4fa988460ff419981b3031a18442fe900507ca0e4c342828f1f522b3c403898924013a1661b8bb69387203c3bb87e28d9343046ec868505f10b8661b9233239e1b244e1909b05c139ae0ff835a9b6b07fc1b042e1906e0ff441a8427023648ec21a9005119e234c4538873176a279459a83eb1cd6178417081d71d0a36d41f2827f0526407c1fe8f53101e48043988f551ad61cec7d7c6771ea13a162f089e507fa109c8028b1d24961a5c1f28f5105263a1440786f11d553a16900815d0cee35aa170c5e1023648ec1fe8427064e3ebc1f2829105c23a1280fc6c5100a0a840f4835c9d0b48ec80291e51d0a0d6a735cb35023603ac5cd86d5019e39ac151812103ae20140f480f11c520d827d7c335066e0f644f283fd084e046c91d90050bc23ebc40286df0de2490c31983610e6208a40b390c506013ebe2f08fae9b6b17f44c483fd084e40141ec8337249236d436f901e9b6b0cd41ec83fd101e35541aa8db4a4970ff421383d9066e49246ec872b0c664804378880ea493109c39882f90d0a35aa921c335066e0f6491d81ff04be075c21385fd131218cc76887310601479691d81ff03ae438e2fe8e8f09be26248714faf87fa203c91d83d9066a0d546aa81d71b6b0ff421390050bfa26249008731045235ac18086771da202a413c49c3986e48cc8e786c9106a109c8758837023627944f08b7108060e8c21a923b119a234c4688feb1176214419b8db5163a0c0c4e1860d0dc21bcc3194db590aa27844f28bb502361a5c39f870503ae109c6b5879f1bde1f8c768877721b135063cf90c08d93473c61b92331a8220dc1fe883502360c8c6da8bb513be278c5b88b4b166a0e8c1f5828123ca360c6c38d85119a233c0eb88c3114e17f42148329065e0cc417a83e51e42490c10d821903d20a7c15080c501961b24367919485eb3ebc17a8d6aa46b1e446924d41a39e30dc9198bb91b6a046c41b8b71074610d446688d3117621cc91a8d4103ad48de144870905b535060fc83fb036610a492183e5065248dc16380c3024203c407784df1a822eb291bc9e113ca201491b5243885227844f29242a46b2d2c5b88bb5064a48d458e5245900a0d8291bc1f9085243645678361066a48da921c3d906b605840b392379fe238a291ac2170d2e3c8476e8f50a4671fd43f98ccea457) (ReplayFast.packedGroup 6 0x46c18a81f917fa1bdc4028ee506c229cc7fb4bfd83f20fec30682c10b960d6c14787890f1e06ac139827d0cf60b9481d4a77862a0fec1e883d322bd29ce8a981ab04e508de70b82471c45087623c86c1009e0afa080cb1d00ae0404145830507f6106441587f3043a0ccc7f7800d0d8a0b040f08a77046e08c46888a7317d71a5c6cb421d80ae0404145830507f610645fe81d3104e20ac3f990eb023608745f581e7066e3004340823d0032007c82d913922560b04073835520013006182828b0832139c6ec862521892ff61fd820322ba43625f5c28b201e2fac5fe8c011f2645fc6664c3f87f6080c9254bfd87f62564885820505812fae5fe8f93074a2faa5fec3a51961087614583fb02360f9400692310d8a224c16080e3040a2ff410e823703010876807895904392ff653b807310c208f253bc28b2452403a080c1d30202209c02b495b8e5e4802190d1270e6d0406581810106362d2c11ccbb90822466c5da42378cf62ff2080cb030472040461f8c16820308dc11c80570fe60fec21c8cad06660c846478a7714f2333407d869702023d546fc823b1b2601e41ae92491ad1040619983fb023639ec4ad81a70352490c0c8818706b604041af43218666015c3f983fb023610546468215169603ec6d48321110e0f9445982e3188537e6342867b1045364e3c783fb24021aac6cb9126991b17c420a8333072239ec5f1c79f02e2461a11cc82b00ad08de02b8367046e20ac92a423786ce323410a9037047245bc8e691c3046e364c33d807d1bf203ec5f14c8d86ce015c41591ed074a1e9c7ac90cf191a1a5c7a890558cee41543e151eda4da323a8d6c4b70a310cc61988518a3471c148de405780ae493a8bccbb517722d2c92d8b02a2a7423c00c903b035619ec13e5053a3263a8431940578872015a5e7c1a90b0d21ee39a830081db10542f891792379027e08b830080af03b45c09053013e2edc0e98bcf060a08a411281e313ca2c0c43d8056a0c30d843248e07835609f243dc28b07f607e416086c5001a21ea02bc30507f62dc420689e5051607e416086c5001a3fdc41687f50e6a43048758feb09ce182c830833701e202a486c805704fa1ddc32887951b721aa43fe84851c0e255c0b88fd1037d2f3e829809f179e08cc118830503c6454c68189e51a221fdc3fc8632a2a7414c04f8bcf04620c140f1882d0fea27946884c0198022fac34b9152979f414c04f81d3060a0a2c8a7882d0e4e139c6ec80f10d0a2ee45e78415249a3f344b791a2979f2f3c5f583a50f4e3d628d1d17b16e1453e39a90c10d0a376283fc5c70b82160a829c09f060a414c807505b801e00641fd820505820afc37a80e6a0a71cd4393882c9f2710548a74e7f8a2e161a73dc333071d36f668d83e487ab0f5415f4d67835209ca04fc09f249d13e67f8910e813f497c6b3809f03f2074c27c833304562b3c1fd833306b627940d3816702d605841c98ecd20fe0b0227cc1f9206e36f413e867b207601e403e84f89c0f1f1c40e915889f307e41fd811b21422c0c5b88e07159e0d6c73d816b0f2a1da427c4e07801e00641ec83370c1a3fdc32480e70dc60b926ded0370236468c0398dbd21422c0c5b881a909f3161c5d6817d09f239fa04fcd6724be074c04f4d138b6216d428c4c89a0a61462621cd131f260b5261fcc3f24b6310a5fece7b0d55027e7aa8bfd066632241c98b1d0d0a08ec03c8e07013e39ee1fd92689c0f42846b4ce071ad23a5a0c0c18119b132261998f5507f601f40d3818704760d6c58e86250cf6080c766886107ca31be66d8d8904aa36625fed241042a08e48b791cd046e470c33d807d17fa305c63783a51eb21ea486d8c8897fb39ec6fc80fb17d6436c1d28bfd0f523d6273dcc25235a39ec868836d1d493d566c980730666494274fc79506b93a2626585189c73172428c4df99c0e43446b4c2551d3d359e92f8d6703f209cc13a905b03f20fec05080b303560d6c1b081e707b20cd4306864b1fee1d4435486250c4247b26b3cb4b24e6497c0e9811b06660e3c0d4839107f606440d38195030e0d6c1af904f163a04046c48f211eaa0b4c9214101840a046c6b481011c72359c7448df901f627fa71cc2491c0e0b4c71c4101820204626b4cd690492336a939d25f24e62d2a93cc9590d5649de33b843aa4e749cc5b852759a363cc41625273a4da2c72938c75d0d6149be3d390cea4db085c1d28f20a4d70d6c1ec82bea0b707e41fd80450086416a934c2050c960d72933c68500f208ea5f1d0db17c5499603780b500220462931c6950e7d32b66568c6ea4c315042e6525f887e493a5f1cc6f1912323c5f1925d8bde1054477817d22f132b66568beb1962496e208919aa4ab305c61f8c25179e310c205919aa4a7104c8b250558c361aaa02bc3d907f6080c0b390d901c60b1c02b865108da4152928c23b0d0a06a41c9524f81da2e02925c043057d492610286aa9a23046c7f790eb036e003491880290d8a038c4494321836e0c8468852439b0a490c74b4df987f60f946fc81671d99490e1f2923380ee346a8a7c28b05ee403c0788705229e4932913c2050b95489617e82f70d02488e039823ca3db00a406e86f8a367398c71a811d1d3921ee68186dd10f546a613e8275234701cc77c511b80e6446a076c42b01d9466e3868da9229f)) (q (ReplayFast.packedGroup 6 0x480445a419d977210fc02b919f0472106445583fd0fe621c43628805001a347c8028337033a3d048d186f10dbe27945da8b1d22a618cc34b8faf1eb1067602b811b047206748f64871887e015c8cf81d311560ff48f592290bc2203c3bb887101862c0c2f891a3181624ec7ba4c0b98c2316c8ec8c0a90e322ac1fe85e1101e1ddc02b919f047210648d18e5f227a21c44288f4ca487092412a8e5d026a399289ec11b227a003c0b380d307b244dc0788120a453015c08d80eb1e8247b68d18e5ea3d70ff43c885df101d476634b8ce4a39b06ac8cb51b9882a49328d1cb1d074a2dc28cfc82b1155466e2ee84fb0b86158a8cbc20f008e0d6a8c3ca6d0be6262253bca77060137f6312867d1bfa00a28bfc5fd022e225439a90c122f33a2428d8932a2df100c216515d8c9e192c1b048aba49e10fc455507d822e41f2888c70501e20bea83ec72705f5188631486210f8d118e29a8463208525468069210917f22fc4a8420984120d8282dc6850f8d0bbe40d82eea0370a448dc4fcf83ca078c17c4f7b8bea10ea7bacf531e020a7472f4f5584a638c2107c35b1c5a083a75cd0c505ee46e48cf4df98caa1bea61dc22905f522ae92781d3115529d63fc907c85df0bbc1c848ab976e08e44558727187522ae53a833307ea20b43fa88ab0eee1dec1af816b174922ae6fc83f314ea0ccc11c841907ea2ed436989e113ca00343ff83e512be09fc14888ab054207a41ad8167034e05848ec4c3b94ea0ccc6fc823908320fd402b8829187609047aa835f06ba3aac0d381ab0c9e465c63792471d720f927aac3f3066608e43bb89e1177227945818c8d1ca208cc4ab91a11f861ffc5cd8ba50d8a1e4c3c586330526252253ac1d314e91cce39687330c6538568ae916e9c0f14d42ee84630ab529d65db9111047220b439a8057047210641fa911116062dc42068df907e620b43fa8bb50da600348bc8e071b6a29d40788f5504fe0f647e7901b1c293d5600689e513c208e41f28335218929d6120841905fa29d41498ee520b63dea703c057047210641fa8df9176a1b4c8bc800d13ca278420683f3105a1fd43bb87ff12ae257c7e88873115643043b48e0701e207147aa85ef17362eb40f890650f2a192c75d8f750d2a2e3a703c2fd05f609fc1ec829304520a8431981e91c5a192c7035179976a2c741d286971ea63d4432486ab0c421bea8b4cfcb23461fb420681b11fa23f2c926837301e245a4461516f88320fd47cd8e6b05f945a613f82fca2232edc6fc882916e22ee4581917b12d23f548d09110833b457489e4197833a065c0144c41a26e01f417b4c3b905208e420c81d304722c745dc8b03044a32321b9c40f0be225541b981c294eb0fd420c920705fa0bec90183d906be059c0b0816b187629d48cf8c40987730ec11389e5005130ee3bd8c3a9b5b1fdc6d6515d809601341b04e6b87b20a44072804b1cd5454e5b887a7177144de89b82fca27b3e6c07280190522480c89bc2f70d0208f27a0cf4116690b9e05e82e6a24b07a48f54901920215c2868c53d0b99432e1f58432a14317cc744509b842a0e3a694c2151a51416e10086fa9ffb0d7c7168e790f293f3e0d883f30fd6200c3ff85a10eee071444188a7108a0ca470a4f55819e0482069ce2d01a60d6a728c5f1082a3f447e58e509c5b0d6c32c835e9c4b1e7c2c54d4f8666353a70ac35d07ca07a413f82a09a3f0d7432a8eaa85c303ec8674239a49e2d2c170882b104e08e2602c5e10dd6203a45ace5f1cd21f7473148a59f962552170c2e1249d0bb610a839085c3074c70a8d1f07ea2d2c02b8b35176e0b8458182ed0666308c1af8c0502d61dec5d242ed88222ed402b8b3507e60a045b888b505da1dec4528ba5219605ac89e4e159a3e08e45a54db582ce36d268fcd1f10522ee268fcb4b08262edc02b8b3507e60a040e98b031b52220c4538d1f2221086e20484328433086c10c91949a47102c7e588bb1a46230a11cc1d304710b86170924e9ad30ccc84d4ccf8d2a1d02631c6830f850b860e982e1104e2d2c415823898071a143e142e183a60b8241fc83f012d0b86170877722f2300c1998c231bf22edc602c3f3176a3ff436988831faa1ffa601c77716962c0c6fc8bb7116b0a042088b7107e60bb45da89570da61ffa11cc23916050b865a5882921420b8420b8df9050230145dc8b03191a36a410a88b485c32d2c02b8c0516e242841708c0316060fcc14082ed1ad2255c7e68bb912de44da601cccf24de300a170cc6305c23f3c8924df980ae2cd26ecc217074a43426cbc2511e51301620884131809364e6bb83e4916b22d416a47199c4a38541288e2c8db71c6436d4d699b522ee2688c5b10ab933362e285b70ab932b62fe8988991f19d493b4c4380963baa600c7a90a62212e2f7884a97fb0a2c18182c092b71ca44ad4a799e62003c7704a778aca146211bc2371e1245a471b4237846e09341298ef294e701bc03982f694e306448cb4a3587b20d541604101823a38c202bd24f00ae0fec08d8101062a07e451a84190516457c7fb82c1066e1bcc37b880506c20dfc84782fd05ee009489c4a3587f6015c080831503f220ac3f98a77104e29cc1998acf06b6457c3c4878f100e0f7c0f2828f034e39ec1c9822d0c6629c43e08a3514f2262420985f7233627fa539c0570202) (q (ReplayFast.packedGroup 6 0x166c6044cc78baa174c2e88cc697e717ac2f38bf30b362fda963c407038a057e7e8815ea3eb17ac20391f4a58b170c28c52c386be1da4831ce2d20c52976465860690eb21d421a4a578b2616746194a318a3214844994a1d8bce15c24c1ca5d1462287452b91c913054b0631786250f8d056e7e58fd105160c1c20f815a8037006c007816e859b10440d882cc91af102446b9164a52f18bc30e879aa36301f42c14f4392b219d47a142cd9fa222ec46181bf059a0dda665c22502120bda64ec19104620e5264cd1b107c9316e32c8796984b30946658c9c984b1df464c4c2185c60e2a172d29705ca18ca04ad2bd01290e1e62d8c2518420e6c617414f870e053a735c4031cd54afe0218ee0a57b008400d811885cb0b940128118a5770cfc1f252b984ea09cc05986a8829f053c95a52b783fe02a413952b58ee20cfa1bdc40d06f535ee10b83a51af64552959c1b11605411e0c390469b53104c6d452a3883e418264cc77b19311ffe36987fea24b0fa49519124a5630fa41a852af919a432a691c5f314850dc67e587ed06e2348a956c49101054aae1f48432a5530fb440152519f9649442d68f48a54f14ec2e6476f8d061dba952c53108aa153a658c40d082a32c25f1c28107de21123ffc77d0ffd1aee2f986ba868b107c11284150be224c45f1839085433f543ff88a7108a0d1415042ed9106221c42288b306520bb416a52a3842a4826195840322de48241bc528b83f64a2a950c70525054a7e7e9916ea53b0ffc1f250a7810a06a485381229cd70e6c735529b8a3a20da94cc1fd04e944961d4843311a2214463091250fc54a5e011801d02311c2e28085cc8d1b1c2c346873ea52b1ea42c787e4a5271b843798d62a1370f0c194909b05a94a460d981f099971e046654ef188163bc2947c5f90c66358c397843aa51b1ef482f528b81c60afa3b9c7730a7a0cfa944c39b22dd4a1e1ff86f717ba4002452c7a711494a1619d8390a5070c0c112841f201d481e2128117240d0cf63fb833d07c94a06010801301cd49fe7e88fcb02b549f63828812a4f70fa492652518656494293bc7f30bbe14d4288858298c30cac1cd8c60a4e70634887526f83c2078c13a526983f6038c161525f8086039a92ac339072549463f687a71a45493e362873ca49b10241d4843091931e9c464524b8f52243a7fccff908690bc61cd82f0a2eb063426f48c9881e0e7c19581b10be2255486788c912d603c413f88bd22ea0bda924c6c50eee203a923c7690f8531460f891fa8eff108c62846158ef21dfc30a52438cf218ca16ec77705b9455e2c79156a453429c090521b8cee0e52177c2250c260bec1ec82eea17301b485c874aa3b7107c112830b24363f344b78955237a1e7c38291daa4370c2c20a85f12372070c07881712417482c3095057838205c48ef89311036415a905c3d91261463e8c78930a3db0a0420282d5108a08541948610a3b31e7c62b5047867224c2178c40311c50b9e17882e69ea73d5c8238f52a34703c4309519f842a0b5a1a1c3c306860a7a823c651208d466611882f6a30f0e0c17b517386720f928a9c28b20060b04026913d8c9e08426d8c7351b6141867e88fcb1ca20f640ad42dd83d20d3a16cc2dd077a0b627d7c6ab0c9615827acc64b0d56188c3cb4f4d8c9e0b0a7a0c1950be6417a75cc46b0cb939ae905890e9c2b17ec82f4d65912a0e3483e4ca18832328269dc6c522c1056e20a815a99430a2c6504d1f881a34ea650d14f0e6a403a09cc05502710dee0be85ef06f645cc0e14c61885a3fd41a74c5b98b632441d38ca098b70e741d08c9297bb0b14160804d2261292e026804b06b5229645288cc944b0fac15041019cbe040474b49ff8e563592455c7a71f611aee28c84850a5908e635d851880af015c927419d87fa347c40740d386be01441ae40579156209c11c841911560ff4069830b00ae0ccc49882250352069c0ca8391242240341af40579772046c02b823911560ff40698419233e074c185819d100a36d45128bdd0fe61b1400690051016292c1ec833513fe3ae2525c23911560ff40698419233e074c185819d100a36d451287f30d8a0034802880b06be0f940d381ab02c20a4462d89ff93fe292c92e918698b700a4862822701060bec13d867f09121aa25eec30b0d8a003420c8e151cd6302c7cd8dad22720bda512c20120c1067645591eb07fa1fcc11c8057033a030c7a092310bc24014407878f08ee005c45a83d917b90676455823900ae046c0ce85e1144a079c1ec84cb17ba112c80b8c0b804a005c0724bdd87fa203c3c787890e660be41149198944b22ac1fe85e1101e1e3c8f587f30472015c08d88b5144a11de265851b08ee405a512ce6b01ca06dc1f248b583fe486a0cec057166a015c08d80eb176a22d473340d39772015c45583fd033a0ccc06988051a3d21c62f884150385034e08d8057047222ac3f983fd08320674069833303a621c45818f410bc2203c21f8c8d2462078c1198a7513ca4802438c11b00ae08e445587f307fa10640ce80d3066647348cf88710bc2203c21f878f1cbe38149218b1c81a70ccc0698167034e03947c48393036e0a441c548718236015c075819d233e074c11c8419087e399c4388bb5116b1b545cd4871847222ac1fe8333246229d43f9900500ae28945ee8c8d0466) (ReplayFast.packedGroup 6 0x16745a15113a28e46845ba8f1f177d33068d08b4e84771474290875d0a161d8c01b823b1056075c08b81130396071c6608c6f25f933060eb81c7039603c46608c6f1c462a02637d1c32226224211dc0f110620fd40e98e9f01d6178c11d81150692498497e92dd18de262497581ad071a208a930c60712223f446609260a5ff2c8c8dc8aeea5932bc48dc8b3aa4c329fc8dc8a9a9983181c48b88731982048c0478b2d0c0e245c4398123011e4b245c4423b81e208ec93092fd9c464b762ce8b14a4c3331c71192dd19824982646cc8d153908ee03c823aa14f105490f4ffd832a39ea7b3cffd214e0f747b348899ee23d3c3ed8f6a847708ec31192fc88e339f423888890cae0d8297ec0790476470c30b83330f2a3aaa967cf4f1dc6388c79392cf21e63d8a97dc64b0c9e0d72491c5e912454be642c90caa5ef3f4c86552f5a0462002977c5d30ba22e5a970c7a716dd2fde2c9859917ed4b7660e92cd17a928d61fd8a34a4c317a464592609993164c2cc8cc8a0970b04025904aa4df47fc54452618c0624447e891b914fd451e5d091ff16d544a61fe9201101d441655a91ff155943de58692531635429e49c8ffc9a7b17a4337445b8026116a55ec1d703964bcc80292f092730cd41ee833724c1116e02a9115034900de2928037105224e48a140378bf21c8c49c851d006e116c29087630eba05ac51c827b04fa07fc73e8abd1a7a146255ec16b0bf21c8c75b808114c22af429a8fed084e451a837cefd243124e63b18938955f07840f182789273149449c4a3983c22aba49cc0370a3a1d7449c80bb01ce497c4c6c1ff04f924e6412851d0a0e1d743ab8521006e116c41487230e72473c49c49838bd6211c0e049399aca03c42fc81d7038e35ac08b90f902d6483c8ac926f01523fc42258983258215848168777042a3bf422581d7102224e451c90a725c225fc837898c947321bc4398fd511a6343421984051471438e48e8859086a2be2816c33308460e3a815c33521ed40662ea8b20806f149401b48dd8caa23727f6c335225100de414803703ad3f9e1c682fa9d1f0b0c1608eeb07b2292a65ace7d196938a63c9835c9acb17542e98b9e998b29a465ac55d06b2156a008c011001e046201bc45b0e4617e44088739068210a46b5851d0a421d8c3ab875d1aca32d47148e8f09be444c0d4893301de063428c8da10b8616d42ae8e7d0a2a4b7401b4cc1a3f22c5c0678b0a996b1c8c6b587631aca044c88985070eba1d5c290851d08b617e4408873906823cd488e902d1c3249640b685610eee00dc21488251052071c73d91590b3a33046628593196933167f68cc4998317542e98cc0998b3f9c80c89070bce331280ccfe725ad34f62da8d3c9b3f0fec6cf4f3582d64bca645c5d50ba22ea256fc3ed0b262ec2561c5930b322e8a55ed2ef206d2abe0f1827288b7149422d471388461ed4942445b905220943b1875d08b61c4a52bc5eb20791c4e28e85210e26075a4b1c89306911c4e2f187230bf21fd40d984291ad638a426f8933031e063428c8da109a640ac1b081e121c636d42148e290e4635ac2fc84df031e06346d0902b06c2178c499851909a606a41c687131c46295a389c42903661fd40f090e3009a46cc9678e23155d19861fd91cf03f22ff453c445b8a02141c412851d0bc6331c3ae87570ec6148441487230bf21fd4408873903ae071c91d8d6b022e26242e6845b24de4bc40d680a91fe211cc19a853d25860f9c1e58ea10cc20d843bb893919662b7c853886f10e63f544698917100210cc30284050bce322a330c3e7105202a4239926f03ae35ac4128cc70402358c3308cb315be429c43988d3122e10cc30284050806179c636466190221ce449c445b83ae04340e3845b24be423c0d6445b83ae35ac3fa85e30bf22624214845b07f60b1480283d925e24b0a22dc1d71ad6045c08991130bc617e43fa8989198e20441a08f35006e32cc77e845b15862af4202896288b7075c22d9019214e1ddc43788731faa234c68692d91641116e979823713324bc201bce631ede3db47838f6b006e198435a8641053a1c4c22d81f69e6b178c4c481e125e238649794efd87d60fb459c49399ede3d747718f6d1ed63d8c33086b500d6126423f89390e253bd603a80470169137626e81c2854f17ac15381c29c83033c57e4e1f9ac610ea70cc04722391c663fa83332209094e70f8e411c32091c12987189c83387c12a824b0e31386670c824d1de9387e70f8e410486093c38c4e419e6a09147204e1f9e2a3bf41248e1ea5e7071c0d652f182ce05847f852ef8e4617e47e0842309261eec21d52ed87b20f2c1b14f29840a192c2e54e23a5da3c8479482551c454bb69768e37049638c2976c24d04923d4265dc5930b3232ea975c16102ce4312974c77b1d214b9e0c78582a5cb01dc03c8e7aa5c7175468652e18b3a2aea96fc535212a13f42c152dd846e295a74dd0051d360f9296dc8cb0c092b962cc859d15b12b7e2c9859915c92af62cc8adf157a46845744e9f83c2079c74f52d9875a10d296bc3ed12c6343296ac07700de06b2969c69b0fd13a7e318861f1d3d3fee2c483ed1ff54b462f5840709d14b3e7b58e3509423d8a966c411243d4b2e79383691dc532ce2ce859919654b2606791f8a2ab102c8aa4c09923a216421a4c07980e)))) (q (q (ReplayFast.packedGroup 6 0x1176030845c9aab0a4c6aa4db98baa36e27afc10f203537fe3968dfe879b0f7c00686c5079a0b123a9c4150ea5182e7e7860a930f0fbc4c34f238be247ca75bc3fb22bd15d63d4857481931754064433d836a0cf2747c5e922da180a732cb7523fe2efa719c3f3100133262ea89ee996b17a42f58bd4992b46845954c8d84060d6a644c525012930c60f190e697ff166457f4bf382c23fb2557ce331e4609247a549638bd217ac2f38bfe8a0703ec96644718bd217ac554445b8be61462080c0fb21d9025622d8101012a00dc28e85210ec61d343ab875d1a0e3d7c415843909ce359474785031a26298465a8471034e24cc4b18ae517ee4c2c07d914692c7181c4888fcb186643dc59144719d1e344c5308cb5040635941fd8355035a05c42388bf312c511c62f98fed08e1258e7478d0707f64c5c449904b055a00640108dad034a0ccc83145038a3a148422d87630eae3a3c73e8203040a3d7c4158d6502021d3404a84e708721d7468383fb06aa00dc22692411c46140c0b590a70f1633340d68a350cde01fc43083e5055a3232491c9130c09140e3ae87630e9a025422d8f5f09ce341c9208e2309fa140c226851d0eae3a3c101820510563594080843907f60d5429080370bc6258c0b08aaf1862124424780291d9a248c8294aaf8c0e44144888fd125fe2c3407d8aee92c706b403f89631ecd24ce2f98582924706dc6d6447183263adc644445b8202025401b84710a3a14843b1874d0eae1d748f5816b035a05c441883f508723594075845b0be614d47f68193032a3adc4998d130b02157c65a879f0f1609f44918c951c464c3481f9098926724cc557827d04f607fc81b901b005124ce2b28cc888b724cc6898a610abe15743c98475001e116a530c5bb258924ce499807f14c209ec00593149cc3006400780e488e3148428e84710eae1d8c3ae8101012a00dc0eb80eb1056248c5729113238649847338e651cc21b5c2518b929993388c646d2dd19192fce5fb8cc917e6105426ec4dd0c09248e07591b312454c5e61991b3150132368d98c8ca61f1a1c319518f880e432a882d241191b44146468ab49ecb0e342c04f5f83ae04063a6810098733d7c24d8f64941f282c2cb8a0e98673dac71a82551e9d30c661c8c310b1a30ca61cc5970b2230e2337c633051e414a080c101006e4c3c3374e8f87f63a3a337c1d3012a17ec28e8eb702020fec01b88310dda463c28c84d30ec619bc82582c2a6133e74725518f8ec6463a337c1e1040619ba8c7c09502021d7428e852108e2341c6038565231d4c162f48906a31f388c8c74e4b9c8e392c727410182024c1401b9308a60b1d5c8f553018b8616d42af41018eae1d8c08052db87fa203a939d2db12dd19b63368604a2db45b44884c358bd24642603c42124e504060e981010eba09f40ff8a390e9a148404a80371062301c2fd8eb7112a10949019120980f09f40ff827b147217ec75b8c070cde1462603d03710822982337c3fd0b6a134c407912106b206b2080c1d30eba148428e8471012a00dc07592ef0cde32cc5728101075a4c346038c2d8bd210241f589068cdf3dac7a78e351eba09542538c2d186230d420485d10bd21f54337518fa5ba463a8dac5e90812241a8c7c2fb1ede38d47ae8f6b1d3a3c9c25382d3049a304279acc090c0d0d560f09300812b1d3404a423b8812219204ac0950a3a1d8c3ab9305012a1d8c3ab823b1e6a0d52853d1b50b9531be03c8c6e86ab0fec93a816b25a9025679a823b006e147429087630a161d5c3ae850723d620c41fa8095022a10640b580eb0692359498c878b0f2603c40d681711306429c84c827b04fa0b8c1aa8e7d199a0f9284cc165034a14d42c08c952131429e0b58333231e0d6c1078a69002e33346f882332133388c5774095a3d620c41fa8439263200443c984750f1605ac8f5909901e206b496a8ccd02320d2498b80bd214e025475083e50a6a0b941aa85810d0a09f412992dca63305ac8da8360a62f0ccc9728119036e02f41f2531582ca0692989c5d51531429e303891112263f447e58fd5214d4c4681b827a82cb004c19a8165041d3cd679a823aa61f2af4984c1d31061412e07382032095429e6b290a6a5fb105460e502b8a7240aa967c5d3151d248e5418a8f1536248c54c4d4f8366353a55ec6ed23d508ee28e823a8cc3114431786250f86160211dcabd04760c6c1fd852126121d5c3ae8507260a198493a807700f24bf4967530d8b3a30d2985cbf717e6332442391b8a613074c55e53078bd2181255ec76315794c161fd810f051644ac160804d01cd2af655e81d6a6071f0c2c54abd8f9208ec1fd81b3038e17ec01b8abd0c5e1894906875d0f82208a7cecf9d1f42126c7d5530183ca0b02964cf9d1c8e392e24c8e4a9f3b12842538f9c990b174c2e88c8484370fb410d423b8a3a08ea444c6c5001908ee3b18889105608ec0eb81cb0226045c0d983fd0fe61d7413d92c90c4a18ac81d8d771d654b260eb81b315793fb629e8fec9cd310148654cc787d6086a444c23b0a4200dc3ae8831063a09ec03c827d03fe3c941a4820107ea074c17180f10872331c6d68795111239a4889d1c3019e4982734ce650fb239a2444c831063a09f410087951111429e88992c8998f331c5728a9b214e29fa930c59d1659470e2ce8b88a28f) (q (ReplayFast.packedGroup 6 0x18d467f46379ce219e46db86370eb10dd633883751b6d19c60358dab1ce24be466f8d6d00be1a2c250827b0ce2419c3acccd51b761a763ac805c8ce31ce402e8dbb0e7636fc33e92ff1b8501ae0358daf06ea36dc97c8cdf048211746d9437584da3622035c7f90fee0784226806b1b6e193c921406b9ada000c97c8cdf00d6370c338844d04821a2c253827b06ea19fc6df8d0920ea199e39c873b00ba36ea1bac7f90fee078431982010d3901ae3fb87f50afe1a0c3e04003a5f209041eb83dd071e01ac136800319be35b46db8d4700be199c1ba8dc30f9a32a46d58cf50fee1fd483a873900ba402c6318dba9a13017c67ac92b072e335a654d2f919be09b46db82410fee1fcc67a8dc1195207e462d4cf58fb236ca654c5bf03c2112c2db87f90b920f8c32d876f1b5e47a4696802f247236ca3e6c4a7094236ac6d786831ce10dd697c800319be35b402f8d4700d609b46db82412082227c1cb83750c6e1f346e091e9218e34b234ec7f70fe61f3462d8dc086eb01ac13680031b6e090497c8cdf056a36ec1ba8637895236ca1bac6371ada351c820889712521e7c33383750d3a1414631c73b1b7d000e035800318c632a2655c09b113a00241b587f30fea0ebc2158763105d32a613687d71bcd318e3ea800280bb1fe43f9805c924f1274673405d856a37e2001c06b04da0f741eb838f25f209043fb87f5000601746318cee80bb11343fc85c907c616fc2db81e1124e35e469f8d8100ba1a0c3b78e710cb235bc6bf8cd71aea32ac42f492780be249c3418df71aa243fc44f8397195212a46f64cd7894e4162493c05f089a1fe43fb87f503c239c43198659124e33d466b87ca99eb1f6c7014cd78fee16fc3fa85c50f861612493c9271b9e37d4019809710be379c655d0291589249e4938dcf18e312946f349278952129c6e5400380d609b41ee83d7071e4be41208c711ce24c5c03487f70fea000c3e18cee8007249c0018caa924f1fdc3fa87c31aa1000e1b48003124e43fc6ed40038fee1fd444e889f10fe0e5c00180970ace00cc3e58dd299571fdc3fa87c31b0131c697c806900d609b4120865f18e235e466b8d3f1ae6128467a8cab10b933d62508635012e33d401782b31a4e47a43ed8d7e99573a348618d7498e34be4034806b04da0904638867d1bee33bc6a88de3094243fc44f8397195318d404b87db1a1200bc70182b323d234e2638c06b04da0f741eb838f0d1216fc2e285830fea1f12636c4a91bad254e6f384a119cd01ae1ee83d7071e4be412085bf0b8a078413d864f262a4c6432f869f0cea19e42c5806b19de370c6c08d511bc6254c6f6406b80d20f5c1ee838f1b1236441f083d705f21fd40358d3f1afa0db42b78c6d19561c34654406b8132227c476806b1a8531b663687a518e14c660f083dd07ae0e3c97c827b0c9e4c543fc87f71ce24c643194a4994a21e9452443759ada351c6d783751b854c6622683dd07ae0e3c120931b19be35b46a38db31b5e4c646d5531b8b7e1714226858b263634fc6b98d751b0215a41b68a48a637113498b85bf0b8a162c98d8d511a96428c6a4531b889a1fd41b48a5114921e946778de31ba637b498cc03324714c5e98b8ce71bae126c6e55317a62e338424f8dc6a62f125c2528ce2a62b1fe43fb85bf0fea19dc3e5920d0c654c4e6d9849d1b5d4c363e987df1b854c2e9858499093a372a985cdd70946371a97fc7d50fa636ca97cc26b04de36646c487df1b2939c63fc87f703c2112c32d86329cdb376c6e7849b19d512ce2598499093a39ba259ce6d094639c2064c6d1019101ae035856f090510b633a84b2859b101c1f4832b085a0b34466518787b2461a8f9c4090baa47ca967c5990ba2223a966c40508660ed416d52c58e1a2192930c0fb24c14a4620385eb120d49ce1f986d301913a063fa8e80a4c317ac2ea84e89c3f107c70f5257874645ba817c4cb205d014e029804903593cde1b3889720ed3ad63398eb49e2f3d5c2a38f4a9dff17a493991909cc317ac302884d12a9390e2e185b50ab538be73092569c433bfc7108e43048638ba77fcf17049e092477f4f179e2e091479b466d8bd219b291ac697074a1fa28f9c3ed111e34f4489891d1faa216468687d1086145de19990be89af16643bd85db0fd614c42f391a51222244c47c8fd50a9e20043fe83b709ae16ba435c3370e6621aa8afc3ed0da645dc865473d8e7a441642a8916a1ef16443034945a2be2a2c2e88a9126261fcc96790f7036607c4549894523d62a1c873c3a9213125168af8a8b259e4c4c28e8a970a362a3434a90e70d8a1bdc3a08a8325f2251287bd15f151629fc2039313259e146c546910520022a0c87b90caa20b457c54592cf0a362a3453f84070ba22a449898791150e0fa41d49104a2bf4c4c8af916d904e2a6a8afc5d1152245b43d38a890f3e3d048af516da2be4c4c2e88a91259e1fcc8b68955252229fa8b6d2cf12de232c28d8a8d0b3a181a8afca930f4a4b3c2d0851d152e444c6618f1f12aa2a14544904914fd444e2c990a6a20b10bc87bc59d21db297446a50e7880a10242038a85153645fc53f50a7909a181a46bc3e90752235a4a4c6df1291426660490dca0a71bc43c6880ea07f10548b2501b8bce164c3014fed80f248727adc4131a7930e661c84a709423d6a7b3c16b2469) (ReplayFast.packedGroup 6 0x113433081a11409098e2c98a6a84bf3dcc2b78ee2849b1ae435e82fc837b1254324811d8cee1aa2048c11d012106ee29a8d1122b1052e3c89176811b0fcc36985d51005016632888051f29015634d869517a100262ae91710abd000e341892c8003000402c865b14d20f841e7808d00b201540a5800121f639c400484bf097a12c40018059097a052c3ef80ff81363662046c08d0a2a03fa001c7f51a5a36dc66f8daf261a1a146b687f1049a000a0a5c00100b229a40a5800100aa43ec69780591b6639c432f80091cfa12fc25e84b119ce379c6eb802f04aa0184836414b87c20f3c27784ed01ff0b1404dc7f30fea01763b1882c80ab016402e80550cb60ba202ec00100b204e41e783dd217d000e42e8f370005016602c809b00ba03fc6fa87dd1b6d03fe07f809b0fbe370207fc7d9013703fc136809a81ff37ac02cc65900b1026e6f3805d8c9e017404d80591b2a1f3c6d1409b8c9e017400080ff1b4d01763b0837480b300043fb87f321f633343ca40098012000424a927080130164004805d19d6376c24f895280b3002402e8059094231b202cc92719c5002602e8001008e002489e813900b24c2c6ed405980ba00040048139008e44f402c8499029501669858dce8013026c03785bf003e01743fc85c90fee078400480591bb6193c12f863280b3026c038805d1a9201cc6b9806f1a3a027400085c90b7e0f5c1ee81bb039e092c1b4838f155a2f1c07d8c0f0a321a543938c268013026c1a083d700de16fc03881cf00e600043f987f507ba016424e81bb071e35d46a58369049643fc6148c2b178e22743ea8415001225541d7897107da354a0ddc05d2625016604d809d00de01c4039805900ba06ec0de8d791a9a098c1658db70ce60da4111889d10fe06ac6f391071a65098e6a68d791a420f5c2df81cf0ff21fd41ee85c504c61d3c39b867d073237dc2c58db70ade0dac5f48ad284c716fc71c41bd813601bc02e84950b9216fc32781bc8377026c03785bf00ba17240dd8d9904bf19d428c41bb8136007c3fc87f703c239c4319864f1b9e052e24b8de681370004023806b892a050c05a405d892a000402e814b1dea051424a809b00ba052c0008ef50a3e39f46c6405d84be017404d8dcf0b7e11340f085b70ff217241f1865b0ede37dc0358d79000229a424a813907c20f3c0dd8515058a0d046db82491955097e04d84a91b964bfc2df844d03c216dc3fc85c907c6196c3b78dec8297078404d8ce10cb616fc22685b70ff217241f1876f19de017467587d519bd026e04d84a3094e125467380011dea05146ca409b80ba12540008c7119d63bd40a28d9880bb0784327814a8003017404d800104be098c0f0806b0cb236646c487db1b45026e000825f1b2101ae3fc87f7089a4c3a02ec00104be4be466d800104be098c6cc800100d639c4342805d0002097c6c4406b8136000412f82b31b46018412087f70fe6196466b885f20521e542a1806a8567000412f8d8c8137026c120845d04d904a63fb87f5025109b63ed8db282531a143e0409b8fb2372a035c639094e4202001c85d1d1a3ad42b387c4800309b4000806b00061fe43fb87f503c204a404d844d0c6619646fa82b30afe1f02159c7d11bed026e1368001025239c46bc92f90482376c736809b0fee1fd43e087c30ace0d9c2ac412986b200041368d7925f209ec12087f501361a0c33e8ddb1be604a43e2836720e2127c6f341298ace379c24f893709b200ac0168d211a0a0acc0948f9a813700041368d7925f209ec1ac806b048237dc1b5809b113a00243b182410fee1fcc3fa87d11bea20bc8448c5a84db09b434f83758fe61fd4416426d83c2193c0a5826d06b201ac00192f90ff21fdc738863306ea371c019931704821fdc3fa86371ae6378c04d889f072e259a1bac3750936199c6d383dd07ae0e4412087f50ce21f5c6ba467186d629443d285588ccf1fdc3fa86378f8206543e14559a0ba3ad21bac2410fee1fd46b7867306ea374c3e087c30ace0d9c98b907720d648521bacd6f0482026c44f88ed211a372a1acc00125f233ac1368cda82971fe43fb844d24850006000806b0fee1fcc3ef87db1bd619643ca8c5b06b2333209fd0972101000697c868b04f601ac000814b027e1f7c3ed8dea827f04fc2ac8666827f04fc3ef8d74827f09042508e7100aa18dc01783751a5e04fc15984ef21463c9469c8d0b0cfa136469b46678cb61fdc3f987948c6f12844734375805a00bc678414b80d64be43ef8ce68003196c22592f900d61fe42e483e30b7e16dc0f0800119c61dbc3ea8cee80034be4345827b0002052c34e8dde8297000403592f90d1609ec32d844b0ff217241f185bf0b6e07843b7869d0faa0302000c06b000216fc32d81e1089616dc3fc85c907c61dbc02ec7d5261a37b2000c24100d64be4345827b00ba39c46b987d51bc619f46f0814b125224ac44b83970fde34746eb84a90c6a0004680811b056602ec66e414b98da335202ece710e7201740a58ddf0e76378433e87d51bc5052e738865b08961fe42e483e30b7e16dc0f0876f0cfe1f54700873b018101ae00192f90482337c6b6806b1b5639c41ba8daf0cf219fc13d8db71b7e199c738867f1b7e19e46db807f00aa112c0f08637125224ac44b83970fde345c6d984a90fe234b40a580290176))) (q (ReplayFast.packedGroup 6 0x4c6098812706911d664f486d51399026604c8a7b14521b54533474f880a10ca39ec73d0c0d1a7652487a70f5229ba25fc001058112c620a8e8e818318ac3128039018212fc39b89e513ea271c291851b03ae142c2589049136d12fe060850d0d3a075c2148c0701de26dc25f89dc8d3b00e429189c6818300e4060851b138d09b64f285e90bd6179c13640c18d3a209c2268451103620842c089ef0c56187437c89e50a1627a44e680c113ba1b4480d85931f22244c3e88fd50ff91d2e2cc86068d3b1c144fa81d30cfe2792033c30500cd19fe2858865082a265a0a2c145131519c61f68d348ccf0fb468c466587360fa494f8d1e8cc3268c93989ee8cbf0fb4948465b8baa19161f687988c7f17444ea456f91ea245a25cc427097114562d2843083eb15bc31f89dd21ba244c48e8fd510b2191441289ef07da16244858d0d24ae27544d88777136e05ac8bb851507f607d44e646458baa20944f7463f8c7e15bc2fa844d08a2160c15981710c12265a31fc56f0896220c7ea882513de17542c4890b1a1a27544d887771a6118e61d1843489bb06cc26e456f8a4220a401c8a528ac7359c1c745598baa174c5334515889611442ee85628a17174c4e64509884234aa26ec7f5195912ee3c08ff288c305ac23044b98e4a0bf2259c6ed19f912867f4921889330fd48c044838e0a03c43cf90da88c3112c22887910bbe158a220c32b073e1ea41bd42b38bee4b9a138c5df0ab909be07881c084d7104c7474269881234f2132c9b713ea23bc4ee425f92263f54565421f874e10d2108c26f042107d68d089a283e70c1480a4145940203ec51b40e9940a03ec51e40998132299436b8a2681331b443698a2280d7097c7b14039807201ac04c859113b9026601c806b0b2a29b2035c44d08a219fc499406788323a4a01dc419201d00e603584dd007609a4138863904823d3c7938039111a225c83b81a9259500e6225806b09ba00ec1388f5d04de3c1c01c8f6d048212ec0f982971cc604ec605403b8c7201ac26e844b028a126401d821f1e3100ee01d82970072112c31c814509323e8c04c8eb10566197c2268dc500d6090426e8495002e113c2288025053a3d7425984b901d23cec27985cd0a123e9439d86b505a6424c859874a807718e42258099028a126475880670cca1374035824104ca3c6401d8087111a3a3424186390896126403584dd0ace07d47d3856f03523b9a01dc44b007619c2132c63909321374035844b043f09ac7ae41f58482112c0fa82651e7507d6446889700ce1994312862f0896087c83b82d306ce3e9440d87ca828b0acc04c865f089611346e280390c7201ac12084dd092a005c7d08ebd1f6618fc7b5826b09723e3c78e8f47007e19cc0a28e8b111a225c89981a91ddd05162258fa1007e18fc00b844f08a2009414b829d1ce603a426a84f30b9a14247da82d30e9622648148fad08c207d4322854306824a5c7db4099888202642868fb48133112c22080391f66051426e812f0cbe11346e2863900d6090424a8625002e18bc3358f6b04d612e47c78f1d1e8e14b4036850b131213cc73981f3111a225c74690770132120c1b390731f7111060a28495003e1374097865f089611346e280390c7201ac01284991f46128408c850b0a1a26247d2873b08823d741358f8503a60c8c52c83a3149a184429683c907b213cc16344a18c72126422584a10a1a3e92250c2cb0072112c31c84991f46199426e806b04821cec35a84411e7601b485a4441889609961328f5c828b18e43b1855909323daa01cc4dd092a00e409d84f50cc100e6333851d028a199c278806b0d8a196c26e844f08a212842e680390a123ed41388f6e8567050c26e403989ba050c227866709e2114403586c50cb613740a284a10b9a0acc28585151ce63af401c80b70cfe3bbc0d58ed702923dac31c806b0482137424a8441002e09ac25c8f1d1e8e076416990b88cff06a426e44a18c5618743f983cf07c200046f386fb04e20afa159c06b09ba112c25041458cce13c403586390482137424a801708961a2c24c82b3028a3d7413584b91f0a3c6479d85091f4a142c75882d30e9622647d68d710ce306ac769466789ba050c24a86618eae14b232fc44d08964c2c6f3465b89ba11342258dc504e2003231cc4dd00d6113431c8f3d04ca3d8a31cc44d0c723c6c03584dd1f0e3d8c1388fab035206ac7748ed521fe3f846b842ef88460bba31cc44d00d613741358f6280d7005c00f806b09b905160a28f6b09323d7231bca5d12c115662258f5c89bb112c22684dd09da1254312861d0d52112c22684dd0eba13b67ce849f095212947cf44dd89da1d7426e85588b9317d42e644dd889a112c26e85bf892e12747244559889a112c72544ed89da112c22692c91c9e145630e8625092a1aa2276c61d0c4a125422684ed092e128c3548e4c8553113422882a889db112c24a861d0c4a391c2268e45093a1aa472444dd9c8a13662518e4c818327a44f7862b0c3a273437c86d1018112fe2fe81b30fea26242e781d313ca26fc80d83a3181112c622885e9081e18144888fcb11de205c8ec89dc894f17ac20684dc8567112c15944a19f4209c47ae445d83ba077c42243e3882249821d7c30922550e5e18b81f9058509b61368a6e86b302cc26242b39b9637244c4426da41a) (q (ReplayFast.packedGroup 6 0xb404848e78ba2180a3e3c7690f8d21ae3e387190f81005e00b886a913f005c70f489d802e367a337c0170cdd226600b9128912f005c89f487f802e4bc2436c01725d5216e00b8e9a905f005c9494197802e065a411c0172241208600b928e8e67005c39947f9802e27fa3f8c01712b51c6e00b871a89f3005c27c47ef802e43123edc0171fe11f5600b8ed08fa3005c74047cd802e37c23e5c0171e7d1d6600b8d628e03005c6fd460b802e182a099c01702651bee00b91388dcf005c8c9469d802e33ca33fc0172459199e00b90348cc3005c3734647802e480206cc01701b118fe00b8ecc8c67005c756462f802e343a315c0170c6500a600b80288c4b10144598dcc8c3b0c4c17d412f825e4472108c047042112fe2ea85e91a7a180c1d892f481ff17542f484be8137026c3f987f500ba36243ef80fe8137026c6ca45b78fee16dc3f985c50f2e1c0c32b855c81ff03fc3f987f50eba20b22f2c7510df5142e5f188ce89bb005c16282c10176216a230c28b0c26107c1f28931001a01dc362845b83ea0b02228c017083e0a2c1998fef21d606dc1e68a4b00524b948cc444f883a3dea226c48f21b50c761ec83cb06b509960f582a284c7005c32a913883eb005c099834883b32cd436a8bb481830ecc218403d880e0a9a01cc3ad1811005e01c89c7007a005c29181d6807f0764323803f232900f64f281f5018200f40d9831d13ea47cc4f787f30bbe26242fb89dd11ae11844d841f5889a11442c982b313b903064f281f504c60c7406081f513ea10244f2863f111e34f4488891d0f3e3f2c42c82650842063444892ab136107d622684510565030622684510bfa4b9c0608d6b0f3e005c4f281f5106e13742f081d12582063426f80f1112a14b424a82630c0e247442c891111f622bc18e89d513ba26a4298863b143a3cd41d6840521e645421acc7a523210c7600b89be85531e7c31d41458baa199a074c28b060e0bf201ec9e5002e07d426e85df106d005e0ea801712ed00ee4888606804b105c448401f8bd2330a00bc03d0182005c3cf801f2182009494182a90d39009601e83050049007e21f80170f3e007c012c625063a18743558822803f005c3cf831d007a2794060862b0c4a1874226844f0c5e0c540e982e5003e0d640128a3d0f4a116c519402593ca0c74312862b0c5e18741728025028a03a4013c4132589009674b87d71d39007e060841d2115005e01e862b0c4a1874013801f002e18bc012803b03a6142c61882e513520c544cb80fb0bca3a92285c03b063a00f41fb80c108320c14273828b01e2142c9418661218220b43f9867f1b4a0f9233fc027002e18bc19f8ff70c1a1bdc770466183a62794312862f0f864b04413881d1992265c4c181712419142e060803d09ce03c4145830503a60c741fb86250c3a007c355823d0a1619843fa838b13d22fac4ce4661871a1894226862f08a224cc3e0450b8c4a187435590c10a16198450090cf14f9198634b8f788a17284c86789f68077074c01d86250c5618bc30e80c1007a13ac172844d089e142a2f2c0c10c4a1134227862f0a17142c22d87c08a170304226844f103a1462275c419060a403a01dc43f007a030431586250c3a18bc0e9803b05ca142c2758ea48a17030401e803b135113ae79682d31efd112e2cc91fe863b0c740ea89e503ea18ac312861d0c5e074c172899712ee27d44d480fb219e1d74275431d90560c744f281f5007a0c6c20c828b03a61f4218eccc913c90a563d28e6084db10fc7848e37049e3d4204cc43f04f900f633f89e5089e112c0ea809903a6302c13685cf0baa142c4cb899d13de20ac80b89e90d8a0c7434b803d0e8210544c4893d0be63f2c8b289dc84db07544bb87cb04da279414a85e513d10a564f285eb0c0a24447e8826d013236a44d48295062227a214ac4191fa246e407880c10c4a007c93f82fb07b2394411e426d83a61ce44f2826d052a0c7641389f4852b27940ea81d30e7209b46058099089e112c2f48605122e21544ce89a322c21b1480b8758847721b411d82431b2d098e2cc826284db265c4f485eb0cc1026614a831d03aa02644f287cd03a61c04136897b082225fa3e6c827013207544f281d3132e25dc4d483e313dd0a5621c82948e030d64136897f13224b144c545599216164c4274295803e075460583490132074c012862b052a19fc4f2843d07ca0ca42ac8997036217ac4d489a313de0a041f985d508221fac42289228ab320ac413826d12ed0d664a2826d935227a44cb925b13e902664f286250c3a106418583590eba026441381d30d5209b428d850a84db27942ac826d0c0915663ae868b13ca244448b88550ab227d438087590e8227a2380cfcb0f9a41844fd45598eba189430e851b0d5102661ac875d13ca189430e882d0d52030422785f90a3646b42ac80990e02045c48986050bd6265a380cfd50e0227ba3e8c99713ea17ac93f884286b300e44e3844d08960d623e6ca2d1e3e28623b0c84f01191c0640183f3134519fe3f987f5105a148428e80390fe6298c50f862b0c3a1c0452f86d70ec6367225fc84f1005091e1f084be84773c841238f508183279438287610182142c11d89bf01821d84382867e81831794060467f83a619fa3e5c1d3132d17960fa89f484db1794136476f83d639523b0c51d0181) (ReplayFast.packedGroup 6 0x78408c86ab1eea222200ec34712fa00742048403149d0076178897f0fe6046c91d81c9200a0f9c1a3801d240e0c9c4f3809f0352225204fc43311a621540f181e503c209e4345873f0e0a027a00ec2f1023625fc3f9923b039240141f3843311aa232c40689e105c2189c30f81e3002a00740f08323023211dc28d81f10d5a02d411b86071416164450841c993c20bc44bf834705c217843f98425039207340e5842902360c8c08c862d0c4e1cdc91d861f03c6005400e81e1099614642e6851b0aee124c35680b52366385411b8a0e92ff147417043479cee0bc621f89a285c30d1c21f811b1cee25fc0ae82e107fa10a41a381e303ca0bc409080f1104a21ec191497f93c21fcc0d9897f084a40141f389c90ba626ec8da89f092ff27244cf897f07d626ea4bfc9bb0ba626c44bf42f1935a21cc469899f087e046c0f181e703ae26ec30882f1136512ce2f58cec868f046425981ab136e0d1c17081e303c2395472e82431cbd0d1e0f08a07141a28240678e551ca60d1c72f49b783ce078485744b382320b842598998936310242028a3a93531a5430749a383ca07841fc82bf087926761d18c091349265e49480fb15a9264e07d92c687430e84218498f9cfe35aa4c5c3a9074628fa4c0c8cd1fa23f2c47a497fa60a27c244dc3ed1ab62002126c24d13660e8c4f5840311363fec4e8489b93d609344d983ed03c2495c4f088cf0baa3f54971890b0eee47944d6424d93d625f44c9824d13b2065444d89ad12fe278244dc1e303ce078473d83c7113525fe2ea84a187da0ea4250890a92fb078c0f38610849b078c0f3824d0c22264a4bcc5d525c625de811901a849b17bc2b389eb07da09340b884071ba2070a0aec1b302b9257e0be897691eb46e488891bc8f830b4c78545639faa472a228c5d50c050dbe3f2916708690a662ea92d682bb1fd421490048233078c0f381e1147206ac22881a90f2e0a643088563072a24c412683c708461e7c1ad836f02ba007401181190846100486588cd1f961f045018c3513f91f064aa8a3b148e03ec1d48e9686df25f44bc898f13020fac4aa843724990a664cf83eb0352078c0f087c11366100c1d18edf11c6360c6c38f011e42397c1b788cd0532230a3cbc43d1375183e21891670fcd10f621c843d11ea187c31887f30f2e26b43078da291eb10f41e787f303ce078444dc35b02d63a7a444c1e303c225fa3e0c015004604dc07244b383c6078472e8e05048a395221ec1e503ce10f41f281d509651796316861f03c6078411d85e51c4119467868f2b048a38ea307c77d13d5183678082491de517067808e31048a3c82259c015003a008c072834888c307940f383f706aa22241f243d587ee00540f281e100460c6c1ea835488a302bc51c4381873610d2170c99f019e2722136c30308c1099e18484b2849b189c0f1863103ce0e3c1ca84230f8106063de90c082bb1e7c0f181e70c2227e4611819514563e241708a14826702a40fd8272812b1c9421d40818f223f6203dc2250015005e00b83cd01361064875828b07ea0f6c525860b01020d7c1ad81f902ba04cc539807b03c211440c087351e721c142e085c703660252076c5c10b8e160204acb2315de2c44076925d02e2162c58d40178136106414583f5200a3fac1368017049a09b420c809b05160fd46d6808121d60af41b0865109ea049c133860b187e025420c83f5010209b415e8361100a0a2c6d6865101363fac12684f504ce43ac30580e3187e1e5427582150eee1b141948fef105a045c6b280f101864304907879f02e2260c5838e9112ae257c57e8af7117623d41c0902509c9099e05d82bd06c21944402828b0d721d1413392d510b513d617e86fb05ed09361368081049a13d415e924489eb1064126826d01363fbc7f5828b1f92183451a804d2002075427a424d84da106404d8feb07ea4014145824d002f3f24102804d002d13d67708019226d093613684f5010209b415e83610ca2183c20c86f9049a049c02b8a948c1f09b420c828b07ea36b404d90051a061a7402b84e7024e2a52136c09b1fde10647f5828b07ea3fdc15f820304da225c087913686ff1bdc4164353824621dc302426d87ea0a2c15f8419013644ac32a8dad200a1ccc273807909d50206145809b07ea10640409013079a0f92040c09b083243ac145804b0c1609b47e4820503f2183c20c828b04da3f241fa809b06a60f94099807b06fe038453981f9113613146e28181162901ee03d808105ed0dfe20c828b04da3f241fa809b06a60f940db813d209509b604d86c5001a3fbc20c828b1316185c37a837f05ee09b411e81d5003126462df8e4484db262c32481ab1a0d0946136899104a23d524c8ce1704aa3c024c5c41901361b140068feb07ea4014025801693130bf47e787d492ff09d411d8a068033006400780e692f705f41cf87a9081a3f924bbc58f1801259e2038dd102012526149894892b7174c20386d7124d254e39a84e6927b21dc09149378bce239a495c7b90f6618aa282c5050b0d24a62f58100924f0fb4753484f8bd218062e8884f15951386242893284c71634298860121aa154a074c28b01d20c1c17b900304c60afa1a5c45509c10aee39787290c55017e018824500be0d2c11042af855e0aec1f249238cee1dc431548ed8156028c014409180b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28742b9879f02e20db44da87b19122287a1dfc9951202278c4f987ed08120efc3d8879f136a06342108891255626ba511c5d30a3e272a480c9e3120226f422484451446287447f89150c0d288e4f185d513da1e9441389f29203278c2228449120223ec50e85e70ae617444e985d513da3cd41b689b50296287e1d489ae920300ec4f147b18bda112422287b1120223ba50dc7eb10a7112422381b1222d0efe2f38449088a287442988ff077e474a50cc3e907d626bc50489a0878311242238603078224441dc83b70b5d25de2ea89771215284e509902e942b1ddc80043c18892111c21e83bf0782445a509c5390c3d284684f861e86fb085c1be4a0f8892111c3f685ed0b5d214e224844510a5283634a87e08887110c0f84a0b8996425429a81b7036a282c0c9849122b1282e170802908da1572221c1b5036e110c2228dd51b921244236802894131e4480048fd8ada2552429c85311f9281e466927a940b1b843ca4a038666308a500c48505650056183801493fb14d43de9026924f1b4449349fb8ef64b5a481c65724091f5e7e88fcd119a25bc90c87d7232102c605881ac91171124222817d0ae6240c4458d1e90971ea4206817d109527de2fb915893b30fd475948158bf220524eac31903fa1a8c13e49bb8f1604622f2c5e5039d0f2614583c906720b044ee804d005126664ec8af492ff102c8d74965863207e48d445db8bb64c1a429c4470892214a496c41f23b924ae39f8965237923b61818612913f107c18591dc853b105c185893123be08941ec879f24fa0be212ec29d04b9226620483ed23e6175421887d70fba3eec61a487f8bd217ac5fd486d8c0e18142f485eb0b322fea417c5d3260d208e26385188ff31fe471f82451e251fe612182491c391fc61e890068fdf235446585e90baa18123edc427060e403a11cc6d113f504ee35c823881d304ec95f4015802a03a23eac01513a9164600a85908f2f005447642bb802a0aea3cac0151255137600a84dc800700540014759802a227a337c0150cdd1cce00a88988dcf005443f46ad802a21b234ec015105d065e00a81968ccf00544114661802a1ab2323c01512fd18c600a87328c5f00543fc462b802a1fc227cc01509f1189e00a87ee8c3f00543ed45e5802a1f522e0c0150eb10f5600a86e6879f005434e4355802a48ba170c0150ccd093600a866083cf005432340d9802a03620f1c0151259078600a862e8233005431540298052005608c801503cd04660f389f703c604640f0823b0482189c30f86af01620eb42e041e7849a07541aa82e113ee078c08c81e104760904313861f0c62079c1ad835d02d61e54355882b13750b8612689f703c604640f0823b0482189c30f83c7079e0b841ea83fb07fa286c35586af0162179429389fc87ab0f1c4fb83cf05c20d56520824d13ee078c08c81e104760904313861f0d5e02c41d585c0849b09344fb81e30232078411d82410c4e187c4dd83d50d5509364fb8796823328044fb899902320d541ff824c86ab27dc4cc811906aa26644fb86270c3e078c0f082750ea24ae2500c9f7013610e417049ff87d246d24feca5b0dae29524fbc14713ed27ee2ed892693f33a8c0eb424d849a26ea4fbc015087e26ea00ac015049927d63be92d693e305c471249ef8baa249a2e0c1e303c217024b9c1fd17f9005600a897293d729a4028856093d3089c08a82fa93cf15947b243898bc2203a1c1c38907060f92081c063016e040a096c8050259279619c91c693c314dc81749dd8612400a09fc033027d0d5e01984a506ad27665838acb15fd27560da80d9079927469518b2281d3107c14582f704621fcc1ff80e901b206d48b940e987fe1fcc20f828b079a035c07449c78bea271a444c3e9111121361f4884c8b7b102c84e401d8b7a0072157c001055d257e206895e86b317a41ac49cd836644222dfc49f0b7d27261e89186938f0654946480d883e20324dfc6a51d75248e0f38922812b109c04a49b7882e002a0a5c3fd029526ce2f0905287c30f4c1f042118c9e0842123c3cf048d26c63718d5c935b00046ab49a38746449210cc1db0431267e1208dd89317102c6bd49818776426a4bfc6851bf925f61e88dee927317cc93b488987364822426c40318c11c6e213914e8cdf1c6c337482187b624e2406c30d19951ffe1f787fe8f970fa473546ad884620821a1c3b306850b3e20582ce8c5b192479443e187c21f2a2c8c5f50e2e2524495457786761dd228ac53509c111862308b1b023606e40eb85f30a2a14d480c8827164647c452192dd007514562e88b1888c3174c58b85d108c22c6223bd0dd109a40fa230d01908c243744888fcb207e209c5914461a03211848008791161e439c589446188c2235446590dc88c32c2c8c78b12887b145430143e787fe1bdc87043718fe64a721a3c42707c90bc64c0921885c3118421e42679fba470211bc39b06564ac20f2c3ff04cd008e3cd880e802b046c3f9801507fe008c802923b087e1182011c439004620d400a83ff0dda1d8c1aa41cd8f4e0dc20aec0fb25a103961f489068047209c00a83ff02ba39da00ec5c30a1e160200ac11b002a008c072801c8393322402b409f87d6259a00ec2f113760bc408d897f068e48ec17087f3039240141fe880d003a25f44c5809f22fe0c8a04fc6270c3e) (ReplayFast.packedGroup 6 0x147440843afa002079432c83ff0dd62774026828b03660ebc212913106e2219c3b683cf13620462408cb7f144e20445118c2d166520460ae8b7f144e2a4c4a68a2313ae17a44088605236a24444248fcb186a1e7c2848a1a944f05743b288251765273619989cd180e06342108c6f0c2105760ae8bac93f317e421481b30fe6022481780e301ba14e433384f882bb057441a484987d22d720f7c6cf03de0a8a2edc1ed03de21220aecbaf02ba2a4c5bf89f91666176c8bf8b01144e463a4fcc9f902bb2ebc5bf815d1526176c5998b49080a432c513c8d51196181c3e5c59d0a362e322edcb3309ca2e620aecb7f15261d943e589d70dee2d24580815d0bd603ec2e892c7174647ac2ed49d7944605765a4815d160123de002883e8f970ffc3f988f70c0e16742cc87cb174522b60788c068f97177c1ff8b8d115a176c5ae843511a6234442a885113ae1f2c089810d05c2278458d80b325e5278634b916124921f8a3e5cc0709be2dbc0b887ca91ef10a448e8859086a176c1d18b6f031a353c4488c0706660a3c4f085c0915b177c0b590f923d61e4437986e10ac2157c23385370c3e0aec08c8a610d0635aa272c3eb0ba6033c36a8a29134a16a427288f710b222b45134a2987d6244c48e88a710b2289e15283bd21950a9606786d50549288e2e98b98943f1bcc370811893d7038c04449d78f3e1f4c6b08d6a8d231a443668740929b45040eb490987161dc482d476585662ec2388c69512551c3e4948fd1122217ac4d246d98e7e46fc3f142b3856610ac48442b3975a075c1598b7f04362eca31ec6a3061e0efc90845db87522d72159cb7f05662a4c2ed917f1299176e75182b3975a242441b82b3143e0fb421985d5166627ac6168bb28567287c14b83ed053227bc21988d5119623347e5863d0e722d244eb89eb176617a42ed881710321d94388870f05661b6250fc405169127863738e2c93b711b42b0421984320de2236c7f50bfa40bc29c89e1085211b2497c1a709f124264978b7f175a276c48487390596074c50f882916022ccc4eb86cb1765287e414896293b72eb448481d3143e17ac580490983a6005c2ea8b0114ae276a424c8491211287e5d79273166528762ea86052046468250dd2e11765286618c929894271a5c1d587e8941f0fcc4de48478bd6211c494492f95262dfc0e9892f175924d63279278925f2d241f18b00839f03c40e748c788a612ba38ac715126a231a06bc7f701ad0ace49788c682070acc081403f856600fa41fc2b3107d1856159861484330acc10c4839856620e2463c2b3118d2426159890894170acc84248498566212241ec2b3107925365cc894d1665280634a87e69313033c21f8e66875f10940d986ef07f60a2c1848d03075e36b412380e3079e43ac4c449f3880a0a0468a88e293db174c61649eb8baa233c7ea803713b5278e19591548e771f8439d8e9090d736b44354921915e0b62432c3f101911b2e15983f3082a175430288651222244c7e58fd512aa38cc40187650cd218f4365892093b7242c5ae42ef844a0bbc078905684af095c16a49d38d2e24aa347cfcb0d1d0f261ea83c885d33f0c8048f1e8113178480084cb0dee17343b591490112195c17480130a81272e3829262938b10247e38cc2937b3f0c81191a4936b101448349af840a0d724d3c8cd1222255c21884510fba4b8a1b9c4150fda06c47e88fcb06e6230a105c20b1db227aa4d0c33306891fbe1f68f49086e495a10dc7ef0435005e1828016933705c401245178a2e35aa4cac5351401145e28b84de931f108c3de83c092eb14d4691490188461ed421d488f8a763aba445c4d10dc2250a236c46b08da0aec50984f922f235aa3e7c7cf1001214e2ee8a0a85670acc4f143c18bf20f021dfc0a9208e028401442b3856617544f685d113a6174c4e583bf0b9e16742c989c513b6420c7b38e0702aa26bc3bb8853137a28641d4888b138e26d48b782379fea08da445c85305660efc2ce89c50ba6272c293883490a70acc2e889d3077e16744e285d513da164c4ed81d3104e26548f889f28f63263c26f42b3877e16742cc8593138a274c4ed84850a6a17cc8ac82b302e206544ca84a7136915ce24889328a1f1ddc24c44498a22162a223c7bd0efe143c2c5444388521ef46b443c188761c8c41b4095812a20da1dfc3bf13b6278c1e085d30ba217544e589d313da1fcc22143c18f6226f44f183c10bd21fb42248447222e06c42b947b193c60f042f487ed0892111c2049117076e34621e0c9f310a626f41e089f310a626f444589e30f6226542f58a1a9117278c2ea83c090a727cc3d88995080e278c2f58607122224747e88859038a463c07889a110a625d40808f35134e109c39a904d075a266a429c7b1132a278c20385eb08660ee451188528f63074c4de83bf13b617d44f18607122224744578859088a03c408b89a7086a4b34382877f074626d2222c42901dd0efe1df89bd088a15ce0e98994888b24044f185e7036211144f98a0f223111160d883bf137a24044f185e70892111c88b87eb0783209c4f643bf93c6179c1df888b136a24042b989f30846101c2248445054e180c1e08171122223ec50e879f0f6115ce3f68852877f24044f189950ae627cc1df88d51196223a2b9c90113c610a42f38449088a0f04301891111f6)) (q (ReplayFast.packedGroup 6 0xe543df8aaf86620e3c19d866e93cb4004416415385860b140fc81fd07b218fc1c181528ee740ec02546dd809619e413d46898356279452345778f6e15da025c27b0dba09ca010c31507ee06540d6804b211e3bac01081f902dd0ac613d82730c9e0ac2172c58b0a761dcc351912705c609dc34481fd05c91dd61fb82c3057e1bd41ec84210eea0aec22747f98a7a18fc351465d83e6197416045478706162a127caaf0fee151c2a4824f21f63c5c71d82491e551fde71a8f4f04923c9a127ce0d1d9e092476442479e9e3dac1258f26848b1fdc3718246848709141278bd10ff2090c70585491c4d1fe670d85491c11093e12782491df63b1477b424598c631ac3fc82451c7a15247074c6b9e6631ac7654c6398c63b1a636c5c7070531ae2a48f2e98c73c4c2a48f1098c301e4037827a98b70c1414583f722c607ca62bc33d023104e67118251248231bc09c4c4383a6000a61ec04f08d230f261fc5e90bd62c225f0c27b0be6121428d84c50d8214d48ac823f204d293e0b8898315dd1be65e1884725fa13a235ccbe1094e31aa314c41905160c541fb81f32462293c32a86f907ca18a435c928309d60cfc0a68261031206b261ece95058530c635185cc982b40dc77c858697ab2f542818bcd178a2b2c5e94bd5982a306c5658c0c97a31fe47154bc397aa2f0c0138bd0943310fc001487f9832211c5e84655858a195415f484181ae1b8a351c5c50ee60f921c1c53b0ee6449c08c419b833618fc1c145e590fe18144888fd112522fec0138bf886631a8c50c41a18bee063c2f24003a0f2210400181d703421484198436d8fc20db43f440818bbe0202420c003106a075c222841b106e1b9c4204c298ed6189a0d1c1a30336291a613c3d307be0a3c44e863321d10c661fd81f90632473c6218964981f05ac2314c0b8806101455f4763898a1d5c3b186c10586013c7754ad58a362b924b2c3fb1a890cc601b818f0bee0fec3b1875d0e9a322441881ab15aa21244b28ef51c320cc256ac6ed031e315c52c85870a764b6c247878f0cdd21060c78bf309f2080c86c831d0f1e18ac4028ea10f2a35aa210c81b15a9068642086e707f60ccc21081a1238e323427c4c01a37e0b625fec59917512fd61d18b7497d70e8c5bb4be9961224a45a84bc78bc21cca574c59d0b322e2a56ac9b10f292b4e2ce8b9295a318bc2c84aad8b3218da552c7bd072929562ea8b84932b17445be47c9873e1f9236ec64f0d51000e0eb86dd0006026c41881b30be61f2249cc1b3031e24e23e4c5df031e4b7a36ec4450006141c52a42698b3a2d5a001c0030a3a09a40eb465d809a3b82134c0030a42000c32e8825228209a45c38cb30c0e244c47c8b5519664bbc5be8b4116f22dec3c08f5b08aa153c3cf852f18ad09a6001865d104a450497786dd0c0e24443e488af04d2063c4ff879f08122cf43d391b516a60ed4420922b07291f2648e885916ca11bc5a846dda5de16745ca89ff16ad19760eb80030a42178c3e48831088a000c3918d6b0f721ecc33786dd0e06063c0d98a4b040e1d8c3ae865c929b29fc4ba88428cbb0b0c864865c911717cc04d861990a614b22abc5df09a2134c0f082e10abd12461ff85df0a6a17cc3d987b91036287c44581e1101d000e0018491132a075a248c1d7013606cc0f8852c88df101495541e38f022a1a05ec0e309960ffc37b90010bc2405c49d846f058e1e6c1ef8e78800702f426585f31d321f2441a88370dee40042f086190ed6000c0f18587103e13e40eb40038996124400185568ed706d4868400381c613ec001851703ad155e2838a4683c7400430c91fb0dee038c80b846f03c61e6c3b58580817b14b424280bd032a155c2c340bd8a5a12142f98835106e0ffc74c84e10b0e16cc2e185c70a7614f43dc881f256a206c28c9127143e0dc43ca880f017a192c0f1894c948f291c06e802894fb0fa44da4a7b851e0b121a3c7f505160d1a539c407255529be2908ae494db0e8c44d4a6b8ec61d747114a67a24e1e52532c775143d13a62f584e894c730545e683e3187925362c1852d0a7a2532223c5f5088d294e06a8a528dbb1b7437487950e8a35aa52fc33f0c4608f252ec59915a1296e1f4879894b316cc89646c38d86046252bc599154911e630b867708f2131252ac1c713ed294e19983988dc71bd43718118948f291c0144a518baa17445744139a27a04e42624a4f85160c0c15f4a4da0c64b0c29d858a913b0ccc3df889c927b24f430345538ef6154a02ec05d0eae0b12525c61f0a7a144449945e5884a179243bc60710ee0492524c09b03e1291e31f8d5e8eeb14ec3ba4a4194c224ca51fc195225d28f618181f90142479a51dc53b204d28e61d18f34946f1384513c193144d277637689dc946b0ce41b84a338e0a436a0dcc5f3037224cc2e18f23122221b2516c5d10ba62fd2515c3a522a928a63de81950049289e0c4802894371e044ebcf1f0f4e0e7c7d8494d8f2e13123e5c1d302b91db65d6876502ba2a4c4158827129a2ecc2f4843f03a61db458092a312221f2a4a6cbb30bd22dbc78f896f11961f2e30286070f96288a433d04f193a13723b6cbb30eda2eba424c31d21dd20460fc8ff70586201477247cd844a4a123b6cb4924b62c02375c59b0f021fa232cc2330f9905760ae8bac8adf15bc271415d82ba) (q (ReplayFast.packedGroup 6 0x1aca02ac009091a28640d480550eae1d3452082b71dea0b0a02ac48d001206a400184390be6286404d86b10a5a132c429805502a620b4800874324b20adc03991e30ae6161c11d90691e8a171c77682ad0c85054e2f981531f5208ec77a85191036161a02ac009091a17cc04d852d10a6132c35881a9000610e40e98a1900aa20b480087430186496415b84ef0d4e478c2c38dc520d23d14776879b184e190a02ac009091a17cc04d852d10a6132c0d580030352074c50c83f7104e054c6458a630b32181c4898fd517aa1bbc02a85188ddf0adc77a926a89e732d480c84f28d4f30444cb8bc8891b0024001848d105220ac0e4874d0d4e29ac9208c9c8d4f40640e98cb509e718144898fd509e6472c60d884717a513ce60688471789123600184390be6286404d800909e620b429684cb0e8640042f080e301ba214c3b58a27091a291c9208fa923c641a47a2879b184e41fc4ec469f88c22bba279c0090d62000c50c88270a5a310c2798e230cdf3ea42dbc19502a513ce2f9809b10a6406453185990c0e244c7ea8bd514522fcc7d491b3091b038c06e8a47144e4ab223cc1d324c90dfe608884717910156776858680430154423869518310026001831507ee10e4004802100de074c0d492bd1d5249d4798809b24623fdc15f82610662035c1ca81bb0f7e2abc50f882c86631a8c19840bf8f7e0e52010c009000610e418a83f7004214d40e980bf13aa0724290837f032a19ba1bfc5f3257a004429a809b10a629e423a92310662069c91985b70ac102fe0e98535062a0fdc05f8195138e3d042b9882d0f6e1efc50f9274817f074c008853508720c541fb888b09c2409c03b8a27246649d47988c8d036e3fdc0a782ae804300240018439062a0fdc05f81d30a3a146c010819518d60b9693a8f310dee1bbc41640218d120b940768a2109ee008463042e586fe1434344809b0be60b941c180790096460c64791fb13c90e0e95e87731e62346c3118ff725750b962f9827b1a0e13dc172437f80ee13cc1bf927482df14ec3e140bf8012000c18a83f70706074c00892bd14f2121491880bf02de1a9c3b140bf83a617cc53c801108720c541fb847900ee48cc64692751fee000405f880b0bc511e624284e10b0e13dc23c827b18e209ca1c1c009000610e418a83f703a629e4918852d13aa0e0c0ca848d18c209ec68d9275045a1a7a1c1c00307ee0c5421c800903a629e4918852d105607242f185f30022026c1c180bf944e48cc05f8c3098d701e4630921b00951bbe2f9877f18461ca41ec833b0caa19820b7c195035a06ec0b7881110591a7e06b83d4891b1d4434f8cb305890e0e4ea92bd03920cc41c186a30d3e318468d43318be616142b992b51b7906ee2f9877f0f7a39fa010c6770095002604d8009091a008405480a1148e06d40f84009891a008400181bb0dde02cc1fb81a90a6a10e418a80a903560cc42d88008866302a482f87b70f7e0f5455782611dd506ee246802100061bbc4148535016602a405081a90356305419884750aba15840dd8a590d06491a2dbc5b722991bbe282848c808b0124022855c80e301c403a91588a0b02cc296448d8042000c21c831507ee14142468ca90dde275493481a318d61edc3df8cb302320b144d880dd0e8e06b490982e09953271c41687f317a317cc429448d8a0a000c010851d091924ce0d6857305c115de2ea8ad2891b0c5404192311491020e18a80e301ba289c0d682e1010612343444083a2b2161c04185f50d0a491c4f24505804214142bb89d5032a14d4337c5f31266161424787b70cdd15de29a852d032a1382282c02100060c5465485050d4e2f82282c3150a6a2f8481386a10d4a12f477686bb09a2390c3ca81e1105913f618a800f03f61dcc04c867b04e513ce2fa8d9b00bb09ec647804a8043008402e84f3057b065405482bc89e70174010800308720c540ca84f10dde1d743a689d524d209ec4d88c6b045a32b2278c09b099617cc0ca81ad02a620b42f086f70ed649a4523816f03f22b6a0a9c5f30efe1ef4282405d80ba00840018439062a0fdc04d80a9014206a40d58a47036a14f42f984cb1266173424784f109e6054a02ec0210a36008428e802100060c5434485f31d120ac477686811d0a1dca010c00308720c541fb84fd032a008405980a90a5a1d5c775826117a100860ca843907ee15dc664882910561d744ea8763004201742458cb29993065421c831507ee12142708be10b0e16cc2e285c70a76298435287bd113a1e6c196880f105932ce1ec828f072632b63db81188e6f1cdc08c86bb0f6e42a251dc5f30efe1ef451d82ba97c32f8404c4577862a14b4415875d13aa0724381827b045a19bc29d857689fb000c21c831507ee32b405980a1035214b404d8c1510561d743a6833121e209d42f1867f148217cc24784fd07061732656c003062a0fdc6548cab0eba4c443b14cab88720c541fb8c6f03260624646800103f207ec0fa863f07ca1a8c0a790269953000c18a852d0eba1d3413d9037193b17cc28c8a61215208fc2c14c8d813209cc350903a98e31a940fc838298df12142c384e11dda2982635c39507260ce41158a4698c707e442445478bea10e418a83f7013209ec68381fd128e108411780ed0a8d1a2681b86dc857b0284344402180421d4415e809897a3) (ReplayFast.packedGroup 6 0x29fc2f58a8715321804548407780ca000c18a8077057a09cc13d81fd03f604740d1839480bb17d402e40778be60194001831507ee10e403b807f091e3a2433e8bce80ff000c03283f7062a10e403b807f03f207f42f9800918da02840e981a90b0a1e7c4a28a9b1cc229fa050c3f7062a10e403b807f03f208440fe85f30842113c39481a9070901fe2f9831504ea01fc1759001105a0bac18a83f70eea1aa407186f51f8a028203bc5f304f601dc03fc48f0cea3a2203bc27b04e607f408e81f903f617cc63685850b0201fc60f8a4680cb000c18a83f71886019420b8139002201dc1578079064207d40008c21033633e2157c0b304e609ec0fe86a1055e20b453c837080ef310c09c8003062a0fdc0328417013601dc116807905c649d4798832103ea195406b838b0df6287c227882c80ef04e4001831507ee019420b8c4300ee01bc75490bb1e6219543df87bd06e220b203bc003062a0194139827b03fa01da09cc50502710abe2f9877f0e260aea09cc00300ca0abc29683f7082e121424686a50272065402a41398be61dfc15d853b0271123618a8be0855f000c18a806504e609ec0fe82af00ed0dc61b887b70232287c53d4371a50a43a435342af862a09ec350827303fa0fdc2f98485147620b439b828f09a204ec16288930046332203bc11d217501966218003062a0fdc1b892bd00ca01e417192751e620c8481d81f51fee188c19f8439055d01962828c4306e20044001831507ee09cc13d81fd03f214b424286a10a020194416848d00ee15cc21c8c6c891b00042f9927503ea287c40592a680cb0fdc20e8c6d00c901ce03981a918290dc62828370879339f44c282c0870b09d487881fd18da1e542c240658bea16042c18795032601940a78a6686e3000c655852c814306a40d580a106e10dfe0c9857286e3471c523416f82de161a196c4610d550c8668d8f31057d04e63db813884e3105c06b4139832a162a004c2710a3a000c004827100ce005c20c830507ee04e4122c4eb13620a2c2f98231250e20b43bf871a84630a2c486928b0452315c3134139800600241388067002e0c1414583f7027220b43f985e1250e4a2c2f98513185104e639a8008817b08c409c81f507c9019e18284e700ce1a041228017051617cc4a987270996214c41680bd0bc24a1c3b58227148d09c6001800908320c1414583f7048609c40ca80d7017e0c841278a1f07aa060441643218012000c18282710516184c03384e7032a02fc12183f70832035c00b89530e4e20b43f98a1f07162f7452c880e84e3000c004832d049e1d5c0018009065a093c190830504861064145882d0fe60dc440583f7002e0a2c20c86a30be614442e6851309d609c47708013256a1602138c115021e17cc00b8419060a0a2c1fb82bf04e2189c62d8a27067a08a4981432d8006002427387270006002420c828b060a090c190882d06e2139c033868107ee005c35185f30e5a0cb400c913706fe25cc08c88570ee216021bfc5f30fe6202c50f85cd0ee20072196c7f309ce07cc40584ff0b990c86001800906420c1412183f7068e209c41487f5002e3284860810f256a004c07386288643000c4a98008817f08cc05f4271802607ec52f424f860a0a2c1fb865c84870034918823f8d8a224a09cc33b04660f22011c7f3004501562f985870b0629041c286850b8e0c82011c5df212900863fa85c880130dfc001843f0042148402a882d001214d428a9027034e06a411f8271097a388a004c0030042074c02a851b0a4212141bf8439087e00241fb92ef10da245c439802301e2004453c8123010a090c0ca858702721efc24642438006074c977886d122e21cc0788123010a29e47d4824309de388a121c00303a629e497783f702e206a491982430caa0afc10e824e8047148441687f3090a13cc0ca84e11482161c2d985c70a760cb47a2889d004513ce2908fa909e605c40d482430b321fda121c5e50d710156010852106fe000c21f80090b6e3ea402a85350a2a409c0d381a90f72388c25e8fae80ab002401085b71f52000c0e988270a3614841bf8439087e0fdc02a86c10b32090c07887f7010a24f2360cd65168e211c57f42438be63ea463781a70352090c49a8e228d67103427444f38a4231ba1bfc4f301e2008400480030a42146c0e9869f06fe209c37c437f8d3e0dfc52785148d4f287c1624643865a18fc7a28643101d13ce0108521090a002400181d30d3e1a9c65a860512223f447e584f28d4f002400181d30042146c2908485104e0dfc29a851513fa409c0d38eed0d76344c26886a686ff0dfc5568a628d4f4c04481879489e72f0c4238c1d1cc221c48de879f02e228ca1bfc37f10fe298c3538847182613cc60d46a797962f4c279c6d125d109c629a827089df1184246c6ab091719247a64461891619dc2c3437f8ba611845e541c98bea1dfa02ac6c1187a440477540218006002402a847901e2286404d85f30a02008441588270d6214b43a185e10176038c3b5861f005201e4711848c80430154001800908f228641fb8021105a07243ab81d324ea13cc03c8a6a8043000c02a850d0be6002423c8a19013620a43bf844f0d6214b47d4879f0f661ee42108e230dc640640e9837f004216743038913122a3f5442887e10eee214c9138bd4891b1a7c37c42b78c36)))) (q (q (ReplayFast.packedGroup 6 0xb7616082dd101d14161999127051913fe68f8c5889fb107418582ee851b0ccc21184fc832f07e43fa83fb1a9e0a3421183330366449c10282030b82065c6b58a5309bd13f656781e70f7608b400544f78de62014370869d10761982232c29108c913ce263911689e30f641e5835e89df0a2c40644d396a62cf49418b0e89670fa40f58a2507860d321a1c34317c512368d08a98891723bc9298bde88d323bc57b40bd87da10242f491f31132269c4678fcb1faa1f3c61a40a1817a495a01ac03501410ba61f982e8833f408c7e141998bee22540c090c10e6a045c35d8199033e15fc2bd852d09a2134c0148795015a279c88182fe815b11a405686a50989120e1f583e9156d11361458fcb12aa1e7c8de87051fa246e4078887102e20acc2268565143e3a844b9811888f30c3c3908c3a872337fc08c426f844a477c1c8817104de2722236cfcb1fa221c447a817122b5119620f8eb2888f20e442e4439820a040e083802881a30344081405580020152210c5e916110e2e59491a116e90e161c08af687070fac578437190aa4582198c10900290c864558f1e85cb17a48fe881285c71b547df42cd967612cc54d42bf8c6e0232039c5d300e50af60678af08413121415942078d0241ea0b6c79302da082206cc0d9143e0b14161828f0c7e081c08c42b39f963f442f98f2310e225542e189f0855f079c7574275950a033c592403f854600fc271414d8bce0532135c5c3088d098e0d9846c84c3107c3e6425187f64632123c58d126d091620b89d884870ffc4ee423f8ff60aca11dc0030ed908be14588ec80f7107c03d42118236090a0e6c403134506e61f591ec8347102c0e6419b87360b320a9c2cb133d05362e88262829310fc1284139880e43d2076cabd16b1038e1ff86ed101d03561f58798817b10dc78f40b58baa0fb421e40a38ba62d12050c1490205026648e88591cd101fe36889ee80e728748d086d70b523b0a037cc951709019e34a8455095d01961f5894a80bb03647fb40098be6008c8434003801214740014055851602f2023c3d5049e1c9c273400380060024023872709ce1d5c12740098006011c02a81810012251402e40558012000c4a28055008e01760e98a9b0ea629fa02ac003008e005c02a806708320c141fb8735048901560018055008d0086351802080ab005c182828b07ee36c439a90c11942093c27587b30d8a00341a3833f029a053c94082bf04c206b2025c00d047e0f32023c0090006074c023882908e2012c4a2894d1535012e023875d00de06ac0d4800307ee011c18d805500ba10e441585f300963ff419992411499012e0238003001220ac52881d3009629bc03781a907ee0c6c02a805d15022a6c039823b00ca06e42428ef480df011c644805480cb47fc550405d9a0e07e487881ab06b60ccc0394055808e1d740048003008e20ac528804b1536074c53f841500ba12145728d3d0f3e2b34381805480bb10540018009008e20ac5288a6f054e3a3c69e921f02e2120a02acaa31f6d012e0018829008f011c025800307ee10e402e80551f510176032800303a63e34023805d00122514037851501da06a4711406f80ba17cc023882d0fe61862032c04700122514025806e808f000c02e85f5009619bc20e81d307ee3e3404c8009150208ec7118047035201c428a80b480ab06547d4924100aa499c2c3405d800610e4004894500960fdc03292411f520654051807f09c2015406a805c80ff0024025800303a625140328fa9014602840ca84391f1a2b947d4924107ee01fc23c80548147012c3378065800610e40e98f8d0012251402583f700ca20b43f980a101c612140768e230476028c0d480ab0cfe13842c385b30a7614f402e86431dd903b624285f300963d0c02e84e10b02065482a405d890a000c0e9800914c203c402e40e38012012c00181d3128a01940508f8d0d622b9412340a195662aac55a8ab1153a1c342cc84b080cb17cc001843903a63e340258009104e019454080e3090a1fd40018439001225140e983f7014606a405584e10b0e171c29e879f10361ef431f8a6107ca03c419480ed0c0e244445d8139014213a209ccaa114562a7a076ca5d0d66295a071ce23191e1aac316864b0c9e2b3432840658006074c7c6804b00121ac429684cb1502388c23c81a902a5017602e8065082a104456440a1881a104455f40998bea1ac464786ab0c9e122c32484650c960b042b08e07051a423a041c5d3004d01fe7d48c331fda487403e805480ef1c34135406f95662aac0138ab480cb13a402ecaa7153e009c554404b8096146c032404b80ee0194001831507ee01740e9804b00de0b92025c1d3062a0fdc025807905c9012e18a86dd0095017603b805d00de026c001831507ee10e40d481d3257a346c79883cd1fee0cc202ec09b00ee0194001831507ee10e434484fd009601e427b877310c219ec1c18d070bee071c3fc858a809710e404d831500ba09cc13d804b105a07e433b900101da314203bc0650a3601940018077057a0c5465484f080ef01dc032903700fe446c850407f80ee019403f80830cf60bac4f2408380ee019400183150132341c0fe800308720fdc81b85f31d121a0481d8c6d236101fe001843900ee40dc0328315001217d441382f51b36251c2a3822f0d5218b4245808315ca) (ReplayFast.packedGroup 6 0x1744483414d83f20fec1ad8acf02aa1ddc0a6437392f622fc94a43459c22388a150c3f10fd60a8219dc18724a90ce6009800f03490cbe3f98307002a3fbc08387d485e30f4c57642dd8bbe1862146c1052405058e19c816322d50026292800885130ccc97d86ab026a19dc4db4285834e08e2004c1d50011092e2f0833304964b6c0ce822d00f5092e213878f049509ae2ca8a008017108c45788fb05ae0854816901f0015099e3cf8a3e84b716544d4425984b21b7c3788ad10f2a1e2444742598bc24b6c6aa8bc70f1e1cc42c8424b8f12092c317800b129208cc0f3424b903625242e040098a3e002211cc4230bc205ac0b08e7b11221a143da881b045a1504399881d099a250a116c6df0de21702115c2811cd248fc51240d181a23772096c8b7108a09fc096421da4a242b20e6c3d103470f6419b84f4806b0e6c19583e90346281a004cb9b1702002401a8bb5081208e45db40f98456036611680d8806b2e0400480f9039a07445818b1d006a0c1c1988b7124ba1d545d68207919a00fe347846c806b2c740e88b030be2277c165840902360cbc0ec8b35086623344678fd11f96229c45b8871038a25540b8879f007e44bc5af83a7096600d413241cd976a074458185f108122c745a5870d138a470413383b512da22cc16b824b125503e600480f9039a13bc18681d116062dc492e8bad00ba2d7c1f4839b040d01765f9805c840f17cc1ff840905e210c44668a430a7611320e6c1d116060b2c0e6803f88122c0c19781d9166a2dc486588cd119e0dcc45388f3050a00fa0e6c80d07b20d1207cc00903a203e45da81d1160602bc0e68b4a81b30c5c1ff81f906662b3c1ad878902c203620e6c5f108121c344e291c1076a0fa44b68b5f1166467c8c240f996962ed419780f91389066e1ff828b0582400c21387f521d6081430587310e561f442dc8732828f0ccc1ff87bb0b82079c4d7413d8bbe203c2c08131851e1c7a096c3ff05b90176183828b00b9049e211800b1122081c21d40b98956018441e9216816f05840b3802880bb28f402e4093860e0a2c21383ff002a049c08381312006195406b8a1f0c5e08cc3ed4091862e0a32004cb8103a200245818bb5176e101c6dc8926801300245c0401d916a00a2004c091016e2ee45b8826b23162d2c1ff85f300121cbc3dc843b07a600740968b5e803b17cc24790e502360a241208317015e0d0430b8ba5043a47ec3c08f611ed23e0471d84551d8100265da8b7104d6462c5a583a3086a234c42a88a3119a22ec457829713be07445818de9023600245af801d027a1c14315888f0576287c1028147163a1a5c10b825b04b20b5c16c8031078602e40498376828f0c5c2e5413da3162d2c5b885f3087604b60a383d307a20c5c75b401d96be462c5a583a3086a234c42a88a3119a22ec14b89df02361e7c3d9801d163a1a5c10b837d0b7a096c12c80fd0062024a00eca1f027a0e5a004d18b16962dc41d18435119a3f440e88b031bd217cc004849120be05c40e185ab033500261a0918b16e20e8c2f98ba50f0221340f48289062e02bc0e6812d0f3e02bc18b801d1b0a3d5c13e88070c960022144cb711696051e7d48b1d028e49b2096c84d03d20c5c05781cd0f3e10ec1e8875b025a2992135cbb503b22cd40e88637160502de05b8b8083ef08ac19d80d8816f06542f981d116062ed45dc8407138e0724501826b174a1c143978b5f07d20ea43c0843311a6215405b81f71ffe2c720fbc3ff0f7a065418b8d851eae308c1ca88071cf20ce411580d8816f2ed40ec862881232e0404881d1016d024e0b98179107a20e442f888d012607dc3668cce83bb132438486c705121ada05bcb03175a2dc42f783a302fa1ea41bd83b3027102463218091106a2e04223842303a22c0c5da8bad163a101c2f792d9075a1a5c46688d11fa221440e181dd02e202dc5d2858f0c9d02de2f781c303ba108c2fc85df03be02dc4928f96888f0c5c146844716bd0a361468333051e3ada223c3a9027a397a048c8350c86462c2fc809083bf323c2f286aa83bb1fa42b687e282f707740ef88c2812320d421181d117022c0c5da8bad169610142f78091174a14c432884db02e22c740e18fd325b102460e88b030bde10144ef84230296177c5af83e9075210cc09c92c711a623440bd817510aa21440488b1d0d2e02dc21d87051ffd02de1ff879f0d3a270a048c0b704820c5c0578e31005a111c048465183a22c0c2f785310b1e136c58e92d9075a1a5c46888510fd2193e3f387810f3e22445af44db8bae030c0e892b3062e20445af83e907521e042198d872376136c46a464383a22e0458181d9176a2cd431bd18f11a62154314cccf0a462e3a2a9c5310aa510be1d6842e8a17214450640c18be2101c3d383a3219e4644078896b12e20bec45e8859042a03041bc43a18b7a233420283a089b7136c4624065880a0e6c195850b00c9188e452927a85070c34309403f9f9625548de86691fa221c48dc80630f5a05cc1b981dd050600fc06780d08c330ffc40791eb17b917961ff86f30c96203a2e4c3ff0de625ca2dbc28b083e28d22d4d30909da26422c5c77d07563d5a2c2c5d525510e66211843b1a520e622c0c7870f1a19822bfd009011915ee14880288a8f0c3c114907c8a270fac948451199822c92282c3ff0a09)) (q (ReplayFast.packedGroup 6 0xfac2e88798864b463c5924145a31e3112009c013028a074c5a042cf937a2d1a128c1d316a9004e0e98013028a2d520cbcb63164e49cc5b0401383a2074c009417f8d8a3a42009c013028a13cc2bf817f02d6065c17a844302ba164c41b82b5064a094215ac16b07f60ad4631419787f6065a128cb6709b62c4a0bfc44302ba179c21487f503662df48d28911122a23ec4288837059e03c4373817f0a0a27320bfc8fb0b2610a417a8b670f5205fc31d8b1302e207e412884b309f21ddc05491d71fad0b3e1fd842909be05c40c281a70c761e7c6b5862b09660d7c1028337057505fe3d482ce8027074c27981450afe004c0bf814b106d05fe221815d106e47ac36285931706437439e89170e0a21546b587410c42368434a86fd1ece2de2009c4f3028a15fc2218995197605742f3842903662a2c5c18b2b13722df42c083fd234a244c47c817f16ce301c38c80f11aee47e435e80cf00262dea0bfc5e7234a2454428891111f622bc140840b0f5246740b8817f02ee137c078835323f20b3c16a802d018a20fc1b4826a8b0326542f38b8316562df45c2858d0ec115f62be8b828aff00dc279444383a600dc2218081106d110e00181d3006e0c8c22182f5088a2fcc0788b2b16fa2d9c14085990c0e244430f88af256e25fc589457d970a2cac5be8b7f011a408c123456d840238a22a0c3f3057e3f0c5d3450996520afc5b944f383a213ca167c8bb115e0e944c582cf12fd0aae2c982aa89e705140e984f2856b1e448f582b523c913ce5458b870bd20ab45bd85d30a12000c2798b7e8a13174c2f48b2b050247245c2850916ce47fc2c9859916fe02045be4517970614745bd450988260ccc60385090c2203c43cf8215102e3f6c16a401389961fcc0d985e10bf6173429783fd07121ddc3c481510a9e1504887845300263e6c80b44f38b2647f492944ef952e2a64541857f003d132654b8a99011a2a0a0a2c1d102890b962c987a505c9106e2f4870d0daa4042142c3fd05090ede2c9859d15863d9c5c64099813243720cbc19722290c861d1832085e30df446a41f186d20b5a0a2c14503e22cf2142c791180a20d20f8c145150a05140f882850476164c0d982f108523cd41d683a3161a141459f42f188560ab4051901b12223f2c1ac8b50855b147441a4285855a0a1459242c78102280c62682c718890a16215803707fa2d342728b450bc20bc40ae9099075a0e8c5868b3f0666052c6038509050a0d6c45a8f9b045a24ea178c08114062d1c59f82c78b3228e2156c42b164a2d441f584090866233446a8fcb11964594967815d047302045a341f1828a073c01b842b106d073e5a7821b16a105160a28239150d05160a282390bf610140f8800307fe08ec2f38593039e2d642e9901b1a3242644888917076a0eb41d18fcb115e21cc5878b5306b206346038b6501e20b6c16a81210e0a08540618d6b12020bc43dd869d1d4204640fe82c6839f17ec3f981b30a3a02241e9841b0186037433381cf23f107c62158b271cd22354465874b16b607c486e815c83e31fcc0d9893903e211145ac882f16c90a662ea8b62828b08e414c823b0bce10142c9814516c50a6611c842b106e10ac3ce874f11aa232c303859d0a422d5a11cc23905320edc15643d38fe627aa1dbc42b000605742f38945076e180c48e885925b210ac001815d0bce251430189111f960d6448e8859036610d454d8a81074610a42828a88876f10ac18c42ad88560ab4191840509920edc2f3815d17e6063c1e98429140613e417a92b715122a0426dc2171e4d13360d9857d0a2d0f4e20283d2899310ac2c9859902ba020454842ad880a00dc21582ad07a70edc2f48a9a876f251468c83eb15050ab615683198b260572156c08114dd0aae3d28d3c847308e414c823b0bce000c3f9840503660c6415582ad25de0f4c21485932036346448e83b9076e216484c92d9074613342828b6d0a6213cc26444cd939a2c42264c4290bf607e40a683351042201c259d0d9125e0d821e9d2ef0476101480d8911123a3f2c42c909922ca4b641d18bab16462ddc199814c855b08ec0a5879121320eb41d191e503f22c42155c5fb07fa1fcc0d985e10dee4004265808923d61e2420d85cd104215041f282ab02c20ab4424431984761fcc20286ed157a209428e92ef0632406c488891d1f9621648b28beb08690c6618c89cc84730a6411c840507a612cc01b84c90b32181c488891d115e2164734874f086a0ed41d18b29066644d2264cb97166213945d344b3a5de1014236859909662cec69e91ff0f3e1424594446da5de2eac6168b3087a710ac0a5808102ba164c3039099123a0e8c42c8e69165108e614c851d07a617841fe846d089a181c79a891d074621647348b29031a280c60382390a1244541168de5127512ce8768e6888db10ac41a43d3885606cc3c8816b07a5113628d8ae887a7276c41a4299853208ec1e98405123d0f4e1e9842b08990f4e202911322c90a6620283d30532247c3b24299880a0f4c14c87770baa10ac10d846d13f6111c5d5446d831e05ac29a85150ac242f473e91e487a7101477e843311aa232c1e990dd0ec90f4e2fd842b031e0f4c226cbbf088f00dc41b43d3880a3bf421988d5119623347e585e9186a1e7c82f8c8b0c090df6465824686f72cec4778b2886ef) (q (ReplayFast.packedGroup 6 0xc96102807f0aa2173419284ab1916000c42384ef15350c9603f8551040a173404083250ba225145d5925b174d0c961928585108e2b52192c5e5064a140c54b45e5908e2a6c2cc80768b9b000c10287f5104e2f4464585b90b9a211c54845cd8bd6211c2e5ca0f150516e64238a988b232eac5078b3a8b1f10442f581c5243e3f342e8896f175647045d345858a3616145738aeb15b21c3438845858bd604042c0cfd10075154603f8205002615422bfc93f0119067e5848af115fe17a41f9819f118115460ea8afd0a3a154457e84ab05461414013859917f1154657e8b090fea154428d8bd115d115464138003160e2bc4289c2bf160902d605a8b048a0b01dc582407f80fe004c28245118a462b4a282c52503ad13ce29191c289d316745bc44b3880a0e0a22cc5d5160d0e0e1c18d188547174457f42398baa2ec20a2c027161102d6578808d160d02462cc8b7c80ff01fc5d782050a2608e403f8b7f082217ac04880b515be10cc46a88cb134a147c5cc40b58cb62ec2048c2050a2608e403f8b7f0bd6024456183b702962e644ce8b6e81232dfc2f58091174602d428f8a22816b180c48e814b10b218e45b740918bd61744473879900ee24741f58bb310b22ccc96c843516360e8c0488b6e80ff081411c8513028a0a8c03f8459016912ae04d8bd088b316742918b90816b10442f58bbb0baa02d405e83a3177a280c5b9407f88b2104428f859d0a462b4c03f8b8888b317ac32d851f1aca180c03b891d177e21644c78bf508690a8e5c182a3072f1674167c52316f10a8e2f58b850baa180c48b88550a462de428f8b7b0da2333a0a2c239040a144c0a282a3059e0c962cc8081174d0b3e2f5851f01024bbc301891d0a4621647348b3725b22c7c18b81f9015e460c259827c858f17445d342a3840a147c15180810a462ba2151c08125de10442f591f50f320a9c301807701e20fac0b88917123a23c442a8859086a148c04083ad07460b1c50182a316d90b1e59d8b2316ee036618b81f9015e460c56d80d88547280c5b48b6b16521a541514145970608e4289851f040a02044ca84110bd62dec5be89a50b3213a401382a7122e03c45c3817111e221542918b790d2a333c22a86d509560514595423980262c0400982050a2608e457c8b05080a147c57e807f160d08e600982050a2608e4582808117fe020428f8a2d00ee2c24142ca0314722bda11cc01315f100be22c802f0aa108160188b3c839f02bc8c2414d82ce06b2093c40711bd00e62ea8760806300e40ea8013006200e457985d5039e08ec80d89111f9640fc102812710522d42093c3f502d608ec2ea901b12223f4468f891510a2244c7ea859300062d340a68b3f22ee44543bb81f91d222c343628697024d081611d80030baa406c48988f90b2617ac1fa87fb168e0b3c1cb855307620ccc0aa82a72586266a0e7c013006200e40e78b2515e6081457985eb0baa1fec5428a1d168a08e480d86030eca303c8a3423987ea175448889131fa23f2c7ea8e330eee45dc59f917b10522fa2102cb250bd60fcc16741cf802600c457985eb164a49cc5a6409d8d2e1ea41d287e68073004c018803915e617ac5a0840707da269c4de8fd10c1205c404e8b470a26451c0b580b0813b00c41f685eb080e269c7e8860902e217543fd8603016a244c1d183ad1faa4b8c2c287770d8a073c1678b3f161a05ac8f28333084646044b2820107260f2c28885c10db62d1201ccb4d002600c40eb8af30bd6175401c85930b3a166410283fb1682101c1f6912303860714064817101e208e40b5902b050a445405881ad0406320404e8a46850b2d145a4853502d6303c85e8c690eee29b211cc523190508162f585d51682101c1f6915f0192313c6248c4d181e312a01cc5d50c8a2d02018c01300622bcc01c8b4e824f0ccc2fc81270f3e1f843bb835d026208142e04039807207542c984f301021db201cc827007205365a4847716a100e64138081058e17ac30189111fa22d4420a91ff1a7a21c43cf8171004a2cfa018c031169e05342cc8238806300c4009803915e62d3c192882501460a141634325864a101c4128b4905562d421cbc50516910c9663b83251222406c12385d318ea0bc463943259f9640fc4128c7e85e3209414240398062004c5798b4f01022d0429282c7000600e2163c5d1168d00e62f582c70c0500c60188039029b164c5a44039802600c45798b4f0a2617ac5a08039014600f41788b4902fa028c301891d10b24b6459f8b0d0666052c0a68b4680730bc45a486f701c20e5c5048b47161a00e412342f1969215fc5a4814b064a0bc45a3457f864a23347e88d1f167d144e00981d68a0b2d1c4af8b3e8063004c5798b4f006220d2163c91d10b20c92018c08109e6020450182c7006217ac6428603123a21645a092d9064a2c340578317230a341c29184b38c5a4622151c4550956051623d8695199e1cfc36287050262344c86d87b90e6500c62f58c850c06247442c8003028a103490f82a700c605cc0188c7b2196314a018c91d10b218e448b885510e6244c47988a7145e31d45608c4718e6033c07986d51bba0a8c0929161006220fa163c2c7010212ca279c599168d136e2e88512896716742cc851b19050b1e28f80030c0e247442c8b41231e0b1a0a2c14518cd110e1f689bc86d3) (ReplayFast.packedGroup 6 0x113c911887a800310641fa85eb1916180c4898fd512220af47198777057e0ccc24c835d000205b215fc77b16d90af659483331ca2465c59d87f502d90a265958e330ef62df211ac095160e01ac107809515f20fd411a823d8666473211acaf1057e0ba44148b04841f10ac0d241f58a2a2e220cec7772089064e15e8e4117b505be77e813882cf111c5f841619a3e221447f85748223179c0af8111132a180c4888fd11a3e2d9a088c111086a23541be8b6c82bf0a8c8718602829310340be884b0b460a9a088c15f1a3d01f60be813880d7025403e81d705fe1fcc810816d034e0c041738111087e01ac0a48e230d621184355861b0f1e19243e18a5925b505262b2820f046a161c0b78c03248e16c419b819c80d7025403e81d7087e106417f87f3204205b40d3816702c20c0417381110f8a1db4356857b0b2630cc03584890d6101f604a902105fe0b9c18081d703ea06b40b8843f00fa02040c982890292388c358915d12b2146c17d92ef01e2260c5ff414983ae159411e867b029229a42628ae8851302540eb82e7060210fc619915d026a1fda0fac4190fe60ccc5389181222a0a247168789087e388c0fa865886030bfc04a827a85cf0bfc3f9809520420444173816b02da042c2cc8b1885cf0bfc0888c89035a02541738301010205c40858327067221b4253891118563f4443843398d3e2512193c59917990c0604a9021220601f2173d0210296460488a8a6903ae0a24173830103ce41946ff430184661a0c4db427b9056075a107c56504f608f203ec339041e0f4419a807c85ff3224088882c85cf13642628b14834b02540eb416d866629c406980b682230254088814d904e075a088c111012a40842138447029a05840b381a70e6a43043568f8d1f3215ec17d83d9046a15945208da10f8e3aaa0a6c447022202548108427035a1cd48608f8d071a0bfc17c83d907be38b410782e7067101f619c81a5041e4b5403e8ebe822302541998a7120421fd406980b71c5a44548608f8d03ea1c02085ccb51632239c4888fcb16223c7c59140d3836e119204ac1d1071602540e98117228502561c5809503a60ff4276814d0216137c0c2818b034e034c0888d6b0e621cac0f385e506c20cdc308411189be069c1fe8da10c4204440b68db50aa2079a0b6c18b030a10940d986670c8e0a44435411187fa17f42128c8f12461792069c4df104a0ff4212832701a61e3c3c4862f0b9902560e9838b012a13b40a6810b09be069c088883708f205b43e384f082db0c3c25c41118716042c26f81a703a6053404a84ed0c423684212838d02220f641e5831d09e2083c961876902da18bc341840e822331041808725064d042e0858111016e4bca276c333031a29c426f92f3021602da04ac5fd0129068658883a3162505360c7814d03410e2e1c581d3112a06a46448832881f29846898cc483432fcc0d0438b8fe60ff41c58333031a29c46a78f89052208cc05b85e487170e2c207830f07fa03d4331854707b21792207c1d3228a0c648a281d302ba181c207891d10b224447e584ed11de4b645b344eda5b22e1a267c51d071511ae2e882470a62435a207c91d10b22c445898b0b1646103c865438b83a620d20d1c38b16d503863fa842721d60fec18380e103460f341a341a387f60a2c18380e101b612341628655034600a2126c7250bba17d438b87b30f7209346aa87950f2611ac81942f190560bc2154c17105510dc657b807b15dd0abe1b8891681b70a4408284cf01b62f020d1c107034509f65d88d1f16e909ee3428586814f09ec13e822703ea029c13d8029112e216c1148a7507c214fc157444f8e621ee422742e787ea109c3fa85f114ea0f943ca82e7089d136698485a909da16fc26c40a7814e2632308c2010c5d14262848b7481a744dc2bd83d901a515ee2bd913685ef0fd423c8611049a15b417b82fd0e3a18cc3c982011d7115b61ec856d07c118461fa87471f320bec1ec82930cf64bec08c45fb8f261e2c318416d81a605b44dd42ffa1820e3417f45f187b20cdc31782f88bcb10940d98a7503ce0d7a2e6cfe71ad5172e7ea8e651c662ca48ff8b3a8aa308a47eb416f82de160a246c30705160fec50b441b8baa1a5c2c985e70f520e943f3911f129d0c963fa85f9216d01fe19282cd00fe20ac24643258026081403f82cd16020c94511841a864b0c94246c1d50ec90c961928bae8837211c0ea8a92864b0edc4138bb3214e007a174c2e916110b3603f832508360754166444b9652112c59842cd802608142a8882b0006174c4238a830006174c2f98847105210442f582cd091a3f447e581c312aa05c43cf905f0b0912364ab848c804b10445488599054e3d6c8ff81710f3e0094544455183aa1542174caf1160e2bfc1748af68aa320ac00185508837081420d807f064a172c0ea85d3108e2a5c0418a9a8b97081419285d30836211c2f5807f104e075400185cb122626922e5cfd50991106e03f8325040a004c0ea80030836209c2a8ca7f15e24724583441b95e22c24582841308350c9603f81d5064912ae5cb8ba108962daa192c325040a154403f851d105612aa2c2ca990b962a42192c07f03aa0c92277cb2f173e283c5cb43258aa201fc102832509de16146b2808125dd16164238ae1004e2b8a277c205104e12ae6b28847151d))))) (q (q (q (ReplayFast.packedGroup 6 0x136c5d590cb119a3f2c1ac8f1f12aa2e8c1338b6c816f01ec0a68bab16fa075420c85eb003a000418580b7122226940b2c607089a2e5a0a6c5d100f617ac00e81ff03aa1064000830b029a2ef48d280b7122105360a680010ba2007404a886d122202dc2cc8164816f3f2c7e8927f11ea0a441498229044e079c05b84f082cb0254436891710aa244447d8fcb1fa2000400e8165176606945bb840d243e03c411e84ab01d6033c731423d8be6146c5ca86950e821cfc36287051bfe3a2417d8687178d07fe5c38091082a34f48ff82a70f3e2d9c0b8912e829b174454d80011342166493740d1883e069203dc5eb003a01ec20384db2196235446589a5172e096412583b7174605245b6407b803a209c5be801d012a01ec08d814c80f700742cc85d10bd6180c488891711f6215403d81d5170603445bf895f16ce092c0228b7b186e2c4a068c1d5137217ac2e88603122623cc1658a0304b22d9c5bd840d243e0a9c0b982cf0daa034203dc8271515007604a807b15e208f40ff807b003a2a0c59d81d504362caa11ec1ff0bd601ec11e882916622cac77e89bc851313fc62f423d83fe17ac03d801d15062cdc0ea8b2b1dfa032428f8b2e83ff2ce403dc01d012a01ec0ff8b0714fe075457c823d23e62c2211ec1d5088d083e2f48409070507fe03d801d191617ac30189131faa07fc10783f3234208f40ea879904bb14a45bd423d8bd600742c2420f9532075406a8b8483ff01ec64585eb0c06247442c89131faa00740ff84c903aa463c5c241ff80f6322c2f5860312263f5400e83f3011a13240ea8799170501ee04a807b17fd057e2908b7880f717ac00e8ae90b0a14ac5fe83f315d201ec064851b09dd01ee4de8ba6806f07fc014401d806e046c00e403795d2148441680370236164c3b28ae9064e20dc03d830b137d01ee86087950a361bfc6ff406b974e49cc5d4401d800201ac03d815f003a17ac6458603122223ec7e58fd1122610640b28765034a39942e582bf0ef645ec5d541a5844a3ff20b2cd1f207e2ddc0228baa803b17ac645860312263f544888fd1061610641fa882909fa1504284827d081a2fcc00e415f991601ec2f5860312263f544888fd1000201ac185841907ea2ce4598877b0ffa3f0c36283b1054e487c0b880f11bfe482c59485cb1a3e430439a87650f2a27a47cc920304020f6405b835a803b487c078873513d23e6490183d9003901ee035809515e22c1c57f851307e626f4414842080d7322c03585eb0c06244c48e8fd510b201ec8c78289170901ee2f58b2b1dfa2ce44de8b3080d7025403585e900e3111c584406b95fe2c1c2218af8808b0ccc03d82a9126100060358001008a05ac8f5879111ba0d82022c04500d601c4572859305fe2a4a038c04500d6000403889450fe60ff415e8a8923fe45b2022c06b008a0d74561410b8b322cc2022c15f00e200041fe882b0c0e245c42a88a310e624447e5804517e601ac3f982bd010a02540b28f1f05ce209c5de810b172a1a5c8b083a504ba47da0b2cb7316221a5c8b0893d0e7e1b1436a80f10e0a37fc5b585f31d12123c5e3415f80e200041fe806b0fe60af45988b290ba247fc088c827167501c60228bf300d600043f983fd057a01c479a899516ce47fc5c3882504b20b9c296409d904e2c22022c06b00021fcc1fe82bd012a011404e86070eda24447e88fcb1a3e40fc4138b76813b0574088807183420eb41d28b66808b000404a82a3008a20ac11e8b01203624545778b0515ee214404e404582ba179c0af8aef075a2be2000c045000201ac0b2876517e601c42ce82e715b901c6193816b008a41143bb809500e229fc2f5894506a505962c9800080e30c9c0228001041e01ac55c83f50b3a05941738aba808b0c9c0b5800100d6011403885eb034a0fd40b290450eee0df41738ad286fb17541a9d03d1c6501c6193800100d602540eb83f502ca16741738afa808b0c9c0b5800100d602141be81a507ea106411e8165208a465c1ec83db0bf6164c3b28535149217cc07580711ebe00a402285b514ee03c41c585eb06a50e2e2ea8b3886fb0c9c000820f00d602545eb83f50b3a05941738bd8864f01ac000832706bb2fcc1738ae8864f164c3b242ff97e60b9e3cb8f5f0a3603aa11ec3f5047a01aa11ac5eb0b090006000816b041e01ac04a823507ea465c1ee833305ce0bfc5908b75074a0c9c2d18d6510962f443b2432796ea10342f586031cca487c48880f11176430439a879f12f90bfe2f5816b0baa180c4898fd505fe0c060ce8e3285ff17540b583f5232e0ccc1ec84191652103490f80f1087e4892173c095160e025422c806b000205ac107823507ea465c19982e705d3144c57b91ff10522c22173c09515e108d60b5808514aa2be42f58b850c06244c48b8fd511e22cac1f98a1d1c66200c5bd8b130eee1b146928e2f16f2466c34d88c6800308d42f5820f00d6322c30189111fa23f2c0008b8505ce10641748333140639445df42e9964217ac6458603122a21447328b7510520e945dd869723564302173c765207e2efc3fa827d07ea0af6199816d232d000611a85eb1916180c4898fd512223f44107806b051210640008d1f0eca0af41f9854110520c448b48590857b00041fa91cd07b20d9c645840d243e03c420c85eb0c0624447e5917b1676) (ReplayFast.packedGroup 6 0x226c66987770dae15845d08a6925da12e206ac3eb0bd62dd45fa80a102de2efc96381710e4a17d407885830aca187205fc01d006e029c05b80bf018103465ba8149176102fe1f584070bd602fc0b8860902723f444d38bf4814f00dc058801d02d61e4404080a72089030600e803703aa02c418980b701820e2c59c80bd088e2cea060d1eb029620943a28b2901822cea052c0d1014902fe057920e816f02c400e803703aa02dc05f814b014a29545958b8516fe406c4898fd52342097205fc0b7006e02c4189801d03aa17ac0b58b2b01a6020452a8b850c0a2444489803f1faa2e1c8d0824d16f502de00e803703aa17ac0b580af020a2cac5b380d3081a02040d68a55170a05c40e182a7110613a47ea846323422dea053c105015e0c4c3f983fd23d620944a087450ea21b943e283d1051a029a058c01d006e05ac05b80bf0232101c06d814b1dfa041c86588cd1fa218240b8912f01621e7c06a85d5047240644708bbb075a096a06ac01d01b600dc0b58119016e101c05f814b020e432c4668fd10c1205c405888cf1faa03541808ad2820f0e2c5998b0b25b2169480d40db8232101c05f80db020e432c46688cf1fa23f5413e81e70baa457c68f8bae820f046405f810681b702fc05b801d006e07540b587f30bbe0ff43c891eb01b620d2083cb2902c22cca06dc4270ac2157c53486530b76171c29b92ed06c618bc21d862112121bf43f880db1232041c44b4119803a00dc0ea81190296111c4164119817e00dc0ea80d396ce05245bf40bf816e007401b85eb02d602040698407017e04642ea915f025611442ce8b9112b6118c5ce412b923a216483783ad163d046620385352196234446a8851119604642e78d652032157c5dd83ad08c61a5c3bb85770fd104662f585110c0502fe1c5865f167102965f9816b0666107c5388195147e02fc82281ad0f6e1e4c09b80a5028204ac1f0811900520bf435f8bc081a7007401b81d50102295429a816b16562e141f980d312c2232c5c181d514aa17ac30180c909d2146c5bd40d39c6646840468777217a32e205bc01d006e07540b580af01a6040c08280b7080e059c0d6817125ee18220b3c40702ce40c43044105861a0ccc112904714e24adc014810505220a0a05bca550bd605b43028911122602dc7e88fd5034602346518d1f1979068e65f817d194905b662c814918bd040e18681d502d61e448f5894106ca4794278883507a20cdc19a82010c5e13d4146810281a700dc057801d02d6020406881ad02e2034c20386091fa24abc0b3d1231671034e01b81d5003a020405b85eb14aa181205bc5eb12223f4430481c3081a2d9a01bc095247a02540eb807b01a61d9401b8001105202dc2ea8bbf134249745ba40d3812a075c00080d1003a14d401b830f00f605ac20c8829016e173c2ea8d650abe2efc5ba87a70f16433c07882f6816f05b40698001006e0c3c03d85eb1222244c7e88fd502ce1d9468f81a316ce000401b830f00f600740b58829016e06940008037061e01ec00e816b07ea20a405b8bbf1c661ddc8bb8b7682cf24440698001006e0c3c03d801d02d602540eb8829016e059c0d2c5d5177d059e00e853512263f544888001006e0c3c03d816b105202dc5df91a11c661ddc85e8ba0816f10641fa8fcb1fa249fc47a8229016d034e03d838b0bd618140008037061e01ec2f589111fa23f2c069876502ce068e199841f044a411c538838f256e00a40b88291234607020b3cd1f051220a481f8c5c81a700dc000801d01a2034c4148b2a81a72444069897518b9034e4888fcb1e3e2cea01bc167000201ec00e816b06ea20b441b83f5029a1d940d1911501a60ccc8238a71006d068e0b685d516ea05262c9814882db17ac302414d829a069437f4167812a48f44888fd1000201ec2f5809502ce20b427e81d682cf059c4888fd11226000403d801d012a05b43fa81ff1a3e1d940eb8bd1034507fe7ea81e796ea02345b941a392263f544888fd100f6007437f814d0eca347c0d1416d80f620b20b3c9111fa2000403d85eb02ce20b427e844682cf05b403d8001003a20b422389111fa206940b38764834b0c2c3fa816b0a6a17d40a690430d8a003422f416d92223f44000807b0bd62cac0b684fd105905b603d8b2b0dfe24447e88001003a20b40a6876d02cf347c594414d82d60fd422780b7029a47941af930104020cdc31786c2829b1e4c3c58390816f15b43c584f080f700743c8816b00020d944a091e509e20f4419b8335040218c43138692808b2f5c5f78bed02ce49ca00ec09500f62bc400e807b021500762f5807b1662239c48e8859122223ec00e80b71676209c59592d9161605345998149008a2ca20a6ca030c722ca205bc07b1662174420a8d3d0556112c3cf8a3f166501ee04a807b05462bfc05b8af917fe02541078b09050a2c0480d85e7122224741c188fb10b2100c96c8af7008a2bba05bc07b012a0a8c00e8bff083207541fe87f3012a209c0008b0904820c2c8ff8af706e205b48c080d3034a0efc4a8407b80f605341f585eb003a0ff43f981e7104a16645d587d7014218245b6817102da268405b41e780f6053420383eb003a079c4128bab01422db4199841f1342394458c88cd085d079e03d8369029b00744158995104a07fa05bc2bd035901ee03d80b7080e)) (q (ReplayFast.packedGroup 6 0x27e04e80130752166479a409da28a01ea040c3a9181101ee040807b03a62caa04cc25f167101ee0e9809900260fbc040807b0ba201940e8815d13722d042c682470502244c48b8915114e23e47ea887310aa21445658b850f0212ec01b846b02ae05645b38453031a137c078882517060c8c152868d024604845bd8005018603142f084cb107a13ec474850720ca325c7b44099810207440e9800104a20574123891510a200dc8248b66806f1e0401b408183a210ac0ae8247123a21640408099002502060e8842b02ba091c48e8859010202661d4843481030744215815d048e247442c8001164e432c201904916a501ee0e8807b03a62a2a03dc1d11526091c48e8859013207445498247123a21642c68001150e087c1c08a81151208940c6839503c61e7c1d4836e80cb01940008b5b16622eac1f785e90102074c5be846d228a2d1c4e2807a81030194040809583a62df2040c06517462eac2f48b3100022d6c236840900e2432c5b688cd1f9641245a38cc300f714745d3406580f6019404081d3031a301c5a08b87165603c414080910bd2104c2e886031eb624443cf88af04ad0206032807b0ba2074c5a08b8716ce009c5c180810b2e057a040c5d123fd019603d801307d202040328c0701e210cc46688cf115e02542d585ad0bd22cec0dc8b5081332a0c7348a8480cb01ec00980950b5616b42f48b3b16ee01945a8409580f6004c04083e906ed0206202840916a101ee0e881d300f645140ae407b83a600041238911123a3f2c42c904906f6020403d808d970e23bc5b3408196ca23bc5a9407b8702331c5bb407191de10dc1c04037873e4a52012caf723fe2c2200ec0712349001e36a82af0bfd000601b83410002004c00e800708b201fc018901b123a21647348af90682000403f8031002600740038459203624447e5925312263f5458488290169007600e85d3004a47ac36280070682000403f801315fa3d9c1788afb160a1a5486e8071a20a1d0200ec341000201fc2c980370682001c000807f0bce004c0188603123a216400e8070806f0d04003800100262bc200ec3410002004c0038025029601fc2f3860312223f2c245809c800f0d04000807f0b26001c00e803706820004018807f14aa02641c540078682000403f85e70c06247442c89131faa00c400e8037000e39a45c2806f011a145a003cb39000e2caa00ec341000201fc2c98341000201fc018801d03aa01ea00ec1d50682000403f85e70c06244c7ea80310a060fd40128037003a45dc3bb8a831c662a6201bc341000201fc01b8593010100de1a08025006e47ac362814b0f220ff40008031082206c40b5807f0ace169c0698095050239a41f5822b119a230c0f4914a812b052459440818682009401b814b000200c4208807f0bce180c153891d02fa21640408e6916cd0206012814b165100de0ea8341004a209c415814b000200c403f8593006e01ee4a28581219900de20885670a060a9c56b817d00ee2dda012c3410002004c03f85e7004a00dc57f8af1141e2c1a01bc0250682000403f856719162b0c01b8341000200c4012807f0bce180c489891d1faa21642f3856700f639a4037857d0a3a13ba03dcb3916621624595403783aa0d040128c8b000201fc2c98341000200c4012807f0bce140c2c240258682000403f85e70ace004c018802517ee00dc15184b315f101c67348af8806f0d04000807f002600940188aff048e24447e59253013900961a0800100fe00c401280370ba2265404c8b30806f0d04000807f0ace00dc5618025006210442f382a7243e180c0b8817d01e22444489891d115e23ec479885900e20a047348b6716fa0aac2988b87104a108c81685f91706224410a879f05ae15c4382847b1d1214645bd8523098e1b541a58b7880e30d04000807f0ace2b0c2f38603122223ec45780310822487c07882a702fa05c401281b116522cc4595853105562cec211902d0bf2224410a87990f3e0ed41dc857105ae445c23d8705104500de0128341000201fc2b38319004a0d04000807f0bce00c401b80710ba2265404f8a9080e300dc2e88b30806f0d04000803100fe00942f386030a06247442c8a831cd22a2a012c1d50682000403f8567158600c401289451056209c07d858e804b0d04000803100fe159c5618503004a45b200ec411054e140c0be8a88800300dc00e8095000210ac03d8af107d6020422c8b07017a01c2040c14b01022bdc5808403074602842c987a91612183c4128103160a1a5c577407b812a48f4000c037012a00040ea8af8800300dc04a800115e201ec3b285e7014a2be401b801d02d602544148459160e2c242c987a505d2143c25f40a595e201ce583927316090006000851d012a007401b8af1010201165838a7f15fa064c0394001803a02040008037012a01140a6882c806f007401b816b016202dc20380a7020a029405f85d5033a4b5a05fc10502960c4c5d88b210b260eb47a740a7806e029c06a80d1017e02dc06083eb080e02c418985eb134e196c7e8859d0b2607145b78b8d01e2149c06d40d5806e007405880b70182029c05f853501aa17540b580bd0cb61674083824d08c62e52083c5eb016e101c06083eb006e007405880a7017e14d406a89a71fa20714078831301b6256c5b540db8baa02f400e816b0746) (q (ReplayFast.packedGroup 6 0xfe4003916116b21b141c48827087e1ddc5b292a3246a2d4a045c14101ee010c00e88270bd646944888fcb01162a6c81f8a9281ef05040118a7e811724441048a9a803b2ba4011801d011646dc57d85eb137a2e4a045c08b003a174402180f7020617ac28185ff122204ac3008b4f062220a409fc163027d04ae0008a0f16c5040e0218023160e20a40cf40f78ba2010c011800101ee17ac28181970c0217fc5a78bbb122e24543c0869510aa214439f87e10dd61c143cf83ab073e2c8444f8b7481ef144c583408b803a01060a08023046a29fa00ec14100860074415800100462d5c54680430ba22bec5c887810bd617fc48988f9029a010403bc827172901062f585ff122622dc4888fcb1fa205a420c89c107de46e44aa91bd23fe03cc07b86690f421c1c5b485db1ca2476c194810316290076021882b008605b441385d10282010c011800100ee06c42f585030bfe244448989171fa223e40be83ef0256159c0c287ed082a46e4438845d01e603dc00e8b4d029a47fc0c18b7310fa476c41e8b1f03da056404584570196010200ec5d10bd617fc4888fcb237a25543348fd1237203dc3f683ef122606c420a845d10e2159c38385d10bfe244c47c814d23fe1e8434a8183003a21f43678a0a830b17442ff891510a2245c42a8bbd16a21e0434a87e90e7e1f841d5839f0e0a1e7c591889f16ed04ae2e885eb0bfe24447e5812b207e1db2095c5d10bd617fc48a8851122e21542818bb3177a2d4409587810d2a2ddc3f4873f0fc20eac382879f113e2c8a0bec5eb0bfe245c47889111f96140c5b28b61040a47fc81f8b5316ba476c1598b0f02df11ec0af407782de2bd42e88b09160a17a403b80250d2a17fc5798195122224547e58851053a1bac1d58aee82df17444b185ff16022c245828af5122a1e943c0850a82db010c0a080230002209c2e8847114fe180c48a8851150e2a6c54b91ff00ee1a545448a850dd6476c1d58a8082d3211c5a14167a03a213c583416596c62a1c4d58af502322d920b1d2a3177d058680e84691601057e04786990959055e0c48195067d05060ea8042827f2efc5d48a1b16e900e658f803916410496303891710aa244c47980cf0daa30dc27191f910ee1a44667814080b7181c48b8855122623cc45380cf0daa30dc27191f910ee07bc667805a8247033c36a8c370246049409081ef00b7016c09f414d8f0214cc0ab8cd0828303dc09f41378f3e475a095c781073e0dca093c7812549048e2b789a4823317ac93988470d9503462f480d0820f08dc944410587562782081c3ab069d03d61d5909081b70fa46a940d584be091a068c4090879031634c857e8183061c0b140b790b20e1205acb7515962db2021c02303ae149402140a7816a0812021c0431706010c053851f0bd62cac5bd86d5134a245c42a8ccf059d02c628f8b7a814f010c05340ab92ea2332021c0b10086147c2f58001016e2cbc59380ab134902de2f5918f11aa232c4d284f28163010c01180658b3a0192021c51f000202dc02185d301622d62021c043016d02fe2e98afc816f0004011809115e902d646b8b488163181c055c3e9024d010e2f58603123a216452d8042814f008c57c40a59fa23f2c47e887080fb0e6c03e409f8a462d5a04ec3e9252101be28d8b2c80cb148c57d4043880e00048658b268047074c000806503a2008c04e809f104a045c0e380130086141c4fb806f0f95027e3918429102a20942fe8c07088a137c6d081a71f2a4c04518409d83a201940118043013a20dc2fe87f50366177c2808a1102260434170852d01564bca04ec04303a203ac0328023013e0c8c603844522861f2c2f3809d0b2646ca04ec945013a2a2a04fc19921821cd408b80f520922254075818b030a3d7c0148621106e14b42ef84670ac215740f0848714c101be2f38d650c0a244c7ea80a5010201ba021c1d300ca06cc524929b0046019400081b30bba0c9429c84cb04c610a40538d6b013e137c27c81690ac2016480b804325e5027e0538d6b03661774192853922fe10a42fe87f5031a062c8bc809f021a202417089da814f06cc39787290a1a078426f81a713b5027e31092b51b25027600084831816241a011c1d3014e027404f81d100ca06cc0ae85f7031e14d42c1905f0d0615cc8a28023002635943cf85e90c0a3bfc336891308263f548e58c7c813b074c59d80a70366019404f81d102ba14d42fb818f0b06417c34185730046451404e8bbf16a247245d040238a6a155c01140a7813e074403281b314921f2a04fc09f099e2cbc59d85d303a6000459389ff1655027e0e9809e814b35942f38559173d027e2678001014a029c04f88d716f6174c2c987a51eb641245a040a7a1ce2e1a052cb5916aa27b45b2409f91ae444c046409d83a22a6a04aca9b150e235c545407b873e1ea4135406580f6025404e807b00ca07445488b31002602045a38e69119e3f548e58ba9104a2e9c2728164813b01ec04a914500f600045ad8ac301230ea479a407b80f6063c0e881d300ca10a4000809f16aa02740488781014a2e1456583c1131e25743cf8b6710a21f22052c00116aa1e040488a8b1656111407885d10fea06cc41283230c0e47e449e89130186033c47c8b7b0bc2132c19284cd0a5e153c229851b0a1a13ec5bc8d6b037a30e2050c7bd23bd) (ReplayFast.packedGroup 6 0x2422011c7f3011100761b38152800f0074011806b15e217ac03780071672000402d8b26800f00740218007104e01ac0118af10bd62cec0378605122225d4012406f8ba62cba035c01d004600045788b270bd601ac1c58b392396258446586030b3a01ba035c01d0086001c0118af10fe6209c5e88025967611dc599401d804a148400e403997421c3c5a8401d8072010c00e808b02822a6403586ff01d62e7c171898880e7218c31a401d8002001c2a1801d004a12540a0806b00e647c423b876c80e717ac54d8b65177a2e844d28913122e229c4398855024501ae28d802480c702e4257402580c617543fd8025028200742f580430046000430289131faa242c414816480c70094021806310562e4a031c02502820074021806300d62a64569860712223f447e58929169e01cc4148bbe80e73c7c8ed8b7480c700040a0806316c62a645698b210c0e07ac48b88a301e9018e0358025804a00e62ea87fb003a17ac000805b032d0096021802502820074000803916ae2e445468b9307de01dc92d8b4308320c2c8ed88c916d100e60218025028200742f58007007216740318a990c0e24444898fd11faa24a45a7830b105a13f40f3839f1e9d018e2ce8063152e181c4888fd11f9624a45a68827177a3c7c8ed8b7280c7209c2ce86071222018c23b89750ed9018e2ce8607122a214448b885512223f4434a85df07f2150c54d81251252498c3a08ba116a21c1436284190616252440781e10eee08a43f087e905f21e7c1cf90e916ed00e60218025028200742f580070a8600045b08197150e09a41fc85df0d2a04943038b591222245c7e88fcb10aa24a49318741040a1c14362830b1292203c41381e116ca08a447a4025800200e43fd80250baa00742f5805b8c0a158c48940398086001c000803916ae2c545c88b9307f2177c358820d238900e60a0801d0bd6010c00380230002018c358820b0b3a01cc19c8a8100722c7c423860307f2177c34a8b0d1222245c42a87410d8a203c3bb88271f1a274402d407383d61a6c1d58f1480c7050404d801d0bd6010c003854300022d840cb8a8704d204943038b5912223f2c4138bd116ca40fc5ae405b9646275c58840458e0a182a012cb6116c62c3c0628b56803b007402188290002008c57a8025008620ac00e402588b22c1c48589610046116446584210c0900760128141000e008c583801d00e601143fa85e717a208fa012c023160a010c41380230086001c0a08a7f00022bd43f98063092a150c58485e9004a016c580809912d225b4453887310aa048c5e88afc813317a46618f1f15e62bdc0ca829c80b729fc2c9805b0a362bf2012c00700462c242f4800115ea177c031820b15de471434b83ab097a009429a855b0eee1e34672832d032a2bda012cb010b260092031c06300462bec583859d0a25018e031808b904e010a031c023003a010c0118afb160a022c2ce860712223f2c2108b091e3e330c57b806315e60c2c1128d670539018e0118043000e2bec582859d0c0e10844888fcb16123c7c57b808b00022914031830b044a0a740d381a9032a158490882b1201a24b2031c02315f62c142ce8b0900c61414579408b804600740218007004600041fc85df0d62083457a91c515dd018e0008a45000e177c02183f9004602fc5848af3136633a410986c5009a47ba012c1eb07563c4a003c025000e2cc2012c007004a018c2f58001164e02648d2406380c601ae415804280c700942f585d1000e010c0a08063166e042c3018913122a3f54428878114262b2c5418b0b1672211c0358b2523b6112a035c1110085018e0038001164d01061d592d2804b008c5788007800e010c0118aff004a018c415804080c7008c0038aff0bd601ac02188270046010c0038aff004a2eac03182c725de146c23b8ba324b62d1c2f58b8b15d2181c48889171fa23f2c15988f110e23c7c23d817116da057c14e8b1880c72eac5d3884710da39845a38911122e1e9c3d288f116da2e8c8ed820905662c645c58ae902dd01066458ba9008220a45d54041939e0462012c00702822a42003c025000e018c1f780410116010c0118bff1052213c58440418282001c012804100c617440218023160e17ac2cc91a50a0624444148b4f1f1a04fa031c0230002018c1f98af5011717ac4de406380022d8a020c007008100960a08007004a17ac03183ef00021c0c2e88043137a2eec2dc8bfd0c0a2d3c3c0891510a2284c590830b1ee1018e0008196804b001c0118b0717fe144a00ecc3f00e5001e00e8521008600740118007160a17ac8d28911004a209c5de40259f9640fc1048bae800f00040118043003a022c00385d1004a17ac42386051222244c48a88cb1fa2229c45b88f910a216643c0814d1426018c413810316a1018e7e58fd103620fbc3f684151cc212c48ff8871237240fc0bd87a10f461c1c03180f3030621f441e8a0b019607ba081c043083217ac0d883ef164602cc18580f716ee10341cf832b234e361c8dd829b078903de908813704dd009604580010046010c00385d1004a2bcc4138144804b209c2e885990f022c242f491a5004a244448a8fcb11f621445098aef053a05c40ca91d51601001e5b085d115ea166400388470409001e0038b0f104e2d948ff91db16a5001e2f58605122a214448b88551222)))) (q (q (ReplayFast.packedGroup 6 0x1ddc039924f101d01ce195840b0e120de40ed82d30c2a24f40398120805b002c5454023802a00442c986070102004402588250096002c86e8a8b000e245c4398083005a40042f085670bfa06cc3fa84cb004605440619228805b002c2c990dd12262a2c48a8851122e21cc47c899516fa2e0c4dc8b7b0f02049c01b814d14262d9c8ba80f1024224f4063802c8107005403e407f81ae1724317928280fb002c0eb406b8006001a025c04b00160054003800312ee0572025c00700160054001815d21ce2e14005c015000e002c751800b000e000c012c30507ee430439a806509d6012c012834680cf0a2c18283f703e60f34420406585160c141fb841d0fea17e44a990c10e6a045427589b100d61c6c3ac8c210dea116a008c23b000d002e41381d3000e019c0058205002a000c4bb87648017019c003807d0bf2175400a80030eca179c1fb882907c62c144bb901b0b262bd44888913122a22bc47d88f91faa21440088aff0a623f0c062877b076a0ec40aa800b15ee1ea494a919d0e7607c2008c829160a0fdc0b5801115ee106c577831503f2479418e877702fe0b02008c16b002a0fdc20e833322ee01940608e2d0eee1e2c00892e51d220aec330863f0d8a3a8203ec067002a001c53f8411002a000c3b28977150e17541fb841d203605242c989131512487c15388f9066603c40b8839300ca4b0c54881550189019e5a78015000e000c3b2807d00cd002e199800b20c61c14480406582d60fdc20e87f5222a030403282030c7e00a40db824480cb0ccc0c8839300ca0e3a03ecb070b7224a46b28fd10a36244487b8b9280cf005454c4065866617e41ad8e2d03f21704920813b02610176184900e80830e744f1403f8a362e5201ec0a71681005629280148063174c6b280ed25dd00560ea8014805f14f451b4015802a2e0c0e88af90bd600bc01e8031005e00540e88af90bd62e0c00383ff23162d04208851f16f626944888917122a3f4442a8851038605c401f8b7f072e148c5bc8695199e1b1402e804106da1f845898b670f3e0c5c21181c918460e5419d872f03ed01763bb8781101e177c5be403f8bd6001c28f8b7b134a244c47c85d30ace164c069806316fa049c1674031805e00540e88af90bd62e0c018803d970a21940584031970e00c45a08083016100c60038b870bd60c1c14583e716f6174c4d28e611222056c3d38b66805f00540e88af90bd62e0c0038b5507f620d428f8b7b134a24444898fd11faa00bc5c286d11d221ddc8c5807f1a3e2d9c8bb84d716f900be2f5851f16f626944888fd116aa001c05c82050136034c2088423038605c401f4015805e07445828015013a174c28f8b9c805f0054018809d005e0054018809d0ba6169c20385eb03620fa4003805d007a147c97780a308660ea446688d300c604e4963885516d605c4195807d1186288c168926303e900f62e985eb0a3e00f202ec0070ba6169c2e784070bd606c41f4830705160f9c977805d1742024c1d48b6b255604e4195807d119e05c4511812d0bea417c3798a0480bb001c183828b07ce4bbc2e985eb07d20cc45b5807d070202ac511403d968a27145d04031802a00c40e88af308de235446580650c0d00c600381d100622c1c10d80f2806303cc145830707ce2bf42f489a5123a0cc405b4015800e00c42f58407002a2d841fd803d17760fb402e807f137a25e40a48ba70eee45dc5b9405d802a00c4203803d1776175400380bd23162ef201ecb61000e147c5ce85d3007a01fc2c982ab02920a9c5de8b7302e2108c01fc0e1112100f6003830701720cbc5de8b7324ba2ebc02e8b7324ba2ebc2e985eb007e210a00ac015106d00be28f8d64802b00c420385eb000e00f42e989a525a224444898917123a3f4447c88f110aa21640e18015040a020c07e8435015e2d941d192d916a6018c5ad8599005e2d7429181c913962d5a017c175005d018e27b83ff027900be4d5811b0a62027c34a845500ce00bc03140af806217ac01e89a5123a216400a82050ba626d41dc83b50106101c4888fd1038605c445792d101e2001c0d8807f1a3e03242fc80af066603841cc40af886a22bc96c81a1062e02bc15a81cf1a0e2db410a862d0cf614c406586a90b5e1c1426391ac81932ddc96c80d91645005601885eb007a26944888fcb0ba64b440788007002a03245a98f1f23162d92064c007017220d201ec0070a3e2d64064820500fe037c5d0859302922dac199814b08464bbc01e81710726038634e8131028d037e00f925d12de2dac465814b048e2e5a064c007060e02e41978ba116d649745cc805d162e081c3aa403183a22c1457a80c900fe00c42f380df08b22c1c1f689b481bf032403f85e7000e147c57e89a5123a216496c843515de0e8c0e780f915ed032600380df160e0fb40708afd019217a4079d18b16110386070821b1611037e003828b060e0f9c05c832f017e2c2457b87a71dfd02e63fa8307084e02e4875819b08721b1437981cd001a3faa017c5d7005d032e20282d6818b17642a940678b36019a012c129004902e606f848c8137159c1664099836a16da045c20518c901fe1a0807e80630d040184089809212d47f1855500ea0d5432b902f08e901de205821880df109c177406b860608c202dc1b31495010e2f98448805b00b447b402587b2) (q (ReplayFast.packedGroup 6 0xec01c8419060a009c2ea860312223f2c93f88ef03a62bda013c00700260c1420c81d3004d00e601d80730bce002c01e85d50072180a01ecb8500e22dd201dc0730bce002c5bb8bbf0baa180c488891d1fa2216468f83812039004602580030026001c0e98073060a107c0088977004f004c1458b0724fe00ea008c073001625dc5df4003804e004401e80070006004c182828b083210ac0e9803b0026002c7e5927f02c100f6013801100e6002c3038039922224747e5885924f6023200fc3ff0bbe007a008c013000e0a2c1ff80030022030401385df007a20ac18281d30072400437b92872506219c1174039800e0ffc03980130c0e244448b8915254621544288b05017e00e417292a115dd00f600383ff0022177c009803d003f400403e89b30f0e0f3c00f403d804e00f4204860701b6247201ec07300262dec41789111f96412481f8af8804f00440058073004e244448e803d1fa23f2c42c8b770702347c81c808c804f01cc2f3800b0c0643dc01f8026807b0244009841f00e6179c003828b07fe000c00587f3170e20ac1828bbd203a181c48889171fa22154020826f04da1dc401e404180160b7469d8b22807b107c13790a5250500460088c8b007a17a430189131faa24447e580411e3e02d2020c03d0022322c009800700e601041f4840901a23a3c1d38705250601ea020c007191617a43018911002601045be83052546074c57f4041800e004c005884f170a0c1495181d302cd00f6008800b17562efc06a80728023004401e8073008201c45b685d113fd010630389110026001c145856700163f2c0468419060a49fc049403d80e6004c01e85670082012a008c011008a00f400380810bce180c48e88590026002c03583af14e62c22035c42b00f9011602280730102002c2f380830c06244448a8fd110a2347c5c3800b006e074c5fd4045807a01cc009800b0ace2e1c020c3f90016001c14590010dee0c148fd8bdd12e642c4130879a807b004c03592ef00821d942f386031222244c7e58fd5007a23bc003804507d210240688e8f074e1c1403d9283016901ee58c80d51641011602092ef00d61d942f38603122600f44888fcb11de3f5403d8045016901ee035876516fa03545c2404580d61d9401e8fd50026001c18292a303a6266201ec00b007a2efa020d2ef008217a4301891d10b249ec02092ef0bd2180c4888fcb00e623bc04a92ef008217a4301807300f624447e580070026107c145809904860c240f2804d008a246a03dd2ef008217a430189111f9623bc03d809596ce004c003828b25de17a4301891108320c1493f8fcb00d6002c049c1d302c101ee02592ef008217a4301891510a224447e58013000e0c140e992a315fe004c582891b0f021c14509928315dd012e828801280834bbc03985e70c06247442c804100f60e04025808380162dda025c00b00e64bbc2f3807b00962c2482480128097101c0724041801640e40038013060a20ac20c92ef00e6179c301891510a2244c47c89111fa2002c68f8bab17422ddc0938b9500e6179c009800b17561e0402080b301ed00e63d28104805b0a2c20f80d7079e0c24145841f01ae0174119805507aa0b0200fc6ed01c60a2c184928317b9004e01c801f005a147405180130095007e01c807c802717a4016801f00262d0420480e480e70054008404b80162d44016c03900e6012c016407d801620d2016c11b000e08ec016801f0026235c08d8007047600b42098b7b0ba60aaa039c02d003e004c00a894513fe0054545403d81aa01ca016c03d005a10ac025c00b055901060058b2314262ef201ec01f00260054003823b005a179c0138a7c8073074c00f402d803e074c03d40278016174c5d0401f802a007c0138af2803f007c28e8027000e00b4209823b017e0aaa016c07d004f009c2f5801f0e72001c11d802d040a012c20a8b4f0baa00f4302402d805a001c11d8039000e08ec4948fcd12de40fa01cc9291fa2244487b800b007e00e2016c0070476009c016820512ee2b1a01ec3f10fda17ac0d8891112263f2c052817b1faa206440b80ff10021ebc3d586b50f061c52013c01f004e00444158567007a012a013c007004e007c11d882b157a010404180fb0f4a433a041c23b10562af40058094808317ac005804100f6259c1f48b6480f7002c5c340278106009c03d8010804f009c0418c8b108d009e54280830082001c64580270475020e13d801e8103002c2e88baa8073002c01c402788220aaa00fc01f004e2c1200fc0110102009c5799113003d02060058027161101f60058b08804f004423b802680f708145a780d5168d009e025802712523f4448890dd002101ce0058baa804f2a140208a97128a009a025c00b16a101060058a9a805b2514208806b1526002c1558a9a80471cd421386c88017002c01680011d46020a005c015008200b4011800700163a8c57a400b8046001c005806b02ba0b2c84c8149075a1cd426940418046002c0208be5005a3a8c0034041802a002c869402d802a008c009807c80470054011800b00d6439c0ae40238096209400580230106012c0168b830016001c020839f00e50106005806b02ba001c0208ea316810106005800707fe177c020807380c62d9a020d0dd122e2154346891510a221cc48888bb0b261ea403d80410fca) (ReplayFast.packedGroup 6 0x4ad40a78053005e0f22018c827014e025c04881d3015e10740ea805707ee0264026803d0efa0c540498030813f36e4485403181f6040486685a10eda242c01881c912ae08543828920812703ec20883f10fd6220c4438fd510e63a0c3628fdf05860b140fe8092812f023401b409384fe0a3c2e082ec8123074c413841d011a07541fb804d062a02443b6802d006e110404c4091805a00dc3fa80a7073e015c3be8099007a03ec74b8d851eae4af4381913b0a6a0f941bf8d1a811f177c035408d83aa02e2041c829007d02060ea8056808b00b40228057002201f441a8739006a02043be8083011a1fbc2f6801b0121020603e88350e7200d405d803f00e61fbc2d0889a80fb074c022c05700220264016803f006e0114055862306560e7c4aa90cf00e625ac07d88bd007a10fc1bc8419119208541f78f9300f501a608b917480b700b410b803c80a300dc1f48072809f14740204045805a1e9c01f4035806a029c0228041105639da01ac0450236010405381d3003605744128011006a00dc025c8d7007d011600480568087030c7fc402b826a13aa001c69707561f8a000c037009600040018073009a07ac1f788a9114e00ac45c88cf00d6010c022834c808701340f584d5052e046c07580cf0085012e0018073009a07ac1f780011152229c45c88cf069e01161dd88e28057046c001804d03d6135414b80eb019e082c72b40018236000c039804d03d60fbc26a829701d6033c132829f00020ef41e192ab119e22dc1a68987008601ac1058e5500563962021c54d0a9639645348e6e80571f643af8e5a8007000c008811b20a202ca001c4d5052e046c00880eb0166033c18f802b19f633dc021808d080a075c45680028087046c14b831f09aa03ac067804300fa1dbc1648e130689010e1d3804c8057020404583a70089000e01b8281019e000c43788b1023e0b54124804c803f1fd42e184d10f2a010a00dc1d300e6006c015808501e2074c0e880bb10ea015a00dc1d303a2007c00d80bb228a301c0778401006a00dc01e803f005a0fa410e403583a601ca015c02b031e06b2015c1cb03a6007c00d9145005601cc01b803d007e00d4016402b83a601cc0e9801f03a202ec00d810d02260b840aa80f1228a063c01b803d007e01ac93d83e90f02233446788af116e26041a8401f83a202e200dc1d10172007c015818f03a2137c0dd81d300e6451408680bb009e02a405b92f300a2012c00d404f831e137c21485f700b5012e345843511a2214401b806b0dd600ea00fc02b031e137c8a281d30f621ee421481d1009e17dc2b3801f0356012c02dc86909f1007e05d805b05e6007a02dc6b10d5e20943af864b1eae1584058404b83a645140e8818f09be06ec015805705ea02ec979804d00a200ec129808f0d621d7c718402b831e074426f81bb03a601cc8a280570f621e7c08680f105ea1ecc21487f50176013c2fb8567090a138428a85210b6614f441b805b0f2e10d426280690a36233443a8ff9005a00ac026857903be012c2de8274805700ac24a8241015a025c3cd885d1d1a11f47c18f8706ae3e2a027c18f00a6013c24284e10b0e16cc2e2853b00b6301c222900b1481013e0e9818f00a617dc0498c07088a03bc1e383d7009e417c5e882b708e9013e02788308127063c02985f710d2187a025c09300963df404f401b835a006c60a8279016901e63388038809f45f42398fe30711003e1e183b30c4a0b6a006c1d503663e34006850707be06d40db84190a1a0be403c802906921514027803b1b1e336424d8d8a801b06d421f81d50c4e0034362800f0692146c44940bd87ee0c6c8f040bb80e602e41d480368173004402b40b78a6a24ca05ac2530099000600081d8816700041c340b180023092057c001256502ae0008cb0814f00045db40a58002167a051c0011921027e0008ca6813b0004657409b80022eb204cc001160502560008be68127000465b40918002326a046c0011925020e0008c9e8103000460b407d800230ba03dc001166901ce0008b8080e300044ef406b80022e9202bc001152901360008b1c809700046434045800231e2020c001176900b60008b708033006411790470c4d00669418019060600b411281fb0586437c32480a904ed0066117801905720c0c11280e904e500b63939282803308bc05d830325060a2c20f8019005a0b044b9804d079e039c19e8438805b1b14374800d005900661819283045e08941458109017600649408ee124be13740fd90df0c9209da01fc001177100f60008b4a807700045c7403980022e6a01bc00116bd00260008008806306545524027903e1ef464c401f9e9e3d447a584a300023d3c7a88f4b1d9e23642a48904802f0fa40834015806e459c1c040138e4a109c1878225125a1c4c17c87bb052218f41f040118002015a005c495012d001e2f789668007229c1a140018026000c00080072282000c0008013002e01f2003c003002a0004009801703ad000e00880730006002c5b280071056074c14c829515e9001e001800b16ca00445aa800704362d8a003c00b00062d945aa840900e6001c00985930556173c2e8803101c62d6c00f877706422d4a008c01100fa181c4888fcb0006002c5b28073207e074c57a4003800600462c9807280070054001801100e6179c00980070516))) (q (ReplayFast.packedGroup 6 0xe0446688af002e0034026800703ad005e005807300ae004401b8381119a22ec07880fb0132006c26f809b02e2492a006c241001601cc02b8011006e0e044698855119a3f441cd832b08060144000807b00e2003404c8665132600840df809b0b420a1c0b8817902e6128401a80a7002a01ac3c08017109a056441c888d1d16021c3208740802b17e4248905e801b002c0398057002200dc201800d00271ce401a851d00650036005807300ae004401b83810036026c469885510e6233c46688bb115e0e6c1958403000201ec0209237106e1ea4925801502e205dc03589f9007201e40908691019a14bc06380770ef21d9a003c00b00e6015c1658367002201441d0805b1801000600e802b004a01041a0800d005a002c003803d0012015c00980010091001e005807300560094020800d005a0fac0048057005e02640038fc1013500be006802d0056002c03984050012009402083eb22ea02ec078843113e623443828851039235ac412809b0f3e029c019877d0fca149c027402b8012002c039803f11ae026c00d8022804b002c39c8009106a002c03983a90e72003401683eb00ae20dc011917501e210d446688cf11a222bc4538851004a00f420282811f7a0a943828039003635ac2f084cb01361e7c116915700d6098c02184fa804b003401680690047002c0eb400d801601cc0068035004600dc1c088cd11761ce441a802500563504487402b801600240eb8171112a009600680350e72002c0048073004600dc1c088cd07360fac14b803d06460a040128d831de100960058073006e0e6c6c340218362259c2d588c2801b002c039800d00820fac92b88cf1faa4684024401d804600da006c7fb0e7220dc005c081001a10fc00880370236002c016802f008a0e7c0208827014e1df439c801d00f5002e0e980990016002441580570082209c01f802124b6009401e40218016074c415800900ae010434b8023006e0eac1208827007e026492d803d087e3d44010807b1c2600c2005c1d5001609040e980a7008e003403d8099009602e401b8053007a00ac04d85ef004a074c023804101321ffc43c806e805700ac416405383a602e401b8057008e0104006807b0da60264057841101f60a041508969110622c48e08fbd1ab200fc38281c90135012e0e98f8c8017029c21f800d00f601340ea80b9006e07ac018800b148a39d476c87850ac201aa023c1d5001a020c023843f017200dc3be809923b601ec05c8037009a07ac005404780f6011c024c51d0071011e01e91c9010100ee34b86d88017002c70982c91db2474471d82551eed00ce6dc89f4806307ac005402f90520112012c04d0132476c01f400b9e0e009470b800b005e012c01d8f091e0a3c0c33c875d18a9002e0128e170016015425b8f088017002c78240259e0e00942618032804b3c1c0298f05008e3c240188f03098214747808f0700a63c140238f0900623c0c326811d1e1e130402481af1de619cc036836b004a41dc1118241025e10b43e08e86804b3c1c0298f05008e3c240188f030c9a04747878569098201240d78ef30ce60092029cf0700b2014c78480610a3a0bac03240618286014c784875d0a59014e03a8059092617cc78389ad00a63c0c04487d91e19016678386790d063c243e98f0e80ab4434783400b9e0e002c0254033a21a3c22005c00b1e063c1c78084bd0fbe3c22005c47b010a114c262803300c23c1c02a88db11ca3a34431908d00163c3c120867700b20b7c032cf0d0fba3c0202cc47b010a114c2628f071d1a4234787824100c21d24785866b00ca15ac76d838d0c19015623d808508a613147838ac51e1a0154120875d0c963c1c35590ab1e1e15a484688eb1102019c2a1802323f501567838ac51e1a00cc030800b10ba3a348468f0f00b20154335856721f901e626f85fd0366177c3f9870a80cf12540524065892a120202cc49508fd015624a847c8077129401d4053894600ea027c5950075012e24f803a808f127401d4031892e00ea017c4a9007500ae0ca80a0804f01e4053402580da4882011c0090171007e01b804b00e5007614b86d31ea500360ea801f008a007c0e9800d011a075402b8829104e3e3400e8023007a0eac02082410d2e3d4476e8f5924da162c04e40238482008a00ec241012a007404580238516008a00ec0a301f6007200fc1d3001a02340ea801f1052209c7c68041014e009401b869707563d42012c2411eb2162c01b4021860a0fdc8a9910b0c9200aa00fc03f003e0a2c0e981d51f1a105c02b83f701323e4c1198021004a08441388046804b08cc145841707ee02f403380dd00a900860e981d51f1a007c046800d0132015c020828b082e3e4c119824107ee20b4943821104e2287c12784e70e0a274a00fc1d30132007c01f882b03a602340ea80570a3a008200fc1d500ae010401f925b00790036006804d003e00f4012803f03aa015c0e9809924b6013a012c03f003e075402b81d3011a00844158041007a496c04c4021813200f46d488831faa00dc04f80a6803f0c54145801f0c26411c11281330c4d007e0ea807c801b02340ea83f7083a209c0e98031060a0a2c4a98065004a430400681810f660d1c19f81572502009c32a85e3003e0082013c28b060a1fd41fb895300ca4304006810f049e009c02c83470ac2) (q (ReplayFast.packedGroup 4 0x7c04d40038016434a000c023000600b4211800100f606cc003801507fe001401e828b00fd0016009800d0072015c00080110016000c0169175000e00544128041048203c4028803700e601c4202874f119a233c46988af116e21cc42a81dd024221d43468691000a005c6b5870505b2003c02f8221069e228430a401780ae002c008805100e61d3c4688851000201ec001802d002a00dc3cf87bd0136455c031806a802b004c0068007000600b402b8011006e000403d800b00e6029c00c8db9007a10144fa4013801602ea006c5fd0016000c01691750366108c02b8011006e000403d8073001a10d446888510036044c086806307a6026c014806b22ae1e7c19d400d80164a6a003c00d000e0104005807300ae004401b804d074e10d4468885111a621544678fd5000201ec01383ff22c200ec36287770f02023c407400d80ae001c020800b00e6004401b804d074e10d4468885111a62154000807b106e285401d4007800600b402b8011006e002c0398069007a1014009400380ae004401b800b00e6000403d8007007a000c04d86651d460262001c007007a109c005807300ae004401b838111a2214446688bb000201ec86087350f3e243c4448171042a01748078041106e0c0c00a804d00d61e040014007801601cc02b8011006e) (ReplayFast.packedGroup 0 0x2400580570022000400180990036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37688 : (runProg 6 (evenMask 217) (s37688,get4 s37688 0) p37688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h92 h103 h104 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s37688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3181 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z4240,Z924,Z924⟩,⟨Z1553,(R Z5303 u112 112),Z1553,Z1553⟩,⟨(R (R Z2457 u16 16) u40 40),Z6696,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z130 65),Z3460,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z4752 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z5542,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z7061 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3722,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1200,(R (R Z5067 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6068,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2785,(R (R Z7501 u24 24) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R Z534 u12 12),Z3998,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1386,(R (R (R Z5143 u14 14) u78 78) u112 112),Z1386,Z1386⟩,⟨(R Z2236 u108 108),Z6444,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z2962 60),(R Z7685 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3245 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z4334,Z960,Z960⟩,⟨(R u93 Z1591 93),(R Z5347 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z6801,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3506,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1117 u24 24),Z4772,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,(R Z5658 u112 112),Z1828,Z1828⟩,⟨Z2664,(R Z7113 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3767,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1250,(R (R Z5086 u14 14) u78 78),Z1250,Z1250⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6148,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2820,(R (R Z7567 u24 24) u92 92),Z2820,Z2820⟩⟩,⟨⟨Z557,(R (R Z4131 u14 14) u78 78),Z557,Z557⟩,⟨Z1418,(R (R Z5164 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u45 Z2297 45),(R Z6482 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3000 60),(R Z7748 u108 108),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨Z61,Z3321,Z61,Z61⟩,⟨Z989,Z4426,Z989,Z989⟩,⟨Z1659,(R Z5410 u112 112),Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R Z6833 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3585,Z244,Z244⟩,⟨Z1143,Z4815,Z1143,Z1143⟩,⟨Z1860,Z5759,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z7161,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3829,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1307,(R (R Z5104 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2133,(R Z6246 u24 24),Z2133,Z2133⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z7600,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4149 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1476 29),Z5193,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),(R Z6524 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3046 u124 124),Z7844,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z4568,Z1018,Z1018⟩,⟨Z1737,(R Z5499 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R Z6972 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z289,Z3637,Z289,Z289⟩,⟨Z1177,Z4872,Z1177,Z1177⟩,⟨(R Z1945 u40 40),Z5992,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2769,(R Z7334 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z488 76),Z3878,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1357 u92 92),(R (R Z5123 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2186 u108 108),(R Z6374 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u104 Z2885 104),(R Z7649 u24 24),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1497 93),Z5228,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6588,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3197 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,Z4262,Z929,Z929⟩,⟨(R u29 Z1557 29),Z5320,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6750,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z148,Z3465,Z148,Z148⟩,⟨(R u29 Z1057 29),(R (R Z4756 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1798 103),(R Z5572 u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2626,(R Z7095 u24 24),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z336 103),Z3733,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1231,(R (R Z5072 u14 14) u78 78),Z1231,Z1231⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6096,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2791,(R Z7506 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u76 Z542 76),Z4012,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1403,(R (R Z5148 u14 14) u78 78),Z1403,Z1403⟩,⟨(R Z2240 u108 108),(R (R Z6452 u24 24) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2979,(R Z7699 u92 92),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3299 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z4364,Z969,Z969⟩,⟨(R u93 Z1595 93),Z5361,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),Z6809,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3530,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1122,Z4783,Z1122,Z1122⟩,⟨Z1838,Z5694,Z1838,Z1838⟩,⟨(R Z2675 u124 124),(R Z7119 u92 92),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z382,Z3793,Z382,Z382⟩,⟨Z1254,(R (R Z5090 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u104 Z2072 104),(R Z6186 u24 24),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u103 Z2827 103),(R Z7572 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4136 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u60 Z1426 60),(R (R Z5176 u14 14) u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),(R Z6494 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3009 60),Z7761,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,Z4492,Z997,Z997⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5421,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6842,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z257,Z3596,Z257,Z257⟩,⟨Z1147,Z4825,Z1147,Z1147⟩,⟨(R u45 Z1879 45),Z5842,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2738,(R Z7215 u24 24),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R (R Z5109 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2151,Z6260,Z2151,Z2151⟩,⟨(R u104 Z2872 104),Z7625,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4154 u14 14) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1485 93),Z5198,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R Z6542 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,Z4650,Z1025,Z1025⟩,⟨Z1754,Z5522,Z1754,Z1754⟩,⟨(R u49 Z2586 49),(R Z6979 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z296,Z3644,Z296,Z296⟩,⟨Z1182,Z4887,Z1182,Z1182⟩,⟨Z1956,Z6006,Z1956,Z1956⟩,⟨Z2773,(R Z7363 u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u76 Z500 76),Z3882,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1368,(R (R Z5128 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2197,(R Z6404 u24 24),Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R Z7657 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,(R (R Z4176 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 Z1501 29),Z5252,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),(R Z6634 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z4290,Z933,Z933⟩,⟨(R u29 Z1567 29),Z5330,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6766,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3493,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1082 93),(R (R Z4761 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),(R Z5593 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2639 60),(R Z7100 u108 108),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z343,Z3758,Z343,Z343⟩,⟨Z1236,(R (R Z5076 u14 14) u78 78),Z1236,Z1236⟩,⟨(R u103 Z2016 103),(R Z6122 u24 24),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2805,(R Z7512 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u76 Z546 76),Z4048,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1408 u92 92),(R (R Z5153 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2247,(R Z6460 u24 24),Z2247,Z2247⟩,⟨Z2991,(R (R Z7713 u92 92) u108 108),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,Z4380,Z979,Z979⟩,⟨(R (R Z1629 u16 16) u64 64),Z5375,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6818 u24 24) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3538,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1132,Z4792,Z1132,Z1132⟩,⟨(R u104 Z1845 104),(R Z5701 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2679 u124 124),(R Z7130 u108 108),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u80 Z387 80),Z3818,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1267 29),(R (R Z5095 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),Z6210,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,(R Z7579 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4140 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R (R Z6506 u92 92) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,Z7789,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,Z4512,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5426 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6876,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z266,Z3616,Z266,Z266⟩,⟨Z1164,Z4842,Z1164,Z1164⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5935,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,(R Z7229 u24 24),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z447 65),Z3864,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R (R Z5114 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2158,Z6288,Z2158,Z2158⟩,⟨(R u128 Z2877 128),(R (R Z7637 u24 24) u92 92),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4162 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1489 93),Z5204,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6550,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3394,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,(R Z4694 u112 112),Z1034,Z1034⟩,⟨Z1759,Z5531,Z1759,Z1759⟩,⟨(R u49 Z2590 49),(R Z7002 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨Z1190,(R (R Z5058 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u104 Z1964 104),Z6036,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2777,Z7390,Z2777,Z2777⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨Z1375,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1375,Z1375⟩,⟨Z2210,Z6414,Z2210,Z2210⟩,⟨(R u113 Z2934 113),(R (R Z7670 u24 24) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z904,(R (R Z4186 u14 14) u78 78),Z904,Z904⟩,⟨(R u29 Z1507 29),Z5267,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6658,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3235 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z953,Z4324,Z953,Z953⟩,⟨(R u93 Z1581 93),Z5336,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R Z6795 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3500,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1101,(R (R Z4766 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1821,(R Z5633 u112 112),Z1821,Z1821⟩,⟨Z2647,(R Z7108 u24 24),Z2647,Z2647⟩⟩,⟨⟨Z347,Z3762,Z347,Z347⟩,⟨Z1240,(R (R Z5081 u14 14) u78 78),Z1240,Z1240⟩,⟨(R u103 Z2029 103),Z6130,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2815,(R Z7524 u108 108),Z2815,Z2815⟩⟩,⟨⟨Z551,(R (R Z4126 u14 14) u78 78),Z551,Z551⟩,⟨Z1412,(R (R Z5159 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u60 Z2254 60),(R Z6472 u24 24),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2995 u124 124),(R Z7725 u92 92),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,Z4416,Z984,Z984⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5397,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2525 49),(R Z6825 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3566,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1138,Z4802,Z1138,Z1138⟩,⟨(R u104 Z1851 104),Z5721,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2708 113),Z7142,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z391,Z3824,Z391,Z391⟩,⟨(R u93 Z1292 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6228,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,Z7588,Z2840,Z2840⟩⟩,⟨⟨Z724,(R (R Z4145 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1472 29),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),(R Z6514 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3042,(R Z7821 u108 108),Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨(R Z1011 u24 24),Z4540,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1730,Z5443,Z1730,Z1730⟩,⟨(R u113 Z2557 113),(R Z6952 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3620,Z276,Z276⟩,⟨(R Z1171 u24 24),Z4861,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1931,(R Z5982 u24 24),Z1931,Z1931⟩,⟨Z2757,Z7285,Z2757,Z2757⟩⟩,⟨⟨Z479,Z3874,Z479,Z479⟩,⟨Z1353,(R (R Z5118 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2182,(R Z6358 u92 92),Z2182,Z2182⟩,⟨(R u128 Z2881 128),(R (R Z7641 u24 24) u92 92),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4166 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5212,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6578,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1039 u92 92),(R Z4708 u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1763,(R Z5537 u112 112),Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z7055,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z306,Z3708,Z306,Z306⟩,⟨Z1196,(R (R Z5062 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1969,(R Z6054 u24 24),Z1969,Z1969⟩,⟨Z2781,Z7492,Z2781,Z2781⟩⟩,⟨⟨Z529,Z3982,Z529,Z529⟩,⟨Z1382,(R (R Z5138 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2230,Z6428,Z2230,Z2230⟩,⟨(R u60 Z2950 60),(R Z7676 u24 24),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z920,Z4194,Z920,Z920⟩,⟨(R u93 Z1530 93),Z5294,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6674,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3182 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z4250,Z926,Z926⟩,⟨(R u29 Z1554 29),(R Z5305 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6704,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z139,Z3462,Z139,Z139⟩,⟨(R u29 Z1050 29),(R (R Z4753 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1791 u39 39),Z5544,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),Z7062,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3724,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1228,(R (R (R Z5068 u14 14) u78 78) u112 112),Z1228,Z1228⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6078,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2786,(R Z7502 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R Z536 u12 12),Z4008,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1400,(R (R Z5144 u14 14) u78 78),Z1400,Z1400⟩,⟨(R Z2237 u108 108),(R (R Z6449 u24 24) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2964,(R Z7688 u92 92),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3263,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,Z4336,Z962,Z962⟩,⟨(R u93 Z1592 93),Z5353,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R Z6806 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3512,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1118 u24 24),Z4774,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1832,Z5659,Z1832,Z1832⟩,⟨Z2667,(R Z7114 u24 24),Z2667,Z2667⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3769,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1251,(R (R Z5087 u14 14) u78 78),Z1251,Z1251⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6150,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u103 Z2821 103),(R Z7568 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z558,(R (R Z4132 u14 14) u78 78),Z558,Z558⟩,⟨(R u60 Z1420 60),(R (R Z5172 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),(R Z6484 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3004 60),(R Z7749 u108 108),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3322,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z991,Z4442,Z991,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5411 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6834 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3589,Z247,Z247⟩,⟨Z1144,Z4816,Z1144,Z1144⟩,⟨(R u104 Z1863 104),Z5768,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2731,Z7165,Z2731,Z2731⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3830,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1309,(R (R Z5105 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2136,(R Z6248 u24 24),Z2136,Z2136⟩,⟨Z2867,Z7601,Z2867,Z2867⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4150 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),Z5194,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6528 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3047 u124 124),Z7846,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1019,Z4584,Z1019,Z1019⟩,⟨Z1749,(R Z5502 u112 112),Z1749,Z1749⟩,⟨(R u49 Z2577 49),(R (R Z6975 u24 24) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z3639,Z292,Z292⟩,⟨Z1179,Z4875,Z1179,Z1179⟩,⟨(R Z1947 u40 40),Z5996,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2770,(R (R Z7336 u24 24) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z489 76),Z3879,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1358,(R (R Z5125 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2187,Z6378,Z2187,Z2187⟩,⟨(R u128 (R u104 Z2886 104) 128),(R (R Z7653 u24 24) u108 108),(R u128 (R u104 Z2886 104) 128),(R u128 (R u104 Z2886 104) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5230 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6596,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3198 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,Z4274,Z930,Z930⟩,⟨(R u29 Z1564 29),(R Z5322 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6751,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z153,Z3467,Z153,Z153⟩,⟨(R u93 Z1070 93),(R (R Z4757 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z5575,Z1799,Z1799⟩,⟨Z2628,(R Z7096 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z340,Z3735,Z340,Z340⟩,⟨Z1232,(R (R Z5073 u14 14) u78 78),Z1232,Z1232⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6104,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2794,(R Z7508 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R u76 Z543 76),Z4036,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1404,(R (R Z5150 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2241,(R Z6454 u24 24),Z2241,Z2241⟩,⟨Z2982,(R Z7702 u92 92),Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3305 128),Z35,Z35⟩,⟨Z970,Z4366,Z970,Z970⟩,⟨Z1606,Z5362,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z6811 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3531,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1124,Z4785,Z1124,Z1124⟩,⟨(R Z1839 u40 40),Z5697,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2676 u124 124),(R (R Z7121 u92 92) u108 108),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u80 Z384 80),Z3799,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1255 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2075 104),(R Z6190 u92 92),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2828,(R Z7575 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4137 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u60 Z1428 60),(R (R Z5177 u14 14) u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2304 45),(R Z6496 u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3011,(R Z7776 u108 108),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,(R Z4496 u112 112),Z998,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6849 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z259,Z3613,Z259,Z259⟩,⟨Z1148,Z4831,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5845 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2743,(R Z7216 u92 92),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1327,Z1327⟩,⟨Z2152,(R Z6268 u108 108),Z2152,Z2152⟩,⟨Z2873,(R (R Z7633 u24 24) u92 92),Z2873,Z2873⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4155 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1486 93),Z5199,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R Z6544 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1027,Z4652,Z1027,Z1027⟩,⟨Z1755,Z5525,Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R Z6987 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3647,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1184,Z4888,Z1184,Z1184⟩,⟨(R u104 Z1961 104),Z6008,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2774,Z7364,Z2774,Z2774⟩⟩,⟨⟨(R u76 Z501 76),Z3883,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1369,(R (R Z5129 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2198,(R Z6406 u92 92),Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R (R Z7667 u24 24) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z894,(R (R Z4182 u14 14) u78 78),Z894,Z894⟩,⟨(R u29 Z1502 29),(R Z5253 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R Z6644 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3232 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z4312,Z934,Z934⟩,⟨(R u29 Z1568 29),Z5331,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),Z6770,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3495,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1083 93),(R (R Z4762 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,(R Z5603 u112 112),Z1815,Z1815⟩,⟨(R u60 Z2643 60),Z7101,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3759,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1237,(R (R Z5077 u14 14) u78 78),Z1237,Z1237⟩,⟨(R u103 Z2019 103),(R Z6124 u24 24),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2808 u39 39),(R (R Z7515 u92 92) u108 108),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4122 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1409 u92 92),(R (R Z5155 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u60 Z2248 60),(R (R Z6466 u24 24) u108 108),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2992,(R (R Z7715 u92 92) u108 108),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R Z3314 u112 112) 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z4400,Z980,Z980⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5376,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6819 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3540,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1133,Z4795,Z1133,Z1133⟩,⟨Z1847,Z5710,Z1847,Z1847⟩,⟨(R Z2680 u124 124),Z7131,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3820,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨(R u93 Z1281 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2090 45),Z6212,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2832 103),(R (R Z7581 u92 92) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4142 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R (R Z6508 u92 92) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3037,(R Z7818 u108 108),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3334,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z4516,Z1005,Z1005⟩,⟨Z1712,Z5427,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z6905 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3617,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1167,Z4843,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5974,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,(R Z7250 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨Z1341,(R (R Z5115 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2159,Z6350,Z2159,Z2159⟩,⟨(R u104 Z2878 104),(R (R Z7638 u24 24) u92 92),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4163 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1490 93),Z5206,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6564,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1036 u92 92),(R Z4696 u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1760,Z5533,Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R Z7016 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z302,Z3672,Z302,Z302⟩,⟨Z1191,(R (R Z5059 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u104 Z1965 104),Z6046,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2778,(R Z7489 u24 24),Z2778,Z2778⟩⟩,⟨⟨Z524,(R (R Z3978 u14 14) u78 78),Z524,Z524⟩,⟨Z1376,(R (R Z5134 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2211,Z6416,Z2211,Z2211⟩,⟨(R u113 Z2939 113),(R (R Z7671 u24 24) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z906,(R (R Z4187 u14 14) u78 78),Z906,Z906⟩,⟨(R u29 Z1509 29),Z5271,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6660,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3242 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,Z4326,Z954,Z954⟩,⟨(R u93 Z1582 93),Z5338,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6796,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3501,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1102,(R (R Z4767 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1822,(R Z5638 u112 112),Z1822,Z1822⟩,⟨(R u60 Z2648 60),(R Z7109 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z353,Z3763,Z353,Z353⟩,⟨Z1242,(R (R Z5082 u14 14) u78 78),Z1242,Z1242⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6132,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2816 103),(R Z7532 u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z554,(R (R Z4127 u14 14) u78 78),Z554,Z554⟩,⟨Z1414,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1414,Z1414⟩,⟨(R u60 Z2256 60),(R Z6474 u24 24),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z2996 u124 124),(R Z7730 u92 92),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z4418,Z985,Z985⟩,⟨(R u80 Z1646 80),(R Z5398 u112 112),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2526 49),(R Z6826 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z4803,Z1139,Z1139⟩,⟨Z1854,Z5732,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z7143,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3825,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 Z1293 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6238,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R Z7590 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z741,(R (R Z4146 u14 14) u78 78),Z741,Z741⟩,⟨(R u29 Z1473 29),(R (R Z5188 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R Z6516 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,(R Z7825 u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u24 24),Z4546,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1734,(R Z5449 u112 112),Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6953,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z3632,Z277,Z277⟩,⟨(R Z1172 u24 24),Z4862,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1934,(R Z5984 u24 24),Z1934,Z1934⟩,⟨Z2763,(R Z7308 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3875,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1354 u92 92),(R (R Z5120 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2183 u108 108),Z6362,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u104 Z2882 104),(R Z7643 u24 24),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4167 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z5213,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z6580,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u92 92),Z4716,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1765,Z5538,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z7056 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3716,Z308,Z308⟩,⟨Z1197,(R (R Z5063 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1975,(R Z6055 u24 24),Z1975,Z1975⟩,⟨Z2782,(R Z7494 u108 108),Z2782,Z2782⟩⟩,⟨⟨Z530,Z3984,Z530,Z530⟩,⟨Z1383,(R (R Z5139 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2231,Z6430,Z2231,Z2231⟩,⟨(R u60 Z2958 60),(R Z7679 u24 24),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z921,Z4196,Z921,Z921⟩,⟨(R u93 Z1531 93),Z5297,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6678,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3195 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z927,Z4252,Z927,Z927⟩,⟨(R u29 Z1555 29),(R Z5306 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6719 u24 24),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z141,Z3463,Z141,Z141⟩,⟨(R u29 Z1051 29),(R (R Z4754 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1796 103),Z5552,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),Z7066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z3726,Z329,Z329⟩,⟨Z1229,(R (R Z5069 u14 14) u78 78),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6080,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2787,(R Z7503 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z539 76),Z4009,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1401,(R (R Z5146 u14 14) u78 78),Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R (R Z6450 u24 24) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2965,(R (R Z7690 u92 92) u108 108),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3292 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R Z4352 u112 112),Z967,Z967⟩,⟨(R u93 Z1593 93),(R Z5358 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R Z6807 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3527,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1119 u24 24),Z4777,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1833,Z5661,Z1833,Z1833⟩,⟨Z2670,(R Z7116 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3773,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1252,(R (R Z5088 u14 14) u78 78),Z1252,Z1252⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6178,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2822,(R Z7569 u24 24),Z2822,Z2822⟩⟩,⟨⟨Z564,(R (R Z4134 u14 14) u78 78),Z564,Z564⟩,⟨(R u60 Z1422 60),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2299 45),(R Z6486 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3005 60),(R Z7750 u108 108),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3323,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,Z4444,Z992,Z992⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5419,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6839,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z250,Z3591,Z250,Z250⟩,⟨Z1145,Z4819,Z1145,Z1145⟩,⟨(R Z1868 u108 108),Z5777,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2734,Z7202,Z2734,Z2734⟩⟩,⟨⟨(R u104 Z398 104),Z3832,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1316,(R (R Z5106 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2138,(R Z6250 u92 92),Z2138,Z2138⟩,⟨(R u128 Z2868 128),Z7603,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4151 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1483 29),Z5195,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6534,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3048 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,Z4608,Z1021,Z1021⟩,⟨Z1752,(R Z5516 u112 112),Z1752,Z1752⟩,⟨(R u49 Z2578 49),(R Z6976 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3641,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1180,Z4883,Z1180,Z1180⟩,⟨(R Z1948 u40 40),(R Z6002 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2771,(R Z7344 u92 92),Z2771,Z2771⟩⟩,⟨⟨Z495,Z3880,Z495,Z495⟩,⟨(R Z1359 u92 92),(R (R Z5126 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2188 u108 108),Z6382,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u49 Z2895 49),(R Z7654 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1499 93),Z5236,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,(R Z6630 u108 108),Z2382,Z2382⟩,(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3199 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,Z4278,Z931,Z931⟩,⟨(R u29 Z1565 29),Z5327,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),(R Z6752 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z154,Z3488,Z154,Z154⟩,⟨(R u93 Z1076 93),(R (R Z4758 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R Z5577 u112 112),Z1800,Z1800⟩,⟨(R u60 Z2633 60),Z7097,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3739,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1233,(R (R Z5074 u14 14) u78 78),Z1233,Z1233⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6118,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2796,(R Z7509 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R u76 Z544 76),Z4044,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1406,(R (R Z5151 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2243,(R Z6456 u24 24),Z2243,Z2243⟩,⟨Z2989,(R Z7703 u92 92),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z4368,Z971,Z971⟩,⟨(R (R Z1627 u16 16) u24 24),Z5363,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3534,Z183,Z183⟩,⟨Z1127,Z4787,Z1127,Z1127⟩,⟨(R Z1843 u40 40),(R Z5698 u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2677,(R Z7122 u92 92),Z2677,Z2677⟩⟩,⟨⟨Z385,Z3801,Z385,Z385⟩,⟨(R u29 Z1260 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u104 Z2082 104) u112 112),(R Z6192 u92 92),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u103 Z2829 103),(R Z7576 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4138 u14 14) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u60 Z1431 60),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2305 45),(R Z6498 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3012,(R Z7780 u108 108),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,Z4500,Z999,Z999⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6850,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z260,Z3614,Z260,Z260⟩,⟨Z1160,Z4836,Z1160,Z1160⟩,⟨(R u109 Z1905 109),(R Z5865 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2746,Z7218,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,(R (R Z5111 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2156,Z6272,Z2156,Z2156⟩,⟨(R u128 (R u104 Z2874 104) 128),(R (R Z7634 u24 24) u92 92),(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4156 u14 14) u78 78),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1487 93),Z5201,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6546,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1028,(R Z4676 u112 112),Z1028,Z1028⟩,⟨Z1756,Z5526,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z6992,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3649,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1186,Z4890,Z1186,Z1186⟩,⟨(R u104 Z1962 104),Z6010,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2775,Z7368,Z2775,Z2775⟩⟩,⟨⟨Z505,Z3884,Z505,Z505⟩,⟨Z1370,(R (R Z5131 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2199,(R Z6408 u92 92),Z2199,Z2199⟩,⟨(R u113 Z2928 113),(R (R Z7668 u24 24) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z900,(R (R Z4183 u14 14) u78 78),Z900,Z900⟩,⟨(R u29 Z1504 29),Z5264,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R Z6648 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3233 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,Z4314,Z936,Z936⟩,⟨(R u29 Z1569 29),Z5333,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z6793,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z164,Z3496,Z164,Z164⟩,⟨Z1091,(R (R (R Z4763 u14 14) u78 78) u112 112),Z1091,Z1091⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R u60 Z2645 60),Z7105,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3760,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1238,(R (R Z5078 u14 14) u78 78),Z1238,Z1238⟩,⟨(R u103 Z2021 103),(R Z6126 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2810 u39 39),(R Z7516 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4123 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1410 u92 92),(R (R Z5156 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 Z2250 60),(R (R Z6468 u24 24) u108 108),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2993 u124 124),(R (R Z7716 u92 92) u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z981,(R Z4404 u112 112),Z981,Z981⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5381,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,(R (R Z6822 u24 24) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z190,Z3542,Z190,Z190⟩,⟨Z1134,Z4798,Z1134,Z1134⟩,⟨Z1848,Z5711,Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R Z7138 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u104 Z389 104),Z3821,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u93 Z1286 93),(R (R (R Z5097 u14 14) u78 78) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6214,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2833 103),(R Z7582 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4143 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),(R (R (R Z5183 u14 14) u78 78) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),(R Z6510 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,(R Z7819 u108 108),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z4518,Z1009,Z1009⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R Z6947 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3618,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1169 u24 24),(R Z4844 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨Z2750,(R Z7258 u108 108),Z2750,Z2750⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1342,(R (R Z5116 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2170,(R Z6354 u24 24),Z2170,Z2170⟩,⟨Z2879,(R (R Z7639 u24 24) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4164 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1491 93),Z5207,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R Z6574 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1037 u92 92),(R Z4704 u112 112),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z7029,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z303,Z3675,Z303,Z303⟩,⟨Z1193,(R (R Z5060 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u104 Z1966 104),Z6052,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2779,(R Z7490 u92 92),Z2779,Z2779⟩⟩,⟨⟨Z525,(R (R Z3979 u14 14) u78 78),Z525,Z525⟩,⟨Z1380,(R (R Z5136 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2212,(R Z6424 u108 108),Z2212,Z2212⟩,⟨Z2942,(R Z7673 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z907,(R (R Z4188 u14 14) u78 78),Z907,Z907⟩,⟨(R u93 Z1527 93),Z5278,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z6664,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3243 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z957,Z4328,Z957,Z957⟩,⟨(R u93 Z1583 93),Z5339,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),(R Z6799 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3503,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1114,Z4768,Z1114,Z1114⟩,⟨Z1826,(R Z5645 u112 112),Z1826,Z1826⟩,⟨Z2651,(R (R Z7111 u24 24) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z354,Z3764,Z354,Z354⟩,⟨Z1245,(R (R (R Z5083 u14 14) u78 78) u112 112),Z1245,Z1245⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6136,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2817,(R Z7546 u108 108),Z2817,Z2817⟩⟩,⟨⟨Z555,(R (R Z4128 u14 14) u78 78),Z555,Z555⟩,⟨Z1415,(R (R Z5161 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u60 Z2259 60),(R Z6476 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2998 u124 124),(R Z7734 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,Z4420,Z986,Z986⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5401,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2527 49),(R Z6829 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3575,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z4806,Z1140,Z1140⟩,⟨(R u104 Z1856 104),Z5739,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2714 113),(R Z7152 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3826,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u93 Z1299 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z6242,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7598 u108 108),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z742,(R (R Z4147 u14 14) u78 78),Z742,Z742⟩,⟨(R u29 Z1474 29),(R (R Z5189 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R Z6518 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,(R Z7830 u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1015 u24 24),Z4548,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1735,Z5453,Z1735,Z1735⟩,⟨Z2574,(R Z6959 u24 24),Z2574,Z2574⟩⟩,⟨⟨Z283,Z3633,Z283,Z283⟩,⟨(R Z1173 u24 24),Z4866,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1942,(R Z5986 u92 92),Z1942,Z1942⟩,⟨Z2764,Z7323,Z2764,Z2764⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3876,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R Z1355 u92 92),(R (R Z5121 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2184 u108 108),Z6366,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 (R u104 Z2883 104) 128),(R (R Z7645 u24 24) u108 108),(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4168 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5217 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6582,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3424,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1041 u92 92),Z4720,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1787 u39 39),Z5540,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2612 113),(R Z7057 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z3718,Z314,Z314⟩,⟨Z1198,(R (R Z5064 u14 14) u78 78),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6058 u92 92),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2783,Z7495,Z2783,Z2783⟩⟩,⟨⟨Z531,Z3990,Z531,Z531⟩,⟨Z1384,(R (R Z5141 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2232,Z6436,Z2232,Z2232⟩,⟨(R u60 Z2959 60),(R Z7680 u24 24),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z922,(R Z4234 u112 112),Z922,Z922⟩,⟨(R u93 Z1533 93),(R Z5298 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2424 109),Z6682,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3196 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z928,Z4254,Z928,Z928⟩,⟨(R u29 Z1556 29),Z5317,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6736 u24 24),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z147,Z3464,Z147,Z147⟩,⟨(R u29 Z1056 29),(R (R Z4755 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1797 103),(R Z5554 u112 112),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),(R Z7083 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,Z3729,Z332,Z332⟩,⟨Z1230,(R (R Z5071 u14 14) u78 78),Z1230,Z1230⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6082,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2789,(R (R Z7505 u24 24) u108 108),Z2789,Z2789⟩⟩,⟨⟨(R u76 Z541 76),Z4010,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1402,(R (R Z5147 u14 14) u78 78),Z1402,Z1402⟩,⟨(R Z2239 u108 108),(R (R Z6451 u24 24) u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2978,(R (R Z7698 u92 92) u108 108),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3294 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z968,Z4356,Z968,Z968⟩,⟨(R u93 Z1594 93),Z5359,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6808,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z179,Z3528,Z179,Z179⟩,⟨(R Z1121 u24 24),Z4780,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,(R Z5675 u112 112),Z1834,Z1834⟩,⟨Z2673,(R Z7118 u92 92),Z2673,Z2673⟩⟩,⟨⟨(R u80 Z381 80),Z3774,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1253,(R (R Z5089 u14 14) u78 78),Z1253,Z1253⟩,⟨(R u104 Z2068 104),Z6184,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u103 Z2823 103),(R (R Z7571 u24 24) u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4135 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1424,(R (R Z5174 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u45 Z2300 45),(R Z6488 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3006 60),(R Z7752 u108 108),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3324,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,Z4466,Z993,Z993⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5420,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6841 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z251,Z3595,Z251,Z251⟩,⟨Z1146,Z4824,Z1146,Z1146⟩,⟨Z1871,Z5800,Z1871,Z1871⟩,⟨Z2737,(R Z7204 u92 92),Z2737,Z2737⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3835,(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1321,(R (R Z5108 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2150,(R Z6252 u92 92),Z2150,Z2150⟩,⟨(R u128 Z2871 128),(R Z7612 u108 108),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4152 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1484 93),Z5196,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6536,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1022,Z4616,Z1022,Z1022⟩,⟨Z1753,Z5521,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R Z6977 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3642,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1181,Z4885,Z1181,Z1181⟩,⟨(R Z1950 u40 40),(R Z6004 u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2772,(R Z7355 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z499 76),Z3881,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1360,(R (R Z5127 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2189,(R Z6402 u24 24),Z2189,Z2189⟩,⟨Z2916,(R Z7656 u24 24),Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4174 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,(R Z5242 u112 112),Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6632 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z4286,Z932,Z932⟩,⟨(R u29 Z1566 29),Z5328,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),(R Z6753 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z160,Z3489,Z160,Z160⟩,⟨(R u93 Z1077 93),(R (R Z4759 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),(R Z5580 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2637 60),Z7098,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3756,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1234,(R (R Z5075 u14 14) u78 78),Z1234,Z1234⟩,⟨(R u103 Z2015 103),Z6120,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2802,(R Z7510 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R u76 Z545 76),Z4046,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1407 u92 92),(R (R (R Z5152 u14 14) u78 78) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 Z2245 60),(R Z6458 u24 24),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2990,(R (R Z7712 u92 92) u108 108),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R Z3312 u124 124) 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,Z4377,Z972,Z972⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5368 u112 112),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z6813,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3536,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1128,Z4789,Z1128,Z1128⟩,⟨(R Z1844 u40 40),(R Z5700 u112 112),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2678 u124 124),(R Z7126 u92 92),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u104 Z386 104),Z3813,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u29 Z1266 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,(R Z6208 u108 108),Z2083,Z2083⟩,⟨(R u103 Z2830 103),(R Z7578 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z618,(R (R Z4139 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1434 u12 12),(R (R Z5179 u14 14) u78 78),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2312 45),(R Z6500 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3016,Z7785,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3331,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z4510,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6863 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,Z3615,Z263,Z263⟩,⟨Z1161,Z4839,Z1161,Z1161⟩,⟨(R u109 Z1906 109),(R Z5868 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2747,(R (R Z7227 u24 24) u92 92),Z2747,Z2747⟩⟩,⟨⟨(R u65 Z446 65),Z3863,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,(R (R Z5113 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2157,Z6274,Z2157,Z2157⟩,⟨(R u104 Z2876 104),(R (R (R Z7636 u24 24) u92 92) u108 108),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z776,(R (R Z4161 u14 14) u78 78),Z776,Z776⟩,⟨(R u93 Z1488 93),(R Z5203 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6548,Z2329,Z2329⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3393,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z4692,Z1031,Z1031⟩,⟨Z1757,(R Z5527 u112 112),Z1757,Z1757⟩,⟨(R u49 Z2589 49),(R Z6994 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3651,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1187,(R (R Z5057 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u104 Z1963 104),Z6024,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2776,(R Z7377 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R Z510 u78 78),Z3885,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1374,(R (R Z5132 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R (R Z7669 u24 24) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z901,(R (R Z4184 u14 14) u78 78),Z901,Z901⟩,⟨(R u29 Z1505 29),Z5266,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6654,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3234 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,Z4316,Z941,Z941⟩,⟨(R u93 Z1580 93),(R Z5335 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R Z6794 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3498,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1095,(R (R Z4764 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1820,Z5610,Z1820,Z1820⟩,⟨(R u60 Z2646 60),(R (R Z7107 u24 24) u92 92),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3761,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1239,(R (R Z5079 u14 14) u78 78),Z1239,Z1239⟩,⟨(R u103 Z2022 103),(R Z6128 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2813 u39 39),(R Z7517 u92 92),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z550,(R (R Z4124 u14 14) u78 78),Z550,Z550⟩,⟨(R Z1411 u92 92),(R (R Z5158 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2253,(R Z6470 u24 24),Z2253,Z2253⟩,⟨(R Z2994 u124 124),(R Z7721 u92 92),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,Z4408,Z983,Z983⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5385 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6823 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3564,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1135,Z4800,Z1135,Z1135⟩,⟨(R u104 Z1850 104),(R Z5720 u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2705,Z7139,Z2705,Z2705⟩⟩,⟨⟨(R u80 Z390 80),Z3823,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1287 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z6220,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2835,(R Z7583 u92 92),Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4144 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1471 29),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),(R Z6512 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,(R Z7820 u108 108),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z87,Z3337,Z87,Z87⟩,⟨(R Z1010 u24 24),Z4520,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1727,Z5441,Z1727,Z1727⟩,⟨(R u113 Z2556 113),(R Z6948 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3619,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1170 u24 24),Z4845,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1930,Z5980,Z1930,Z1930⟩,⟨Z2754,(R Z7272 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,⟨Z1351,(R (R Z5117 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2179,(R Z6356 u24 24),Z2179,Z2179⟩,⟨(R u128 (R u104 Z2880 104) 128),(R (R Z7640 u24 24) u92 92),(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R Z4165 u14 14) u78 78),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨(R u93 Z1492 93),Z5211,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),(R Z6576 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3399,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1038,(R Z4706 u112 112),Z1038,Z1038⟩,⟨Z1762,Z5536,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R Z7041 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z305,Z3679,Z305,Z305⟩,⟨Z1195,(R (R Z5061 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1967,(R Z6053 u24 24),Z1967,Z1967⟩,⟨Z2780,Z7491,Z2780,Z2780⟩⟩,⟨⟨Z528,(R (R Z3980 u14 14) u78 78),Z528,Z528⟩,⟨Z1381,(R (R Z5137 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2229,Z6426,Z2229,Z2229⟩,⟨Z2946,(R Z7675 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z908,Z4192,Z908,Z908⟩,⟨(R u93 Z1528 93),Z5292,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z6668,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3244 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z4332,Z959,Z959⟩,⟨(R u93 Z1590 93),Z5345,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z173,Z3505,Z173,Z173⟩,⟨(R Z1116 u24 24),Z4770,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1827,(R Z5646 u112 112),Z1827,Z1827⟩,⟨Z2661,(R Z7112 u24 24),Z2661,Z2661⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3765,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1248,(R (R Z5084 u14 14) u78 78),Z1248,Z1248⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6146,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u103 Z2819 103),Z7559,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z556,(R (R Z4130 u14 14) u78 78),Z556,Z556⟩,⟨(R u60 Z1417 60),(R (R Z5163 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2264 u12 12),(R Z6478 u24 24),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2999,Z7735,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,Z4422,Z988,Z988⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5408 u112 112),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2528 49),(R (R Z6832 u92 92) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3579,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,Z4814,Z1142,Z1142⟩,⟨(R u104 Z1857 104),Z5741,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2719 113),(R Z7156 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u104 Z395 104),Z3827,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1304,(R (R Z5103 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u109 Z2128 109),Z6244,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z7599,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4148 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R Z6520 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3045,Z7835,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,Z4556,Z1016,Z1016⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨Z2575,(R (R Z6971 u24 24) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z285,Z3635,Z285,Z285⟩,⟨Z1175,Z4869,Z1175,Z1175⟩,⟨Z1943,(R Z5988 u92 92),Z1943,Z1943⟩,⟨Z2768,(R (R Z7332 u24 24) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z483 u12 12),Z3877,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1356 u92 92),(R (R (R Z5122 u14 14) u78 78) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2185 u108 108),Z6368,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 Z2884 128),(R Z7646 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),Z5223,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z6584,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3427,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,(R (R Z4751 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1788 u39 39),Z5541,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),Z7059,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,Z3719,Z321,Z321⟩,⟨Z1199,(R (R Z5066 u14 14) u78 78),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z6060 u92 92),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2784,Z7496,Z2784,Z2784⟩⟩,⟨⟨Z532,Z3996,Z532,Z532⟩,⟨Z1385,(R (R Z5142 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2235,Z6440,Z2235,Z2235⟩,⟨(R u60 Z2961 60),(R Z7683 u24 24),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z923,(R Z4236 u112 112),Z923,Z923⟩,⟨(R u93 Z1535 93),Z5302,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6684,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3180 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37688 ok37688)
