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
private def s27257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548880) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 131955757547606) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770662473870) (lf 108864805060676) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1990771)) (node (node (lf 40134926016521) (lf 963877533244899358) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702322573461) (lf 7379508369780556333096) (lf 134702322573461) (lf 134702322573461)) (lf 122060556353738) (lf 140204310323383)) (node (node (lf 30238650327059) (lf 1144013269854748688) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107757) (lf 7527172400960118521908) (lf 8389107757) (lf 8389107757)) (lf 7315693605) (lf 3326217)) (node (node (lf 125906229502117) (lf 98967723868206) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 6124994650483552600078) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 68726792478797) (lf 3375437))) (node (node (node (lf 1335435) (lf 13087637548) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 7379454321087469649950) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 1933420) (lf 16309215443) (lf 16309215443)) (lf 68727329169461)) (node (node (lf 11476787339) (lf 1135014320159031342) (lf 11476787339) (lf 11476787339)) (node (lf 7986405399) (lf 9150539916047970631720) (lf 7986405399) (lf 7986405399)) (lf 8523620447) (lf 136905708437736)) (node (node (lf 12282159239) (lf 1144030862041055248) (lf 12282159239) (lf 12282159239)) (node (lf 4228243487) (lf 8855355995265201438784) (lf 4228243487) (lf 4228243487)) (lf 7047274535) (lf 3490079)) (node (node (lf 88859811120682653817520134) (lf 116560312827956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 8560181040999756775438) (lf 13490512069) (lf 13490512069)) (lf 139104396091621) (lf 3408225))) (node (node (node (lf 13221568645) (lf 13423108168) (lf 13221568645) (lf 13221568645)) (node (lf 16174669997) (lf 7084360459103108497438) (lf 16174669997) (lf 16174669997)) (lf 1098999269653364884) (lf 139104664461525)) (node (node (lf 25840603766799) (lf 12080021520) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 9150485875051465343020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 193520556818524) (lf 139104060407996)) (node (node (lf 1288081174635470870) (lf 123155906297886) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581245) (lf 9298276029010826690656) (lf 1581245) (lf 1581245)) (lf 1908841) (lf 3391789)) (node (node (lf 2751782921) (lf 139650191573046) (lf 2751782921) (lf 2751782921)) (node (lf 1663115) (lf 134150351650836) (lf 1663115) (lf 1663115)) (lf 69826572574823) (lf 3244399))) (node (node (node (lf 4764917767) (lf 15033172035) (lf 4764917767) (lf 4764917767)) (node (lf 7717953587) (lf 9150593953745941037086) (lf 7717953587) (lf 7717953587)) (lf 1108007568553951382) (lf 69826975162455)) (node (node (lf 12013723795) (lf 783718697226534928) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 9150449847353957941294) (lf 516139) (lf 516139)) (lf 1876131) (lf 3187075)) (node (node (lf 1400995) (lf 136350717116456) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 8560036922513145774088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136905372803241) (lf 3408193)) (node (node (lf 15637749897) (lf 138551887888456) (lf 15637749897) (lf 15637749897)) (node (lf 15906480269) (lf 107763145932836) (lf 15906480269) (lf 15906480269)) (lf 16040911023) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 131954482479120) (lf 548883) (lf 548883)) (node (lf 11068532865973856059404) (lf 131956428636256) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1843401) (lf 130855037943876) (lf 1843401) (lf 1843401)) (lf 16443662547)) (node (node (lf 11342520455) (lf 1144003926154002462) (lf 11342520455) (lf 11342520455)) (node (lf 134702322458773) (lf 9297969753449839362088) (lf 134702322458773) (lf 134702322458773)) (lf 8389402717) (lf 9372063017957968363702)) (node (node (lf 47832447049751) (lf 1135007169977434128) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 8265060178308352278580) (lf 12685058221) (lf 12685058221)) (lf 16443580645) (lf 3408145)) (node (node (lf 8412526040113757855906) (lf 112161863598126) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503909063) (lf 6125057700878335901710) (lf 15503909063) (lf 15503909063)) (lf 68727060930637) (lf 3539277))) (node (node (node (lf 7158066364012550996100) (lf 13087653934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 8855193846986918133790) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 134155988795496) (lf 1744981) (lf 1744981)) (lf 139104933028083)) (node (node (lf 42332338626571) (lf 1008913530995081268) (lf 42332338626571) (lf 42332338626571)) (node (lf 93696104730988573316399126) (lf 9371954888128416448552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8523603999) (lf 16712106216)) (node (node (lf 118208171532435) (lf 1144050653250650128) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 8265096220299510841420) (lf 12953575599) (lf 12953575599)) (lf 7986798631) (lf 3260709)) (node (node (lf 100616656707719) (lf 136351522422836) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512009) (lf 135249460641806) (lf 13490512009) (lf 13490512009)) (lf 139104127590605) (lf 3514795))) (node (node (node (lf 11074183301) (lf 13690830915) (lf 11074183301) (lf 11074183301)) (node (lf 12953428137) (lf 9371756724247253647390) (lf 12953428137) (lf 12953428137)) (lf 1761367) (lf 9298276040563618513108)) (node (node (lf 11745222795) (lf 13690830864) (lf 11745222795) (lf 11745222795)) (node (lf 4362526761) (lf 9371954890327439704108) (lf 4362526761) (lf 4362526761)) (lf 23623114844) (lf 1720444884563640382)) (node (node (lf 14966579351) (lf 139648580960286) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 8559919828922833928200) (lf 680003) (lf 680003)) (lf 62129453998121) (lf 3408175)) (node (node (lf 7046766629) (lf 117660629778496) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 7305793441184017317910) (lf 59928551661581) (lf 59928551661581)) (lf 13503521126143666995246) (lf 3441009))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (node (lf 12282388627) (lf 7527046293573482151976) (lf 12282388627) (lf 12282388627)) (lf 778333) (lf 136905775538391)) (node (node (lf 46732801122323) (lf 918828887084204048) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548467) (lf 9371864819434403758126) (lf 1548467) (lf 1548467)) (lf 1892515) (lf 3260675)) (node (node (lf 55528357437477) (lf 98967589650476) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377247941) (lf 1114120) (lf 125908377247941) (lf 125908377247941)) (lf 8855486620552901755048) (lf 3522881)) (node (node (lf 3020251147) (lf 123158993305676) (lf 3020251147) (lf 3020251147)) (node (lf 1958091) (lf 108862657576996) (lf 1958091) (lf 1958091)) (lf 62129856946281) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 10603749406) (lf 1204357) (lf 1204357)) (node (lf 15906218155) (lf 136355548954736) (lf 15906218155) (lf 15906218155)) (node (lf 16175079629) (lf 130855172161606) (lf 16175079629) (lf 16175079629)) (lf 1108019665060905138)) (node (node (lf 13490266249) (lf 918826693899681832) (lf 13490266249) (lf 13490266249)) (node (lf 1098977826827436180) (lf 8265006128515753967656) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101305045) (lf 9372058511608756486326)) (node (node (lf 10256777044238822162438) (lf 1144019866924613648) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3277077)) (node (node (lf 1368103) (lf 131953073193006) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8560036925811680657422) (lf 1646665) (lf 1646665)) (lf 68726792429613) (lf 3359063))) (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 6420241643651337650206) (lf 12819226791) (lf 12819226791)) (lf 12544308438262509879316) (lf 139104664576181)) (node (node (lf 112711552835717) (lf 1116992774085738550) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 7379508371979579588652) (lf 105015642742935) (lf 105015642742935)) (lf 1827031) (lf 1711436585662906428)) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 8855401037858544992332) (lf 12819292319) (lf 12819292319)) (lf 15638257863) (lf 3211559)) (node (node (lf 6715398561535624495238) (lf 109963377180726) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012041) (lf 7305793440084505690132) (lf 15638012041) (lf 15638012041)) (lf 9298240007368016167116) (lf 3228003))) (node (node (node (lf 1105927) (lf 14227767363) (lf 1105927) (lf 1105927)) (node (lf 105564794618024) (lf 8265042151815214858270) (lf 105564794618024) (lf 105564794618024)) (lf 12617996332616565440534) (lf 9298276040562678857908)) (node (node (lf 11745353871) (lf 16107044880) (lf 11745353871) (lf 11745353871)) (node (lf 8120705077) (lf 8264961095818015064110) (lf 8120705077) (lf 8120705077)) (lf 942183) (lf 140204310388959)) (node (node (lf 1843393) (lf 100066832859176) (lf 1843393) (lf 1843393)) (node (lf 1728707) (lf 81372987424776) (lf 1728707) (lf 1728707)) (lf 136905372803303) (lf 3178809)) (node (node (lf 11342766245) (lf 138551351017536) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285601153036) (lf 8707754997987748134934) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16175194343) (lf 3277173))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412501) (lf 7379481348182792060968) (lf 64324987412501) (lf 64324987412501)) (lf 680011) (lf 140204444672183)) (node (node (lf 14295408787) (lf 864786790262095888) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 9371954891426951331886) (lf 1466539) (lf 1466539)) (lf 1990851) (lf 3457285)) (node (node (lf 88255274414891845003001860) (lf 112161729380396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 6124958620587021942796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 3162439)) (node (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 1630351) (lf 107763280150566) (lf 1630351) (lf 1630351)) (lf 202317723697256) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (node (lf 15906218125) (lf 139654620758136) (lf 15906218125) (lf 15906218125)) (node (lf 5704933395) (lf 8781695123058330501190) (lf 5704933395) (lf 5704933395)) (lf 68727597867093)) (node (node (lf 2885787659) (lf 810742501865848876) (lf 2885787659) (lf 2885787659)) (node (lf 3691405351) (lf 9371846801737359360040) (lf 3691405351) (lf 3691405351)) (lf 16980353229) (lf 8121131113)) (node (node (lf 14429642899) (lf 1135019264605519888) (lf 14429642899) (lf 14429642899)) (node (lf 8523358271) (lf 9298167919530025418806) (lf 8523358271) (lf 8523358271)) (lf 15369543845) (lf 3359007)) (node (node (lf 30239724199943) (lf 100067638165556) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 107761669537806) (lf 57729259970569) (lf 57729259970569)) (lf 132507057873069) (lf 3359067))) (node (node (node (lf 78582687194285503361908741) (lf 12885426211) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 131403384938639) (lf 8264925058224903012382) (lf 131403384938639) (lf 131403384938639)) (lf 121510330671253) (lf 139104933028021)) (node (node (lf 112161729912964) (lf 10603446288) (lf 112161729912964) (lf 112161729912964)) (node (lf 1107989974220161190) (lf 8264961094718503436332) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1826975) (lf 139104664527037)) (node (node (lf 10067542152) (lf 109961766567966) (lf 10067542152) (lf 10067542152)) (node (lf 17114325151) (lf 9371954912317672259668) (lf 17114325151) (lf 17114325151)) (lf 16577781959) (lf 3424553)) (node (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679563) (lf 9002902902068126203924) (lf 1679563) (lf 1679563)) (lf 9298240007367613317292) (lf 3211625))) (node (node (node (lf 4764803079) (lf 14362001475) (lf 4764803079) (lf 4764803079)) (node (lf 131954281644200) (lf 9298113863140357341214) (lf 131954281644200) (lf 131954281644200)) (lf 135804653068487) (lf 69827109511255)) (node (node (lf 149534722342920) (lf 756691601501437968) (lf 149534722342920) (lf 149534722342920)) (node (lf 1405189058061565992) (lf 7527136368864564609070) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 1892581) (lf 140204243140798)) (node (node (lf 352291) (lf 116559507521576) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 8560027915313891016712) (lf 55531042086981) (lf 55531042086981)) (lf 136904835899593) (lf 3391803)) (node (node (lf 128104447402121) (lf 117661166649416) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480325) (lf 127553416003606) (lf 15906480325) (lf 15906480325)) (lf 140203773485231) (lf 3309943))) (node (node (node (lf 22541129293831) (lf 16913031292) (lf 22541129293831) (lf 22541129293831)) (node (lf 64325524299797) (lf 8855220874082240544808) (lf 64325524299797) (lf 64325524299797)) (lf 1810635) (lf 140204310421719)) (node (node (lf 14295670933) (lf 918833285130780688) (lf 14295670933) (lf 14295670933)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (lf 7852597349) (lf 3178761)) (node (node (lf 125905692598437) (lf 131952938975276) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 8560036924712169029644) (lf 1630279) (lf 1630279)) (lf 16040943787) (lf 3424585)) (node (node (lf 15771984011) (lf 136353669906516) (lf 15771984011) (lf 15771984011)) (node (lf 13624729743) (lf 127554489745446) (lf 13624729743) (lf 13624729743)) (lf 16175177961) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 1597456) (lf 155655) (lf 155655)) (node (lf 11068316684945203691532) (lf 136353804124246) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679561) (lf 127556503011396) (lf 1679561) (lf 1679561)) (lf 7986913395)) (node (node (lf 9740061023700435124228) (lf 1008895937332641822) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915996881045) (lf 7822230227550390878248) (lf 103915996881045) (lf 103915996881045)) (lf 1810525) (lf 140204310192311)) (node (node (lf 47830836371475) (lf 864791188308672528) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559221) (lf 7896107282434980642868) (lf 12953559221) (lf 12953559221)) (lf 7852564517) (lf 3244303)) (node (node (lf 125905692565637) (lf 100067235512366) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430052551) (lf 7305586271203111387150) (lf 14430052551) (lf 14430052551)) (lf 68726792478765) (lf 3391821))) (node (node (node (lf 1597579) (lf 11677319203) (lf 1597579) (lf 1597579)) (node (lf 11142112669538808283150) (lf 7527028273677414498334) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 1949806) (lf 14430134419) (lf 14430134419)) (lf 112434676557187077582258228)) (node (node (lf 909820592747806859) (lf 1144009973803499566) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 30239992635415) (lf 9298113868637915480104) (lf 30239992635415) (lf 30239992635415)) (lf 6510338079) (lf 16712122612)) (node (node (lf 14429642887) (lf 1117024657037197328) (lf 14429642887) (lf 14429642887)) (node (lf 8523341871) (lf 8855392024062220468288) (lf 8523341871) (lf 8523341871)) (lf 7986864231) (lf 3522847)) (node (node (lf 88859811120685952352403462) (lf 117659824472116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 8707754993589701623822) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823917) (lf 3440993))) (node (node (node (lf 10000375941) (lf 13422362691) (lf 10000375941) (lf 10000375941)) (node (lf 12953444521) (lf 8264952079822667284510) (lf 12953444521) (lf 12953444521)) (lf 1098995421161226388) (lf 139104664461493)) (node (node (lf 9961448974183116652550) (lf 12214255632) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362526773) (lf 8265060173910305767468) (lf 4362526773) (lf 4362526773)) (lf 193520556818524) (lf 1139544861982818492)) (node (node (lf 1288081174635470862) (lf 131951999451166) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 565315) (lf 9372081019704308629600) (lf 565315) (lf 565315)) (lf 66528037642341) (lf 3457325)) (node (node (lf 7046766631) (lf 109964048269376) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 7305649325995941199894) (lf 1679437) (lf 1679437)) (lf 69826572574767) (lf 3285391))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 9371954882630858309662) (lf 12282405043) (lf 12282405043)) (lf 1108003719927611542) (lf 69826975031351)) (node (node (lf 14161207443) (lf 1080956277062172688) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 9298023799943902789678) (lf 417835) (lf 417835)) (lf 1925351) (lf 3195139)) (node (node (lf 1466531) (lf 138549740404776) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 91268592222216) (lf 117111747322053) (lf 117111747322053)) (lf 136904835670185) (lf 3440961)) (node (node (lf 1044928033423917192) (lf 139651399532616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629957) (lf 107763145932836) (lf 130306960629957) (lf 130306960629957)) (lf 17114718383) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856010252) (lf 136354475212896) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1974473) (lf 134153572876356) (lf 1974473) (lf 1974473)) (lf 16577880275)) (node (node (lf 13490004103) (lf 1144021518340046878) (lf 13490004103) (lf 13490004103)) (node (lf 846776247694688404) (lf 7379517376979811090472) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241820749) (lf 9372063017957968232630)) (node (node (lf 10256632915856606773254) (lf 1144014369366392848) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091061) (lf 8855355988668131672116) (lf 16980091061) (lf 16980091061)) (lf 15638241477) (lf 3457297)) (node (node (lf 8412490009117514285188) (lf 116559910174766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430036103) (lf 7305649321597894688782) (lf 14430036103) (lf 14430036103)) (lf 68727060930605) (lf 3391829))) (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 9150341752166807830558) (lf 11745452199) (lf 11745452199)) (node (lf 64327135043605) (lf 135255500439656) (lf 64327135043605) (lf 64327135043605)) (lf 136905641320661)) (node (node (lf 24740152582149) (lf 1116991674574110772) (lf 24740152582149) (lf 24740152582149)) (node (lf 100617327796375) (lf 9298239969427482083368) (lf 100617327796375) (lf 100617327796375)) (lf 15101321431) (lf 2072701)) (node (node (lf 118209782145171) (lf 1144052852273938448) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575583) (lf 8855392030659290234956) (lf 12953575583) (lf 12953575583)) (lf 6912794663) (lf 3309861)) (node (node (lf 127005875314855) (lf 138550545711156) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 1163278) (lf 128106595147913) (lf 128106595147913)) (lf 139104127590573) (lf 3539297))) (node (node (node (lf 13221666949) (lf 13691805772) (lf 13221666949) (lf 13221666949)) (node (lf 16174653609) (lf 8264961087021922041886) (lf 16174653609) (lf 16174653609)) (lf 65426781003799) (lf 9298276040563618382004)) (node (node (lf 96217938911367) (lf 14227767312) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120705079) (lf 9150666019036560490540) (lf 8120705079) (lf 8120705079)) (lf 1843421) (lf 1720444884563509310)) (node (node (lf 999903581552427150) (lf 94569274638376) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 6124958618387998687240) (lf 1614019) (lf 1614019)) (lf 66527500509225) (lf 3457327)) (node (node (lf 57727112224777) (lf 123158187999296) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285601153092) (lf 107762206408726) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 140203907735787) (lf 3457393))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (node (lf 16308953267) (lf 8855211866882985787432) (lf 16308953267) (lf 16308953267)) (lf 761939) (lf 136905775538359)) (node (node (lf 46732801122309) (lf 1080958476085461008) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548459) (lf 8265105211006091182126) (lf 1548459) (lf 1548459)) (lf 1990891) (lf 3293443)) (node (node (lf 29140078338053) (lf 100067101294636) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289221) (lf 127552476479496) (lf 117111747289221) (lf 117111747289221)) (lf 9150666052579047833768) (lf 3547567)) (node (node (lf 7181033515) (lf 131955086458956) (lf 7181033515) (lf 7181033515)) (node (lf 1663119) (lf 135250937036836) (lf 1663119) (lf 1663119)) (lf 1657386792662171752) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 13087522846) (lf 1335429) (lf 1335429)) (node (lf 12684992677) (lf 138554572243056) (lf 12684992677) (lf 12684992677)) (node (lf 131956429390024) (lf 134153707094086) (lf 131956429390024) (lf 131956429390024)) (lf 2007157)) (node (node (lf 900812293645844612) (lf 1008898686447255592) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857884217955877012) (lf 8855301938875533361192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16980386013) (lf 2039929)) (node (node (lf 10256777044239291965446) (lf 954875276826345488) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592311) (lf 9371810780636921724982) (lf 4362592311) (lf 4362592311)) (lf 15906676901) (lf 3211543)) (node (node (lf 30239724216359) (lf 136351119769646) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 8707610878401625505806) (lf 57729259987013) (lf 57729259987013)) (lf 68726792233005) (lf 3424599))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 11745419407) (lf 8264916051025648255006) (lf 11745419407) (lf 11745419407)) (lf 134704470319301) (lf 134706483601589)) (node (node (lf 94567463469188) (lf 900827140743299136) (lf 94567463469188) (lf 94567463469188)) (node (lf 135802505322663) (lf 7822230229749414133804) (lf 135802505322663) (lf 135802505322663)) (lf 17114587351) (lf 1711436585126035516)) (node (node (lf 1237141) (lf 98966650126366) (lf 1237141) (lf 1237141)) (node (lf 17114325175) (lf 9371954907919625748556) (lf 17114325175) (lf 17114325175)) (lf 15638257831) (lf 3260711)) (node (node (lf 8486322024707362447522) (lf 112162400469046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044945627757707400) (lf 107762072190996) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298240007368016167084) (lf 3309923))) (node (node (node (lf 1006706695) (lf 14228676692) (lf 1006706695) (lf 1006706695)) (node (lf 131953073684648) (lf 8265060166213724373022) (lf 131953073684648) (lf 131953073684648)) (lf 12618104422856248672278) (lf 2023543)) (node (node (lf 783713206178758790) (lf 16643981328) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8120606761) (lf 9150404811357684154414) (lf 8120606761) (lf 8120606761)) (lf 843843) (lf 140204310388927)) (node (node (lf 15033958558) (lf 105564391079976) (lf 15033958558) (lf 15033958558)) (node (lf 1613893) (lf 6124994647185017716744) (lf 1613893) (lf 1613893)) (lf 136904835915977) (lf 3211577)) (node (node (lf 128104447402149) (lf 139650862661696) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601103884) (lf 8781541974282720559126) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 17114734831) (lf 3342709))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (node (lf 3557072917) (lf 7527055300772736909352) (lf 3557072917) (lf 3557072917)) (lf 1558297154291384394) (lf 136905775440087)) (node (node (lf 117110136283283) (lf 954858784151683088) (lf 117110136283283) (lf 117110136283283)) (node (lf 104466222563498) (lf 9372026949020989390894) (lf 104466222563498) (lf 104466222563498)) (lf 1990819) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 116559775957036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 6125057699778824273932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726091) (lf 3260743)) (node (node (lf 15772000427) (lf 117661971955796) (lf 15772000427) (lf 15772000427)) (node (lf 1826959) (lf 107763280150566) (lf 1826959) (lf 1826959)) (lf 132507192107241) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 139654889193596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 127556637229126) (lf 14430150867) (lf 14430150867)) (lf 68727597867061)) (node (node (lf 5033287691) (lf 1135014320024813612) (lf 5033287691) (lf 5033287691)) (node (lf 4228309031) (lf 8265060171711282511912) (lf 4228309031) (lf 4228309031)) (lf 1135030266232471756) (lf 1693419988264583272)) (node (node (lf 10671546503) (lf 1144026463994478608) (lf 10671546503) (lf 10671546503)) (node (lf 4228309039) (lf 9371954895824997842998) (lf 4228309039) (lf 4228309039)) (lf 1892455) (lf 3408159)) (node (node (lf 56628540203047) (lf 105565196386356) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477237857281687620) (lf 8560172033800502018062) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 139104127639757) (lf 3391835))) (node (node (node (lf 9463472261) (lf 12886237248) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 8855220868584682405918) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134704470204565) (lf 136905641205973)) (node (node (lf 1171471) (lf 11274616848) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 9150404810258172526636) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 17114587295) (lf 139104597410012)) (node (node (lf 1302559) (lf 112160789856286) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9150666041026793046100) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 3244331)) (node (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 108861583835156) (lf 15772262603) (lf 15772262603)) (lf 1957999) (lf 3342697))) (node (node (node (lf 1543626759) (lf 14362894422) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 8265105202209998159902) (lf 1466419) (lf 1466419)) (lf 135804116066455) (lf 69827109511223)) (node (node (lf 149534722326536) (lf 783713199668314128) (lf 149534722326536) (lf 149534722326536)) (node (lf 1405189058732654632) (lf 7822284274044454305838) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 1925349) (lf 140203706269886)) (node (node (lf 417827) (lf 117659019165736) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 90169080578056) (lf 46734412128261) (lf 46734412128261)) (lf 136904835899561) (lf 3506491)) (node (node (lf 11342749833) (lf 123158724870216) (lf 11342749833) (lf 11342749833)) (node (lf 13758931085) (lf 1228822) (lf 13758931085) (lf 13758931085)) (lf 16040943791) (lf 3424633))) (node (node (node (lf 40133315338247) (lf 17046986878) (lf 40133315338247) (lf 40133315338247)) (node (lf 64324987297813) (lf 9150368779262130241576) (lf 64324987297813) (lf 64324987297813)) (lf 1827027) (lf 140204310421687)) (node (node (lf 117110136283269) (lf 954862082686615568) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 8265006135112823734324) (lf 8389140541) (lf 8389140541)) (lf 7047258181) (lf 3211529)) (node (node (lf 99517145063557) (lf 136350985551916) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 107761535320076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1071986469458493610) (lf 3457353)) (node (node (lf 8633859947400709554314) (lf 138552693194836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681615) (lf 1359910) (lf 16040681615) (lf 16040681615)) (lf 16175177961) (lf 3506559))))) (node (node (node (node (node (lf 286727) (lf 107212987154448) (lf 286727) (lf 286727)) (node (lf 11068532865973856059428) (lf 138552827412566) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1843405) (lf 1605700) (lf 1843405) (lf 1843405)) (lf 7852679251)) (node (node (lf 79791760605864921497911300) (lf 1008913529518686238) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702859460773) (lf 8264952085320225423400) (lf 134702859460773) (lf 134702859460773)) (lf 6510321749) (lf 135805189939383)) (node (node (lf 47832446984211) (lf 954863182198259728) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559213) (lf 9298059832039456702516) (lf 12953559213) (lf 12953559213)) (lf 6778560549) (lf 3293455)) (node (node (lf 125906229436549) (lf 105564793733166) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503794375) (lf 82472901722126) (lf 15503794375) (lf 15503794375)) (lf 62129722662989) (lf 3457357))) (node (node (node (lf 1335443) (lf 11678277678) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852390) (lf 7822176178857304195102) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309182611) (lf 1998964) (lf 16309182611) (lf 16309182611)) (lf 112434528969722038816768052)) (node (node (lf 1155085) (lf 819754099167117364) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 8855446054063609479208) (lf 65424633258023) (lf 65424633258023)) (lf 8523604055) (lf 136905708437736)) (node (node (lf 14429905047) (lf 1135039055815114768) (lf 14429905047) (lf 14429905047)) (node (lf 8523341855) (lf 9371954901322555981888) (lf 8523341855) (lf 8523341855)) (lf 7449927751) (lf 3178789)) (node (node (lf 100617059377319) (lf 123157382692916) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 9076689875064563744782) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091597) (lf 3473761))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (node (lf 16174669993) (lf 8855247890182446678046) (lf 16174669993) (lf 16174669993)) (lf 9003002017000365523092) (lf 139104664330421)) (node (node (lf 96217938911371) (lf 12885426192) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421737) (lf 8265096202707324796972) (lf 3691421737) (lf 3691421737)) (lf 193520556818524) (lf 2089087)) (node (node (lf 10551960982613777367054) (lf 136350046027806) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 9298276037806919712880) (lf 581699) (lf 581699)) (lf 66528037642313) (lf 3522861)) (node (node (lf 57727112241161) (lf 112163071557696) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 90170020102166) (lf 42336231399437) (lf 42336231399437)) (lf 69826438324271) (lf 3375473))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 9150666011339979096094) (lf 12148170899) (lf 12148170899)) (lf 1108007568553853078) (lf 113039213253971786519593014)) (node (node (lf 945853788350218387) (lf 1144006672784883728) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1414164371881738282) (lf 9371810776238875213870) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1990887) (lf 3219847)) (node (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 107761266884616) (lf 117111478853765) (lf 117111478853765)) (lf 9150666052579048063176) (lf 3473729)) (node (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 108862657576996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9372026984762366017710) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 139651063988240) (lf 1106053) (lf 1106053)) (node (lf 11611234469) (lf 138553498501216) (lf 11611234469) (lf 11611234469)) (node (lf 1974497) (lf 135253084520516) (lf 1974497) (lf 1974497)) (lf 16577880243)) (node (node (lf 11342520453) (lf 774711505823563816) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675319574692) (lf 8264961092519480180776) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 8389369941) (lf 9150697582724241866934)) (node (node (lf 10256777031044682629126) (lf 918839882200645648) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980091053) (lf 8855392017465150701620) (lf 16980091053) (lf 16980091053)) (lf 15638241445) (lf 3522833)) (node (node (lf 8412526037914533249156) (lf 117659421818926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503777927) (lf 7305658328797149446158) (lf 15503777927) (lf 15503777927)) (lf 62129722466349) (lf 3424597))) (node (node (node (lf 872488965) (lf 12080930868) (lf 872488965) (lf 872488965)) (node (lf 11745452175) (lf 9297915704756752678942) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262509879364) (lf 135255903092846) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 136905641320629)) (node (node (lf 42334217707533) (lf 864791194952532022) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968418983) (lf 9298275998224501112872) (lf 135801968418983) (lf 135801968418983)) (lf 1843423) (lf 1711436585663037532)) (node (node (lf 100615985488007) (lf 92369580261406) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114341567) (lf 9298113888429124780108) (lf 17114341567) (lf 17114341567)) (lf 16040927463) (lf 3326245)) (node (node (lf 100617059360903) (lf 139650057355316) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012101) (lf 127552879132686) (lf 15638012101) (lf 15638012101)) (lf 130307497500845) (lf 3162467))) (node (node (node (lf 13221798021) (lf 14227767331) (lf 13221798021) (lf 13221798021)) (node (lf 16174817453) (lf 9150404802561591132190) (lf 16174817453) (lf 16174817453)) (lf 65426780905495) (lf 9150688575524852891828)) (node (node (lf 10671480967) (lf 14362001424) (lf 10671480967) (lf 10671480967)) (node (lf 8120623145) (lf 7084360467899201519662) (lf 8120623145) (lf 8120623145)) (lf 843877) (lf 1720444884026638398)) (node (node (lf 1581215) (lf 95668786282536) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 8559928836122088685576) (lf 1630403) (lf 1630403)) (lf 108807751488355205487820840) (lf 3506479)) (node (node (lf 7046766601) (lf 131954281152576) (lf 7046766601) (lf 7046766601)) (node (lf 12249052438445024641036) (lf 108861718052886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175194347) (lf 3482023))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 9150359772062875484200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 761931) (lf 140204444672231)) (node (node (lf 10182981059645083369476) (lf 1135001672419213328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 8855446057362144362542) (lf 1564851) (lf 1564851)) (lf 1925315) (lf 3350935)) (node (node (lf 55528894341157) (lf 105564659515436) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 130851011411976) (lf 125907840311429) (lf 125907840311429)) (lf 9150666052578913616040) (lf 3195205)) (node (node (lf 90068884478223274941366282) (lf 136353133035596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827015) (lf 1343524) (lf 1827015) (lf 1827015)) (lf 202317723713644) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (node (lf 11611185293) (lf 139654083887216) (lf 11611185293) (lf 11611185293)) (node (lf 1728595) (lf 135253218738246) (lf 1728595) (lf 1728595)) (lf 68727329415253)) (node (node (lf 1138699) (lf 1008913530189774888) (lf 1138699) (lf 1138699)) (node (lf 1098981675319459988) (lf 7527172394363048755240) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 14832804045) (lf 8121147509)) (node (node (lf 10671546515) (lf 1080976068271767568) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 8855446061760190873654) (lf 4362592303) (lf 4362592303)) (lf 16443547845) (lf 3277079)) (node (node (lf 25841275035655) (lf 138550143057966) (lf 25841275035655) (lf 25841275035655)) (node (lf 40136939708425) (lf 9076545759876487626766) (lf 40136939708425) (lf 40136939708425)) (lf 110016382146554406048989228) (lf 3490135))) (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 7527055295275178770462) (lf 16040452263) (lf 16040452263)) (lf 117112149942421) (lf 139104933028069)) (node (node (lf 112159649513604) (lf 1135017070347386952) (lf 112159649513604) (lf 112159649513604)) (node (lf 135801968320663) (lf 9297969755648862617644) (lf 135801968320663) (lf 135801968320663)) (lf 14967038111) (lf 14020088509751603462204)) (node (node (lf 1237129) (lf 100066161770526) (lf 1237129) (lf 1237129)) (node (lf 12819226783) (lf 9150666036628746534988) (lf 12819226783) (lf 12819226783)) (lf 16577847527) (lf 3309863)) (node (node (lf 8486285992611741450374) (lf 116560447045686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7181279307) (lf 108861583835156) (lf 7181279307) (lf 7181279307)) (lf 8855504637150434525356) (lf 3342691))) (node (node (node (lf 1543577607) (lf 14362001443) (lf 1543577607) (lf 1543577607)) (node (lf 131954281660588) (lf 8855355976573503766558) (lf 131954281660588) (lf 131954281660588)) (lf 135804116164807) (lf 69827109511283)) (node (node (lf 9346855575561) (lf 16912449552) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120705065) (lf 9371765740242601426990) (lf 8120705065) (lf 8120705065)) (lf 942147) (lf 140204243271902)) (node (node (lf 303139) (lf 109962437656616) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 7305586267904576503816) (lf 46734412161093) (lf 46734412161093)) (lf 136904835915945) (lf 3277113)) (node (node (lf 11342766217) (lf 112163608428616) (lf 11342766217) (lf 11342766217)) (node (lf 13758980293) (lf 9076689879462610255894) (lf 13758980293) (lf 13758980293)) (lf 140203907735727) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852171301) (lf 7822203205952626606120) (lf 7852171301) (lf 7852171301)) (lf 1827037) (lf 136905775440055)) (node (node (lf 12147925125) (lf 1135002771930857488) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 9372062977818008420398) (lf 1548349) (lf 1548349)) (lf 8929278100447367282850) (lf 3547567)) (node (node (lf 99517413531813) (lf 117659287601196) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 8707601870102859120652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726059) (lf 3293511)) (node (node (lf 11745452171) (lf 123159530176596) (lf 11745452171) (lf 11745452171)) (node (lf 1958031) (lf 108862791794726) (lf 1958031) (lf 1958031)) (lf 16175194349) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 11544059948) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 6346436652957855711262) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 9076870049835984470086) (lf 16309199059) (lf 16309199059)) (lf 66528305913909)) (node (node (lf 9597722763) (lf 864786790262095907) (lf 9597722763) (lf 9597722763)) (node (lf 3691307031) (lf 9298077839840896450600) (lf 3691307031) (lf 3691307031)) (lf 1826911) (lf 136905775554793)) (node (node (lf 12282224791) (lf 1080980466318344208) (lf 12282224791) (lf 12282224791)) (node (lf 4228309023) (lf 8855337980866691924032) (lf 4228309023) (lf 4228309023)) (lf 7449944167) (lf 3440927)) (node (node (lf 88859811120685952419553314) (lf 109963242962996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1477237857281687560) (lf 107761669537806) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 139104127639725) (lf 3318163))) (node (node (node (lf 10000343173) (lf 12885450816) (lf 10000343173) (lf 10000343173)) (node (lf 11745468585) (lf 9371729702649489375262) (lf 11745468585) (lf 11745468585)) (lf 1098999269653364932) (lf 136905641205941)) (node (node (lf 17043571204107) (lf 11543085072) (lf 17043571204107) (lf 17043571204107)) (node (lf 1107986125593821334) (lf 9371765739143089799212) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1843297) (lf 139104597409980)) (node (node (lf 1288063580368977934) (lf 116558836432926) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 175926223028284) (lf 9298239993616737894484) (lf 175926223028284) (lf 175926223028284)) (lf 15503777959) (lf 3309867)) (node (node (lf 2751782949) (lf 136351656640566) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 127553281785876) (lf 13758980235) (lf 13758980235)) (lf 69826572574827) (lf 3244397))) (node (node (node (lf 2617368583) (lf 15033172003) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 9371909846634584522782) (lf 3691421747) (lf 3691421747)) (lf 1108007568553951430) (lf 66528440148023)) (node (node (lf 1543675923) (lf 1080950779503951888) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 7896071250339426730030) (lf 516157) (lf 516157)) (lf 1990885) (lf 1148553160883421374)) (node (node (lf 1351843) (lf 123156577386536) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 7305658325498614562824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108474212521) (lf 3350935)) (node (node (lf 15637749925) (lf 131954818023496) (lf 15637749925) (lf 15637749925)) (node (lf 15906611405) (lf 8560036937906308562980) (lf 15906611405) (lf 15906611405)) (lf 17114718439) (lf 3449251))) (node (node (node (lf 22541129293829) (lf 17046683715) (lf 22541129293829) (lf 22541129293829)) (node (lf 99517816152213) (lf 9297942731852075089960) (lf 99517816152213) (lf 99517816152213)) (lf 1827019) (lf 135805995245751)) (node (node (lf 954862087049461892) (lf 1080962874132037648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074925) (lf 8855301945472603127860) (lf 4094074925) (lf 4094074925)) (lf 7047258149) (lf 3260681)) (node (node (lf 125906229469349) (lf 138550008840236) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 1146892) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1941613) (lf 3244363)) (node (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 127554489745446) (lf 14966907023) (lf 14966907023)) (lf 1974509) (lf 3539327))))) (node (node (node (node (node (lf 548871) (lf 107214061027344) (lf 548871) (lf 548871)) (node (lf 11068532857727317475340) (lf 139652339056726) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1974477) (lf 127556503011396) (lf 1974477) (lf 1974477)) (lf 16577896691)) (node (node (lf 9740205152082650513412) (lf 1135014319085289502) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460757) (lf 9150395800859894513704) (lf 134702859460757) (lf 134702859460757)) (lf 6510321741) (lf 9372063017957968363734)) (node (node (lf 47830836371463) (lf 1116992771199516688) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980123837) (lf 9371846808334429126708) (lf 16980123837) (lf 16980123837)) (lf 15906709733) (lf 3375377)) (node (node (lf 6641602578041397330052) (lf 109962840309806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 82472901722126) (lf 127008023060679) (lf 127008023060679)) (lf 62129722662957) (lf 3490125))) (node (node (node (lf 1597587) (lf 11677491246) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852366) (lf 8264898036627138740254) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 2015350) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 112434676557187076642734132)) (node (node (lf 24740152582155) (lf 864790095440904244) (lf 24740152582155) (lf 24740152582155)) (node (lf 65424633159703) (lf 9298167911833444024360) (lf 65424633159703) (lf 65424633159703)) (lf 6376054815) (lf 16712122600)) (node (node (lf 100615985488019) (lf 1144046255204073488) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575607) (lf 9298239982621621616704) (lf 12953575607) (lf 12953575607)) (lf 7449927719) (lf 3195173)) (node (node (lf 127005338443943) (lf 131953475846196) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 127552879132686) (lf 15638012103) (lf 15638012103)) (lf 139104396091565) (lf 3490145))) (node (node (node (lf 13221601413) (lf 13691543628) (lf 13221601413) (lf 13221601413)) (node (lf 16174817455) (lf 9150395795362336374814) (lf 16174817455) (lf 16174817455)) (lf 1098999269653250196) (lf 134705544077493)) (node (node (lf 10671480971) (lf 13422362640) (lf 10671480971) (lf 10671480971)) (node (lf 8120623157) (lf 9150593961442522431532) (lf 8120623157) (lf 8120623157)) (lf 23623114846) (lf 1720444884563640414)) (node (node (lf 10671546511) (lf 138549069316126) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 6124949611188743929864) (lf 614467) (lf 614467)) (lf 66528037642281) (lf 3359023)) (node (node (lf 2751766537) (lf 116561118134336) (lf 2751766537) (lf 2751766537)) (node (lf 59928551710733) (lf 7305658333195195957270) (lf 59928551710733) (lf 59928551710733)) (lf 69826438291503) (lf 3408241))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (node (lf 16308936883) (lf 7379472340983537303592) (lf 16308936883) (lf 16308936883)) (lf 9076798001593970114710) (lf 140204444672243)) (node (node (lf 1220629) (lf 819749693805658128) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 8265042160611307880494) (lf 1564861) (lf 1564861)) (lf 1892547) (lf 3227907)) (node (node (lf 29140078370853) (lf 95669054717996) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 108860778528776) (lf 125907571875973) (lf 125907571875973)) (lf 9150666052579048063144) (lf 3506497)) (node (node (lf 3154485291) (lf 117661435084876) (lf 3154485291) (lf 3154485291)) (node (lf 1663175) (lf 8781541981979301953572) (lf 1663175) (lf 1663175)) (lf 1974385) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 10940039198) (lf 1138821) (lf 1138821)) (node (lf 11611234445) (lf 139653010145376) (lf 11611234445) (lf 11611234445)) (node (lf 16174915785) (lf 127556637229126) (lf 16174915785) (lf 16174915785)) (lf 16309182643)) (node (node (lf 13490004101) (lf 864783498371137576) (lf 13490004101) (lf 13490004101)) (node (lf 1098981675319574676) (lf 8855256902879259574312) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 8389369933) (lf 9372063017957162926262)) (node (node (lf 10256777044239291965458) (lf 1080969471201902608) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1135012671898681516) (lf 9150593965840568942644) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16443613413) (lf 3358995)) (node (node (lf 8412526040113556504708) (lf 123156980039726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 91268994875406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792429645) (lf 3539285))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 9371702681051725103134) (lf 16040452267) (lf 16040452267)) (node (lf 12544200348022960848916) (lf 135256305746036) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 139104664576213)) (node (node (lf 112711552835723) (lf 1008913531129298998) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418967) (lf 7084360466799689891884) (lf 135801968418967) (lf 135801968418967)) (lf 17114603743) (lf 1711436585663037500)) (node (node (lf 118209782210711) (lf 94568603549726) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 9371900864724097204300) (lf 12819292335) (lf 12819292335)) (lf 16577798375) (lf 3162407)) (node (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 129751902421006) (lf 13490495625) (lf 13490495625)) (lf 139104127393965) (lf 3195235))) (node (node (node (lf 7231862348606289805445) (lf 14228414548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174817449) (lf 9371765731446508404766) (lf 16174817449) (lf 16174817449)) (lf 12618104422856248672326) (lf 9298262528114529304756)) (node (node (lf 11745222791) (lf 15033171984) (lf 11745222791) (lf 11745222791)) (node (lf 4362510377) (lf 7084369475098456277038) (lf 4362510377) (lf 4362510377)) (lf 942181) (lf 14093884494345342271550)) (node (node (lf 1843359) (lf 98967321215016) (lf 1843359) (lf 1843359)) (node (lf 1663171) (lf 78074452492296) (lf 1663171) (lf 1663171)) (lf 108807751456828358694338600) (lf 3424567)) (node (node (lf 10920940888539839889416) (lf 136352327729216) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12249124496039062568972) (lf 8560181045397803286550) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 140203907735783) (lf 3539313))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 9297933724652820332584) (lf 1482805) (lf 1482805)) (lf 778315) (lf 140204444672215)) (node (node (lf 12147925139) (lf 810743593928343568) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 9150593962542034059310) (lf 1564843) (lf 1564843)) (lf 1925283) (lf 3449251)) (node (node (lf 88255274378863047984037892) (lf 109962706092076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 134149546344456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449976939) (lf 3293509)) (node (node (lf 11745468587) (lf 138552156323916) (lf 11745468587) (lf 11745468587)) (node (lf 1958087) (lf 127554355527716) (lf 1958087) (lf 1958087)) (lf 202317723713640) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 11275624488) (lf 1138823) (lf 1138823)) (node (lf 15906218149) (lf 138555109113976) (lf 15906218149) (lf 15906218149)) (node (lf 5839167571) (lf 1622086) (lf 5839167571) (lf 5839167571)) (lf 68727329415221)) (node (node (lf 1006739467) (lf 1144006675268616232) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 9298059825442386935848) (lf 1499191) (lf 1499191)) (lf 16980353237) (lf 8121147497)) (node (node (lf 12282159251) (lf 1117004865827602448) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 9150593966940080570422) (lf 4362592287) (lf 4362592287)) (lf 16443547813) (lf 3293463)) (node (node (lf 56628003282983) (lf 139649654702126) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259986953) (lf 7305793436785970806798) (lf 57729259986953) (lf 57729259986953)) (lf 139104396091627) (lf 3539287))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 7895990176750040891422) (lf 96218744414351) (lf 96218744414351)) (lf 134705007206597) (lf 139104933028053)) (node (node (lf 112161729912970) (lf 1135019269370642508) (lf 112161729912970) (lf 112161729912970)) (node (lf 855784546461073558) (lf 9371756731943835041836) (lf 855784546461073558) (lf 855784546461073558)) (lf 2089183) (lf 139104664527069)) (node (node (lf 1220745) (lf 105563719991326) (lf 1220745) (lf 1220745)) (node (lf 17114325167) (lf 9298239989218691383372) (lf 17114325167) (lf 17114325167)) (lf 16040911015) (lf 3326247)) (node (node (lf 8486322021408760414342) (lf 117659958689846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328511995280900106) (lf 8781541973183208931348) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 9298240007368015970476) (lf 3178857))) (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660584) (lf 9371864810638310735902) (lf 131954281660584) (lf 131954281660584)) (lf 118211661586583) (lf 69827109511271)) (node (node (lf 149534722342924) (lf 17046683664) (lf 149534722342924) (lf 149534722342924)) (node (lf 1405189058732671028) (lf 7379562416274619760686) (lf 1405189058732671028) (lf 1405189058732671028)) (lf 106994141370981130044981282) (lf 140204243271870)) (node (node (lf 319523) (lf 112161460944936) (lf 319523) (lf 319523)) (node (lf 46734143692805) (lf 6125057697579801018376) (lf 46734143692805) (lf 46734143692805)) (lf 136905372803301) (lf 3359035)) (node (node (lf 15637749927) (lf 116561655005256) (lf 15637749927) (lf 15637749927)) (node (lf 14832738501) (lf 108861718052886) (lf 14832738501) (lf 14832738501)) (lf 17114718443) (lf 3277175))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (node (lf 7852171285) (lf 8264925063722461151272) (lf 7852171285) (lf 7852171285)) (lf 1810643) (lf 136905775308983)) (node (node (lf 14295408773) (lf 1144009971319816208) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 7379517383576880857140) (lf 4362575925) (lf 4362575925)) (lf 1876069) (lf 3383707)) (node (node (lf 95119098552453) (lf 123156845821996) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 90169349013516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943819) (lf 3342663)) (node (node (lf 15772016811) (lf 131955623329876) (lf 15772016811) (lf 15772016811)) (node (lf 16040681671) (lf 108862791794726) (lf 16040681671) (lf 16040681671)) (lf 16175194345) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 11543273516) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 6420223629252828135454) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916691) (lf 1900648) (lf 14295916691) (lf 14295916691)) (lf 68727329300533)) (node (node (lf 13624254603) (lf 1008913530592428078) (lf 13624254603) (lf 13624254603)) (node (lf 7986405415) (lf 8855392010868080934952) (lf 7986405415) (lf 7986405415)) (lf 6510338135) (lf 136905708437736)) (node (node (lf 14429708439) (lf 1135023662652096528) (lf 14429708439) (lf 14429708439)) (node (lf 8523341879) (lf 7822338327135587500096) (lf 8523341879) (lf 8523341879)) (lf 7986815079) (lf 3473695)) (node (node (lf 88859811084653856798556166) (lf 112162266251316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477237857281671176) (lf 108861181181966) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 130307900154029) (lf 3375457))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (node (lf 12953444525) (lf 6715425577628246376478) (lf 12953444525) (lf 12953444525)) (lf 990909030104334484) (lf 136905641074869)) (node (node (lf 17043571204103) (lf 11677319184) (lf 17043571204103) (lf 17043571204103)) (node (lf 1107989974220062870) (lf 8855301941074556616748) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 193520556818524) (lf 139104597278908)) (node (node (lf 1288081172555022350) (lf 117658348077086) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581247) (lf 9372026976508780085344) (lf 1581247) (lf 1581247)) (lf 9076870068535266164902) (lf 3375405)) (node (node (lf 22542605918217) (lf 138550679928886) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925323) (lf 1212436) (lf 1925323) (lf 1925323)) (lf 62129856929839) (lf 3211631))) (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (node (lf 3557187603) (lf 8855446048566051340318) (lf 3557187603) (lf 3557187603)) (lf 999917328870719638) (lf 69826975260759)) (node (node (lf 10109185075051545919507) (lf 1144001175226662928) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 499755) (lf 8855301942174068244526) (lf 499755) (lf 499755)) (lf 1876163) (lf 3162371)) (node (node (lf 1368227) (lf 131952670539816) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 91268592222216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136905372803273) (lf 3375425)) (node (node (lf 128104447385737) (lf 136352864600136) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738445) (lf 91270471270436) (lf 14832738445) (lf 14832738445)) (lf 140203773452463) (lf 3187075))) (node (node (node (lf 40133315338245) (lf 17047249022) (lf 40133315338245) (lf 40133315338245)) (node (lf 134702322573477) (lf 9371729708147047514152) (lf 134702322573477) (lf 134702322573477)) (lf 1728715) (lf 140204310323415)) (node (node (lf 1237015) (lf 1135006070465789968) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 9298023803242437673012) (lf 8389107765) (lf 8389107765)) (lf 7852630117) (lf 3293449)) (node (node (lf 99517413499013) (lf 139649520484396) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 129751768203276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68727060930667) (lf 3293515)) (node (node (lf 59926403964965) (lf 123159664394326) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040648847) (lf 108864805060676) (lf 16040648847) (lf 16040648847)) (lf 1974505) (lf 1335312))))))
set_option maxRecDepth 524288 in
private def p27257 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e2e1df84b70bae1b6c177857a970b1afc36086070a1e13d23dcc04b06e11b9637d86e380161b94371472d8cce1b6423d86108e4f1314366843798661e7a1f9c3370db901ee285836e8003000402a807b00b22f5a109c3330dad01ee5c280018e5a015c02c800117ed01e621984370901014625e815280031cb45cf872d00f201ec02c8051028e02845d3823301a60fd41f583f3003e04cc09882b505620aac02880050002305434b8c0e800b057c29981d703690006002800105e60d045cc8ba904261c9c60e8c1917ce2e2c5db4727982a1c9c60d421383a2084c12847278a461a9c002800119322fa427e854f0f721b94393817104de09d41398bb91762145430484330c992ea62ff81d704ad2e9e396807900f6016411983f502be04946088c9e8143028411b80d28e5b1cb46394ba5869a0e9c298838e9737098c15c4b99973612025c6c2fb06792e2e28f8c629707326c3a9472d8a7a014c02883f117061cb463a834d00a204941c783a117311cb6028872d055614f41a68125023a0e3c20482310682054a396c0510e5a01ec0528077191e26c25c1c3f10a7a057c1a6805117160e3c1f38403074e2e3463a81b5056a07441a980a500a601dc0288133022e2ea40278b830052028c0f886a7174727b4056897a971b14f4028834d17160e3c20583e707e22e3415581a506a6029403b80510266045c115815f014608c40148341009e084c12c4b8d8a7a01440af81b704862e325c5c0a500a22e2c0928c7497170e0c0928c9297071a5c5d347558f861d52396c29700f201ec02a805700b2014c028800500021cb45c58b8517062f245e3823302be06e40d884d909c6146c29d853303a22f545e78bc309fa1a5c2a787b90dca1c9c0b781fd040232845e84b8580aa014c5c24ba1869632525cdc4cb02a52e2e5cd805700b22e2c5fa4b9786960574026802897172e6c396829700f201ec02c805300a20014000815f192206e40d884d909c6146c29d8533193e2e5c5d28ba103a22e2c27e86970a9e1ee4372872702de07f41008ba319430f642fe85b4993f057c02881b90a76051c06983f3001e007c098845d08362ffc27384d9192b0ddc2018374992332545cdc05700a601445cd829719212e6e5cd8c7287c714441f1836e98e7015c0298c72993b12542404c978606054a5cdc29700a2057c29e81b7069a1cb40298233048a075c64e8b9b0742325c1c7845787ce0fb422b8480993b14f4028834d00ee014c05282970466323c1c7845b193a1a5c5d44c9d814a01ec29e829700a201dc647834d071e116c64e4c8f87ce057c29e81b7048608cc099834d08120e84647811502a532760af853d036e075c1c186a713bd325e26583d70825318e27e82730a9e05c464d87b897a7146402683728edf1e743b7472d98c60a5c03c807b00aa015c02c8051192e32745e3815f037206c429d85370a6607445ea8bd3179e1cb45e14c9d852e318c64b805500ae014c0288c7507e22e0264bc07900f6015c02c8051192e2e7c0a380d300420fd45fb8c1180a206e40d8853b0a6607446078c991821326e3f08726993330545f2872d8d2e1cb25cfc05900a62e7a64bc05700a60144648cc7518e70fc45c74c6398e60a5c02a805700b2014c5c68c91170b0fc45c2472d8a3a13ec002800118c6153c05687bb02de1bb6376872c971b02945c68c93192a015c02c8bf6992b01640298233173d324e099835300ae014c03b805107ce0fc45c7834d02be08ac29e81b7071e074408c804f014600a25c6c13306a6029402b805900a601dc0288c9301a2045464a8b8d076532561a9805700a601dc028834d07ce2e3c647c15f0456323c05181d1009e00a2649c40902a508c6118822b05e532465c18233178d2e365c681d7191f057c0db85330a7a0eca639cc7300f208fc38cc24312951bde38c86f70f3e1312639c14d18e601ec056805300aa05446488939191e276a648c15100aa014c20189e91276323e09e8c8d8e321bdc645c79f098d322624489e0990f06e429b853b0db9321629d81b69907057c0dc4c7b829e24da639c313063631cc4c2807b062631cc63d807912da08f44a94c7b815a31ea640c0f101ee00a2639c31d063631cc18e831f18f20c4463b4c7f892a10fa63ecc6d098931ee4e28403138531e60a6894898ef12dc2f186da98eb057c29e81b898e705344984c638a3a318a388c7c30e211ef63ea87bc98e31f843b64c6f8a7a06da3c8c7f30f211d063f3874098db1f943d047958f521e523c9c6ef0f2531ae4a4814d13a531a63b7879d0e55319e24c83e498cb158c3534c63800e000427d835d0a9e1db43f087b895af0c641918ad698c3186c17f86b08fe31fc42f64c5f8a5e15922b6c4d90d1115ae2b584d90ad9317629a86888fe31fc43f987c48f9717b4379c6f30f95316e61987e298b30b04178823a98af05840b182f298ab0c342d786c298a70d3c1a8848098a3105c2184c4f882e114a61dcc3b0be131361318c4b83de0c241794c498fca1d82623c309043631160ba82568f5b1c943b4c7df0e5d1bd637a87688dc31b843d684d698871fe43a5c7cd0e951d1e3f987469883106c2204c3f82f6078a61ec5ed0d6630ee3e387e58fce1f9261cc75f186f1fcc38c4c358ff61c863d4872098671fcc3f84c31867a13263f887f30ebd131e2648469098d) (q (ReplayFast.packedGroup 6 0x130c39d87a09a1f098c1454d0d8a7606d2685c26b1921338e0fb84f4837306e466c443b88760dda66cc4b90295330e2fb87da995b1424297869d0acd321e19982f28e6b124c35d41a38e6a068a63dc05f19c53166248843e97d712e4198814a8dcf1b9c0614a4d8082291e2858372947f11345f547cd853a1f323f9c1d900ce024a381c2f1056d1b9e38186e68fcf075403387b08fbf01a43ce47dd8976052a1dec3bd01451f5e1978c588fab1f5416682c5148d1f5652682d3147d1f361be8775199d1f0e35486070d4d1ece28883728f6308d43d4c53703691e9e29e838e8f3b14c41c740e398a6038a3cdc30119591e660af8c868f0f0d2c68547858a0e33623c1c34b19851dae0a88c7a82e705540b9417182aa05c21b0c34306c1068e0ab81a286ff0d141bf419f82ae067a0cec15703390e061a283808e471dac391470d8ed61c323bfc7a90f4d1d763d487868e031d74380470f8f3a1c3a375c79d0dd51c5e3ce87168e0b1e7438240398f9a00e23bec7cd0f091dee3e6877a8e171f3438547798fba1de239cc7dd0e711cee3f3873a8de31f9c378475b8fce1e0a239c7f308e5037e3f980de8eb31f0c3eb43b78faa0eda374c7d50dd11b7e3ef86de89af1ecc26b473d8f62135a239c79908e51cee3cd8472876f1df41db470f8efe0eda172c75b05c91bc63ac82e483db1cf40f646e98e7607b206fc70f01bd00e6378803880171ba400546e78dce002a36fc6df00151bae375800a999f018c66742bf869a0afa0dcc15f0371063e0ae818e86fb018c1be4caf895e32ba27ec1c909f91ee61a587b887c70d2c1f1407b869601ea050c06d014107ee0b081fa836b057c0da41b382be06ca0c6c15d031906260ae8188831705740c541b182be06c21b8c34b06e10dde1a58376871f0d341c7426d82c609b2213c351084d061e0ae818686e70d2c1b9436f86960dba642c06f19091ed625b87b488b714e422d4cc980da33225e7c333179d31d60398c7497a70d2c5e94c5589323152685c3db06e5342617882ef0571341e01484e70369341620d845c9a0704540144d0185020bca67fc5710b6133f612b8c4b04b131361978c4c99c7070c6714cfb88ee117267cc4b307e533de29a857109e932fe0e18cbe990b057c15a8c8499eb11fc2334cf3885a1e2e3d084398fce1e2a071cbd70902038c2134435887210d2678c1570442067a1afc34306bd06860ab81a099c7055c2908ce299df0c2c1794c9580de057c15a8c9499db032401447e18ae612023ddc7bb0e011ed62f183f288b31db4043445588b2115239bc73709ae1d743da43fd87fa120222dc34d00e2116c1c747af8b92135c3df87e10f5d32f602f8cbc98e71254220472789421c9a3e0c5f70ad11cbe1dc8480853f0a7c3978c728eaf1f543e047158fe61d5c17246fd8e2a1f0c37e4ceb8a0e15c42f985b499d30c2c1454c6f82be31ba223c6770579110e2218477088d339e33b846286eb0d2c1ba4ce588fe11f422e4ce3853a0682670c47f08b931ce0ab8c728b2b15bc2ca4cc9846600123baccc90ee9337e02a808688ab11542404cdd8962120260ac7150f863052021c0430169336e33384f499b3075c2fd856685670ab415982f299af1f843d784d6836f057c0db4cd582ae015c639c52918e5334e1a1803106bd30660fb82f28edb30643b64cd182ae14a415381a0999f055c29581a0999b0a5c224868c9997012c09c4cbf853a1a6413b872f197d33263ce8734998f13ac2f2437b868a0dea60ac3450ee60dea232c34d074a3052231c46308f61192662c41b08c1330e303851509e9330601880868dff1e7437f42bf8a7201a41c742bd857a0bb415f44fd82aa13f265fc157197d1c0e3ea8702997f148402f81a0997b055c06e829d0342044439982958f861c5207dc17b01f60a4614a82e9052132ee250832519731b2c65bcc35028132d6258838308b931be0398c6e98ef047c25a846095ff12dc2e986d4956b0cdc63b4aaf956a2bfc1808aae956b0bec17b82f9156932ce23a8cb186661b62328c671042501160ae8045030d192e18b84a307a516e632884dd0c9516de2dc84db0b6d32be17386da995b123c0568bb90b2608243f587438f9a1d0a3a2c76b0e8932ae0f38226831f14640c74435886a120204ec09d016506e61988335037132a619782b6994f1364652c4db0bc9328e05689e88f771d743dd4ca1813a034a64fcc5705e61834136468f8c0e1932345c68b09ca1a3a64cc15f192b14ec0dc474f8fba1d3a649c09d0169324620e8610991f05840f8802898e70a7c0d04c63803613d21bec52b068a0df260ec7290fa31f0c3e84c1b84c60bca48fc15f0a6e13d237cc7690df123ee48f88ff0c3223ea48fc61b0c3a247a60cc7e10df51ede3b487b68f1b1f743c64c1580820dd23edc52d0acd1bbe37787da98230bec3574bf789121ab21aec34306b91dc63ef877082df05540b74be785fe1aba5ebc609090113f613984fd006605c2397c2d90e5e1f7c3a84bd58c8a1afa5e8c11f096a052a05cc4bb06721b6a05bc0b7001e02e25e7c4b30d061b625e4c32d0cce1b625c6c31517192f0e320862f09e92ee618085930d652ede17d848908db127c1e9c4c5067a1e9c3d48766879f0f3c23683d29763121425f4ba9892e18dc3614ba7865a1b6a5cfc4530f261c725ccc4990d81) (ReplayFast.packedGroup 6 0x336272ac4b70da9394e03381b09ca312ec19c86dc9c9f177c27a4e4d8cf613d2715c5931c55392e0f983ba9c931aa4351855919b5391e25381429c8b17641dd479b85f62ee43cd87ef05c2390e37a833c9c830cc41794e3f83e615ea71ec1091c77129c0a04c3b8b1230ec6c3c5891b0d38e61b18e3781f2110a71ac263023a0aea719c363088538c60d782b89c5f0bc410d4e2d8cd619d427a4e2b815a08222e8c7470ebd17362e685d109e938a61c1846296bb0c845ae4d538646354a713c4850861021602e80849ae30c8c6b84e25893e313a6c5c3331b1535661848d588f0f015c3c341ed82b207b2374c1590dd10ede1a383b68e1f0d1c3874e1f8952387a6a1c31f1a85381e1858e069c0312dc7004d2d80d234b21aec03706b934c60318d309a9f12346a747858a661e1270bc4b91c2d10ee28a843a9a2b013468a47a780e61e9a0c7c04d031d33de1968ba719ee1b62711c325186e30cc2548e1f0282194c07f84609c43121c2624e1f864a1b2a70ec30b01f219141474e1b834a32a26a1c4a51a8532c62578cb09c3312a461b8c3302820a843654e17866a03440a54e158942130a709c5d501712fae0978bea9c23098c1848c4d188a0a2a5cfcb9f02810a9661986c9054a1c526bac4bb06721b7408e8d750fb92d4e0a18b5301b1383e26184370d95383618c8d529c1712ec19c86d89c13047419882b69c0f18e435e4e058ba602e2701c2fb1a9138062ee866d0da937fe33786a29bfb035c3838709186e1d6c6a381429bf701b464c4df98b5e2e626fbc5d709e9336e3368cda9beb0ce425d80b90db2173c66d47dd86721f726f9c06703aa024a696c3a91bc110ee025843a949b14ec0db43ab8fbe12c41d5850b08ca293424a841b0e5d0e8e28583a31a5a01cc1ba879d1be312541dc8cdc9bdf0c8c1134ded8c6e1afa6f5c06b026105be01b850502dd318e00e8c629ba70eb46e94de98742374a6f3cc7d0d6537961ec8bd284f717ec28385b481db140c13d80ec9bc714342ff81dd0ad1378601d80929bbf12a40a14d2b80e634aa6eec66f08b90e0629583809bb714ac65e4dd9824a19dc15d4dd78c5218426a6c4a91a99247e2b8891e9ba714446e94dd58ae21b6a6e9c3d906e53746251820a97ab125c1858bd49b9f0d441a6845e9b9b1444287843c9b9712d433b812f08c115de2bb84809b93106c21f4dc78b42165c27a4dc58c62190c27a4dc3894234fc6e0c437098536fe27284d90c9934fe18f8d3e9b7b131c06b8dbb8e1a1eaa6dcc08101b5082e37b8142840f082c16f82069b6f30cc61b83251b12050c2dd80bb080133d62588cf5080136d620d84b1070632d422f8cbb8ca603fc65d4db387720f926bfc2f91afd36c62a086a48b67143c2d984eb0c9d36be33784b30db12bfe3378afe9b5b19bc3da4dab8afa1b026d4c1a50579369e2ea8da09b171a0c6c5414581fe02ec0a24da58a821a6a6d1c4af1b430cdc36d4d9f89921b2a6cec7470445366e0b282049b3314ec0d94d97891231826cac1e70f35039621180e49b2702b45bf4d91860e1b026c7c06d036136362e18d889b17049415d4d89864a12a436640a38782028a663c4e5198d361e24786b29b0b1c5439f82048e9b1d341134d83896e2e9a0c4c5130311360633886d88e9b1c843a64d3f894234fa6bfc1e704112ee62478bb89afb17543284d7b8c721afa229c0ff08a506b60d68ca88b471bac26b45998b46166427a4d5d894a35726bcc3190d95353e17f86210d611f1e3f885ed08de353c3e34d7782ea09941454d6189260c3425783330d821b6436d859d1ac135d63d482bc9ae705d41454d718b861b326b7c263051d312662486b09adb194c07f82bc9ad712a46a04d6998921aca6b3c4930d7d1d763ae83ca9acb1d3c38e4d638a6e06ca6b0c5351709357e20f80e49abb19643654d5b8a8e17c26acc1750519355e20d845e9aab039c1484d538b861fc26a8c5a70d811fc63f886cc9a9f1d6c1e84d4d864a1b2c61a81429a97106c21e4d49891a18643584d4788de0f426a2c59314251fde37787f69a87198c3654d41863e34fe32d86ca8f2b1e543fd475d8eba1fb269ec51703111ece220843d00961eca69dc049030d34e607f8653057534de2c98b7e9a6b14340c44bc78312061c26c800d03692d7605680c102862d5606b8b538e161c7a02cc05916aa018c0308b5296ab01645ae805f16a9016602a805700b22f1a699c03f03151f7e1d587de85b32e0c13a82d89a6314ac0cf4cef8c9a19241318cee847301b411c4d2f895e1b623d4c06d0f512f1638a873f0411146628c8bc49a3300340c643778a3201341bb4bc5809a0dd2076c0ed02e11e1e1108bc487fb142c1d680470f0d074e0e98d1887f30fe41fe4b8384ea2e0a1aec50506b90216293802d01aa02125c1c50302e11c4607c828e87770eec2bd46f984c60aea16ccb8305b103b638880ec810b088404286f9033d34b61d183729a5714f40da41a180be0a740d04d298a2e0632693c263065e0aea692c47508c1348e07c8c409a4304640724d1f8a1a062a66ec41b19b9347613984fd1a372e0c16d4d198a6614340db81b5031a31340c54d178bfe15a268ac5190315320e01f81868e231c443944bc58a4207140cf4239847214dc64147a984721ea251fca3f17891096212860d01c9344e31484f49a23))) (q (q (ReplayFast.packedGroup 6 0x18e470386bf08ea12647668e691baa03bc07a815301720ce4736857118ae3a3426f85b49bab0a44147851305da37542da4ecd9d8a08dc1858e070b5616740a980b91c160ce429a866718ae218c27a4ecb8c7a05f41484df58172172c6fa4ec987720f9420185189d8f07dc7384dfd891637f25a1c58d1ab515e61df85d70af50a8e29c840085030304151423785023a6c2bc8b43141e098c1858153065e047470482f3046e1f7274cca0b05aa25722bcce9b1d8a3b1c50782630616054c199811d01720bcc3ee85791d313b1e74d8ec5141e0c2c131833310c6217c17981f302a6098c08e8e090172382c3ee853b0f5237146ac44538ca6114a762c28114193b0e6298b8496872ad45a14e8b82f60a4211cce8b047239422dfc6451c6507ae0f585bf044d3b06177821a9d7f174c7574ebd832202ec1114ebb82a60474704833105e60aec29d81f318c606d275cc0f505153a262d28b9885270a4c5e9844285033a2474282809d130a0417d8e891d6f0c6419e875f186626e475acd4313fe3aae6a081529d4f158c3544e89941e2ad41404e739c7225042548d399c3e34e40a04e6f88ee11fc1f24dcf9372350c6a089fe9b3b058c7374d41823e385a573c5e31ce50a065738255131e367418c828115ce0bec19e875f0ec21f946198dcf1a823a9c74481529d4f356412b4e8985f60c6419e875f18661d843f28d411d42058c176826506320cf43af8c331372218c6a189ff1d1a2f426a0c6131cf21ac450584691a8226e26cec281141d2b9e1408ae71d12367274fc3311c1204740c88223017633626ceca0f131e0c6417d833d0ebe30dc577894105f60c6419e875f1866098c1988e09023a064415d86530d9612740a580bb1b393a264c78ae70502373a733c1f305e5398e18481810c7a0a326e7c31505f60cf43af8761186e30cc3f28a0f1cc63a946e74e6384c60cc4704811d0576194c29d86cb093a11a40a586b1019a184c6ac81b4854730dc3a382a30e292bbe2548aee854b0a941124ae795ce398a732c6531b61397e2af86a49b9f377c4a04d038236340a622c6530d452bb6032809295cf092c52fc9b905922572368c6711d0d0a06734828104a917462c581e704090a0614085d104c6362c368489f9d4e263a2e8c33304c60c243558e09023a3aac62b82f3032214dc3ee85bb03e23a2405d80cd02ea0a2c2e880ef01ea227c01443fb94be2bb2140c1531cd212ec19c80b9050202ec0a58bd102661774622830904ae382c0ba868d04ce0a2a140c339097639a405c82390b76397c13786c505020bec1fd8aed15ce0cf43b2870b0de603642f780770102150474f8a7687f739a419c830918ae0fec62280ef01ea39b44318e8c988b397c17d833d0ec21f9462243fb8172177419c84bb0b760c2462b8e5f05f6382c19e8e670ebe1d845e8811f0e8e1f941fd80cd018e089c0f282f304ca39943098ea11b9e00a2732c2fb0d6239942418cdc988b0bec73c8c4505213ace09b82909cd3174c73445d1862a08a42e88b8c9ccf399c3464eb18c7a155c3544ead830218f414846d18da20bec19e8ead131d3abe25b86da9d5b1d7c61b8ea69b3b36744bb4eab86120ccc1318e51023a315c33886810cf61f7474481751ab20a2c07780f501f23a3426f86489cc7397c17d833d0ec2398c754c40713d13a360668e8c9d4f250472389fe9d4b263c06089409d4711a40a189409c93096c38a4ced8642050a067c0cf19d90b8e11182e30551032e7248cda818b032c0624ea182fe03d41484e9f82ea078a723c0c10642391a744ce09023a3a240da428188160a0274ec0bb0fb93a6e50582cb1371399e133860705e60a3c0f280f9044e399c3a44e99818e07ea74bc06f0369367618a8b8d03ce36743af4e958c920a3a747c6710d4d3a160a98e39823a385a708cc39067931261488b299a2a110a369ce3913e90a064d28a0f1d0a31241408e688da30c5418b8a3885033a4470882550da61b4429a8a0905f6397c19e87610fca0c2462b825705020bcc6ac81f30c0e2ca2140c25702ea14d417d8e5f067a1d843f282670d1a02441408e8f05210a0614081391d27047c0a94e119d221b44369867b14120954131853505f60c2462b82f303e6095c7088d5916521fbc37a8b8d067a227c18b8a391c1203bc07a81a9191d2ca63098d870d62120c2468c53080613d43238b2894bf030452f4e919c16054a747c0f91cc931265078c491cd13a3606380289d1732543cc8e8980da1f72624ce85134a3124507423984721e64037814a9893312426f84e109b63922624c2551892158c12b4c498d5218b435386d30da23122743c4b70db1312629a830918ae0bec30985d709ea227c6298b8d09063122742cab5141d3a0e17882eb19c53a0617882eb0519031606280289cff099c3084e7d851a0a3c024818a9cf7099c316872c9cf3184c31f86b1091a27d273bc6b31ceb390c3f74e73866e39440f780d11c2e08f4642823a99f319bc67c4e498c7a3922738c3bf0af539be13280289cdb12ec735c13302950a8e11182a3027939a605c81529c9b1a047264e678fca39965058e0313e9338e62b8ce305e5397e18a8e5e9cc71f945dc89769cc3123c4f44e5f86262b4272ec26705e52bbe060814294c32bbc0608a609cb7137426c868c9cb338bc149460b8c1613d272bc0bb01fe) (ReplayFast.packedGroup 6 0x283a5c8c98f0646283406589770602079c0a6894115de1c6c3a08e2b1d51066e18c833c8333066c0cc85a2971f079c1014b898ce20aea5c0c14d16ad2d862af86a8836b06d47684b4d8a8a17c20dac14d036a2d3442f886316bd2d561908c370e8e050c113849d1db52d36441898f06062d5c7448b4d141e250475289e915de02b45aa4b5f9dd2360a44fc53b0d1106d60a681b48dcb1b9404341b5836a184c5af8b6104c6362c4418a0d0602282444f858b0e361f943574b618c26263c4a08883141a079c19089b906020a0450487e30b161aba5abcedf128106d612781b49107032c4bb41b58196094c0a68883036a0c9c75f488392ba3a944c78883169b0c841918a6291072d3444141b5836a2d2e1968ebe9107102c06c808113b506d60da8883131e363c5a589b912ba064c7714b4b8176263c4dc831b169a01dc06c4ac796ae07245b048839df206d40658ea5131e26e44ae8ac7036614cc7298882958f064c5c78b8916e22d2c16681c9026a2e445c085fb05422e4c5ca82010d3a2b1a77cc14d019606d4181833f1df2098c14580f50166005c0998a5b1a1a0aea77cc33f1d7e3a94052898f13720c6c5a680d6971f064c0e38b88969b1c1c61b894115de283a0dac14d01960cfc0da8ebf04a506d677c85170196062c007800d01a600fc19f827f06063a945a68efb171e06d277dc0cb14b60ae409286070d0e2e3e27181fb05e52d365a681b5000a19d43534b4d85721a745c7895d038607045a64ef98196145c0c5803f001e003406981b1131e3a944dc8ef912ba064c5c881cd16953be62ff82529def197477ac417173f129c5cf47c78646170c3e34ee98bae3ba2779cc6f080106b609081ac9de3382c05c84bb0a6a3b0a151c2a30d0d3bbe29b85e49ddb12dc36d86d90bae3932774c5dd1b893b9e18486430b561af2770ce670bc93b7e5078321186a282276ac5330acd39ee254832504c60ae452d8cb98ca603fc65c4df78a5e3b9c3444a4d88c6019c5264cb78672054a616c6591a99032e0658ed096bf28245078b15931e2a944a04af1884219a43168e7e8b331664568ce7109e9032e19f80ca94ef178c11d4237864a12a465b8d88819708dc06589ca8f9715f43e540cb847e032a530c3ff08c5296e13182b694a33a3466c4a4b88ea11e42004885861229423a7c3b908010fee12d86f081973b54768824d0196057c442826312ba3ba43a782bb0a7606d400e806d00ce098c18483fb1496159c528c1810a120a32525c2630612399c52543fb84c60c247338a4b11060bcc1fd8a61041a151c5b581c717dd292e1318ede8e9f2214131874e947314ec03681b4910b3b540658d2b1da209340d98d631b32394c0d88d8f0a6601bc4428a510dae292c67a8a389497220c52583fb0182298c67a85c314b6198c6164a518dae29da442c0cb1daa3b82441cb4f039a2eb2065c0cb04c60adc3a7c30902660a2c10682f281972bc406582e385c626e238ec5670fb614bc36b42e3859a282a114c0650126003c06940cb9dd23b441268af115a2263c58a89b91b5e08a4065810913fd032e73d8883110a12dc57586d909b63ab4065813714a202045af422986362504060813d0e3e1c743a5874f04520b8c2dd86530dad2c560c989b895a3263c5688bfa95e33b544ae4aeb896e38046fb86da95a3064c5254a3995a22bac5788a391553129c1928d43021232da525cb1514962c6c552c321186929de53b8aa5151a289c554831b18693bae1918d5c9dd305347684ee789ba159a13ec27d05e53b9630986a49dc72d8c0e38bde9dc306c46c7806f19b13b7e7318e2c9dbb098c33882b89db716ec36d4ed98a823ad276bc535198e1a2276ac2491da308dc4e54d6580ce06da154cd6505513b161c8854e846f0cec11b4c358b862bbc61a8d889d6f19c47054eb58afa17c274dc4a51ae1312e19a8c4a9d3319dc739c12f0575324e25883330d06324a735cd9918ea06c40378462847312ec19c82389c1b0bec3584d7f8d061b72649c5d30db9311e3a1871e94bf074411d474d8b861d32152c191057908de11b8a5f1afe0a946238319067a1d7c61b8c33192626e4131832f1ce50a966238319067a0a943af8263186e1d1c504898f12ee2bbc2e181e7128208940c88e08854b311c18c833d0ebe1d1c504898f12ee26e42e181e7054935fe6bf8e85046e297c6bf8c471d6d35fe52f8c471d8a08dc18c833d0ec21d04203898f1c1a27a44bb80ad1afe15f47038e9a9c1b0c64623833d0ebe30dc577874704c625dc4a081e71d3d311e17c897694bf311c11e8c47189a297a649cc331d69311e7628e991d7618e4750823706323b440ba8d5905223a040b182ed04c60994431898f137228242e18c470afa17b470687c509523b547468940988f31544c7830b0d86311c23a80a519263b5438380d71cd63a9276acc3718662bbc6a1894117a227fa768cec51d32095c75dc5a71c0d3a6674c823d1d3208dc7688ec506163aec07a80ef1d36098c6ac8ed50afa1674431885f131e28246e281ab1c1a382425489409dab1b0423a886310be054c08e83311d1a052a769c1331c2d3b461258e989d773a6c6268ec506163a6c131828b02ea0a3c32186311d753b3e31f8ecd81f20a42367c5bb0d9d38be1848e2f051539b667586a89bab19c465986be846f283c762830b046e)) (q (ReplayFast.packedGroup 6 0x38240f18269011a3a32592c6370d751d260a682548d5f0b441618a0b1d6e26e2172ce9d01ad0a066198d7083d70c541918b24833306943eb4101941a2574080824f1cf504064ae86af02a6090c4bb8a090b16032c4d282ff1282218442e898f1d4a079c1908b5717ce26e412e828105ca1bc46c28bc50fc61c843a4816d02d6029c751813d03d6088c35a810103312f9e19984b706420bfc6c08a0b0c362f9c3f1871504b63be2368c3330da11abe506814d1cf61aba78ec1e7062a088c378819104b6382278dc65318ed3c1e1348e1a8d5f053458889cb0d5e37be1688a0a8d5f05343578b11139635d616189b88d5f28244bb8b1105fe272c2c58eb7141e066c783876118661f9435986af08d2184c6228d788333185c0cc4d098ce235d20e7c14d039d1d0e286818c8e7f09ac3158c90839f073c5064739845634220e7cf1b1bde37f4193823f06822ad46fe894116220bfc5048977141e162c169816709520c94505873f040e08140f281cf112a353438d86530fca1d0a0e7c0bb01aa1fc42dd823b03220acc3a187e90e72073c3f5c5410d4d1d0e77f8be68e7f1cfc3a18c330fd6387c5f386531dfd3c6e1238def829a37bc6fe83270196263c5048941154a283c3688eda9e3319dc09284471a56118a6f7ca0d049a37f4193814d019626944c7886110ba25dc75289411bde3afc5074def8642079c0b382ff15de1c6c38f87410de21d2c101820504c2097c6f782230156029c2c885830b8e06542d14eff8c261a8a76dc9a51da30b4c5054eb9807e04e2754c5090c9d39f631d86a89cf7272c4bb879b1d5138f618e8e3c9c9f14bc3484dfd8c4e2572588c0cb1349189e4dc80cb0c4d2bee57d8af9059e2c4257dc2c505922bea6efc63b09e9189e16289a48c47008400980b4899f189c267862299df176472746d388020e0c20946cf8ae61002065c0cb1da10b8e18583fb0d8506d614780490519032e0da8ab5036a090c06542a380460054059422f82f63ae2065ca0f019606d4369830b06520b8c131814d1e3208bc1fd86430d9e166c4a08e7b02be06bc1514b3f89520c940a046cf983216d2151c8631b8908be36982e30d9e06d418582631c3a0ca435e8d910c62190c23a847919de08c4117822d14b60ae409282a296730c2c32284970d852c6e0e08ee295930c9470c4ac5826e3c52531c03b1be522561928dde85c71b3c171895c8d9f032c78c814d036a0ca4369830b0c72381c35f8e7d17aa11d423c849905e2098c78d86cf14c62b2459f8b1b16722ccc18e8f1f1db51b3e0da8329029a1b4c065830b0c7239f417882630d7e126477f8ac501961b4c18586390d7e126477f8e7d04ca098c178816308f211d4703857d036a1b3c3a1820702ca071c148889501ea033c78e4ac58da60c2c31c86bf093211e423a8e070afa2f5406581b514662b1456183251bfa3c7e05d8f1d9cda39e278dca0f01961b4c18586390d7e126477f847908ea06d478d86cf8ff21c7c4dc8941063e12a46ef814101760a843678e789e371c2c06d4f19848e06d278bc49507ca11fc2224f159e1600fc1454f0786021d7c0cd89ca9e0b02ec73c4ef380de08ea73ccef304751b4e5068e79036a38e43694f0383862d8a73cc153036a090c3698303128239e455a80cb141606d41978263141e25dc73d8d39060208d43f18f051a923c1a73cc1b5065e098c0658e7d1cf206d419780cb1e0625da73ece7d051a14343544e799dba355611a8650968312ec0688e170bc61ed458cc74f0806116a553c6131aa9220e286850905211b4e76881b5156a1b4c0a681b50486091c4418b19154e0b345a04883819626e44a08a0b141e35ac3fa8c330fca25dc73c8bb9080627a2369c1b5156a283450781b5048e26e40a68941063a090c36988831c3239e63e28a0912ba276c2c585490be11b4e4dc8941063a220c70c83010fc6282473c8bb90b1627a436986b29e2713ac271868c9e2307d40514f0f877e3372786c4b30db93c2e1458e5303153c263a287ce9e0f0a3c07c89f49e0b0c0413181b50c26282c42f8a0f10c6250473d8d39035e1f8c5dc8d490d5e27a44fa857d0c8e18cc27a81f707753c0e18082631cf21f8c69c8a0e8bc3176c2f084f486c7106c24a836308791b4e24686d2825b30cc6c44127825a049c0144f01861635ea77fcca312ed3bc624c8b990b363bc22b6c6070ada192277ec423090139ce13183311ce513262648efb85f20cf277ccc370e8e04f411180ff03220ada76dc58d1db53b7e20187a69db702b46fe4e99815a035a745c3311d3134e62548325186e30cc69c4d8186663602729c28b0a2e0a3a238c65308cd05260a480e2879b1d6c21c83cd08e210b2720c2631c812e562e88aee972316ec5d3474d81821d323e3c1d105191d363a68aee8ba31c8417243fb851a144c73e41b59da2263c065897707f60c2c0da8bd50d7a1afc4fa857d08ea12644f480ad17221f1c5d3857104a616d40be828d04c626e418d85d1029a25023e3c3fb036a0c2c35f849913d22e4450484830d7a15f44c78a0f019625dc05687c697230fec0da830b170317f435e45d1818237f21fdced1029a2e045c88a09131e032c4bb8a0d036a250475284b706420cb4181830103ce2d545d3873f0b76174411381650e920fec1464b8197222e044c74b9381ea3a2a5c8cb911696) (ReplayFast.packedGroup 6 0xc8c37b45bf81f216fa778c30d1de139160fb8e449cc312247304ec781923c422edc5db1d8d36de2548db69f3712246f34f99863e2b3a7cbc319062a0c4c56a4f95937e370c50d4f9386021ac2673c12519cd2ca607c863f16523b3a7c8c4a1094628ba7c7cbb912d93e360bf828a9a0f057c6834d2181de348252ec4a10946127c52e4e9181823a427c5c4a10946237a7c4cacf15ca2aa456e4ced818233b27c3c0c112993e16258845e9bd711ec6f54f8380e20e3a7c0c017001a02ca7bfc3171df52b460b182f104ce2b427becc8508b9013602683708b3313d40f985989ef712841e94f7988fe11e42204f7789421b2a7bac30b0d853dce2508d789bdb0cc46f64f7185da0b9c1464ce199c210027b7c4a106320be41e94f6d89420c641e94f6b86321c9a686c06d1a193da624488d481e7004413280f31e153d9e1928a7e9e87121c4644c0384ce3d0a5ffcbff18060e546074bff872e0e645ff4b1f890e121458f4f6585f6066a690c4231a413d8e18a8efa8dfb1bf40864f6185f2066a686cd8f1a1a1be2489c487090a244a52dc12514b53d7e5e9836f0f7214541484f5d8a1214341464f5b8a160dd27acc6f51df53d5e17c897a9eab0c6473a4f53862639d27a8cc6d0d613966243848513c901360268e589e9f196c4db4e0f8616371436146f78942383a09fc4a30dee04fa7a6c17b009d3d2e1b9801309e93d261318333056d34ce24489628a27144c6994d2184ca34827a3c31706793d16244848713dd3d0e3198c909e83122424389188513345421f82890879034e007800d01a53cfe244848513f53cf65018e3d1379010e288836e807700ec02181389e770be417d897c9e7301a401f80929e6f128c79ac6f70281321e45c8bdd815a24ea5acc263190d2b1e5ac81cd03862b1a5accb59037a071c5634b5997ba07045ac4f33828e04e2798c0f501de3a3272cc309008e012c72c4f2f8c322fda794c11f08bd3c1e035806d14b53b6e56e8e3d159d3b4620d8cdd07ce117a74ac77f098939d617d8e751c190196035806502713a461908dd0965b12242438485165937f62518317041537ae23f84009bbf0a3c3038d3b9ca63a52694c77f098d329617c82fb11d9113e24f844e8c5718ac6ef4c63867234ea5d7c497096e2e2c35d86c117860b9c2ee86da964b125c5924b7f9c0212dc5bf859b17152dfe3a48d8505ce1b6258ac06f08bd2bee3ed852d19492a4600288ce950b141c28786a08143028415946279aea189c27a401f803e37aa157cafb151a2a141618a9081c30abc0704b1196fe03545d7471d9a52063428986bc8c17143438e401f803e006406941cf98a6182c2404005800a073c0658eda8c4f318c01180d2839f2c540e78e91162a19c43138004915f12dc1f78ba6915309b417941cf962a0cb47438b150cce2c4418280050376073c77880cb1bfa3b4445482c5115d3bc62d586350d793b46182832d18ae2baa6fec6d1162934ee62b8ef081c30384306826c9947125c21e4be7822e3c1a58dc63f0e212c565078b1502a63ca46fe8e391e52095c58acb11047e053458a8a0895df03045a9418986462bba022cd3d031201140c78d3b1e2d2c465888f2906760962588cb1116363b440024b1b939625dc7948005039e2c6c16289b8963700140b380cb060e3cb4193825318ae2f9c651886316353cb669e81890d792f9e183832716ee315c05b82a316372f9c3a48135035e2c6c5ad41cf839e00125f3c30717ce1d240d782bc9e570c1c3574f29837600120f4c1e9014e082239bc4b11c4506760ab873703393c9e17b833c9e4b0bec3594f238cd2108422e4f21882e0d542164f1f83ce0bf437846b585fe1ad277cc5550d4d1b4e25886d29dbf19cc752c38908c51f5e05d87d699730cbc0d283250952386c65c82b89bf30c346fc4ea3861a18a435f4def861a0bca6bac0210036034a080c59d0b563932002c10102a6040400280cb134a272c6f78d749d3b15042f74def9396032c4d28eb71bdd04064ae824902013a6625b84f51c9a177436e460f8c1e108c1364005800a25721cdc26b05710016002823d0201044e00f80110169043e1aa839a800b257400281010492054a002c00512b9000e0898003021d00160a68005019626946f789ca83d718dc62a400583d600140658d75134939ee17f8d8683d705344e54005941e263c080824b029a07ac06589cb023a00144d282f7067a1d7c6198a091d3627fa002c4471b9e06a40024ded823a33626e7c6770d4d2f161fa8cd88d5f125c6f6403b807602d2080c977178a054c5e289cb0196269417e81010d5e272c5078319067a1d7c6198e391b9d344e61b8c33112a362405d8d129b0b336c5abc49916ad35fe11a8edf0e9d1f5e07f86530b761f5a689c5bb047533de08e87dc97cf19d43a44bc58202090c4ae41658c0e1a22080c97702ca04040a94b578b522d5631a86ba8e9b0ccc6bf474989322e6435f859b0b52344a080c101049e2572080c101060e0594431894110be263c7528a0903ce1d24507832d16aa12dc38386db0db23a642ee85d713d212645c2474986421d32101c62f096e33da0b2c977029a1d244c789cb019626946ba8315019626944ae82d1141605942038ca282cb158408e833103ce032c4d282fd10be218c66c80bb01ae1c1c38487470e82088c101819102ca)))) (q (q (q (ReplayFast.packedGroup 6 0x30940f084f716d2305c018845b17b60a7416c80df9bc62fb204cc1d717f5020e025801f808204e200dc391003e020c1d1801a8107007c1d5839108b6332a00dc3ed08b605bc34e852f06ea0dcc6e983d707aa10d46208ba500360fbc0e7401f8a4a078434e852507fa06ec6128b6916fa00b400f876f0e61007e5b483fd16fa00b4349869d02de14940dd81d7184a020c00f829705b21802041c02d17f6015c612839106ea14645f68b8305b21cac14e86ff0106035404c821d1a62305a04ccbdb1756051c069401f96d20ff45be86930d3a05bc29281bb0ac2075c5fd857f07ae30942978429003e039c016805702ae0e446f18bed04ea140c5c182d90e4a1ca414c829b053a1d543e882db099e189417d84d50c0a0cf43af80df0dbe026438a401f885200b434e8c250a4a06ec3498c41177e09dc00f84cd09a218943e986ed0dc1007e02b81bb0342067c10e802d03762f6c37d808301aa007c5d546fb805a06ec37d876f99361b865c1860183ba2fb22bfcc2506960e44297807b06e62f4c214802b00962fb416c8b830afe3de428182970e4a1ca43b487d10c4a13443008f4b00ae067c10e8413095a1f8434885d70172034c200401f828e007a30acee3038206f45ad457f84e609d45e0452582de14bc1c88d1689ef2da41ca8c04839f12546398c4108f610740e783bb05e20bbc15b86db0d2105ce1d881e11a2d05be2ad836102de298c2ab8257152e09620b7cc170d3a309428685570ab6298c0b983610a5e142c602816f0e4a1da43498bed006e095c10e82d91a620a5c55f416f8a1a155c285855b14c605cc602825903fa05bc5f643618a1630145b4855914ce05cc2ad850d0d3a00c41ca869317da309416c8297164105ce2868c690d3a141c28587f3180a0d0c547855b0a1a13dc2978bed184a30840aa81bd006e09d42c4857f0b162fec0b987e71aca1c943958c230cee1dbc3ef8361182e185429286e095172ad412b47f38ab214345458c6917da06f454a803d0fe62fea54ac50b0d3a3014612842b88562efa545c69d15161a4c285850d09ee2a5254bc1ef0ab6141c2868d2d07de3d0c10d4a9597da3014612803704ea133c60e81729517298c2ad855703fa0962540c16717d9299e531855913862a04547855b0a0e15645458a971de22d5c5338a9915292a2e2ac8507151e2a041678a8b160a3bc45ab8ab116022a662c68c209517381c4f04a81951e298c2ad85070ab22bf44e18a9915162a041648af695172a642ac855b14c6270c16782c315152a663388677151e1564283855b14c62bf44e1865315322c1c5498b029533156433886770ab6298c4e18653161a0b3c54c4b0d9526276257ec9c315fa0b244aa4afd9842162c4b789b104c6398a549c319094a367c7b24a8f8aae15644ee850b180a2a3c549869d0a1a155c2ad8a630a5e2bf41318f7119f92bf65f68c69037a2afe6b28bfa951f2afc1ab869d0a1a15642ab855b15fa2da41ca8b0d151e2c8660b845b18de2c765ed829d17f52c3634982971617309416c8bec95fb1a742868eb315252afe286855715263b3c4fb4a938aae2a4c4d34a9f894237046bc4a938d3a14342858a93153e110c09b8c68953f156c2ab895e95271a742ac850d0aae141c285855b14c62a4c7d38abf16460b3c54f4abf8c423092549ce07164a3bc45ab8b0b16422bf455f8b1d15262c8c1aa816717c12c2e4ee895f059e3014586835516153e9e2ab8a129f03128c26284371c3d298e2ac855702a2298c2094f698956355a7accf811bc1346e18f86f698d3346c5f64a6398d214345f681c7037a2da45fd855b0a5e019c0db86770fbe142c283855919921f9c5318a4b1b65346e0e38b6898d31a742ac850d0aae142c7ac8f6909ee1a4c1e18c05184a31a4602862117da0cec01b8d1b02e131a65f68c25006e2e0c63483609ed305442094a6f8b1a29ba7acc55b0d3a141c6e689629e870bac173855b0ab20f9c1f883ed1cf208ec33b87a69b9b0c1c35e47e1892231022d8cdcd0fc216c2732ce150dee1e843f286951c191c4613187109ad30bec2c58d691df5376631c8f749b0b17b42d2c6f30f49080e2348f431ed212144658203118a361446b83191eb2234c31b8c55117a0be42d288d11cca3da47a1848511963d64469863718aa22f410188c50b4a234417c8d8511ae0c642348b391752230417482e7059e0b0c45d88c31bb23e9a2d2c5a516493d6610188c5090a232c7b48bd51f51361610188c5090a232c7b487ff10063d0c7d68d8511a63d6459c8fa985a223027acc203118a3d0c7b488030ffe12144658fad1b0a234c20388d10806231c2a28fa90afa16bc2f888bd1eb21f3a6c2cb251c16166c6c24fad8406231445c83171ed23d0c7d68c55117a3ec67d58efa9f5b080c462848511963da4322863711820b444694203890a232c3ff88031ed23d0c24183070c823eb446b8d9104061afa7d6cfad090a232c6f88f429f5f0c1c7444fad9ed212144658f2b11a6233432c8f4308d2101c4688fa31ae234fc70f88bf118638e445c4fab9a521d9a7d4c31506320c5c45f88d7168222e27d3c8cd18623e9a732c57d067a1d7c3b28c330de635e473285f09f4f35c46a18d79117e230c32981a505713e9619b86d69f4710dc2634fa18b360eea320c5a90c821b0a7cfc3251ab93e7624f84c29e23) (ReplayFast.packedGroup 6 0x546e347ad802a37123a8c0151ac11bfe00a8c8e8dfb00545e144f5802a2e12232c01509e900a600a8028874b015406e86fd0ba501a60208069074a0e3c2328df106e5189e24484a11bcd174e0178cde8b47128463e41d98a6607646b244f1971a30e40c444e7865a3c32222c38919e90e6e17882eb05150d862b5852f06c215a21a8c167040d0d36303839a85af0bdc1e940158f5a0b5c00a815282ab055428280370b450b5e531834d05ae139c43f835110e610d443c82d1088a20c21a8c34d0dfe1fcc43c434d89ce053c16b834d10fe0c644318b231c2a1bdc3cf87ab0ca630cc37a8a650662047437c8f2710610d361a68351152913b632c8d7889cf005441f44df8ca6389224ec319094212240fd42d785ae02e21eac4af0da9005600a8802869f0c9c37c434b894235c2151c32307a9005600a823f09da139c26f84f1029a189c4148bab0182204a049c6591f01008e2448f92802b1eb4431834f069620140a682a3002a008c2418489160e21cc409881b10f23ebc633886b0afa024c2a385f1064a314c3e284b11866357442d40239006214c01187ad10c612742e9886a893b1eb443184a3098a1e7c61b8023031220a4123886a8047008c049c2d71b0621fa011c7ad10c600540a685e7100e0a8c402834f0696128426287a50de6206c43988211ab615f46338750802b1eb4431801510fe0534049880510261eb44318f2b16461284262879f186e0d341928f810282194c07f84630045062e0e681c916b5024e3d68863002a05340c582470126127437f880b116a103c44348098abe1a9a0c5c86310d621fc250818a900f204c43584a30315201612782430f5a218c406814d1012226c4028321100d203616b8d829013228444d8807101a0f5440448b7864a2e52450c203113720a44358813154a21fa41bc32d0dad0d762c68d5285af298c2dd883706ba2c1c7b582d7107d221e45088b711362d7444342d786ba20dc2dd82d686bb174c1ae48a9879236f216bc14d05ad214e0a688128d8f1284363484b8b763daa2e9c5d310fd211618f8726906f101c1ae47d196ca1f445b347d38fa61a6434a8c2a8fa730bc34b8c288fa30e4c5b5475190d616344254729862a0cf237dcd85098d0df6192872686bb13b427380930f5a0d741be85e510c621fc422840302a62c1c3e88e39106d0df63d68863002a0d741fa81531bda21cc3e9883686bb024c1ae840310890d760a6835d07ea178c4098803105203045d5435d8b7621fc0a687ad10c60b5e5838727064a204a0fdc2fb07a5062e41083ab10f1009e0fd88a8803b122417d864a802b174c43588030df62e240a6849d0fe62c8c00a87a50981005637d814d102600545c487f3004e1bec379818b0c7203f4385814d0e52009c00e86d1156a04c409c807701b20304414418b860e1aa46e686bf0a8215f423a8b910bd5008e24e87f30d26216c19d8b2309be009c00a8853082e3444011818b05ae09bc07e818d177e09cc5f6418b89ce009c00e8297036e04c458e4023869a305c0498027003a005401187530ea231c43b8818b047e341c1be8bfa83170d2c602809309be0054151818b16fa2fb41e2835c8df7024c42286fb0ba62a2a5c4c6ff10f12c8e24288528efb1df43d24b21861a1b022e9c5d3067612f47344b0d867236ba459cc371c79174e25b85d308162e9c04988b2960f121c4254aef86422bba582c3311c692c0e31f8e36960318746284afd861a169c35e4af7861a3542222c0f908892afe1818d6e956318e454cc30b051d2a5e1318333171111161a583510c8a125c2224a95896a3ca2547c263064e0ada533c17505211bfe04988450dfe20fc2058a6310d60534401849d1026082c1d58829047e2082532c83710fe350c42d488b8f421f946a746ff91161eb4431885b0912127c37f8e950ecd1bfe04988450df6206c1648a64893b127425084a3093e1bfa532c8371eca024c42286fb05f621fc6848f47102524661998edc911724644454a638f5a218a48cc0930592206c37d884491170d3467388368f5b1024049884489fb193c354419f8956117a049c093033e078460f834b09fa0e4c60244fd833e024c1a684fd03aa2fd227ec34d11162f94049819f03c2303c09a8137179a2ed463d87ad09f9222e04981db033d024e00a801d0126067a440cd290fd91fce31b834b06a2328a394c4b70e51067e1a5834d033d1f4e0a682cb107d1f461a884a1063e13143cf8c331a861b2c78d885a8f07128c18e8f348edf1eb45c1475584c60c246b946f182b2056c378472b81822e72105c32104151ca61a683511bb91bfe1a683511102377444546fb869a0d2c376c56301220eca15ac607192a0ad455a86908dc3136427185b48dbf191438846258602162c24486b28c0b18145148545145518162a4854b14c90d7e01b835e8c0314e43c1457f8ce611722a7c32309121bda292c1c119a9024e1c8809288b3116466945038732330227bc5150fc113462c48f9a899f133c49285931229133e2c6858b12311336290854e886b0c642448e6487db121470a43d7862a0cf416f822687ab170c393420b8182082a1d5c3010b163e6a105c4a30912082a1d1c56b14ce14bc2b4429b8616124c6bd4299865a1b620e7c3b91939006e00d80990a49067e27b8c1680371a4c34e8525003606ec1c8852f180a)) (q (ReplayFast.packedGroup 6 0x12cc5c286d889e712cc277c307065a13a2270c41b15d50576243895702ba256c6f884e089d32e445d344e1890a25620aec48712ae12140ae89588657131c21b8f9e82bb0cac699801309060574183864112c2131c3cf8c3718662dfc71e894d12a23e7c4b286bf0d8218bc2cd886b042505761958d3302ba31543228961129e0b444a9415d9f560572195c13b1a6612f40b0cf2b02a505764a58f7f12a500961968dae8027004c1868c57067e0094009830d02c2057427483350d0e0cac311821b0afa219c43d882507ef12846a9432b80260c340b0815d0b4e188c10d40b3818237f2012c013061a00941968c56804b004c1868c6709d1008623f83f708b9004e0098021016600920afc2f9175d00960af849910820cac25c83b9080e12042708e6f09de1ae412a802509e6385c6a081330886109a277c16102c60bcc19a825489c3057c24c832b09720ee424084e100260f645d084330d750cae42084e882bf210427484ef18ce0c2c195815e89d313a40a944ef8d0e13bc19a8c5705ea211c243883b1eda21ea277c847103a13bc17c883a89df20ec24388331981057e2fe84e904b209440a98e1304b213bc0af815d0bfe2b1a277c88f09de0c6444b468789d2217a2fec1370d0e17f4195c847105a13a440e880f0656217a407c15f02c6054c41d8e09185d0cae1958243101e209440bc4a316b91a1e40b81370bfa04d43438841860e21d2343c15f02c6094465488ad114e0b2445245fd82c6057467444ef9126223c4468891112e0be42438f7a89d32f942778c1d09d21a1c42044e989de057c0b185fd05ce0ae427482b68d0f0c2c2fe44e9983a13a427981251d7e1a1a420c84f11620b0c455483386320c5445145fd892617f436044ef983a13a4270814f09de20cc40b823d1aea219c4378c51104a03042048565108215145d64833983a0b5443744ef867613bc419825489df124c27784e1061630e43604833829e226455a8889067a1d7c619887b156a222460e886f18a2057c0b18d5d1c3e215c329865b1066049419782c0983b0a6c6144875867e315a427c2d105962292257c4af1b4d1046651885f193a30a443a8c1d106632c4427848d06260bec0b1815d1cea2d7c19e86130ec20a343f28309103a30d45dc88670822211a651c875183a20cc64e8ca31962213c246865306260bec0b1815d1cea2d7c19e86130c421d7c4168c33051a3dc47b9830910f630d475f8866996305746584ca3993a3074419815d194632c67678cb099833dec43d47bf8f7e1722658c2c31059328e64e8eff10ea213c2468c1d10663d4c43a4c9d983a20cc165886e983b21d464e880f183a215c092815f02c6362c654887b104a13c43ff4c9d82be058c7044c1d82be058c60e8e09101d323e6368f9c983b129c2248875191e0bec64e8c1c991f21d40af844710ae058c704880f094e0bec6478c9d81fe0c5c7088140991f057c0b182b7057a0ccc3298a9310f532060848ef691330bdc17c889898e3122473a4c678672315a195c32b060e315a629c45719c130d643a858b103930a6614887502a220ec4168c3518a3053c4074c3582be0c5c61a887b09523d943af8c3718662cfc36580ff0ca60af46174c358a0a30be161883291130c5c18c88888c47004c01080b31bf2188a614c14f18512f960a8883a947f28fc5f24c29901e30d44168c29061a315a614c151185230ba456c2c5059e22b2614c49302be058c15b82b9026a31446298c290d3a17e435d4c53985213a427084090ad1314624984ef09c2057c0ae81e30ac21a7435d8c39880a16d261ac82d02a210341888c2f0a0a0cbc433887b0ffe30d44124c2f90660b0c41d4447824a111a615c637188130a60af815d158e078c40b4c1d89d2057c2798163056e0af4199868697eb0b9c15b4be18cda199c3f98b24979b165c5e686db08ea11f436082eb0af52f3617382ef0d8211e42bd4213901a084a568c67f15a123b63228d2291d706945cd48e9815a25fa267c4cf11d223ac2c488ec979336ec26240b5802e003405a4bc396062f4c7674bc1891a1cea5d7c3171c2233b25cec1f71f412e566dd80d89723174c36c4b89893e2ec2094c423025211825c2c67f0cf211925bfc4a319d92d7e17d8e7696b303e453348378b7620da591c4a1163b1214583cc7d1a9d2bae1c18f848f1719bc3148a6515a1130620b84c10f1610c2568c4b30da91f8624984ab164a18dc3f08d4b1aae012c6f44a8b895e124c36c85d30db529962ee85d708c91836297860d08c9140e25b8bc8899b023c0458028838b1afc23a86d918ae202a02bc4fb00ae071428187bb09991db61868ea31de21b042ce84648ba714d4360857109e914163388cb086bf14142e9876d06bd1b5e3578b2505d20b9c39686d70b9e1fca531c2fb1e8d29463468b590d0d166628a86c2802b00542cc491f802a383a45ac01515a1228600a8d9c913700547984887802a2dfa43fc015175d18ae00a862a820300540804127802a049a43cc0151a0521ce00a8e988e9300543a445e1802a1782435c01519dd218e00a8ee88b9b00542e6485b802a2baa429c01514a120fe00a8b5e9063005477640cf802a033a414c0151d19031600a80c490430054671481b802a3a0a409c0151be9203600a8e4c9017005466d4807802a247a402c0151c59200e00a8c808fe7) (ReplayFast.packedGroup 6 0x126462a83b90b5e12043048e6f00f214545d084278022109a42cc6d90cce216a428c319186235c2424cd4918da2ec241ec31507a520d6700876c830f061c69e8888905f098c65c4827848e054a40fc0ff069d1fd620d87f4903314541b748118c722a2a400c4b70eb91f662a887f28f2f175c2fe4503865a12dc281885b108e1b622e5c6711b0211ec1358cb30ca2173c2e587f316aa1192135c26b1bad1e4e5788e070c721fcc33986a28dab3c04703830b0c7211dc23a85a10b2e071440582ed0c221b542e787f28e6f213c2d085970d8719cc33484648d3f106c39b457f860e1afa2b9c3330cf61b72277c2eb1ce113562108e7e89a715cc360448b8b962f32228c5ab0d85113e1b4836b115a1e044298b191ca10f5e25883890afe118c0a28dea869302345f3808900510d1e31b8b251db21a7a1a2c1090f050d0e1c58f848217173c5684007800e21641a188610216121c24288491be22142085c34310c2042c25088688217001c42c834310c20d241a3887d0966042c40884a3068a20f4688834310c2120c24484ef10ed0d1643e810b10220d0c43084a3000e2164263879f0f5630dc37a8f7f103e200467688271b5a08f443882d51031042e0a6883d0672001c42c84b306862184263879f0f561d1c37a80090176034441383d70b761d3436e88350cde0b2c438400986722f42003c34310c2127c434834310c2001c41e8349068a002422787930f46131a004c34310c21214428848910ee3cac43884830cb21cac43e4007868621841a2834917ca1e44227849f08a2131c3d586f50f2e121442884871092122443b848b09aa002400384d3054220d436f833d105e042c18c82d10e2e1f643324be58686322c4304797868621842428851090e21242448877093e1e5c18b88350dbe20bc16888710c6e315477d881e90ff22340d2825890d30d241a38d1089170bdc17c882f0916207a421c489191e31823c0c1cf083e20a23aec49709dd1cee25b84e88e5712dc277468f8182035a1a1c34317c913d6183859b09e9122e3228c54868710144248343081a21a2234c57d10fd0f2e1b780430a2a1aea1a1c3cb07860d0a1e5c14f10210d0e3ae8849091621dc347887d17aa20bc17b831706860d1c400887f156a0cf42be88270ec22ebc3ad846907951a3e20488430d1e18dc00d468f90e2124419d873b11da0b44417448b891612a42048343068a21dc43e8ab50d1e2004413872b1801122e43b834306920d1c2498851091611cc3c083cb0afa1634590881e8e570fc4395475d97fa0bec1a183471092361c2c4875c985f0d946e44c2b84c63a2a614c2631b15307623b8f848feb0e0c54a473b895230743fa873b0916216441e887110a22aa416888350dbe20ba60ec8591f3e21c25fec48f10911e5e1a48345021211443cb87231c792e7e32e831d02122e7a5f2c15110792f8619988a6975b12d46ab4b918606306a5c2c1a5065e1ce411d4b5d861618e46ea40698a7201a20a5c2631ca6201437c40c5818a052a54ccb6b03822ff2419c83312652a2e1318a9894cb123c70a473b868e0d2439d49578b361192347c49312ae1a3c5aa836e8d1f124c4ab86c10d760b9c18585150d1e34ba4abc3d90085247e2438e1489d30cb4183849909d10a9e5fd82a717b51d0e0248742916307bc11d48918b122242367c1bd17d915c62b886ce90e7143c2b984648027004c439484f8026213a36bc0130dad13a600984e889df004c27744f3802613ca2fec0130bf920c6009883087e7004c1f942138026084a266c013099922b60098a649157004c5c245d38026174a3b6c0130ed91e2e009878a914f004c54546018026180200ac01300292296009891e9137004c44d48878026221a43fc01310fd18ae009862a8203004c08041278026049a43cc01310f11ae600986b88e93004c3a445e180261782435c01310d5218e00988628b9b004c2e6485b8026216a429c01310a520fe009883e8c47004c31140cf8026033a414c0131051031600980c49027004c409480d80262032451c0131d85202e009880a900b004c40248038026200a3f9c0130fe51eb600987ac8ea3004c3a846fd80261bf227ac01309e9119600984648053004c014489980be3342076c03301d9225e17b8f6c912706f45fe4891891e2d7a41dc4a107551046244858b18790d0657381528027004c19f834118ad004e41d8013082122366198c37095222340a0447181fe11c2447c48916bd22366b68e1e8fff0cd46f7401380261ffa444cd150092110a43dc41b09620e242bf487598de3df2439c3070e9121be24c86c28dcf358c6cc86d485630ac415582f283a7016c04b86e680e701cc0e948678762378242fc5311be23e0a076c0dd01d9215e335826b0575213e24b8637164a16842cb86bf0d3e0ba42a88c9108c9107620e81ce908f05bc73e401b8d46006c35448418a12141c35d4459806211623e0c52d0a1a07743e04833928e353c49e48318ca219c42e585cf0c561a8a36bcbe10c6e1b5a010c47d0041183618e8c8089db128427642b58a760ad20b1c1630c1920b624b8c2a825312d40944825864e2e6a36fc30b0dbd190624c864090370bbc40d481d8b3e392a026c043009900562e68014901f08cc6bf46b9866621ca343c3011c5518be0568db88c470ccc41843f389660fcc5ce8b848bfb))) (q (q (ReplayFast.packedGroup 6 0x2eb2160c2630581167e2d6859f08c906fe6258028810b2df45d58bfb16d22fb461181bf010907360e68a9895c318e462a4acf963e2b3c6e18ae0972b2e542634c8b8c3210c2640c31918e30c8c7cc43f99052108c1fc8f8498cf12f42094c578aa6156423240c5866a0312628c42108c12ffe2638dbb01b51f465ff87d08aef15dc40e4c4b8dfe0ef2425cf85109637aa623cdeb1f092d560928d2696830e2c23146ed87061bb2566caeb101f048c407464d8b561932532c38319cd28de1348dee93b312c47c28cbb08b9168e5968ae3159a2b6c2d18d4e90ab358c6cc84e68bab175467c480f823200a23e5c4cd076516062c0824d016516062ca8df90e1202cc2c08ab50e2e23342ca8df90e122d522c0c4bd047e160238bc14d01651ba61968858833316ec6f540b38166103405984050332280226bc30d0d5d06664f389d9119a02cc4e487cb18960c6450188550d8a08740a7893f146e1d7c3b28c3718661bcc44a8b3f1c3e150c05d80bf017a03fc3298b5f0caa196c693880f1346362432b85bb0b7a066426b873d12b61c5c6ad81110b1a1ba251bcf7f12ea0b5453249d993ce23342ca80b313921f2c24984090536203c6258319067a1d7c3b08765029e30cc3ad86f3127e387c329834713b21cd436085db0c6a18a417382eb061a119468981a704b127664ec89f306aa15f42f883cf0a9229943ab47cb9402233405987cb168228dc4c64b41940e27242ca80b3140609543a882cb136d1f2e2ca80b31392124c14d880f16820c6412a833d061a26343b286c10b861f2a5a0ca070b2a02cc249883504a928de552814f127d1ba6374825f0e2902ce05989fe8313311c0c4480b9de2202a3bec77d079d02ce0598407146d299611e895a946f272451b8a650e123dbc4ba4a658166272451b8595119a09043848b4114ca128436284c51eda1e7c4078c331ee6194c5828b5e946f27240598a3718972ad45034a37919a28dc5324c3d90163e925a0cebb101e3db251bce05140d171e1318c4b1bda04741988d0d1c1102ce05989fe87cb12dc19c885b039e02c4057841f10f2214a059c0b30b2a27241f28975140e0c647d843e58b8e37e41f2480f85ee268a1f2c709140e128418c8f6d1ed6131417b85bb0f3e268c6198f730ca6203c49f80d11bda3b4c1f28b5e901f30dc0a08ac901fe349c4db45c79bf2171a1f2c1ef061a18e47508d6f05220a3c0ba82ed04ca033c11d8c6f042e292c6ec416d8b0e05b4103434182d605b45f340b3940202cc46689c9068225d41f28b41127e3eac7bf4341868202ca005c0dd00151e26407823a816702cc12a43e592ea0f444f340b3939223342ca8789146e29942d780b3090a27cc59c83e494cb1c24059c98d016624fa51bca371405000600086e4946f0c3419c83e5059626dc08e8e410df237b413181f3187a20323c4c595096e32dc43047459de21db4751886b0cda3e92333c1750735002e0888295001511be333886a87a30be424380ad0b1a2994710846f07a21e2437a8745146d299617c87a10f561d0437a8a3784120b8477d4209815a16341044709890e279a2e3c9e7090e16022c2c5ab0b3a11922a1c5430b0a17c22e2c53b0d2116561ba8a0489ff16342f644af96fe30dc3cf84a31c410dd61ba8151095d0e8e351801b07461aa21b5c36b088512be1ba84ff095e2724202821d029e215449f8a07084e279a257c14f139212bc2028a01127e279c2c7c317112110ee21d813889ff13fc206837489ff0dd44e48a01080a053c384889113cd0dd61ba833b0b1d0dd64ff815306ea272424e8a0687cb268c1688a0286eb27241ba88cd07ca2d0451b43e595ce0dd64ff858f07ca054c1ba848912ea38147b78a0686eb315c0fe82fb18e2223c19e87670efe1d7c61984ff0bce263442a8e05140e128453286cb0d9a180c2e385c506ea16521f2c58f07ca314462bc3151319314617d833d0ec21f94500862512e90f961f28152987b226c72943e587ca163a61cc44f08850f962448581131a280419c84bb062a31c444788910c2615f44f383b91872268c31089f3092a073c20f844f07ca110c0588c34889f12ec0e7841f083a0ce42274c398672095c75081751ab20a441328c358266214a5f2c5ad0c91163e2c789c9048e27fc11f814d17c92ff638784d697cb2ad452e8be497cf1bac26b4be594020eac4ba4bcd866e3afa5d0c489098a31b45dc4b5f94063d3c5034b55927e3a444c6414b8612098c08e83311bda399c44d814a839b073478145819402160450347bd860221223abc9e7015a25d22c7c8cd139205344ff898d041624fa2c0c9ff05462632213c4a9062e224424782fb16be39d419e858f0b021d7c6198d791b12148c3018426873f1584350435386a60e7a2e4c56f0a46180c2c784278b921d5c39e43758f7a1cf20e9c42706e9001e00381d282ab001c0aa419d800e0672372c0070dc9002e003800a8e7b001c39e44d7800e135a545c00719ad1bae00386ea8dc7001c3714a3793ce1e6c4ba4709862e0c5451b468783ce1a1a383c0c101ae1c1c3848c370eb6351c6764a51890e3dba43ec69b0bd22fda43bce5d14a121c617f84d08f5f001c180832509121314393879f0f4230cc3f28e1f1f261acc301852309fe160c3d742a5854a088a434cd4918b634fa42cc4b710b12186778885890b7) (ReplayFast.packedGroup 6 0x15dc0a94293897a054c00180c70eee1b347028165825e106c184840b01f2047c63b8bad0a721a240b2826705251dde06387770c0312f40a98003092a106c2bbc4b50aee106c07c811f18ee31fc639860117591dde25e8153018e1dce25e841b023e1c0657584128d9b12f40a980c7000601a620d80f91606047c63b8ead175a01a409c444586320c4c52743f994aa28d41518a56825f2fac44d830904c60cc409780e51f1a214a066c53108c5031e25e815307f2101c1fc87cd098e1eac37a879f1866000c6a084450163002406380cd0612348444d802902fe02c4750828b1c5e099c2d78be4888b37e4380877687f312f40a984450816111425e87cd0006012e1c18309023e2a54025847704c62fac2e3822f07f111166a08e590f9a131c3cf8c330006319c70284451326265c6e18f731306194c739444598ce000c263879f18661e843f287ab0dea1f3472c8d411c0a1dcc2d383150ffe12843668f730b76194c690811f0fea11145e882ef1ce22a6445247ff94320b2c4e08d210fea2faa3b9c7731ee6194c3ff89931316380c4ca47ff971a285c6e18e73137d1fd605d889b105205fc6de8b95014a01dc7af804e8f9b131c25e81470f9a054a380c7010ee51f360018ae10f561bd43cf8c331a822c343b98701080e1dda380c49d0e011dde5098b8d1321051e25e814702a519a64a48b7f132d051e2638777000619a46a0879f1866051c3e68f730ca632d423b8f008f9b18e46158ea70f99051e25a8e590f561bd43cf8c33097a126c3b98f6b1ee616ec3298e29028e314a3bbc4bd0eee054a3e6c9c1059225923d4c94316fe26423bbc4c70f561bd40018c2b18ce2c3475d877704821dcc7b289948eef3aec5c689bf0592092c4b14773932e2e3450d470194360d2c4ca46fd89322292334c66f023e38a2326c86b07e5134e26988a28b5b121c4d945a38836372a2abc48913a114fe24289c6882b0b444d643ff861a11dc21086bf0c9a1b020dcc1ef0ffd000e25e8153082a14fc001841b0962047c63b8d570ca6131c3cf83f118662f444e983111eed000e29f84151be2000c12083ff037212c42ab41b9883612c47a2811f18ee355c329838907160fbc1f88a9f184606e45d589ad17f60b441108af48aaf125c08f8ed08a7f002420a83f10b5910560018407097a054c001840b0006381412083ff0a7e274c26387a10872266c72c89c7139e26144e189c50c3a3c441aa842d0ca6105463b453f800638141208e5907fe131c3cf84670e8e2a7c08f88970ca60c644c089a90cb63db44cc82df17d63af415e4467935a11461688a188883169c59243ff87fe21ec001841b00a231dc334884700290ffe25e81530006110420383fe888309042588af71de22bf423b8629002a17343398551071214fc233806f049604bc0d843ff9cb2000c1208aff07fe274c2d1811f1dbe109619187270dee194c231838b07e22eac0dc822117f50ffe00183ff023e3b7c2508e59098a1e7c6198f730ca631dc35384210aae00521ffcaff135a0f7e4fe83df0f42131a1efc7e51a9e286a1eecc311af10e9605c83ff00110dee24b83bf07821bf44018440852b342c2c24003800612f409487f502a504a625e80499be2104a001c4bd052a01240a98403023e000c025404980920a54086cc671bf216e461288fb11a50186490891d054623ca024c4bd02a61144258806108be108423b8463052a012409483f908060432094c4b100121d3c5f58c5c821b350422884b100c2117c21084630ca601246fc81770cfe14bc1bd810d07b21f440468256821b02c47378041182e2da41cb8c1e80c312f40a9838b08a201241dc84b100c202bc0948efd021a10941f8813707be2eac5b480d516f90436024838b00c202bc0948389052a0fc40048beb0d1101861c4845100920ee4030845507e204321bdcf3f13c62b5c37b410d81620f74086436d81620e242cf83f102190a562288049097a0a540a984b108be108c23b84630cde3c8c76f8df91e7e35040bb83f910a6100c3a783110b76329c393864f0036278a0bbc59f0162043473783f502ed0a5625e8153097a0124228829507160ee425880af1dfa0f7c76f838b015e04a4334859f1a8237e41f8836d17a10dde0b786a886db0b9c177821b04ae07740bc84fc815f20a405742959dbe02c403086690b3e0fc40a9810d9a8204345e84177903a0db4232410d85ce0bbc10d817704ad018605884b108c20184210836d01bb11941f7881c80c32a642308db30842167a024c4bd18ce01240a9800387060494224813b052e0e4460b8bdb0006018460a404998ce12f4024845102a6012e575842108ee0e0c23183910276016444f8c5d0d1237ac29783f9018e023c025405981720ce45e24049897a054c6a0845118ce3b7c57584770eda0124714866f070612c47918a7480932bac23b8e2907060e446f58dfb07f2023c09c80490c2a2f6c60b87cd17f5012e02c802b096211243d4837700962b1c5ed83a506f61dcc3bb82950e02043404380dd16a10e965dd8be9074a2d9a53acca70c9e3a9c12b4451897a3a4a0dfc30d0c6a1142057c1bf015e00a2512c2f710791f2e53a8a2504162a8a3d4c45f0826108c3e542c18f520b02625c80f1f092c7e18c8e190f3d2a6623b8d249213244449589291c062482481cdc3120610d448445ad828e)) (q (ReplayFast.packedGroup 6 0xfc10a80b50f62000c12682490c0204b201fc1130092000c124824d009e053407285bb060a04b40518ca71986331c19f803f05560bca01fc1cd026a00fc0c68d2114b600a462e8b40825b1a0c7c88293098a3a443cf812d14fd044e0248003049209340278ca71986331c0a680e50b760c1410d857d100e000c12682490c021a0c7c8812f01c33614262404f8962000c072824d04920124182832d179e1b6442a85d71156013c10a80b50226060c15680e110ce1852156cbcf10aa18040704183979e0cb41828ee7193d03860a684b1065a1b641b3856d02660384323829081c30384179404f80060cb4126824900920c14027860b0a0e086a027c0a300060924182804f03060604407871d0092000c126814d179e09241b38f450faa128c74884c50f421f94212404f8146000c182821b0b560124001824d179e092442a804f0e990aae7358d2b055a0aac3a140e5800609341248049060a07cc108820d09621b0c0a680e5194e179466183890a6a17f43aeccfb0d8117f6300836c81cb000c12682ef03e60924361820d041e07c41788049060a17f40728ee705162214099874d8c020d9a072c5fd000612c41268249009212f402780e506ce1d741ff870081cb185430081370ad603942664367829a12c42b688af1aad013e0998135101e013c1b38c668d8739ac5e78eee8adb2cb4361856c8e8739ac67a86f90f62329c68c46ed88c6311c156853b1dc11b3624b8cdc8d8f118c62386530b761b1a361c88102ba04bc3e586cd1d2229cc3618a7c8d9b288c51686c38b123cba1c3c3870a5e118a0aec48702ba288a341c15d125908a60a682288c0b29c47488a208aef0a743c1456d94f63a4451545598c0a3a4453d854514f113f62448994887f12c43a6868314c110962128992807b010401e843e884b26546308980833327640cc8236818f108c37f80c686c712cc3cc8c7516290126001823f0006012425e824d1bf2104c2588249060a0cfc058406b8d8618ac351404980d6106c0018249049a01242bb8165025632b41b1816f0d8607cc33b8e6b004a0c141b683b1075a1854221833f04fa1d0a095c67302de15a2035c06b0806000c1248577009201ac2a9812b0ab212c41c18f2308ca1504126802506da13f4212412b9cd63a5c33b8327069e04aa27ec049076201aa212c43b03e63cfc30a82171ce213142dd879f0f4a30dc379856c80d73cfc2bb8049000609341248025097a0e8c284869d084a15a40b283890a5a14cc23b8deb00d608a42098615042e3b22024c00304921a9c33b8e6b004a09342bb80490d9a180410b820d0ce61f0c354851708ca39c40e683f509f91b36201836c8093000c12684bd0092000c12486a70cee39ac33987c30aee09340128f3f0d9a167c37682290a3218042124519841a085479c8519007e39bc1de8c4a8c0318040e181c917bd1bb679f824d04921b3e0e68425884a3e1c14946cd8006093463340b187063c8c05885530eda161423b86bd0d3a0592058cef10d4e1aa433b86730d8618e473380b101c22baa327cbfb0386307a307c6cf17f518064498bee8aef0534001456d8bde1ea227ec08f011601dc1c184031e8a10ec2b68f85084613f4266456d8232203c27ec6ff014602945e480da887712842518948884b34cc1d2c2931d223d9c6e8436d9e8a0d361498e9112990c4663a8c9908c50ac63e184fc82cb1a8c353850902c90a4e5178a1f054628a2035cca100d62d020bbc6c30d4d059625886a708ba32d41c48568825f29e47488a28825719dc35186a70a12193c272834d1d2e215a06ecbd71d51031e30782f2816310843078e6708c902be09586ff056101a617f89d0802b17745684003802a000c25e8577097a054c0018015015e38140b2800300d20052057c0150c020e9400a404b8c32273a00ac4bd1d560054203804a802b12f40a9804b000604bc00a80c7023e381472c89d3159e3c443298ea50849012e2b6804b1bf23cfc25e800302a60054058812f018e274c638811f0006348437b86530d99012e25e8153002a000c0258c66802b15b40578015000502be25e829302a610ec6fc8f3f00062bc40638d21023e03740578edf06da3e140bb881d10a616ec18886ec887712f40a98c67023e10ec12b46ed8e4e274a21dc6ed012210ec753456d897a3aaa1c5c49711d90dde2598da6828f2a642c28dd8802b3ac457881470ce600520a3c6a30d4e18f42a88014818f051c20380c686db1b0c120c63d06ed031e063814704821dcc32984bd000615dc0a98203025e0db46fc856d153e309449089290c3224aa1b6c241097a000c0a980c7028e1dcc08f8d21096a080c5788673015e117c0bb88291096235a057c38b06da02ba3b9c4bd02a6047c0018d210d9b31dc231842107160e240bb80ae81bb31dc210811f08c61a8c353863d0a620372120c4bd02a6000c0a38577052602c20a3c4bd02a6051c0018069048205940a383a5897a1dcc0a94241897a054c08f84b508360e9422f41478d9a09043668147097a054c0638203098e38143d087e50eee194c54f88d68eef12f40018153025e381408f820308c61ddc6138c7512120a9c4818906809b0dbc28a804c8eef169c08f8c771532118c2108f750712190c00a46cd828e12f400181530096104a149cb0d02a5031e00184bd018e0a4c2bbc4950836) (ReplayFast.packedGroup 6 0x177c61e45fd8666126437c86c10bcb166c2d4880c8af31afc360850f0c45122e2d486fc821b07d443c410b82ce2a32063c10b021901ae24580c719661a040354197811e10ba0cac195032e2f9a0f9c1f30af10ace1998b9b0df20acc36e45d981de03d401445cf9c0e18e42ce880b0d4511ee19b874508ea368436c85d910150aae6c086710ca211ec23a85df0bb205742328635150a1aea0c6cef1061a38040c6883505da173c5c582ab0d79173e23b859d0b0a1adc405861082b705640ad87148b57105c645459f82fe00a22c0c35516f515b618588a68ab3059c5bb45379ab63c241a8453587ce11521eac1ef065e28da109c66f07a9031e24580c709b2084a035c67b101a1fcc03542138b9e084a28ccc5b0c4911fe328891905662a5a1cfc30b0c72381c13185a10b2e0fec402839e858311fc59241f1861a098c73381f0838b0c2431c8e071de216740e2420d86720c2470580b91e26396c29a846510ee181c1068e8083e3098c1998518824f05d41848e4103e20ccc1318e67030205fc40681271ca20b043ee45199ab21eb434081ab17350ffe0fa83fe8983098c1988def03e20c2473384c08a230bc4175828e89eb260411e894e89c32ee446a44c18c72398c0da8805024e1be223fc84f0b42165c40244719dd6261222ec30110d1111618983d2887b21ec31544258a2214546e643ff865e306a1fcc8c3015a25aa1d6c4a112910e9617d8946870f0be4497436d8de6356a1b5c58d1a890d9e4bf881711ad0d661ac8f4486b7220431243599e5639621a6cb4b14310c46056892e85e70e0c14142b38a6e3a5a156c6390d450aae3148464852711dc6c84283986630dc2588db7167e387c23f847084fb22fc056896684d723a446b4229892e30ba10cc41b07fd085e24c84f48233127c08c412b825615aa107c28304f907061848d76833303dc1b5418d896e21820c1c327172105ce18b844482cb000c2c0415d8cd609aa096c32f11d504a617c8f1c82331214260411383923472086c48b0616031c3d684770d7a16843f988ab1cfd031e18580b18f5a1afa057c6350f15028e2438988811f0d6c1ac8be6810b0c54042408b9f560cf2042c593111d01b67c789d080d70c2c32186bc80d31cdc59240618f5a1af202bc4870ded012679d8069155d00fe1cc80568007000c11f8003049a018404284b1007e34ac73581251aad00fe0248061007e080c035806d025213841078135039901ae258803f0006053402480610836080c042887b02ca211c036806b03e60efc6f88c670706138409a8615039a085c2a080a280db012401f8203010a04b2024c003004a00fc0308085065a37c445d8c6709c204d40244061810a01840c18003060a39ac19381251cd634ac3768a3908c501860458061007e0214001814d040606640368383041e07343008135011e2bac23181c1194e3b5c547818c80db15ac32740618006021418280611bf2319c19f80b080c3022c0308383007e000c0a68f8b040601b405784c501761e7c619811911ad028e2bd85bb1f1601b4262879f0f4a36dc37985ef124d018601f80850006022c45d83a300c2319c31e8af102ba08a409a8edf0b3e05cc089408b80060cb425986db01462f3c0128085007e0c1408688bb0092022c09a8137011e2bac063818111061802086c10d0302183c45d42159e3239aa107c3830962021457d81c115d611740928df683830e0c001814d007e37ac05d80ae8333238c47088e511b2170c1be40af80da02bc192832111ed018610188d711a2018415188f5164623ba0c1c4b3179e1b9a058c4b1016105765b481c117f504be24382a2825b238c47082a311c904660cc80ff0d8d02be6e8806c8143244c7958f4080db237446d82a311bd019e0338135062100fe01f823f000501265e78855039a182c30a403f8092100c01f4049807e0ee42588085000601b411480490fce34ac2004049800602140368229007e37c4050814d049a01242b58df9015e180410b8518815f3cfc1a6406d807e000c6fc8df1014205341268049010a0c1409680d30232363c0368d2b147202ba096cdf91be2053412681191cd60494695824d060a0cfc37641199e7e15ac36740a1800612c419686db07ea012401f8df9010a000c126814d096237c419686db0b763cfc05086d90cf217742cf8bcf10aa15ac0e681138a321802050c605025e15642f785a5098d02161248002807f021405d803f00ee2e5201fc003049a012412480a10ad60e0c0428cc9029a02ec01f8d8309620c140898615042e14342b3852f070e1d7407f8f45075a04fc6028c2111520fe2050c003029a021405d803f1b06093412483050226034c0e68d8f00da34ac05080af815e118a089c15d07490216001803f1b0612c4126824900920c1425e86d308fe11e4042856b07060ec41d68f8508ba3254656852f087a1afc2b384dd0a1a1a245f586150ad90216001824d007e12f4369847f010a000c12684bd026a1c02042c003049a00fc25e86d308f2360c1248305029a021410a82191b220db42fe8d2b02250216001824d007e12f436983c108f211fc258841307ce0e445758c530766048c08c8c95172e0212089c215041e2b1c73582b3024a33d2072c18b16d500fe1fa803e81470cb43cb404f817e02f4375403f8006053412682490b7601240278ca71986))))) (q (q (q (ReplayFast.packedGroup 6 0x2842093c4a10b8616343f84101824e343a077cc270d2e307a04ec29d044901a6077898101de22fc0778069020202740b2899304360ce416a82cb129a07c44c1421b82f2028c7ce879f186613b44cb4179893216bc229409d932605e44b38e05061626441e8898909320b54165894d1306098c36f8ded160a17f4145822f013a1794764417993260cec4b3899705f20c6419e875f0ece30cc3bf8d5d07da02cc1c5898a820303bc034810104360c240bc83391c0a02e42ee8e87000621dc1788165093e175c25c89951322122417d884909a20f4c4c589890626107407c89831ca61ae210dc1791c0a02e42dd8f3b12ce2654208899082f3265421a8996820301a44c980ef820203bc4604101889e01a407784b913520c54344830d02ca127c6fc899f090e3e741e9879f0f4a0b7c16a82cb18661d1c385894f133213b408e8ded135a02ec113822301ae16ec0c880a51ca215cc3088681020239c4232817904351a262df89688b4f12244d5444f81de113c3448164889f03bc19d8aaf0b4d03be22780ef00d21b1c46982d50676000c059849f0406130c3cf8c3309da235c45d82cb067207c446146c78676095418a8e050d8e128446b46c784060f4c17c88bc8ccf196437b444f889e03bc03481651bf21b1c33383390dce0b5416586eb03e21b5c4da46eb8b8e2542373cdf90d8e199c0b289f90dae171c4b082c913791b5e19c81750ca20994369886301711b4e7508c350521199e72c8165062a199c7ce879f1866357416a82cb13fa25944e082630ca1199e0b2866704c6171c32889f88d8f1b7c32286c705aa0b2c766817512a11b1e4de82c916b22582333ce59062a286423689bc889f01a422783150cce131c3cf87ab0e8e1bd47b1872905be0b2c4b582631d3d1b0e72c89fd1ede25ca333cf570e521d9c3bf89ed123e25ec50c83d11c0a2842327c48713d9113e203844e8b7f3eac7b145a79f561ca20e2c48513f103be03480ef02ca000c0e284c1862a2eda0e2c1c5142e27ec16a89630596194413189be838b071418480f9142e286c19c8e870172177416a88770cce258a0e2c315142e3e8c6ae40ef862a3cec04540858cc6350c3ca8e2480d301a40b2808501de260457084c1038a028c7cb898308da265a077c5a701de16fc0c689ac8b7f0c3415183f7090a15f45d489a081df18e426081c51d4219ec4e082c912ca05d45338f7101de30d22d3c1650b7e269c18685a7088237e435e89a11cb2267c3098b89082e1e8421c842d08160d544ce45bf862a059475d8ae10982071450a89eb1376121c2364069810a01a42df88bf118222f47b1875f18660d2c36188d68b7f01a4042864f13020c2c31c86c312ce265c1e88f6f1312121443785bf13151b0e31c830b0d8d193e361864f135a25a41e88887133d1b0e18586390d861b1e05c8c631cda381a361c67b12fe0f4432689f088db198c37b4069810a01a44c0899112ce1b54326899701463dba034c08508da0cec03480b3134e25a43618f630dae1d9c4d0877f17111b0e4b489ad1ec61d7c3b38c330efe350c5c4899905822682034c9a7161a01a418a8969135a1b0c4d0446d862a0cec36386d5161a3c044bc80b309060be423646c786761b1c05986d30dbb120c78045bf96063b3c2df8de48da71b4c4bc8f6f14291b4e24f8315073e13141e9879f05f230cc367c97f1a8625aa363c3150f260e2c4bc8a1513ee1b0e17c84a1050312141e94085810a0a0436181650d122602361c0850502260419d8aaf062a1ca43af8c33069626ac2448bb71ad202cc5868ab685031b0c0b280030612052c267849f1f2e1a1c79f81fb098a1e7c50d828113291b0e2f3844f86760952042c085132238144ca849d132d02160428165089e1a22335c66b0e7d1a2618a8bb713551a1e31f8b1b0e221aa435182671c9d133e705833904822162227c08502ca0c542278689099d113e18a844f099f2edc509444f862a2edc2038a1b1e8a113c31f8bc31cbe194c54f444f9e7e3c443298663160a26fa042c68711821a1c6528315010a249419e84891cea223c3af87670c26133c619877f0d862c342ca8b89089e2472361c927188a3dca344ceb11025021645e88d5010a101c46446878d0e269c70289ab093a26b2343c6891c0a3cec39487610ece1d043bf897914261a1c4f58b0d0b2a2e244fb844f889e2c0a344c33b04aa1a242038f3b0e521d843a08a1b12fe1a1c4f846898d1216542508f3b0e521d7c6198d431ee6194c582883d091226fa344c4a1062a12d408f8f3b0e521d7c6198f730ca6331479f83d2838b0ce40e2467b85460fdc241857d08a519460ba83090516356407386130231193e25082a31aa62144242857d05ea0be45d48ab28c9b1264780462b9c9234e2008c011001a04c2302ca330c0a290a308c2ef0e0509a61748bf481e309a40788d5e8c1f098c7ae85671daa14bc41245fd861604cc2fe42a982120aa471e460b8afa366a302c167144d114e18586c085c7126413184531eea0b8c2f2812c88a70c2c19b86430c090cce19987470f2208940c88f4908a62e6a26ac65316a90fce1f9859b0b521934455863109a90fce24c8f751c8a1bf432185df07e51816318860510d62e6c5ce81af0f59181624c85d3173a2032300c33716ae18043a482e90c0a21ac5ce84648c0b18a4396460189c6) (q (ReplayFast.packedGroup 6 0x175c030817d04f60a4409b836303c51046039853d07ae13a42e38df11e7e000c748841111ad171e29e83d700e613a41c585c7090a080c4fe8aa513ed171e2e38e9111a1171e74882a311ad13a60018073004a12cc2748df11e7e13442e38e911195171e2518e910a9f22f43de88d289a33a4446a41438642128c0a18dd10e4212143fd89fd1b1a27da23fc4a3191a33b21ebc53d00e601a41eb4453929224bc49e84a10f790f5e49d840707ae24ec6f881f906e90f5e49d8949096613a40018947125e0e1e1ad8942838307044a143758546250a1a2c62514590ace18a828c855b12244a3428d870e0f4a0fcc485127907961518948838324bc3128946836b12242428a5880c30c2c5c58060832f12144fb4181859624d2039c981003b0604034801d00e624c40f28197091206d40e0816483e3098c58d41c195520c940e041e5832e06d451e84a309120594262879f08a630dc71e8ad483833cdc32886f6836b065c0da89310946179c4b3899710461eba0dac19709a2065c5188a3d107628ea0cbc931132a265c0a384851f02194c1564073803a060403480730492059423f8197091224c41a28982832f060403985cf132901ce00e818100d20cb4012807306ea3afc24f82b280e701cc0a3c9951e56262a039c931004a01cc4ca8b5d130501ce24283451319007603980690039040624484a317420c9420b86270dee374468885910b06197c33080bd17f90076498801d130901ce0c08069020226545ea85cf15c2028c75d8931038201cc18b84a30146208c4c58991131a265c4c481b5082e2e244088dfd1e6e2a7c3938d110f42039c02d81030cbe19842de809b0872065a039c073062e128c2e78ae10146265c4c489831c421e0c4228f810f3e03fc2dd8653186e051a0e0c4a31d762b8444e8adb15be2b64710879f0f4230dc21c81c115ca0c9459f8f810e4e225407f805b0ca616ec2e085bd028e2b747c484170cbe040c4088d1101ce026c0cb414795e20f5c0a341c18c722d746ff8eda82030604080899506161aba080c069020224c20dac9971552260a080c101130901ce31c830b04c6339c33b8447036a0a3403986a48203171c0804181932601a40f2853d126207040f8824d060603e40b284891f3a1e7c61b8e3d0f461bbc3d087e5000626440fc89830e22343c309817517ee25342be8547030107c60b2800309123e743d0843909460c0c355898b03e217942d582dd04c6039c79b8ddf103d070603481e50a7a153c4b38931038224c42518489117e130c18184890f3e1e8461b8c330fca3e4c3098711130635ac5a586688383259c25183010381153e03481e51262134625182b392ce0eac4c841e580d214f449881e51329060613184b70566194c34d8613051a07cc0c0880c83cb07945ea84d10cf6264a268cbd500d6031c4c684d1132507964c981e50c2207e64c6832b132d079630881e5132506a6181818304c60d3c7a4868103520744687828d0bb207e43d641e589462f542e384c30f3e30dc181898d132238f426881e50492153c3078547183d0796181818303ca22fc4c884a317aa171c26187a10e82259c129868505ba08244c485fd1732182c687468584c6128c5ea85c709861e7c61b8303028203fc7a4883f0f8d18461c585c70946130c3cf8c370c221a1457a83250dee2cfc32980ff069e2b245694685871619ee2e384a309861e7c61b8997064a370c37b8b3f0ca3194c07f834f1305184625984e9174e16ec00189911312259c2c686fa8bcb13444c645c7890a262a080c4a30202130a2a7c983129a098c36f8651131514f6034805089a3262c3068982899f1a1415e853d08c504063d586f50201114e3cf832704c634e44cb443585f6212211cc2f9090a192a080cf7f12cd01a60808069029a2612106c9971322259c41d899483e3264c0e0c849131504060a6810100d2266a0a5c9ab12d20eac4d34101829a114c034814b038210d40f8869301f2040410641f183e20702080c309020107c618480f9139e2c6c7568267115a02e20e0c4350166133c29f849f06120ce44e38bb10f3e1e843d1879108721f94377854f09a2226c0e081f10b8d07063c88339047226bc32e82cd1c4a254c07f817503821b4c4298613011a369461f454f938e105c34983391d0e274405c85ab1a9216ec2ee80e705be0b74199868d04ce377a267c4cf139d134618483390fba03fc08a81331c4a194c72888630da60a3c0c082671159114e0a6845304a90fde1fb89cc88a738140a5443580060534702825487ef27444b689c7139218946368b8887db0c041ad8d4913ed0f8e4b5835b1375052e034814d0296274c4e784a107c6271424383ed000610d44e443ed890e12844b681e709a2370c4d743e382960f8c0018179139e274c4e486590a9e27421f1c9d312da0f8c4e88499080e0fdc22943e387da101c4e6414b93a6052c32683e30cf627321f1c9c50c720c2c4628ebb0f261a1c7038f0116c225b405b89c707c6270c056858087ef0fdc4e6414b93a623144e885e50006052c4e489af1a861fec3bf89d1091238544e945e592da0fb46ca85af939a146620389c489a30c8c1318ded160a382405d865303221b2c6218222889f19644de43f78afa0fda21acdc11dd5104646888d5117a0fb628c834a844f234446a86251179086e191834b1aba) (ReplayFast.packedGroup 6 0x3122037c31d02122e7c2358f3680cb031425e8c9700ca03cc03780f502a60ca429e822b041e043407287850d7901be09c828f01e6019425e80c5192e054c098806f024605ec29e8615039a06142b585670a5e138c2018cb504f60a4a0bdc1b70a6608c4072827f0d7e1af424c86e08263098c307822e81e712f40628c97156a03cc07c81f5034d03ce0328ab5051e03140798130827f1a0c1014131818a2f540d340f3897a325c19782631ade343c72986311a2a054c3078287104206bc29c882480cb0a14194806501e603d429e822b041e31a2079c065097a0a3c0bd80c5192e04e403780f30836312432381310c2a07341448567195a11d42988d048263106c43a8ed508ea0a2407240f382f612f414780650272031464b806f01fe3cfc25882330c2a0734286856b0fb6159c1c1852f19ca131c20087a101761f9409f81c080df0044785853d04ca01bc0984065850a0ca425e80c5192e2ad4147817b00ca03e40d34065956a03147c8813901fe069c0798c490c8e18cc2708065046608d411d839b10360e242744235817608d2032c01102623c2c1788064846b34cc262813f0f421f941a24233846a08ca15ac6131ea1062e63785c5036d039607281c703162fba119c4b118de08cc6f5887482f712f40628c97050a07d419782631ade343c729817b1bbe08c45cd417b84c60cbc31984e10306208439c822d02f50a3e1238284850f1f441d98954850b12f4062815283eb098c0d683ff0bb101960328ef2834f3e444ac8bb10f3e30cc4b089511a7e2592062cab5018905ee29c84e8829325441658952818b38e4062410d850e3402062c10d016e052470b8d411da63b1c09a8879172605ec7a680c50c5a18fc22e85631ebd03160a48e17021a02dc763887917263b4c09a8f4d0c263504062814d097a19441b28245082505260a681f51c2e3b4c09a81490d521a8c288828504b105260a680c51c2e04d46a084bd021a07d4594849b1e8a18f43168149077e11940d385530aa2104a0d3c0b3093e1a9c15a81cd034d0a1619a8f33027232142fb823a83eb03140868f45016e053470b8d411da63b1c09a80b310f2127c1428291111207d432184c4850b05346a080b3093e03141428c6903e90a160a68d41051e138431986470166127c70b811b01a2031419a828504fe2084274838518de1e740e681f489d337ac5258288851f02cc2748643098d08be11881cc821b05341478e171da604d41178ecb021a178431687c305223a9c3e0445d8a9e078a0eccbed039206f460f81d917f50a3e062814d051e385c6a08ed3026a02cc345849f021a19a4148817d0bc2300c79f845d0986309c34a86108cd33504062814d0c261384328410d9c2e046c6a084b901a20cd43a784030f4e1e7461f810d04751946059849f08b918463cf8c331432350c4de445d9e7e1174261428f829a08be203825883eb34cc0d3c22f0989031618580c504c604740d68e41195207d40d785d9051d03160d38639018a0cd43088b9301a2385c25c8ed310f22ac476581f51d8e099c2f08789016d18460d38639061605345c08258818b12d408f8d21018a03d475c8290834f069c12286111a82053405984c7045e2f54321c79f186639643218d43135e0b547b78aba8c87286416a89d28c23101c0d3460b890a2e2420b8cf289d3131c117c7ab0dea25444a9894b12ca0c7c77d41a786160cd45ea8d410c1613a405b80d11c2e3b1c43c8b93045e190c31882f10bc208ec0d388b510e61adc0a444e997aa0c2c274460b829a09621dbc7270dee37443eb8f368137130c3cf8c370f420c9439386f7112a2cfc378856f0a46197c225873d1a22026c1db44df81fe137a2fec61913791796417894a8bbf2aa44e945d793fa2aa44da436d86da1e922e7ca051c7a26fa2e3cc6f1499171629d846289cf177c33f84e68917136426d848a868b28a41a28a1c8a9f171435343e387c626fa22ec45d0f4113a624c86bf09d2385a29ec1cd1a3e1852274c3b90291138632386330bc10a3e19a8c190f5a0a3a22ec7e508ba3e4c4b5897b1b8625fa22ecf95142d0f5e24f8dc11d350e2e26e84d90d210d9e25b872e818f0d9c063853d00e601a42ca8faf119a1c24748893e86cf01a4039853d018e24fc1b3870907150d9e2ca836714010e2e74888cc86cf12643958a0706c73e8c1a5412786c62522063c53d0716031c093431192d6370c4bd40c780d201cc18880c70006121c74888bd0006121c2588e9116960c84251836707ae30dc61981411c3e03fc3298cc5082217fc35343d78fc61382063c3110f26031c2438e9111ae0d3e19088d31e6e3c446e180ff0ca60d3c4614363925e251c4a2893d08ba24d2188c003078602dc45c831116f9049e039812707160d8c2438e9111a204bc46b436380e60e2c24381271d22128c29e836300060f5c3d08e2087af1f94113436389660cb45d386d90b7619fc4688e210f4a1bcc2f6857d00c1049e29e838b00e601a4001812706c622e44978d95128d049e497894912860c8c093436380060f0c19684b318520d8a1c5c38b00e60f5c20385cf17aa39642e3441191aa153c465438b87ae14f4039841109d2175c7a2838b1cb1175e74889150546246a274c07309d2173e7a285c79d222322274cc2909660cb4001836389e62e9c23b82530db219fc33c88ad107e))) (q (q (ReplayFast.packedGroup 6 0x19400e80c702c20c8479b8e9101fe0d3c46b8b4b01f50586093846b090a07145cf89b4824f0c84086cf371d22042446140fb8352094a07ace911e6e042447340cf8a8e24b2062c0b71d8d01ae4a383ab1285019625e80c500d6019459481531d9e05f407c863f0a2203ec18183291636099c13280ce81cb1f944df86251375019603280c5097a03940a9406580d6031425e816100d6191407c806501f63874766851105da099c132817d019f17840678a5e80d70314035892f094601ac086897317621e7c07a827b051208c44bf40f5894601ac4b98bb10f3e1e444bd80f512fe083c4b682d51296058c4ba806f024e25aa0b1cc29059625aa07ac06b12f625cc24283250dee199c188865316aa25d2035c0c500d607e407a80c5048e24dc5e6822f129103d6062806b03f2043449e80f5126e0314117894904f625140b1893f1f3a127c3cf828d0f220c4c16a8935024e24b20b1cc29030103d6035810d018a250c26387a50de60a1c107406b821a0c2c07a806b0c721e4c1cf86d5050a1af41c5859702c508d625184c3153e1e7c50388b3138101ae07a827f021a08e44fc806b13fa0b2c4da882f05aa2562035c37700d608d211cc0f5047209fe086824704fe1e4c1cf86d51392177c4d7427f848e271c29f827f139e0ddc03589c90c1a26ba0b1c6a90ac2058c1fd4285861618e435f84770d7a1a8473f87d881eb128c086830b01ea0a1418b828f0c720a2411c89fd136a3bec58f8aa90ebe38844f9828313ca2bc41c4848b12ae21ba147c317047227f44fc8efb0ebe30cc2768d3f1c3e27cc26a89b485130c2c0fa8810850b043414289f7138e083c36e8288850b03d4086830b090a0a1431c828f139a28547038f0106520c9423a847904860fec3938dd105e2098c2dd8f04851f1214144c4a3098a1e9437982878c72381c2be85f10a821aa2142c48501ea083c13fc9d3139e0c9437b8dc31e6e194c4d780ff1a4d03d6251810d04f603d418b823913f23bec3b3877f1c4227941f982e3046b27cc03789b4841f090c03240f5821a09ec06284bd046a083c07a4235821a08d413dc3370c723c043008e0708ea39b436d423580ca090c462422f89420c6414641498816270a098c40313d5039612180e4821b031425e8827029204c42518f3f09861e7c61b810d045e25fc19286f7167e194c07f8d2704632b244b5422f8946130c3cf8c37045d052609884a31e7e130c3d586f50f421f947bf8149048e01b428c4149846204c42518f3f09861eac37a8f7f0f3e30dc0a4859507ee38f419483e304c634e450d835b142905261188131021a05242518f3f09861e7c1f182351592286a11ac4a309861e7c1ad8ac9142908c609884a31e7e130c3d586f51efe1e7c61b810d0462091c2ea8d7d135e08ce71e8594846304c42518f3f09861e7c61b810d045f031411785951c7a0f8c6aa8918845f12f4115c02502a5083e1218152839b27dc1d589fa836f286c7b789d0834f101c4f8417382e60cf20a4c67716a904c60628947125e0e1c1238937093a0522086c06504863cfc09884a309861e843d587e50dea069c7bf810d13a1069e251896d1e7625f44b9884912f504c606281310942052655a8948826324f44a28947086a24da093c263025a137c70d406580ca039409380f9167219142898290824f03d403280e511a60c2c09888bb059a230a07ac06500ee06dc69080f50292091c263879f0f4a1dec0d389611422049c55a820f13bd069e0e6814901ca0c2c12384c70f4a1bcc0db8065026201dc062822b156a0b340d3422b937625442a38d5b172a17bc2be858d017616ec2ed89b309621d3c1c486fc839b03d40a48247098e1e943bd879f036e34840328077039a29b45658127156a2b04107ca190a920e741bc8282839b03941858065026225cc4b584851b862ad44bf414980ca03941858131029226f44b082c9139d052603280e5061604c40a441b780ca0394185813101ea131c3cf8c371e7a06dc4ad82cd136d06de3cf8c37186638f47cf8ab5138105260a482d5059a26ba0dacb8912e503d606281b501ea251449682cd126906d6496894505aa24da0c2cc7d1f2505ee244897c824f13347638403016d03d6181812700c903ce251841081cb03d407c80f300ca03140bd83031e2a098c0c281b5094603e424484c30f421f940db80e51f2506de07c83031e2a098c624827f03b2252a0c2c0c5128e031403280f501e605ec0c28247070d0616062892e82f703e403b8557126e128c4e884c30f421e943f2877b12da0c045d08f930d6627144a989cf0c2615f47198f5913863c5c2a5835281eb03d425180f300ca3cfc261879f186e05ec4e88185065206d41318c291a72286a0dac963142e0b344df41858b9e0c0c098417b81ea128c79f84c30f421f943cf8c3701e60194086817b1c7a16540c2824706b60fb4508418582f60c0c56282f1030a25ea027c04f03d9061614b8f3f063a374405d83290946130c3cf8c331ad625fc2738d6514ed05ee18184a31e7e130c3d087e502f63e4c309818503ea2afa0c2c5fd136905ee4b5813184c607d478a410d92da3e4c025c04b138d03d6062894700ca03cc07a8595018a24dc181810d024f098c562410d925e0d6c0938377128503d606281b5093e130c3d087e5018a24dc12381c081e70cec14240e58c26) (ReplayFast.packedGroup 6 0x122424f801b056a12fa05cc407009101660848fa302bd01260a680b9009204ec02c810d13d625e452889cc821b012405c813b00b2053424f8023022a3884097879f0f4a1eac619870b0dea04346f68e39017609f406b411592e2267c4e282fd058621444d98e39131102e6011814d0406235c4608897118901d646b88d1117a23241ae88be80b331ac4bf8a1507a227c2024c14d0172002409d8023009201d408a8161025226bc71c84c7086e0162094c02302520c6424f82f91df621443af8c331aba264c71c89bc8093127c011804902c6069c4e6849d1425069e0d3896d075627420d3c16310a212741068e39137d058e4bf8a150756286a0b0c9a714220b444e6412992d20b444bd411588ce31aa05cc115052e11243458023029a02e4094865d184d04a616189ce822b0a5c0048023029a045412a40758972107431b81cf03321e040b08cd905ce0bbc3208ba90252166c1f0844308ca0ef409b8803071a37ac403807482c312e431b81990f0204cc43c844302520bac1ed83bc82530f645d44115897210740a6833501a2385c769811504da04a418781610c761784201874f1632217c35341619c66110c35483a306d2155441041299da6385c31b8199088621e41ed8ec681730a5c4d68969024e266c18f84c880b311c44e740098012058c0b0800912e616fc4c5400980b2053409480230012266c58689cf179e0b1c4d74009817201a4094805900122c3408f843f021102e66a08059834e01640a6896c80b305340b08069034e04a4059898517121e7c3a387910172273c16389af023a016205cc3391d6e26bc05c8e0b063616ec3298cab1cae38920d3c33b01662e243d586f50252058403482f705861ca44c182d11d6e264a0b0cab5025304a40b08163829a271a0b0c12913fa12844b9802313421b0c18c82c31df626d43af8c331c72262c6b8840713ed04a60b0812902c6053408e8ded130a274c4b680bb03ce1284191848509863c443cf86530e8e0a920b1c12902c201a40a6898513a625b44d78c8103ce0bf412e84a1090a130c38a879e8253058403482f702c606a46f680bb067a1d7c3b08747034e12844bf8129132d06a60b08069034e128416189c0834f0584034816305ee0a020bec1a71429058e18a8319132d05860a681611a8202ca0b0c14d00462e243cf87ab18661bd471c810d8d9e049c086815f93a6350c4d74127935a350c4cc410d85863d844e0410985860b444de40fb94260f5c4ca40f58cc6113a042c1a9176101b6084808480cb16341b684be8047008c241806d01f609bc03280691e020ab2011c26f004603d40368065018e127c0348160804709bc03280c7089203ec011806902be03d4036894716960e1a011c26f00ca031c24f84c30f421f940b180f500da03ec034801d12920dd478886531012251c01189390c26006a07ac06d04de049a036c1c101f601b479f8f4501f218fc719801b191101b607a806d04de019400e832101f6031c79b80ff152e05f207ac26f00da03ec07a81c100ca007419080c7093e3cdc26180ff02121e8454b8b4b01c901b607a81c104de019400e80c7021a127c26187a10f561f9437a8f6313a2274c03683010c4e164404d410d80ca0434193826304de0074063849f1d22130c3cf8d3911ad04361378065003a0c8408680c681eb09bc032801d064203ec07a81b5152e03fc79b41b581ea06d40e0826f00ca007419080c7093e25b479d83d2836b098c13780fb00ca031c1818b1b036a0c9c131879f1a7225fa07ac26f00ca007419080f5018d070607d86dd02c603ec1378065003a0c84063844903822f5436a8285073e194c2eb8ef5046a04244d741c18382058c07d826f00ca031c0fc801c841f2cac6b88b2e83f30c8424f8f37098604243d586f51ec627344d782a316ba274a0e0c26f00ca007419080fb018e3cdc08481c10daa0a141cf86531e222af20e0c26f00ca031c00e83211e6e042407d897912d60a8c368897e82c709bc07d8065018e11240afcf0108ea193470386390d461aa40b78ceb174e17ec37085b509d615d40c1869081f703ec137806500d225140af826f00ca01a40b180fb055a031c00e8f9d0f561bd47b1893704de0194063801d00d2058c07d82ad1f3a1e7c6198eeb0f421f944a48b4b038106a62d285f082bf09bc07d812780ca01a449740fb824e03ec0b1826f00ca00742ab85bf02f5049e1378065018e127c26187ab0dea1e843f2801d01f6058c0938f6313a201b431285ae824f25f45c6896c81f709bc03280c7003a057c1378065018e127c26187a10fca0074748830301f6058c09387110c2622f47c988d482fb0c8424f8e9109863cdc3d581090dea26bc7b188e682c72f5407d415f8406323472340fb84de019403480c7093e03ec0af893d128a24bc3de894682bf03ec79f826f00ca007407d80c7093e3a4420840fb84de0194063849f00d2007407d815f03f20acc49b4161803a130c3d586f51ec624da0afc26f00ca031c03480fb003a24f44a2892f17121e7c3d28c330de63bac4a48b4b1286050e196872b1d5e12642dd84ff127503ee07d826f00ca031c24f801d02860584242853f02be232a0b0c143090a25ca0a1c26f00ca007406380fb093e130c74887ab0dea22f47b188c481f709bc032801d01f639641018faf0e7603040a140fb84de)) (q (ReplayFast.packedGroup 6 0x25145a5845281e7121408b8009004601fc2518e9102962c74042ca17132a0b4c121896280ff0e1c4a3407d807200cc00480f3117100e60198039004600244ce88c7022e12144ef8939007e090c16989548073045c019800900fa3ebc05b8107010a06a410a8b4b090a128c25f87a108721e7c6198c370f4a00cc08b8009004605c417e81dd089208041928895167e1bc405e80bf01d2370c08887130dc605ac075835700fe00e210ac0b7017216044f64201943227c430e80ad04f5077605b8b7d017202b43ab8f9f13e106a65ee8581127505c6072824700e5041e7d7842506dd021601181171182234c12781d080fb045c0838171090a00cc08b8009004607742518e91097e1e7c3d087a5186e10e410082fd0352112410a8325112a2cfc37880bd017e0214508899101d2370c088871304861b8c4af816b01d601f41ab8039815600e2042c485094612fc3cf8c331b12387c2918c37112a02fc17e87a1064a1bc459f84490f4a1dec74881170b7a02141138992810b121425f87a1087203a46e186550a8a044404287130b0e2a2a113c28306f209fa0d4c485094612fc3d2877b0f3e30cc61b8e91044e2cfc1428a03140226342a2824303510a1670f8f9f089a28444c9827f848601b44b04227890a3a4410aca19132e0b4c106c24312c9080625184bf0f4a1dec3cf8c331d2226b44d389a900e63e7c4d182430506253c0f4c37900d907764998485128a25244a182a31262076e12181d985a624b2083c1170066002401184bd020e076427984990825076624288c111ae234c46882a3117e090c0e8c2d31175041e466810702e31cec63341079172121446b809311a500fe74889868067045c019803f02e2165401284850676002401181bd03a2128c26187a10fca353c08341d198d62c8c4a341bd935623044158933047226b20b8c033007e03ee5c487a10fca045c2428009004620cc07d822f020f23547488101848e265207dcb890f3e30dc71e848513562304415899906023a4408080731afa26b201fc117090a3ebc12380fb049e02dc5be8117060e00240118f2d042a3c645fd81c1007e15dc49640fb822e093c24281171f5e091c07d80091696121452e84c30f4a1c2c08381711d2225344c4862f130d05c617e88cd117622fc464841702ce09fa083c7a50e1624e4496893b0c5e22e207dc009004601cc072c8c11d2224ca01fc3f9136500ce08b8485001200cc01f80e5004a10ec261806b0f3e1e843d287e50ef6353c1138a13143613444f0820d05060de4121806d1f220a02072c03f006600242ca80fb045e251c5c4879f0f4230dc71e86d101c903ee2ca849f090a045c004822f128e2e243cf87a10f4a30dc3f2877b14360c9407d86f7167e089c4f08a13089a01b4121828080db02042a4839c807f00cc08b802318ce004c01f86730d4e3be469a853117da118c1398133177d00fe08b8c6700261a4c011806d007e3be42aa8bed0a7609cc0f18137177d01b608b830718ce2e642be800900463cb41298bed0c02059c17e848514ba130c4ad879f0f421e9461b8c330e821bcc45d895f125a20544b281e90bda38f41928b3f1c3e198432f85bd12a20edc083844d02061e9c1a08be88067045c011806d037a06ec349833b05b61d4c64d803f17da05c4019802f177e04dc5b4417182e22e0c280818f984a16cc610403f831e07440ed81dd180a2fec5b4803f183d06f6011894f074616cc69e8c2117da31a41008f5916f901b6242811718ce004c1838009004606f41218ef90cda19cc33a806c837b008c796825317da253c0e081bd035e2fea0e0c1d918d101b652e84bf0f3e30cc03681c08503257c1d5896281c31634070427f83ce1e7c3d084730e8208141e38b8e80db26b44d089a300da2662136c4c70f4a1bcc3d0875b015a16345a183cf1b7a2ffc2a18b4d04d9099624384a309861e9437987a10e820bf4056858d04120d4413282070be22ffc170839906be3cda13ec0ad0b1a2d0c13280db01ae05b4029845884f70d541e640e98c3a10640748e2684db02fc22c4159815a130c3d2870b0f421d042c680650412036c06b81e902b202fc37242678c3a3c82132c77d1c4108e625183ab1d221eba11acf7f0ebe0c9443f423185ee390a117c88b171107e63108f54839f0c941908ae4822f002402840f1822e03c20e0ca4514920d2c03941b784ba174471e41b5935a059c4b241a98ad6307a0d3c48713d5066617b864a82c3100c4b741298cce273a004c14d001238140048115956a095205ccba311a5012619c804900b318ec42c4049892a0d9c20f83391872066461a4009829a016408a8049001202cc25a811f0836117c66285390686350405c80691e8a194c25084c5153e1bdc3d0832319021f9457186771b2e273a08ac14d12fe016400480490166106c25a811f08be331429c83430172350446b8a1b132e36544f840b988360dec3664059809200246f887168093012405c897112fe121c0a6802312d2225c4b64049829a012405c8023022a04a402c8161138a273c24386591e2238e44c2416185a2193c7b7412988a2274a024c14d0172012424f8009004604540948f45036e2e844f88f6f138904a617e849f109e194c160812902c227144d784871a35058616185ad1edd04a64f889d31382121c2224115933e266c52889ac821b) (ReplayFast.packedGroup 6 0x19601c84a3022e004c2148023134e052c4608f2b092e26a413684c7133e1e7c619872b1be226b47cf89a2807300e42058039022e2d2c0118009126601ac0328117007200247d780b7190e2df2032c2ad128e318403287ec80d701ac01c8b4b022d01ae0048945001224e4004811700263cac156801b0c2601943f68f93128d019600482ad0efe0eb4262403980d600e4027c1171002004a01cc1170012250c01c84c70f3e30cc1d689491ae2090c49840398012019408b80130012008c795893303b22512019cc37064a22540278714802700cc00989728067004c0198039022e091c45e84851d22259a01cc06d0066004c01c8117090a25ec45e8e9105a61c644b34039802600e2036c033002601b401c84a3090a2c1c4be406d8066004c03688bd090a3a4403fcab512cd01b608b8013090a00cc1838023117a25fc748896704863cb424283250946252c4bc84c51f023744393879f0f4a194c05e80bf0b8216f461b877b028201fc036896f05e61a8c4ba86130cbe040c305815517d901fe07f865306f2113423189748073008c4b44033801224bc009c033022e002449e8039002602147d78e591d22091c4c54013801200cc49e84a3039a008c019811700260c1c03f89f701c2120c72c857f0d8236fc2be8217106e1bea070c009006624f401c8e91156a262a03fc009022e00cc009893d007227f403f81971cb20714201832b13e62a944c589d7098e1e7c3d282830ef60de4036824312b101fe4fe89f71d22131c7c089f913161e7c3d286590ef627cc12182f3050625640f489d6802700cc08b80090026232c49e807f010b3cfc4fd8085169627f2042c84d047101fe25181cc802700cc08b80090d5600e40098faf048e24f472c8e91028d004e01c811700660024011893d1342004c01289fd0d5627dc55281470486256416289b50cee111c67381251b9e2a640d78383108215a2009c117006600e4004893d0046268435589f7098e0994009879f13ca180461b8b7f028d004e4fe83250d56131c3cf89f713e6175c5528265111a051c4f281af002500e64658033806600e403f80850c42008c2dc8c24810b00e4019807f004616e40b8407f8012008c03f83011266128c42489a880ff008c4d5405b85a6258a019c03300fe045c5b080390046157c15885170a1e184c40486530d26179c242833b0012016c18086b10fc61fa4619878d010a16540128407016e038407984a31c3e2e840be40f397ba34dc49d40e1890a0c045b086130d621f8c61988090ca622e470f88d6810b121420b8c1f17da044c218405b806601fc08b80391012194c00488d5010a16544a38247022e0094242805a810b00e407d807f807201fc25180e101e60bf42428117020e134404241078756212450840e180fe00e42428117004603840838111004a16541178b891d221e7c4ca8c370486173c08c8d351d1d0446019803900fe041c25181630222353c11787e305e61652088c48500fe00e42518163064a045c01981070046134437b84c5132a194c3cf82f304861a8c69e8118820f128c079c02302950386019807f0072045c01180e111a22354310858b031d038647f88fd0c4a1f8c3f6877f1712233401282f3120101fe01c806b801201fa032c43b00d5016e74881b4807300cc20580e101e600cc24280090072250c2518a1117623a443cf899100b62ad450a405b98663e7c1798a008073008c0048117006603cc07080650722121408384a31d2213143cf87a10e8210e401c80e905a6016c0888ab5028626345e782c71305050e2518485098a1e8421c80e91d220bf418382c71602260c075815913122e642d486228223050c4cb405b986630dc17e83251f020df46e18b3f112a3e7c0ad86550cae16f402d80bd02221c4c3718a8b015605b20a1c20d022d00e60708485020e3a4407989930046002408b8065060e090c01c8960820f03840118009022e03cc0328485128a076c49881e5098e1e94379814280cb269c242893313520194748807280cb0194121894e80cb128c26287a50de60c1c0328d5b133e15f45cc40e191a203cc0b584a3022e00cc24288d3020e0cb43958eaf093216ec07088c8820f128c5d8879f1866041c46b8f9f119905ae00488b881e700cc079816b02ee06a20e0ce91132105de2518117090a3a44262879f186e05dc0128ab5131a094c71e8c650ce2260a0bbc4851d2205dc63282430ca606d67c0899682ef128c24284c50f3e0c1c0118f2d023206d40bb80b716ee0e0c056828313e105de183801316ae2e642cd855302ed06d625184c50f3e0bcc0da411997da09d40b382730232256a0d4c023134e05ac0198023022e03cc18384851d2201cc1218f2d129e06a415581c08353128c26287a50de626b47c086530d461a9c314854118ae17c42be85da82d700cc01180f3001224cc4a18117067600240b5849f0352009449f41a9894231aa0b5c2fd022e00cc2428009098a1e843a0816b18ca090c49881e7054608244a4893b0cda004a0b5c117060e00240118039125903ce08b8023001222e407988c0820f1e7c17988d681e7128c18384850046130c3cf8c3300fa3a9c63286350ca6387c37488d680fb22ec01ccf2d150100ce03e8033004600e42dc80f3020e128c0b58b1d02e3285c30e8c2482d7008c4d587bd1351041e08b8009128e)))) (q (q (q (ReplayFast.packedGroup 6 0xe02c8013000206344e840018026033c052806f0006004c02c8001139e0bdc04280b30c9e3e743d586f50e52016a052c0590002273c0098059010a02cc24f82f70002071441e805b859e264c11e896080030b44000400380060f92000c00100de016400982c700b626ba000c2d1013a01bc02c84c7118a004c3d2870b019e000462a8499089212ec1dc885b01c60294172400180b2131c3d088c50f4a1c2c21c853f138e20e44e28267058e03a416989af19ee02ec06b8b9501520002067c05900a10216001801280df2ad4042806f00b2004c00180b3108613044c9408580de016400980030166210c4e7406f942e0b444e88059956a0214037806900b201cc00980030e56120c072832d096e1b646c185dd060e0184108887680df0534037808581ce0162037c09d00de004c24f80591696092407a872b1b06120c2dd84c30f4a1bcc07c80851d2217bc0678944810b02144c940f983a2234a07ac9eb11a22644257894281cf0634009409d82ca004a037c059007337e401c4059829a004c080805900e6000c2ca8843045e264c281898a80b3040424480130006165403780590a0603d4748893d045e24ca02cc4b70912000c2ca849f060a2d2c1058943128a210c7ce89330f3e1e843d187470f2210e43f286ef01f224f420b8d4900b2186416f82dd01ce041c49a865d189e21f404e40f981f224d41668249125903e607c8305065a098c38880fb01e2394c309863301a63c1c5fb88ad0d721bfc2be8e7080df040400980030b2a22e4190810d118203d40018595021a23042448305065a234c7ce806f0f42230c6e88f370872098c05d80ff057603ec6ef88cb01ce0162086c843045e234c28188ca8203265408088d4820f098c1998d3b0b7615ca07dc0f9060a0cb468780f101f605fc37f818281f7098c09082bb01f60ada080c47f128d03ee13184b70516394c0ba880d1a5615c40f940f5865a12dc42c8241053103ce29982bc81c3201471840c78f4210e42168355029101f603e8b5e8127087c04940b9900a1a9a049c25d063a0aa203ec0f5143219744e0407585ee2142036cc8115ca0c6c589406b9e8a3964220864e80cb20f44ca88711311016e18684970af1016624685aa803711f400d404f862e073a012c1fd004900fe13780c6803b09bc00e4001805a000200dc47909a5004e01280090072013c49784a3007e004c4be802312d20bfc26287a10fca3184358897b0c262d8400d896e809f00240128013004624bc2518059009e25f202cc025007225c2027c96910e225e2009c025022e004c24b872b0072002449784a312fe3cac01f84c50f3e1a7c4ba897f065625ea01fc48712e100e60128009004624bc4b484a3007205ec4be803f12f631f46cb403f802600e401f8df10b2900fe012803912fa0584012802312d20bfc0864039804a045c0098009125e1254795897b0e5637c44bf832b12e9009601f840b00d6009402788d500b216dc05b89ef06d6364a012c025002600fc01c805b142e286c1958db50b29016e012803f072200e400984290046016402d8065142236d41958a0080cb008c0098429022e00e401f8391004a016402d8065154a36d4036832b1346279c4c687570b1a090c29b895a80db26a413289ec80cb008c0098429007200fc1c8802500b2016c05b84a311a6080c03a8ec70126233420d8acd01ee08a202dc4a311ae28644d68a1513e238843d087a50e821c2c379827c80b3100c01f4025807e102c01c811700263cac25180250a06058a012c039094600fc0128ba1075604c2012c023022e004c7958039004a128c0a5803f14262a944ca824312c6061c0b384030b6e02dc4f7836b015a2dd2012c11700263cac01f80390406235402c8b611012184c3298f930fc630dc6198e1f11ae20c401282331185016600981171e5623544688023118200fc01c84a3080621c4464403f8072128c02c803f00b62e8420389d480b700fc24486ab00b200e425181170012008c02d84c50f421f94032806d169606f2036cc6110da08e41a6406591823184469405b807e122401c84a30036184c0c2403f80b200e408b805b118e27847d789d5090e091c01f405b80b2016c127811680b70194011806d1356016c50b406d80b2045c0118faf00da01f44a7899f010202b45ff407d80da045c1838faf00463cb401c807d098e091c3cf8c3716fe0216169894c80fb02dc4b080b90ab101b608b8023060e01f44604065822e004c01c805909463cac46a80650ac21a9c329806d1696286a036c3250dee101c1ac406592c60204577810080b301ac08b80650072004c02c89dd118e278424b806d0e56278a036caa50486261a02cc11700ca00e40098059010a038446a84c70f3e30dc5bf806c81c3038446884c70f3e30dc5bf82431321038624b8545098e1e943798eb51b2102165088a17092e02143958a18810b234c55282431325016608b8013007201942518f2b010a058c19680590035021679588d514262a94036c24313290196032806b8d56122401c84a307562344432823903822ad40b14065822e004c0118065133a25544f08f2b05a6277a032c0390946045c009800900460194035856b030e01b4169813f0502257c2618307092e15143d286f31b5617c2036ca1112c215240b38bee80d7019408b801300463cac4b181871501) (ReplayFast.packedGroup 6 0x1874544400580020012012c3191ab9008e00080ca803b0e4404340038002000a004c4a7175d000e0858ab880030004012849d000202740018fa31a85000e000802506320024011800303de007419a8033013a26fc0dc81791366121c3338f6b137a16ec0688e17097218e411e8e7902363a841e088a0804b00e424480010012008c00181ef003a00cc04e823f004a26ba01cc0010012008c00181ef003a00cc04e823f13a226bc0bc831f0cc6015c4e240018012008c00181ef003a00cc11f800113a62704164823d12c900ce1848e40803b00240118003047e0142009c3d50091002600480330026007424e899a802700744d5801d002600fc79589a9098e1e7c619801d000226b404e8f9f007100fe000801d135a266c18c8013098e022c3cf82f9186625a47b981650cb2135c4d44039829a24ca009c033003a2684001801d0002128424284c50f3e30cc04e8127002612f471c823f02a500ce00e80011359009618f846c803b00740128003002608fc019809d093e000401f84890072130a01fc9d1058626fa019c09d093e00044e08a1b0912130c3cf8c371c7a0b0c635401d801200cc00e809d0002131c01cc79f0f5630cc37a803f02bd00760018013047e004c6fc8033003a00e418c84c704621eaa01cc013061a027400189c5090e247c3cf8c331c7224dc1928f9f1f020edc4e78653035e18dc14a8ba880670074000809d098e1e7c0198c37186627041618e3d18f2057a019c03300260c3400084970f4a1bcc1688a19058218dc5d481bf142a15f42ce85f1100a36c2019c0030026000411f89d2803b00e400e80030026027401980130006016411f89c680b3004c0018b23047e274201cc01d00020f7a00ec039003900ce167823d12b208bc4b1401d9cb2007425084c30f561bd4019803f85ee066a019c09d1cb2007425084c30f3e30cc6a18025001226ba012c009000612f4742401d801200cc161801d0002270200ec001013a396424f8033003a252471c8002803b0c5c16b4009802608fc001c05b004a00fc00e8003001237e40348059132a122444b40598006261201fc00301461284001801d00d2261418c82d6804b00044cb800380b600fc250801d00d2000c2448a25000600fc012840709120162012c01d00d2004c0b280031086273c01f848905fe0c8c4e2891f0dee1e8432987e51dfe1ac2001c01302ca007401f84a100d2000c03282f710a200943af876718661dfc5c4840700d501be08e82bc80d700fc03789f680cb000c01f8407002637e42ab82a3164d016615189cc8007004c01f84a1003a01a402c82f710a2009416887670efe000c03588968007004c001816480b3004c0b2803f064601644e68065138a274424384410251019601f8059139a004c0b284a10a7e131429f89c513a2271c20b8afd0c26031a02cc12f138900fe00e8069007e122435580850b2a127c02d8a25006500fe01f8001002637e450d403f803a01a4009816500b2127c01f8a2480b7053400e4059803a0534019403f8002121c4f840338002274a00ec01d002612f41268152803b00cc00e8942806700cc00e8363126100ce000801d1291009617b8728803b009400e847f11a2009400e847f003a0c8401f8023061200cc03a8aa90406199c46181f111a500ce01f801d094601d46b887fb0efe2e24465402580b6264404e805900ca016c019808f078613f40128aa9064a01cc25184c50dee374416b87270f3e02f42de8c37167e112c239870f03da26544c1898505fe0c9c315408f811e019402d80330656004c0f58992811f016c019803900e62654117898a80cb016c032406f8026059410d81eb1425016e23f8059917e01d44688203054500ce251808500b2016c03980330d56122417f8595098a1e843f286b10d66187c30b806f064a1bdc39386f10a4615bc04d8a8b10e21efa037c07300022ba44388af2806701944c48085131a247c3cf8c37167e0c942438dd10e4e1bdc291865f089602f405f807300de2614019899480df121c19284a305ad00ce24383250cce00cc79589928067009424384a3123e1e7c68883b5186e2cfc08187a1087201cc4c58823011e10bc30580eb04e209e401940658002265a02dc08504162dfc39087fb186e1e7c06084af0946000402d8aa51a9a2cdc59886591712004c59a84d7041d016e257800113e1016645f805b00ca01bc02c80a100ea0a8c07a40758002235a037c4a3000201bc48d88f900ea2452037c4a3090e01bc097819911f901be0008a25120101960008929124604bc48b405b810a2334000805b065623da02dc2030642021446680010cce235a02cc0011222243c486812f11e1000e0d38f9c80030004001802315ce033a024c30907fe07d41318d0f035a167a000c01300060124000805a8093059424f800100b2169c024831703f626aa02cc0490006004c23d805880b72b9c49940598002004c10e89a905aa13d2024c00100b20124520800315ce004a024c05902760142001c00100d2033a000c0cf1c0a033c001801302ca016c57382f7093e000441e89908003004c0b2806f045e016c5738001031a0bdc24f80a500920192052c83d131501be02d801315ce00040c682f702ca127c41e899480b7004c000818d1e7e01247a24003819e01640098165000608bc24f8001139a271c43880491389)) (q (ReplayFast.packedGroup 6 0x53405e80c6828f0544000414580b217c20a1c0f50be105061808060827f010401c4131918a163c46a412f87220dfa02cc54900b104a61cc80588103020402c4119872e0162088c39500b104261c9805881eb151402c40e3863a06da039c0e300e5038629880e08173017408c40738be601ca036cf9700d902be2b680ea80ff0a6c07540219bfe02bc07a866f04260084086807f0966132c05c40f581ea08aa083c48d014101fe03f80ea81d316346c940e38a5a33ac18685850c121afa070c3a71bc5027604e80a481bb1f4402c40d386aa016205ec189171d02e635180dd0d4d010e1b780430179000e35585e70172103400140b981a6165c2d080b90bf2034e06980e11de2038c57b84791c7e11942a880b881c3038c06980e91f5e2d5c74482e905ce0bac1dd80e108c903a62ff80e9020e18d405c40e1900a038415c81ab04a1041e2ff86a881d3034c2ff80e90926102c59284db06de11e42bd81f705e2041c128805902a637b470483f103aa1f42083c40b01d2124c04d85ff0b96000412786a70cee053402c8065019e023c0658081094a2bba074c0d309de1b02071c62902ba11dc35d40d381a618a431a85cc81a717d435585e71b9a1cd400183f51bda054a042c4f1084d016602c80d313c2038c4ef829b133a05444e1808513c61414084408580b205444e180d313c2038c4ef829b133a0bdc0748939062e124c19e875f186e2cfc07f810712de0214084c2c31361041e02c840503fa044405b8b7c81c7016406989e102a2270c083830b01c6278c5f082cb1361038e02c88c702a2270c07189dd020e053c49c8aa5130e0b541658955105e26c2083c05902a2270c168899c81a7034c4e1815100b103a60a7805881c7103402c40d380b210344ee80d3029e24e2069c317112210144ea40bd8c6a1cd201cc37309ee0dc2013cb4b00c900664d489f90c42285a00bc9a702522d143108b3a8007039c04d8087020e0424001824d0136041c01180e88007023c001811f00c1000e0118307048e0004796814d067e000c0d881b3002e006427284e3004d000e08d80b700062dcc0c980e4800700e4060800303262dc40e381c9059a034c5a38b79017a157c57640038006038a084c407010d041e0838087049e054a083c09b0046041c084411b8216046c0584127860205a42c88204806700cc0938aac8253186c30e8b3c824f1aac0198aa10c422a1a090c121024e29bc54e41278b161624534412193d629ac2c98aaa823f047c0118e8501d1047e0fe82508237026c0568056822307f408889d48233149c6784117935e196c4e9411582162712089c99b133226b44d5831f1121044608588c6821f0dbc0218598821b124466e410b815a0182084c14d0149041e02482c301c903d60a680f5029e03e207ac107029e001407a8beb07e2339a00fc7b9003e0dc207ac407029e041c011814d01ea158407440f5829e047c76f8b0d029a1f0c35480f50fe618d423285cd1ce20bbc1758cd90d820fc460e40f58d52184c052806501ea039a083c14f0135040e1738ec081a31a8c1b086a881531f84099882c810b1db40df84e30cea03cc05c407f95e2084c33786a70d461424456406180c224bc0a780a880c302a4030840d12f1018606885e700c204544bf4061815201844bd88bd01a225b418b840512e222444be829b12d20bdc19e87650de61d7c6198493081225bc5528d891c3e259c329834712e60d5403f857d0bd21b0435d85db05ce0bac31a86291a260dbc2328533180d01fe3f585f080c303444b68317027602a4085897900fe041c4bf8103092622f4552810912ce25bc2a2840512e201843bc810d010a0b4416a85e512d10436141869f06f2043c4b941078216034408a41038152042c4bc80d112da0c5c4be8891020d01fe4ba88bd094e042c4bc80d112da04444b4807f12fe2a945548967021a25aa03fc07f01a225b408180a882230344168896c821b0b542f24103975e0bd479d82cb0205042e20680a8821310240544107880a25c2081cbe112d503460a880a8817b034416280bc8003000402d41018476051415e4001848e000207dc26b13e103e605280eb00920276168809c81eb39847aa40eb8046026a000c001152103a600082ae81cf000450640e5800226e2071c00115f103460008b16819f00044ff40cb80022502063c00114a502fe0008b08817b000458740b180022b0a054c00112ed029600089ca8147000442e40a1800227d204ec0011415026e00088ce811f00044ae408b80022a6a043c001141101d60008b32807f00fc62040158002005404589ae802b00044dc814f126a000418b89b90676106c2558491081210144d889b3112226fc00a80510ebe1d944de8e230de62d3423489c080c31d8c3e48b4d00ea0cf200ac9af002a26f400089b90536266417b814f1e8e24d200ac0011372124c349810913320c2c0a78935010e3dfc4e0896b002a01842ce80b0811705444dc4087800226e4362893509261024202840d136226cc4dd8545010a1a7c4da8355180a01ec60f40858ebe1f140b98b4d00eb0bd46d540738a0e33fa035c42f154e10b2034c069066e34ba034c46f1b4501960008a0e80b700044c740598002276a02bc00113d1014631b87b31649012600089a4807f3c3c21e403980021812019c0331546186c54140338c32) (ReplayFast.packedGroup 6 0x7600e8ec48137005c3ef4095811e1e9a048c09d07950216052805b139a284c50a894310ca0212046c1311171022602d895e806b0ec429780350ad100ce03180331ca9008e298802280db305c0648c0480cf123c2788f251c1a08dc2e48d7880bf147c2a687b71131017612c88b104ad015e40c80ab07ce01e201ac4d902de008a019c52d004500a602e829e802f000409b801700de039200bc3af0003005c0008135053a2f6a00bc01717f5000600b8bfb026a2f6c6028137019e000400d806f1366034c4da400b920a034c03788c88003017c0ab8c05026a04dc22483a907620004266809500162ed45de852b025e1dd463d400b806a002a00bc017026a171c00cc08f0035005e0378089011a006401480c5002d006609a809f0001005e048801b00ce07840468137007206ec09a8449002e301404d8bd9177a303c6ed8bf8802f005c0f080af0d4d005e048813501e2016c00b806d011a022409a80a500323e14000821901e600a200cc017014202340448135014a02c404f8389006600a200bc06d026e02440468039019e16e406680170032015c4fc4017826e02440468039019e01b42dc8c2501ee016c00b40af814214d204fc0a101620f9c77e406d826e02440468039011204d4690802901f201b407880af180a028461083c916fa027c0648c1708aa03ba064c109183d02be01c80cf13f201de0698c0480db02240468d21005204dc0488039003604d405180a500ee036402d80a1019e02c41e080f3090205d4184842105220a2c287864905da1614057838908c6194c2e98401017603240368945020e3534494410796a612a450c40d98afa03e4044808d1a4200a409b80a1012200e4067801b037604d405180a500ee02c4224805b0782120421080f302ea0c24148828b0a1e19241768585015e146c1c484630ca6174c29d84010176032403680d9127a034c5f88bcb197a2eca06cc10716a60364254870d142a1f3c0a141079a9a242c165891081f30244066c9ed00b604d406689eb01ef03d460f4033806603ce05b8ec704a903c602d80cc818b08f406240eb8006066a073ca670225033e20d80ce819b008c03180cc807b14240b786a2800300f4000403380660002072c13f000103767b48000819f3164000403980720002065c10d0001010e0218000815302a4000406980d20002063cbe1000102fe3a88000817b32bc00040b98ed60002058c4ab000102ae2568000814f124400040a582a20002051c14f000102862658000813b124c00040378cb200da04dc109182d023e204800080df101400040238ad6008c2b2406594ca022a01ec423033d006e092800102a200f42678405081a132c045806f0036023c12a8257003e021c09b81d50eaa0af42dc8535180a307c0848064811f054420684cb09620954019c30d1ace1b042c2860718a1006e0928001081a022c037815109961014267803d00660f2c04780b71d8e09646d481a5069209a400d80dc811f00cc000808b0996049426784b1189a0c3410c86c108c219f42c24033824a0004206808b00de101401e8151006602dc76382590692007c0434033989a08f4000803d081a022c092806f0b723094019801700b2307a045c001081a049426784470cee373c351850903ae15a201ec001024a03c420d8343007a00a41e0810c807b00042488125083603dc01e813880df15ac011806e810f2da46028129183d01be03180f30ac901965da8c13181e09dc34c89a880c715ac0118c5e8037006c22a405b881a000202bc0d3181500de252831907b9008e286850b0a1215742ad81bb03c2075c01b8b6518162fcc5f1802f17061c943b487710a4a30340118c0107e20fbc22d80571811008e26c84dd199e333401140378a160114284850d0a160fc41f780370062308c1f885090a1a2eac5fd80b917da1cc464d8b83184900de5a7803716c5015e29380b903422e1a024c4571f0500de5b68b6f16ca2d6c05c80370edd01165b48c050222305a011c0630701001632c8d5d0fee1a6a001c2f900c1000600180610002029404d802300920014167824b011d000e04580a3010e0004001805b0136091408f40038002029400180a3010e029c07282f90136011406580091926033a022c0a701ca000c0008eb701f1000e0008153013a019405180870006039c00080a5014e039405580cf1526194c77f80a701ca04741988001014a026c05180870006039c05580cf1526194c15d825b1eca1d843f28d4f014201bc3cd80570ebe0c6413782f903fa304478f8715081e016c0ff87a7048a011451f40ab800202942d180a1020e07e204ec0010139028e051809a814f000405282c30115000604d80010009028e2f3800480eb2da460b8119183d00763dd801c804f32140c540018002054404d400182a2000401381e7018d009e03a808b017e053400080b1018e028c065802701820c8417f80bd116e225405580a704c2097c38d871f0e821d2c09382050446160c0ca40c7849a018205fc24f011d02c6127808f049a022c0b38060811703ac024407580ea3ebc073407582a2022c1268075021602dc5bb824f048e093405b80750216023c0758bc71a6a320c2058081168e070c5a4408b8116093c0a8808e81170544126802300c2059c0244075828e09341278151004602c404580bf02ce0bf45a580750236))) (q (q (ReplayFast.packedGroup 6 0x18405f8013143201144c9402d801627b2014c00b13da008c01883170016001c4488a17004600c4016800b017e26a450c82f71e8e00a43af403180162512016c00b128a002c4f68023062e018400ec00700463bec2c6803d0ec21d943a0875b0e161bcc10383cf007600b427f85f1006213ec09481cb00a6147400e403580b6018a004c009006901263478034808b2a9401a403f818200d201ec0ad006900ee06d8034805b035c01a402b80b626ea013c05b134d004602d89cc801f016c4c8400b80de023c0008135004e002c0078087008a01c45d2400b811e0004050800b010e0124022400b815600d402d806f011e008c19d800101422f4c016800b007a0ff4523802b002219ac01d80790c6e10cc1f483bf07d616c45b4846516220204299855500ba015201dc297007606ec585402d88b6015c3514027811e000409a813300de0284010803f001d0086047800108ae0112003c05b00460cec016802f00de023c4f5800101fe04d400380270166014402d806f13d602a40104027806a016c4f58317094e38ec38d8c370e421f943af87fb1df6219450a806100ce284c26b8021804e27da003c08f000201bc01086d1000e00440058a470089003602d8035142600344c84051810a00d2021c05b142900be02d8942805b016c5084023814a016c4e680a50046273a014cc370059008e011802900de02dc0178b7c805337e426b89c700a2009e047804300ed008e4e78937004601bc4e2402380b600d44e883c3004e123c2c489d3004602cc032808f184216dc00080ff02662cfc38d871f0fca1bcc3568e7b0052184c0734023806a274401389d3064a162424780230ffa1fbc3e78e1f0d5a01642f8405f80b628544488a1a80b3194c2a08ee4809715f40254035814a00d4462403380b600cc60f403580d2232c02d803511a2016403586af05ea02a446684a510a201b416184d701460cec03088b9118608d445f403580d6016431b86af164a01bc04780350d52235c02f80bc80db01ac02c807f118101a6214806b00de2324047809100ed016603488d2803f023c02c8001026a011400f808680d7028c02d88d100de232419d808c80d3028c02d88d100de232445c83171f52224446a830b17aa023c465805900de01dc464400b801601d202bc3a100ad017e23b807280b30274087405580b60482028c0a51389012e04e8b208083016c2b5403b80b6034201ac09d00a100be08a88c4805305144a9402781721b444d786ab00421654013899b05fe016c4e68589091e38f4071871b0e3e1f9437986b50c262ad44c286a90a821a8c2f586530125009e02d89cd0b12123c05c8027005e00ea013c0b9004e00a44a9402780b6273405c80410b12123c3558027135e30a413185951ab200d430987ef0d59009e02d80b9008205d44e68589091e0c740258ecd0c261ab43f187ef186e00d401380b280970c744e789c70096183435680b30fc630dc013402f80b6273405c8055130a010424786ab0042165401a84a7005e1e3c577871b00b205d476789c7082e2f041e2806a80b3254c047808080ab016c05c8041047a254c01487b5048201a2014c05b139a162435589cf1ab6151c3e28c3b186e00a2020c9cd0b12123c085803b8e0e2ad44c240358e4602e4017c5e70d560f0c71e8e47135e261462680b70b6e03a4030402985ba0bfc17d8141133600b44e980270b2a38f472389af189a2612013cc29005203fc091813d017603044c285e303de0cdc3da823b047a009a016cb3f01fe00a6047800080471b1409d80850dea1c8c53184a90b12354c4c2802305fe05044cd8c4d155226ba011c58909521fc42dd8d53130a1b146c387e31866387c0af865300460cbc5c281a5045a0402011cc3b12a6023c02c401f80b60e9c011400f80f62064354400d85f60022005c1350001001e7008f8300030034005800700da0fbc0008095057e0af43538e5500fa309a006c0070136002c0038001018a007c02d80630d3a309401a81df0376003c5ed8c050856003200fcc27013e305a007c137000d002e0378007026e010452383730a2a30946f9800a801b2fb40768bbe80172f6c5fd8c1f197e2efa003cbdb0016021c5b48c1f000e01bc6138c1f0232305c02b8bd301560fbc1f887d3184a2fb46118bab09f2180c0e5800d012a331400f400d8a3e2f6c5fd82a700be1e1c1108733033a1d642de8664800f2da408c8c1707e214e403780af17562f4c3d3838f07de2fb45fd8c23005e148411080068017002c1bc804507fa2f6c02d800d018a027c61380630a5e0d8434e8693184a037c0dd8b6916fa00b416c829d0131003606e80831eb5002e014800d001e016c5ed8b69182e0fc40118ba5175601bc1f380cb00f60324602869d011600ec61382a116fa0354005402997b62da460b83f11756029c602803100521e9c3ce8bfb00de0fbc61182210a4e001e0ab8055014a02cc05a8b7d01aa025c06180070e0a04140d1402997b6016c01180a70d260fc45d58531089202c406485090d3a15a46138461198a06ec21181d717f600a4294826f197a03f45df40c980b630940648c27025606ec04c8b69180a00c402d80230d260a7416c80e117d9032602d8c450045031605280b2814f01bc523409f889a2f6a024c531009101e65eb8515090201e40e9405d8206017201fc0a7007d) (ReplayFast.packedGroup 4 0x3ac11e892c8017029400380010ebe30cc01280b3011e006c0c04009800200ba002c001000a002400186c90ff21d2c379802f000e0004004833d05be0b2c00182d105aa03ac1d2892d126624d400981750eaa24c409b822503223a740f140098632000a002c001000a0c644a4400580021d7c61986c91291000e4a480018012000c0028ab5000e029400b806f011e028400d8001004203fc0998039008e2df40058b3f0e421fec70f865b022e00544d983f905a201344cc400b800e274c16589c0800b0024001808f0016001c05280b301ea307c02080350f6a309c03e8659025a10544e940038016001c0078325008a02944c2808f01ea00444c1801b01660b4401b80051302000c60f861304c6356402040118596001a007c06f001e029402789970022001c01f808f01ea000407f813d0e3e1c2c37980490be2012c07d401193a6017c03789f0801f001c006c00b011e03d40194009800e0294008801901660074007800d007e002461682f50596010c063802a803b001c05280190166004455a804315520b440158027105e0b540444019800e02940088019059600aa005c693000f028c037800b13da008c0188317000e2244014800b142e0074030830d137a007c5ea82c3135100a600589450052002c0038023062e00b4448801d142e)) (q (ReplayFast.packedGroup 1 0x40178007001a00040528007000a023c001865b0cb202cc00d8934800b000405289370002001400580030012170c498400b8006001c000800b05aa) (ReplayFast.packedGroup 0 0x146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27257 : (runProg 6 (evenMask 217) (s27257,get4 s27257 0) p27257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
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
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h76 h78 h80 h92 h103 h104 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u88 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108) u128 128)
  have u28 := (R (R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108) u128 128)
  have u72 := (R u104 (R u88 (R u80 Z399 80) 88) 104)
  have good : Claims4 f s27257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z3979 u14 14) u72 72) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R (R Z5179 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u103 Z2029 103),(R (R Z7740 u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2893⟩,⟨⟨Z160,Z4232,Z160,Z160⟩,⟨Z1343,Z5342,Z1343,Z1343⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3043⟩,⟨⟨Z524,(R Z4837 u72 72),Z524,Z524⟩,⟨(R u29 Z1509 29),Z5608,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2529 49),Z3359⟩,⟨⟨Z927,(R (R Z5102 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1791 u39 39),Z7055,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2742,Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4132 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,Z5198,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2965⟩,⟨⟨(R u65 Z232 65),Z4416,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1370 28),Z5400,(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u45 Z2385 45),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u76 Z546 76),(R Z4888 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1567 29),Z5721,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2579 49),Z3465⟩,⟨⟨Z960,(R (R Z5120 u14 14) u78 78),Z960,Z960⟩,⟨(R u104 Z1845 104),Z7139,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2771,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4150 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1231 88),Z5236,(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R Z2185 u108 108),Z2989⟩,⟨⟨Z308,(R (R (R Z4755 u14 14) u72 72) u78 78),Z308,Z308⟩,⟨Z1412,Z5470,Z1412,Z1412⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5068 u14 14) u78 78),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5866,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,Z2628,Z3528⟩,⟨⟨(R u28 Z997 28),(R (R Z5137 u14 14) u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7291 u64 64) u128 128),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2792,Z3821⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4171 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1261 29),Z5304,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R Z2238 u108 108),Z3016⟩,⟨⟨(R u65 Z446 65),(R Z4785 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),Z5539,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2510 113),Z3318⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5085 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z6812,Z1737,Z1737⟩,Z2672,Z3615⟩,⟨⟨(R u88 Z1034 88),(R (R Z5155 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u104 Z1966 104),(R (R Z7524 u44 44) u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u103 Z2832 103),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4036 u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1119 u24 24),(R (R Z5183 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z7765 u64 64) u128 128),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u76 Z175 76),Z4250,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1353,Z5350,Z1353,Z1353⟩,(R u45 Z2332 45),Z3047⟩,⟨⟨Z531,(R Z4847 u72 72),Z531,Z531⟩,⟨(R u93 Z1531 93),Z5620,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2550 113),Z3393⟩,⟨⟨Z931,(R (R Z5106 u14 14) u78 78),Z931,Z931⟩,⟨(R u103 Z1808 103),Z7082,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2748,Z3679⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4136 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1173 u24 24),Z5204,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,(R (R Z7841 u64 64) u128 128),Z2136,Z2136⟩,Z2973⟩,⟨⟨Z251,Z4452,Z251,Z251⟩,⟨Z1386,Z5411,Z1386,Z1386⟩,(R u45 Z2398 45),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨Z551,(R Z4902 u72 72),Z551,Z551⟩,⟨(R u93 Z1581 93),Z5797,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2590 49),Z3493⟩,⟨⟨Z970,(R (R Z5124 u14 14) u78 78),Z970,Z970⟩,⟨(R u104 Z1851 104),(R (R Z7156 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2777,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4155 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1238 88),Z5246,(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2189,Z2993⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4759 u14 14) u72 72) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u28 Z1418 28),Z5502,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u80 Z757 80),(R (R Z5072 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6725,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2647,Z3538⟩,⟨⟨(R u28 Z1004 28),(R (R Z5142 u14 14) u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1943,Z7353,Z1943,Z1943⟩,(R Z2810 u39 39),Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4175 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1292 93),Z5318,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2297 45),Z3028⟩,⟨⟨Z469,(R Z4804 u72 72),Z469,Z469⟩,⟨(R u93 Z1485 93),Z5558,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2514 113),Z3323⟩,⟨⟨Z896,(R (R Z5089 u14 14) u78 78),Z896,Z896⟩,⟨Z1755,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z1755,Z1755⟩,Z2677,Z3619⟩,⟨⟨(R u29 Z1050 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z7538 u64 64) u128 128),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2841,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4123 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1125 88),(R (R Z5187 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u104 Z2070 104),(R (R Z7778 u44 44) u108 108),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u76 Z187 76),Z4278,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1357 u92 92),Z5368,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 Z2356 109),Z3051⟩,⟨⟨(R Z536 u12 12),(R Z4858 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,(R u113 Z2554 113),Z3417⟩,⟨⟨Z936,(R (R Z5111 u14 14) u78 78),Z936,Z936⟩,⟨Z1818,Z7101,Z1818,Z1818⟩,Z2752,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4140 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1179 88),Z5208,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R Z2159 u44 44),Z2979⟩,⟨⟨Z292,Z4502,Z292,Z292⟩,⟨Z1403,Z5433,Z1403,Z1403⟩,(R u109 (R u103 Z2419 103) 109),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z564,(R (R Z5059 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1591 93),Z5803,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2604 113),Z3500⟩,⟨⟨Z983,(R (R Z5128 u14 14) u78 78),Z983,Z983⟩,⟨(R u104 Z1863 104),Z7248,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2781,Z3769⟩⟩,⟨⟨⟨Z88,(R (R Z4163 u14 14) u78 78),Z88,Z88⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5272,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,(R Z2211 u44 44),Z2998⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4764 u14 14) u72 72) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u28 Z1426 28),Z5527,(R u28 Z1426 28),(R u28 Z1426 28)⟩,(R u49 Z2496 49),Z3254⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5076 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6763 u64 64) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2659,Z3581⟩,⟨⟨(R u88 Z1016 88),(R (R Z5146 u14 14) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1948 u40 40),Z7365,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u103 Z2819 103),Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4179 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1317,Z5330,Z1317,Z1317⟩,(R u45 Z2306 45),Z3032⟩,⟨⟨(R u76 Z489 76),(R Z4815 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1493 93),Z5580,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2518 113),Z3334⟩,⟨⟨Z907,(R (R Z5093 u14 14) u78 78),Z907,Z907⟩,⟨Z1760,Z6888,Z1760,Z1760⟩,(R u113 Z2708 113),Z3642⟩,⟨⟨(R u93 Z1076 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z7590 u44 44) u108 108),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4127 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1137 88),(R (R Z5191 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u45 Z2090 45),Z7783,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2958⟩,⟨⟨(R u1 Z200 1),Z4318,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1362 28),Z5381,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R u109 Z2363 109),(R u28 Z3067 28)⟩,⟨⟨(R u76 Z542 76),(R Z4874 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1557 29),Z5700,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2558 113),Z3460⟩,⟨⟨Z953,(R (R Z5115 u14 14) u78 78),Z953,Z953⟩,⟨Z1834,(R (R Z7130 u44 44) u108 108),Z1834,Z1834⟩,Z2764,Z3733⟩⟩,⟨⟨⟨Z61,(R (R Z4145 u14 14) u78 78),Z61,Z61⟩,⟨Z1193,Z5230,Z1193,Z1193⟩,Z2180,Z2985⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z4751 u14 14) u72 72) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1408 u92 92),Z5449,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 (R u103 Z2423 103) 109),Z3202⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5063 u14 14) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1595 93),Z5846,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2615 113),Z3510⟩,⟨⟨Z988,(R (R Z5133 u14 14) u78 78),Z988,Z988⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7262,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2786,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4167 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5296,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,Z2232,Z3005⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4768 u72 72),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5533,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,(R u113 Z2506 113),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5081 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z6800,Z1729,Z1729⟩,Z2668,Z3591⟩,⟨⟨Z1025,(R (R Z5151 u14 14) u78 78),Z1025,Z1025⟩,⟨(R u104 Z1962 104),(R (R Z7377 u44 44) u108 108),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2828,Z3856⟩⟩,⟨⟨⟨Z147,(R (R Z4184 u14 14) u78 78),Z147,Z147⟩,⟨Z1326,Z5336,Z1326,Z1326⟩,(R u109 Z2315 109),Z3037⟩,⟨⟨(R u76 Z501 76),(R Z4829 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2524 49),Z3351⟩,⟨⟨Z922,(R (R Z5098 u14 14) u78 78),Z922,Z922⟩,⟨Z1765,Z6965,Z1765,Z1765⟩,(R u113 Z2720 113),Z3654⟩,⟨⟨(R u93 Z1088 93),(R (R Z5175 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2016 103),(R (R Z7612 u44 44) u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u104 Z2878 104),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3980 u14 14) u72 72) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1116 u24 24),(R (R Z5180 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z7748 u44 44) u108 108),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z162 u12 12),Z4234,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1350,Z5345,Z1350,Z1350⟩,Z2329,Z3044⟩,⟨⟨Z525,(R Z4838 u72 72),Z525,Z525⟩,⟨(R u93 Z1527 93),Z5611,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2531 49),Z3385⟩,⟨⟨Z928,(R (R Z5103 u14 14) u78 78),Z928,Z928⟩,⟨(R u103 Z1796 103),Z7059,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2743,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4133 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1169 u24 24),Z5199,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2122 109),(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2969⟩,⟨⟨(R Z244 u77 77),Z4418,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1374,Z5401,Z1374,Z1374⟩,(R u45 Z2386 45),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨(R u76 Z547 76),(R Z4898 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1568 29),Z5734,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2586 49),Z3467⟩,⟨⟨Z962,(R (R Z5121 u14 14) u78 78),Z962,Z962⟩,⟨Z1847,Z7140,Z1847,Z1847⟩,Z2773,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4151 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1232 88),Z5242,(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R Z2186 u108 108),Z2990⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4756 u14 14) u72 72) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u28 Z1414 28),Z5476,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z3209 u125 125)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5069 u14 14) u78 78),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5868,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2639,Z3531⟩,⟨⟨(R u28 Z998 28),(R (R Z5138 u14 14) u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1924,Z7311,Z1924,Z1924⟩,Z2796,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4172 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z5306,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2239 u108 108),Z3018⟩,⟨⟨(R u65 Z447 65),(R Z4795 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z5540,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2511 113),Z3319⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5086 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,(R (R Z6817 u64 64) u128 128),Z1749,Z1749⟩,Z2674,Z3616⟩,⟨⟨(R Z1039 u92 92),(R (R Z5156 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1967,(R (R Z7530 u64 64) u128 128),Z1967,Z1967⟩,(R u103 Z2833 103),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1121 u24 24),(R (R Z5184 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z7767 u64 64) u128 128),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u76 Z176 76),Z4252,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1354 u92 92),Z5353,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2334 45),Z3048⟩,⟨⟨(R Z533 u12 12),(R Z4848 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1533 93),Z5621,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2551 113),Z3395⟩,⟨⟨Z932,(R (R Z5108 u14 14) u78 78),Z932,Z932⟩,⟨(R u103 Z1809 103),Z7086,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2749,Z3708⟩⟩,⟨⟨⟨Z35,(R (R Z4137 u14 14) u78 78),Z35,Z35⟩,⟨(R u88 Z1175 88),Z5205,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2156,(R (R Z7842 u64 64) u128 128),Z2156,Z2156⟩,Z2975⟩,⟨⟨Z259,Z4458,Z259,Z259⟩,⟨Z1400,Z5413,Z1400,Z1400⟩,(R u109 Z2409 109),Z3158⟩,⟨⟨Z554,(R Z4903 u72 72),Z554,Z554⟩,⟨(R u93 Z1582 93),Z5798,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2591 49),Z3495⟩,⟨⟨Z971,(R (R Z5125 u14 14) u78 78),Z971,Z971⟩,⟨Z1854,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z1854,Z1854⟩,Z2778,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4156 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1240 88),Z5253,(R u88 Z1240 88),(R u88 Z1240 88)⟩,Z2205,Z2995⟩,⟨⟨Z343,(R (R (R Z4761 u14 14) u72 72) u78 78),Z343,Z343⟩,⟨(R u28 Z1420 28),Z5503,(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R u104 (R u80 Z2476 80) 104),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z776 u77 77),(R (R Z5073 u14 14) u78 78),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6735,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2648,Z3540⟩,⟨⟨Z1005,(R (R Z5143 u14 14) u78 78),Z1005,Z1005⟩,⟨(R Z1945 u40 40),(R (R Z7355 u44 44) u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2815,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4176 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),Z5323,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2298 45),Z3029⟩,⟨⟨Z479,(R Z4809 u72 72),Z479,Z479⟩,⟨(R u93 Z1486 93),Z5572,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2515 113),Z3325⟩,⟨⟨Z900,(R (R Z5090 u14 14) u78 78),Z900,Z900⟩,⟨Z1756,(R (R Z6873 u64 64) u128 128),Z1756,Z1756⟩,Z2679,Z3620⟩,⟨⟨(R u29 Z1057 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z7550 u44 44) u108 108),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R (R Z2863 u24 24) u40 40),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4124 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1132 88),(R (R Z5188 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R (R Z7779 u44 44) u108 108),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,Z2946⟩,⟨⟨(R Z190 u72 72),Z4294,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1358,Z5369,Z1358,Z1358⟩,(R u109 Z2358 109),Z3052⟩,⟨⟨(R Z537 u12 12),(R Z4869 u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1554 29),Z5662,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2555 113),Z3424⟩,⟨⟨Z941,(R (R Z5112 u14 14) u78 78),Z941,Z941⟩,⟨Z1821,Z7102,Z1821,Z1821⟩,Z2754,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4142 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1180 88),Z5217,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2170,Z2982⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4516,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1404,Z5436,Z1404,Z1404⟩,(R u109 Z2420 109),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5060 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1592 93),Z5810,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2605 113),Z3503⟩,⟨⟨Z984,(R (R Z5129 u14 14) u78 78),Z984,Z984⟩,⟨(R Z1868 u108 108),(R (R Z7250 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2782,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4164 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5280,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,(R Z2212 u44 44),Z2999⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4765 u14 14) u72 72) u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u28 Z1428 28),Z5529,(R u28 Z1428 28),(R u28 Z1428 28)⟩,(R u49 Z2497 49),Z3255⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z5077 u14 14) u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1712,Z6766,Z1712,Z1712⟩,Z2662,Z3582⟩,⟨⟨Z1019,(R (R Z5147 u14 14) u78 78),Z1019,Z1019⟩,⟨(R Z1950 u40 40),Z7366,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u103 Z2821 103),Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4180 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1321 28),Z5331,(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3033⟩,⟨⟨Z495,(R Z4819 u72 72),Z495,Z495⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5583,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2519 113),Z3335⟩,⟨⟨Z908,(R (R Z5095 u14 14) u78 78),Z908,Z908⟩,⟨Z1761,Z6946,Z1761,Z1761⟩,(R u113 Z2713 113),Z3647⟩,⟨⟨(R u93 Z1077 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z7596 u64 64) u128 128),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,Z2867,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4128 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,(R (R Z5192 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R (R Z7786 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2959⟩,⟨⟨(R u1 Z207 1),Z4364,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u28 Z1365 28),Z5385,(R u28 Z1365 28),(R u28 Z1365 28)⟩,(R Z2381 u78 78),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u76 Z543 76),(R Z4875 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1564 29),Z5701,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2575,Z3462⟩,⟨⟨Z954,(R (R Z5116 u14 14) u78 78),Z954,Z954⟩,⟨(R (R Z1839 u40 40) u44 44),Z7131,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,Z2768,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4146 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z5231,Z1200,Z1200⟩,Z2182,Z2986⟩,⟨⟨Z300,(R (R (R Z4752 u14 14) u72 72) u78 78),Z300,Z300⟩,⟨(R Z1409 u92 92),Z5451,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2424 109),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z724,(R (R Z5064 u14 14) u78 78),Z724,Z724⟩,⟨Z1606,Z5847,Z1606,Z1606⟩,(R u113 Z2616 113),Z3521⟩,⟨⟨Z989,(R (R Z5134 u14 14) u78 78),Z989,Z989⟩,⟨(R u109 Z1905 109),(R (R Z7264 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2787,Z3800⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4168 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5298,Z1254,Z1254⟩,Z2235,Z3006⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4770 u72 72),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5535,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,(R u113 Z2507 113),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5082 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R (R Z6805 u64 64) u128 128),Z1730,Z1730⟩,Z2669,Z3595⟩,⟨⟨(R u88 Z1027 88),(R (R Z5152 u14 14) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u104 Z1963 104),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u103 Z2829 103),Z3860⟩⟩,⟨⟨⟨Z148,(R (R Z4186 u14 14) u78 78),Z148,Z148⟩,⟨Z1327,Z5337,Z1327,Z1327⟩,(R u109 Z2318 109),Z3038⟩,⟨⟨Z505,(R Z4831 u72 72),Z505,Z505⟩,⟨(R u29 Z1504 29),Z5603,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2525 49),Z3352⟩,⟨⟨Z923,(R (R Z5099 u14 14) u78 78),Z923,Z923⟩,⟨(R Z1787 u39 39),(R (R Z7000 u64 64) u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2731 u125 125),Z3656⟩,⟨⟨Z1091,(R (R Z5176 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u103 Z2019 103),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u88 Z2879 88),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3984 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1117 u24 24),(R (R Z5181 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u49 Z2901 49)⟩,⟨⟨Z164,Z4236,Z164,Z164⟩,⟨Z1351,Z5347,Z1351,Z1351⟩,(R u45 Z2330 45),Z3045⟩,⟨⟨Z528,(R Z4842 u72 72),Z528,Z528⟩,⟨(R u93 Z1528 93),Z5615,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2532 49),Z3388⟩,⟨⟨Z929,(R (R Z5104 u14 14) u78 78),Z929,Z929⟩,⟨(R u103 Z1797 103),(R (R Z7061 u44 44) u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2746,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4134 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1170 u24 24),Z5201,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2128 109),(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2970⟩,⟨⟨Z247,Z4422,Z247,Z247⟩,⟨Z1375,Z5408,Z1375,Z1375⟩,(R u45 Z2394 45),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u76 Z548 76),(R Z4899 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1569 29),Z5746,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2587 49),Z3488⟩,⟨⟨Z967,(R (R Z5122 u14 14) u78 78),Z967,Z967⟩,⟨Z1848,Z7143,Z1848,Z1848⟩,Z2774,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4152 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1234 88),Z5243,(R u88 Z1234 88),(R u88 Z1234 88)⟩,Z2187,Z2991⟩,⟨⟨Z340,(R (R (R Z4757 u14 14) u72 72) u78 78),Z340,Z340⟩,⟨(R u28 Z1415 28),Z5489,(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3211⟩,⟨⟨(R Z750 u13 13),(R (R Z5070 u14 14) u78 78),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5869,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2645,Z3534⟩,⟨⟨Z999,(R (R Z5139 u14 14) u78 78),Z999,Z999⟩,⟨Z1931,(R (R Z7313 u44 44) u108 108),Z1931,Z1931⟩,Z2802,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4173 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z5307,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2240 u108 108),Z3021⟩,⟨⟨(R Z455 u77 77),(R Z4798 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5541,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2512 113),Z3320⟩,⟨⟨Z883,(R (R Z5087 u14 14) u78 78),Z883,Z883⟩,⟨Z1753,(R (R Z6847 u64 64) u128 128),Z1753,Z1753⟩,Z2675,Z3617⟩,⟨⟨Z1042,(R (R Z5158 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1975,(R (R Z7532 u44 44) u108 108),Z1975,Z1975⟩,Z2835,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4048 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1122 88),(R (R Z5185 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z7768 u64 64) u128 128),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u76 Z181 76),Z4254,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1355 u92 92),Z5358,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u45 Z2335 45),Z3049⟩,⟨⟨(R Z534 u12 12),(R Z4850 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1535 93),Z5634,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2552 113),Z3399⟩,⟨⟨Z933,(R (R Z5109 u14 14) u78 78),Z933,Z933⟩,⟨(R u103 Z1810 103),Z7098,(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2750,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4138 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1177 88),Z5206,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2157 u44 44),(R (R Z7851 u64 64) u128 128),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2976⟩,⟨⟨Z263,Z4470,Z263,Z263⟩,⟨Z1401,Z5415,Z1401,Z1401⟩,(R u109 (R u103 Z2410 103) 109),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z555,(R (R Z5057 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1583 93),Z5800,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2602 113),Z3496⟩,⟨⟨Z979,(R (R Z5126 u14 14) u78 78),Z979,Z979⟩,⟨(R u104 Z1856 104),(R (R Z7162 u64 64) u128 128),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2779,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4161 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1242 88),Z5255,(R u88 Z1242 88),(R u88 Z1242 88)⟩,Z2209,Z2996⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4762 u14 14) u72 72) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u28 Z1422 28),Z5510,(R u28 Z1422 28),(R u28 Z1422 28)⟩,(R u49 Z2490 49),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5074 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6742,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2650,Z3542⟩,⟨⟨(R u28 Z1009 28),(R (R Z5144 u14 14) u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R Z1946 u40 40),(R (R Z7363 u44 44) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u103 Z2816 103),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4177 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,Z5324,Z1304,Z1304⟩,(R u45 Z2299 45),Z3030⟩,⟨⟨(R Z483 u12 12),(R Z4811 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),Z5577,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2516 113),Z3328⟩,⟨⟨Z901,(R (R Z5091 u14 14) u78 78),Z901,Z901⟩,⟨Z1757,(R (R Z6880 u64 64) u128 128),Z1757,Z1757⟩,Z2680,Z3633⟩,⟨⟨Z1065,(R (R Z5162 u14 14) u78 78),Z1065,Z1065⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4125 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1133 88),(R (R Z5189 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2083,(R (R Z7780 u44 44) u108 108),Z2083,Z2083⟩,Z2952⟩,⟨⟨Z194,Z4296,Z194,Z194⟩,⟨(R Z1359 u92 92),Z5373,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2360 109),(R u28 Z3056 28)⟩,⟨⟨(R u76 Z539 76),(R Z4872 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1555 29),Z5698,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2556 113),Z3427⟩,⟨⟨Z942,(R (R Z5113 u14 14) u78 78),Z942,Z942⟩,⟨Z1822,Z7105,Z1822,Z1822⟩,Z2757,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4143 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1181 88),Z5226,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2171,Z2983⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4584,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1406,Z5441,Z1406,Z1406⟩,(R u109 Z2421 109),(R Z3183 u61 61)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5061 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1593 93),Z5811,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2612 113),Z3505⟩,⟨⟨Z985,(R (R Z5131 u14 14) u78 78),Z985,Z985⟩,⟨(R u45 Z1879 45),(R (R Z7258 u44 44) u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2783,Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4165 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5281,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,Z2229,Z3000⟩,⟨⟨Z354,(R (R (R Z4766 u14 14) u72 72) u78 78),Z354,Z354⟩,⟨(R u28 Z1431 28),Z5531,(R u28 Z1431 28),(R u28 Z1431 28)⟩,(R u49 Z2502 49),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5078 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z6770,Z1723,Z1723⟩,Z2663,Z3585⟩,⟨⟨(R u88 Z1021 88),(R (R Z5148 u14 14) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u104 Z1951 104),Z7368,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2822,Z3854⟩⟩,⟨⟨⟨Z139,(R (R Z4182 u14 14) u78 78),Z139,Z139⟩,⟨(R u28 Z1322 28),Z5333,(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u109 Z2313 109),Z3034⟩,⟨⟨(R u76 Z499 76),(R Z4824 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1500,Z5585,Z1500,Z1500⟩,(R u113 Z2521 113),Z3339⟩,⟨⟨Z920,(R (R Z5096 u14 14) u78 78),Z920,Z920⟩,⟨Z1762,Z6954,Z1762,Z1762⟩,(R u113 Z2714 113),Z3649⟩,⟨⟨(R u93 Z1082 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z7598 u44 44) u108 108),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u104 Z2869 104),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4130 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,Z5193,Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z7792,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2962⟩,⟨⟨(R u65 Z221 65),Z4377,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1368 28),Z5388,(R u28 Z1368 28),(R u28 Z1368 28)⟩,Z2382,Z3080⟩,⟨⟨(R u76 Z544 76),(R Z4885 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1565 29),Z5713,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2576 49),Z3463⟩,⟨⟨Z958,(R (R Z5117 u14 14) u78 78),Z958,Z958⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z7136 u64 64) u128 128),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,Z2769,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4147 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1228 88),Z5234,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R Z2183 u108 108),Z2987⟩,⟨⟨Z302,(R (R (R Z4753 u14 14) u72 72) u78 78),Z302,Z302⟩,⟨(R Z1410 u92 92),Z5453,(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2435,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5066 u14 14) u78 78),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5848,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2617 113),Z3524⟩,⟨⟨(R u28 Z991 28),(R (R Z5135 u14 14) u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u109 Z1906 109),(R (R Z7272 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2789,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4169 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),Z5302,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2236 u108 108),Z3009⟩,⟨⟨(R u1 Z408 1),(R Z4780 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),Z5536,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2508 113),(R Z3263 u125 125)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5083 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z6809,Z1735,Z1735⟩,Z2670,Z3613⟩,⟨⟨(R u88 Z1028 88),(R (R Z5153 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u104 Z1964 104),Z7495,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u103 Z2830 103),Z3861⟩⟩,⟨⟨⟨Z153,(R (R Z4187 u14 14) u78 78),Z153,Z153⟩,⟨Z1341,Z5338,Z1341,Z1341⟩,(R u109 Z2319 109),Z3041⟩,⟨⟨(R Z510 u78 78),(R Z4834 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1505 29),Z5604,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2526 49),Z3355⟩,⟨⟨Z924,(R (R Z5100 u14 14) u78 78),Z924,Z924⟩,⟨(R Z1788 u39 39),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2734,Z3665⟩,⟨⟨Z1095,(R (R Z5177 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u103 Z2021 103),(R (R Z7622 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u104 (R u88 Z2882 88) 104),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3996 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1118 u24 24),(R (R Z5182 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z7758 u64 64) u128 128),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z165 u12 12),Z4248,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1352,Z5349,Z1352,Z1352⟩,(R u45 Z2331 45),Z3046⟩,⟨⟨Z530,(R Z4846 u72 72),Z530,Z530⟩,⟨(R u93 Z1530 93),Z5616,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2549 113),Z3392⟩,⟨⟨Z930,(R (R Z5105 u14 14) u78 78),Z930,Z930⟩,⟨Z1799,(R (R Z7067 u64 64) u128 128),Z1799,Z1799⟩,Z2747,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4135 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1172 u24 24),Z5203,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z2133,Z2133⟩,Z2972⟩,⟨⟨Z250,Z4426,Z250,Z250⟩,⟨Z1380,Z5410,Z1380,Z1380⟩,(R u45 Z2395 45),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨Z550,(R Z4900 u72 72),Z550,Z550⟩,⟨(R u93 Z1580 93),Z5748,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2588 49),Z3489⟩,⟨⟨Z969,(R (R Z5123 u14 14) u78 78),Z969,Z969⟩,⟨(R u104 Z1850 104),(R (R Z7152 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2775,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4154 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1236 88),Z5244,(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R Z2188 u108 108),Z2992⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4758 u14 14) u72 72) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u28 Z1417 28),Z5500,(R u28 Z1417 28),(R u28 Z1417 28)⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u80 Z755 80),(R (R Z5071 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6718,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2646,Z3536⟩,⟨⟨(R u28 Z1003 28),(R (R Z5141 u14 14) u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1934,Z7323,Z1934,Z1934⟩,Z2805,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4174 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1287 93),Z5317,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2241,Z3026⟩,⟨⟨Z459,(R Z4801 u72 72),Z459,Z459⟩,⟨(R u93 Z1484 93),Z5546,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2513 113),Z3321⟩,⟨⟨Z894,(R (R Z5088 u14 14) u78 78),Z894,Z894⟩,⟨Z1754,(R (R Z6855 u64 64) u128 128),Z1754,Z1754⟩,Z2676,Z3618⟩,⟨⟨(R u29 Z1044 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7535,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z2840,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4122 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1124 88),(R (R Z5186 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u104 Z2068 104),(R (R Z7776 u44 44) u108 108),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u76 Z182 76),Z4270,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1356 u92 92),Z5359,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u45 Z2337 45),Z3050⟩,⟨⟨(R Z535 u12 12),(R Z4855 u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1552 u78 78),Z5644,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2553 113),Z3401⟩,⟨⟨Z934,(R (R Z5110 u14 14) u78 78),Z934,Z934⟩,⟨Z1815,(R (R Z7100 u44 44) u108 108),Z1815,Z1815⟩,Z2751,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4139 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1178 88),Z5207,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z2158 u44 44),(R (R Z7852 u64 64) u128 128),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2978⟩,⟨⟨Z283,Z4496,Z283,Z283⟩,⟨Z1402,Z5432,Z1402,Z1402⟩,(R u109 Z2411 109),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z557,(R (R Z5058 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1590 93),Z5801,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2603 113),Z3498⟩,⟨⟨Z980,(R (R Z5127 u14 14) u78 78),Z980,Z980⟩,⟨(R u104 Z1857 104),(R (R Z7166 u64 64) u128 128),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2780,Z3767⟩⟩,⟨⟨⟨Z87,(R (R Z4162 u14 14) u78 78),Z87,Z87⟩,⟨(R u88 Z1245 88),Z5257,(R u88 Z1245 88),(R u88 Z1245 88)⟩,(R Z2210 u44 44),Z2997⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4763 u14 14) u72 72) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u28 Z1424 28),Z5521,(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u49 Z2492 49),(R Z3237 u61 61)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5075 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6747 u64 64) u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2652,Z3575⟩,⟨⟨(R Z1012 u24 24),(R (R Z5145 u14 14) u78 78),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R Z1947 u40 40),Z7364,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2818,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4178 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,Z5325,Z1307,Z1307⟩,(R u45 Z2303 45),Z3031⟩,⟨⟨(R u76 Z488 76),(R Z4813 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),Z5578,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2517 113),Z3333⟩,⟨⟨Z906,(R (R Z5092 u14 14) u78 78),Z906,Z906⟩,⟨Z1759,(R (R Z6882 u64 64) u128 128),Z1759,Z1759⟩,(R u49 Z2682 49),Z3639⟩,⟨⟨(R u93 Z1070 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z7556 u64 64) u128 128),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4126 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1134 88),(R (R Z5190 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z2084 45),(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2953⟩,⟨⟨(R u1 Z195 1),Z4310,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5380,Z1360,Z1360⟩,(R u109 Z2361 109),(R u28 Z3061 28)⟩,⟨⟨(R u76 Z541 76),(R Z4873 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1556 29),Z5699,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2557 113),Z3428⟩,⟨⟨Z943,(R (R Z5114 u14 14) u78 78),Z943,Z943⟩,⟨Z1828,Z7128,Z1828,Z1828⟩,Z2762,Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4144 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,Z5229,Z1186,Z1186⟩,Z2179,Z2984⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4616,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1407 u92 92),Z5442,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 (R u103 Z2422 103) 109),Z3201⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5062 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1594 93),Z5812,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2614 113),Z3506⟩,⟨⟨Z986,(R (R Z5132 u14 14) u78 78),Z986,Z986⟩,⟨(R Z1894 u39 39),Z7261,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2784,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4166 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5284,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,Z2230,Z3004⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z4767 u14 14) u72 72) u78 78),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u28 (R Z1436 u12 12) 28),Z5532,(R u28 (R Z1436 u12 12) 28),(R u28 (R Z1436 u12 12) 28)⟩,(R u49 Z2505 49),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5079 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1727,Z6793,Z1727,Z1727⟩,Z2665,Z3589⟩,⟨⟨(R u88 Z1022 88),(R (R Z5150 u14 14) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u104 Z1961 104),(R (R Z7369 u64 64) u128 128),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u103 Z2827 103),Z3855⟩⟩,⟨⟨⟨Z141,(R (R Z4183 u14 14) u78 78),Z141,Z141⟩,⟨(R u28 Z1323 28),Z5335,(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u109 Z2314 109),Z3035⟩,⟨⟨(R u76 Z500 76),(R Z4825 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1501 29),Z5588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2522,Z3341⟩,⟨⟨Z921,(R (R Z5097 u14 14) u78 78),Z921,Z921⟩,⟨Z1763,(R (R Z6958 u64 64) u128 128),Z1763,Z1763⟩,(R u113 Z2719 113),Z3651⟩,⟨⟨(R u93 Z1083 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2015 103),(R (R Z7604 u64 64) u128 128),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u88 Z2873 88),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4131 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1161,Z5194,Z1161,Z1161⟩,⟨(R u109 Z2116 109),(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2964⟩,⟨⟨(R u65 Z227 65),Z4404,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1369 28),Z5399,(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u45 Z2383 45),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u76 Z545 76),(R Z4887 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1566 29),Z5718,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2577 49),Z3464⟩,⟨⟨Z959,(R (R Z5118 u14 14) u78 78),Z959,Z959⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z7138 u44 44) u108 108),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z2770,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4148 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1229 88),Z5235,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R Z2184 u108 108),Z2988⟩,⟨⟨Z305,(R (R (R Z4754 u14 14) u72 72) u78 78),Z305,Z305⟩,⟨(R Z1411 u92 92),Z5460,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5067 u14 14) u78 78),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5865,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,Z2626,Z3527⟩,⟨⟨Z992,(R (R Z5136 u14 14) u78 78),Z992,Z992⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2791,Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4170 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1260 29),Z5303,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R Z2237 u108 108),Z3011⟩,⟨⟨(R Z429 u13 13),(R Z4783 u72 72),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1470 29),Z5538,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2509 113),Z3317⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5084 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z6811 u44 44) u108 108),Z1736,Z1736⟩,Z2671,Z3614⟩,⟨⟨Z1031,(R (R Z5154 u14 14) u78 78),Z1031,Z1031⟩,⟨(R u104 Z1965 104),(R (R Z7500 u64 64) u128 128),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2831,Z3866⟩⟩,⟨⟨⟨Z154,(R (R Z4188 u14 14) u78 78),Z154,Z154⟩,⟨Z1342,Z5339,Z1342,Z1342⟩,(R u109 Z2322 109),Z3042⟩,⟨⟨Z512,(R Z4836 u72 72),Z512,Z512⟩,⟨(R u29 Z1507 29),Z5606,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2527 49),Z3357⟩,⟨⟨Z926,(R (R Z5101 u14 14) u78 78),Z926,Z926⟩,⟨Z1789,(R (R Z7030 u64 64) u128 128),Z1789,Z1789⟩,Z2736,Z3668⟩,⟨⟨Z1102,(R (R Z5178 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u103 Z2022 103),(R (R Z7734 u44 44) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u104 (R u88 Z2885 88) 104),(R (R (R Z3978 u14 14) u72 72) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27257 ok27257)
